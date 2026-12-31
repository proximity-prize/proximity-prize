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
def uwJ(n m v:ℕ):ℤ:=if 119001<=n+m+v then 499 else if 119000<=n+m+v then 500 else if 105900<=n+m+v then 500 else if 42000<n+m+v then 504 else 515
def uz2(H n m v width:ℕ):Prop:=
 (n+m+v<=42000/\(width<=40000 \/
   1000*(H+4*(n+m)+width)<=4564000000+2680*(n+m+v))) \/
 (1000*(H+4*(n+m)+width)<=4560300000+2341*(n+m+v)/\(98000<=n+m+v->70000<=m))
def uColorLimit(z:ℕ):ℕ:=if z<=42000 then 187000000000000000 else 208000000000000000
namespace u9h
theorem uCRX{wf n m v r t i j:ℕ}
 (short:1000*((wf:ℤ)-5242874)+1278*(2*(n:ℤ)+(m:ℤ))<=318991000+1210*(v:ℤ))
 (few:n+m<=20272)(third:n+m+v<=24100)(loss:j<=t)
 (budget:144*r+187*t+90*n+183*i<=1640000):
 uz2 (wf-1048574) n m v (3*(r+t+i)+2*(2560+n+j)):=by
 left
 refine⟨by omega,?_⟩
 have width:187*(3*(r+t+i)+2*(2560+n+j))+76*n<=9157440:=by omega
 clear budget loss
 omega
theorem uDK1(t n m v d r u h i j c w back cut:ℤ)
 (nd:12*r+18*h+18*i+11*v+5*j+2097166<=7*t+8*(n+m))
 (ur:u<=r)(jl:j<=h)(ln:w<=n)(dt:d<=t)
 (low:1000000*t+2460846*n+1230349*m-1146553*v-75293*d < 297636000000)
 (hi:119000<=n+m+v)
 (n0:0<=n)(v0:0<=v)(h0:0<=h)(i0:0<=i)(r0:0<=r)
 (c0:0<=c)(bk:0<=back)(cu:0<=cut) :
 330408028000000-1100000000*t-3050000000*n-1420000000*m+
  1329750000*v+7000000*(n+m+v)+8000000000*r+9500000000*h+8400000000*i+
  1100000000*u+8100000000*(2560+w+j) <=
  820250000*n+20000000*back+1400000000*cut+
  (if 119001<=n+m+v then 499 else 500)*10000000000+
  12000000000*c+2580250000*j:=by
 split<;>linarith
theorem diag65(t n m v d r h i j:ℤ)(j0:0<=j)
 (nd:12*r+18*h+18*i+11*v+5*j+2097166<=7*t+8*(n+m))
 (jl:j<=h)(dt:d<=t)
 (low:1000000*t+2460846*n+1230349*m-1146553*v-75293*d < 297636000000)
 (n0:0<=n)(m0:0<=m)(v0:0<=v)(h0:0<=h)(i0:0<=i)(r0:0<=r) :
 1000*(t+4194300+4*(n+m)+3*(r+h+i)+2*(2560+n+j)) <=
  4560300000+2341*(n+m+v)/\(98000<=n+m+v->70000<=m):=by
 constructor
 ·linarith
 ·intro hz;linarith
theorem uCRD{H n m v width:ℕ}(w:uz2 H n m v width)
 (top:1000*(H+4*(n+m))<=4517000000+2680*(n+m+v)) :
 (n+m+v<=42000->1000*(H+4*(n+m)+width)<=4564000000+2680*(n+m+v)) /\
 (42000<n+m+v->1000*(H+4*(n+m)+width)<=4560300000+2341*(n+m+v)):=by
 unfold uz2 at w
 constructor<;>intro h<;>omega
def extra80(z:ℕ):ℕ:=if 98000<=z then 60000 else 0
private def uFit48(z:ℕ):ℕ:=if 98000<=z then 1477360 else if z<=42000 then 1477517 else 1477461
private def uik(B N:ℕ)(d m e a b p:ℤ):Prop:=
 0<d/\0<=e/\0<=m/\0<=a/\0<=b/\(N+2:ℤ)*p<=3*d^2/\
 0<=2*a*10000-e/\0<=(a^2+2*b+p)*10000-2*a*e/\
 0<=2*a*b*10000-e*(a^2+2*b)+p*(2*a*10000-e)/\
 0<=b^2*10000-2*a*b*e+p*((a^2+2*b+p)*10000-2*a*e)/\
 (N:ℤ)*(m*(m^2+a*m+b)^2)*10000<(B:ℤ)*
  ((2*a*b*10000-e*(a^2+2*b)+p*(2*a*10000-e))*d^2-N*e*b^2)
private theorem step65{B:ℕ}(N:ℕ)(d m e a b p:ℤ)(h:uik B N d m e a b p):
 level B d ((e:ℝ)/10000) m a b p N:=by
 obtain⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩:=h
 unfold level cap c1 c2 c3 c4
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
theorem uCeq{z x y:ℕ}{s:ℤ}
 (lower:z<=42000->1000*x<=4564000000+2680*z)
 (upper:42000<z->1000*x<=4560300000+2341*z)
 (high:z<=118694)(cnt:y+z<=2097152+extra80 z)
 (shade:s<=515)(mid:42000<z->s<=504)
 (band78:105900<=z->s<=500)(late:119000<=z->s<=500)(endShade:119001<=z->s<=499):
 ∃ (N:ℕ),y<=N /\
  ∃ (l m e:ℤ)(h k p:ℝ),m<=832100/\s<=516 /\
   10000000000*l<=10423369728000000+1640250000*extra80 z-4970250000*z-4100000000*uFit48 z /\
   10000*((x:ℤ)+s)<=10000*(m+2*1479061+1048575)+7*z /\
   s*10000<=e+7*(z:ℤ) /\
   umd.level (uColorLimit z-1720000) l ((e:ℝ)/10000) m h k p N:=by
 by_cases b1834:z<=1834
 ·skip
  have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs<;>omega
  have et:extra80 z=0:=by unfold extra80;split_ifs<;>omega
  refine⟨2097152,by omega,435643,562734,5150000,533,3162,271489,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2097152 435643 562734 5150000 533 3162 271489:=by unfold uik;decide+kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs<;>omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b3820:z<=3820
 ·skip
  have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs<;>omega
  have et:extra80 z=0:=by unfold extra80;split_ifs<;>omega
  refine⟨2095317,by omega,434656,568055,5137155,532,3209,270497,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2095317 434656 568055 5137155 532 3209 270497:=by unfold uik;decide+kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs<;>omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b5949:z<=5949
 ·skip
  have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs<;>omega
  have et:extra80 z=0:=by unfold extra80;split_ifs<;>omega
  refine⟨2093331,by omega,433598,573760,5123253,533,3624,269437,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2093331 433598 573760 5123253 533 3624 269437:=by unfold uik;decide+kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs<;>omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b8202:z<=8202
 ·skip
  have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs<;>omega
  have et:extra80 z=0:=by unfold extra80;split_ifs<;>omega
  refine⟨2091202,by omega,432478,579796,5108350,533,3880,268319,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2091202 432478 579796 5108350 533 3880 268319:=by unfold uik;decide+kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs<;>omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b10558:z<=10558
 ·skip
  have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs<;>omega
  have et:extra80 z=0:=by unfold extra80;split_ifs<;>omega
  refine⟨2088949,by omega,431307,586109,5092579,533,4151,267156,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2088949 431307 586109 5092579 533 4151 267156:=by unfold uik;decide+kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs<;>omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b12989:z<=12989
 ·skip
  have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs<;>omega
  have et:extra80 z=0:=by unfold extra80;split_ifs<;>omega
  refine⟨2086593,by omega,430099,592622,5076087,532,4259,265962,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2086593 430099 592622 5076087 532 4259 265962:=by unfold uik;decide+kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs<;>omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b15462:z<=15462
 ·skip
  have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs<;>omega
  have et:extra80 z=0:=by unfold extra80;split_ifs<;>omega
  refine⟨2084162,by omega,428870,599248,5059070,532,4551,264752,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2084162 428870 599248 5059070 532 4551 264752:=by unfold uik;decide+kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs<;>omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b17942:z<=17942
 ·skip
  have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs<;>omega
  have et:extra80 z=0:=by unfold extra80;split_ifs<;>omega
  refine⟨2081689,by omega,427637,605893,5041759,532,4848,263545,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2081689 427637 605893 5041759 532 4848 263545:=by unfold uik;decide+kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs<;>omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b20394:z<=20394
 ·skip
  have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs<;>omega
  have et:extra80 z=0:=by unfold extra80;split_ifs<;>omega
  refine⟨2079209,by omega,426418,612462,5024399,533,5319,262357,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2079209 426418 612462 5024399 533 5319 262357:=by unfold uik;decide+kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs<;>omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b22783:z<=22783
 ·skip
  have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs<;>omega
  have et:extra80 z=0:=by unfold extra80;split_ifs<;>omega
  refine⟨2076757,by omega,425231,618863,5007235,532,5438,261207,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2076757 425231 618863 5007235 532 5438 261207:=by unfold uik;decide+kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs<;>omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b25077:z<=25077
 ·skip
  have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs<;>omega
  have et:extra80 z=0:=by unfold extra80;split_ifs<;>omega
  refine⟨2074368,by omega,424091,625010,4990512,533,5898,260107,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2074368 424091 625010 4990512 533 5898 260107:=by unfold uik;decide+kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs<;>omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b27249:z<=27249
 ·skip
  have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs<;>omega
  have et:extra80 z=0:=by unfold extra80;split_ifs<;>omega
  refine⟨2072074,by omega,423011,630829,4974454,533,6172,259071,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2072074 423011 630829 4974454 533 6172 259071:=by unfold uik;decide+kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs<;>omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b29278:z<=29278
 ·skip
  have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs<;>omega
  have et:extra80 z=0:=by unfold extra80;split_ifs<;>omega
  refine⟨2069902,by omega,422003,636265,4959250,533,6432,258108,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2069902 422003 636265 4959250 533 6432 258108:=by unfold uik;decide+kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs<;>omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b31149:z<=31149
 ·skip
  have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs<;>omega
  have et:extra80 z=0:=by unfold extra80;split_ifs<;>omega
  refine⟨2067873,by omega,421073,641278,4945047,533,6674,257224,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2067873 421073 641278 4945047 533 6674 257224:=by unfold uik;decide+kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs<;>omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b32855:z<=32855
 ·skip
  have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs<;>omega
  have et:extra80 z=0:=by unfold extra80;split_ifs<;>omega
  refine⟨2066002,by omega,420225,645849,4931950,533,6898,256421,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2066002 420225 645849 4931950 533 6898 256421:=by unfold uik;decide+kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs<;>omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b34396:z<=34396
 ·skip
  have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs<;>omega
  have et:extra80 z=0:=by unfold extra80;split_ifs<;>omega
  refine⟨2064296,by omega,419459,649978,4920008,535,7449,255698,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2064296 419459 649978 4920008 535 7449 255698:=by unfold uik;decide+kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs<;>omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b35772:z<=35772
 ·skip
  have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs<;>omega
  have et:extra80 z=0:=by unfold extra80;split_ifs<;>omega
  refine⟨2062755,by omega,418775,653663,4909221,534,7460,255055,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2062755 418775 653663 4909221 534 7460 255055:=by unfold uik;decide+kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs<;>omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b36992:z<=36992
 ·skip
  have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs<;>omega
  have et:extra80 z=0:=by unfold extra80;split_ifs<;>omega
  refine⟨2061379,by omega,418169,656932,4899589,535,7798,254487,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2061379 418169 656932 4899589 535 7798 254487:=by unfold uik;decide+kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs<;>omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b38064:z<=38064
 ·skip
  have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs<;>omega
  have et:extra80 z=0:=by unfold extra80;split_ifs<;>omega
  refine⟨2060159,by omega,417636,659805,4891049,535,7944,253989,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2060159 417636 659805 4891049 535 7944 253989:=by unfold uik;decide+kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs<;>omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b39001:z<=39001
 ·skip
  have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs<;>omega
  have et:extra80 z=0:=by unfold extra80;split_ifs<;>omega
  refine⟨2059087,by omega,417170,662315,4883545,536,8245,253555,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2059087 417170 662315 4883545 536 8245 253555:=by unfold uik;decide+kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs<;>omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b39814:z<=39814
 ·skip
  have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs<;>omega
  have et:extra80 z=0:=by unfold extra80;split_ifs<;>omega
  refine⟨2058150,by omega,416766,664493,4876986,536,8358,253179,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2058150 416766 664493 4876986 536 8358 253179:=by unfold uik;decide+kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs<;>omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b40517:z<=40517
 ·skip
  have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs<;>omega
  have et:extra80 z=0:=by unfold extra80;split_ifs<;>omega
  refine⟨2057337,by omega,416417,666377,4871295,537,8628,252855,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2057337 416417 666377 4871295 537 8628 252855:=by unfold uik;decide+kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs<;>omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b41120:z<=41120
 ·skip
  have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs<;>omega
  have et:extra80 z=0:=by unfold extra80;split_ifs<;>omega
  refine⟨2056634,by omega,416117,667992,4866374,536,8540,252577,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2056634 416117 667992 4866374 536 8540 252577:=by unfold uik;decide+kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs<;>omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b41637:z<=41637
 ·skip
  have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs<;>omega
  have et:extra80 z=0:=by unfold extra80;split_ifs<;>omega
  refine⟨2056031,by omega,415860,669378,4862153,537,8785,252339,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2056031 415860 669378 4862153 537 8785 252339:=by unfold uik;decide+kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs<;>omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b42000:z<=42000
 ·skip
  have hx:=lower (by omega)
  have ft:uFit48 z=1477517:=by unfold uFit48;split_ifs<;>omega
  have et:extra80 z=0:=by unfold extra80;split_ifs<;>omega
  refine⟨2055514,by omega,415679,670350,4858534,526,6946,252183,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 186999999998280000 2055514 415679 670350 4858534 526 6946 252183:=by unfold uik;decide+kernel
  have bu:uColorLimit z-1720000=186999999998280000:=by unfold uColorLimit;split_ifs<;>omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b57972:z<=57972
 ·have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:uFit48 z=1477461:=by unfold uFit48;split_ifs<;>omega
  have et:extra80 z=0:=by unfold extra80;split_ifs<;>omega
  refine⟨2055151,by omega,407764,689791,4745993,532,9785,242714,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207999999998280000 2055151 407764 689791 4745993 532 9785 242714:=by unfold uik;decide+kernel
  have bu:uColorLimit z-1720000=207999999998280000:=by unfold uColorLimit;split_ifs<;>omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b71203:z<=71203
 ·have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:uFit48 z=1477461:=by unfold uFit48;split_ifs<;>omega
  have et:extra80 z=0:=by unfold extra80;split_ifs<;>omega
  refine⟨2039179,by omega,401188,720754,4634189,538,12702,236788,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207999999998280000 2039179 401188 720754 4634189 538 12702 236788:=by unfold uik;decide+kernel
  have bu:uColorLimit z-1720000=207999999998280000:=by unfold uColorLimit;split_ifs<;>omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b81432:z<=81432
 ·have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:uFit48 z=1477461:=by unfold uFit48;split_ifs<;>omega
  have et:extra80 z=0:=by unfold extra80;split_ifs<;>omega
  refine⟨2025948,by omega,396104,744691,4541572,545,15490,232333,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207999999998280000 2025948 396104 744691 4541572 545 15490 232333:=by unfold uik;decide+kernel
  have bu:uColorLimit z-1720000=207999999998280000:=by unfold uColorLimit;split_ifs<;>omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b88941:z<=88941
 ·have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:uFit48 z=1477461:=by unfold uFit48;split_ifs<;>omega
  have et:extra80 z=0:=by unfold extra80;split_ifs<;>omega
  refine⟨2015719,by omega,392372,762261,4469969,552,17941,229132,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207999999998280000 2015719 392372 762261 4469969 552 17941 229132:=by unfold uik;decide+kernel
  have bu:uColorLimit z-1720000=207999999998280000:=by unfold uColorLimit;split_ifs<;>omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b94256:z<=94256
 ·have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:uFit48 z=1477461:=by unfold uFit48;split_ifs<;>omega
  have et:extra80 z=0:=by unfold extra80;split_ifs<;>omega
  refine⟨2008210,by omega,389730,774699,4417406,558,19905,226902,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207999999998280000 2008210 389730 774699 4417406 558 19905 226902:=by unfold uik;decide+kernel
  have bu:uColorLimit z-1720000=207999999998280000:=by unfold uColorLimit;split_ifs<;>omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b97926:z<=97926
 ·have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:uFit48 z=1477461:=by unfold uFit48;split_ifs<;>omega
  have et:extra80 z=0:=by unfold extra80;split_ifs<;>omega
  refine⟨2002895,by omega,387906,783287,4380201,562,21264,225380,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207999999998280000 2002895 387906 783287 4380201 562 21264 225380:=by unfold uik;decide+kernel
  have bu:uColorLimit z-1720000=207999999998280000:=by unfold uColorLimit;split_ifs<;>omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b97999:z<=97999
 ·have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:uFit48 z=1477461:=by unfold uFit48;split_ifs<;>omega
  have et:extra80 z=0:=by unfold extra80;split_ifs<;>omega
  refine⟨1999225,by omega,387870,783455,4354511,500,11154,225751,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207999999998280000 1999225 387870 783455 4354511 500 11154 225751:=by unfold uik;decide+kernel
  have bu:uColorLimit z-1720000=207999999998280000:=by unfold uColorLimit;split_ifs<;>omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b105499:z<=105499
 ·have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:uFit48 z=1477360:=by unfold uFit48;split_ifs<;>omega
  have et:extra80 z=60000:=by unfold extra80;split_ifs<;>omega
  refine⟨2059152,by omega,394025,801013,4354000,573,23828,226193,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207999999998280000 2059152 394025 801013 4354000 573 23828 226193:=by unfold uik;decide+kernel
  have bu:uColorLimit z-1720000=207999999998280000:=by unfold uColorLimit;split_ifs<;>omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b105899:z<=105899
 ·have hs:s<=504:=mid (by omega)
  have hx:=upper (by omega)
  have ft:uFit48 z=1477360:=by unfold uFit48;split_ifs<;>omega
  have et:extra80 z=60000:=by unfold extra80;split_ifs<;>omega
  refine⟨2051652,by omega,393826,801944,4301500,500,12275,226791,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207999999998280000 2051652 393826 801944 4301500 500 12275 226791:=by unfold uik;decide+kernel
  have bu:uColorLimit z-1720000=207999999998280000:=by unfold uColorLimit;split_ifs<;>omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b113756:z<=113756
 ·have hs:s<=500:=band78 (by omega)
  have hx:=upper (by omega)
  have ft:uFit48 z=1477360:=by unfold uFit48;split_ifs<;>omega
  have et:extra80 z=60000:=by unfold extra80;split_ifs<;>omega
  refine⟨2051252,by omega,389921,820332,4258700,588,28217,222359,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207999999998280000 2051252 389921 820332 4258700 588 28217 222359:=by unfold uik;decide+kernel
  have bu:uColorLimit z-1720000=207999999998280000:=by unfold uColorLimit;split_ifs<;>omega
  rw[bu]
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases b118694:z<=118694
 ·have hs:s<=500:=band78 (by omega)
  have hx:=upper (by omega)
  have ft:uFit48 z=1477360:=by unfold uFit48;split_ifs<;>omega
  have et:extra80 z=60000:=by unfold extra80;split_ifs<;>omega
  refine⟨2043395,by omega,387466,831887,4203701,586,28948,220412,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 207999999998280000 2043395 387466 831887 4203701 586 28948 220412:=by unfold uik;decide+kernel
  have bu:uColorLimit z-1720000=207999999998280000:=by unfold uColorLimit;split_ifs<;>omega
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
local notation (priority:=high) "X" => Polynomial.X
variable {D:ubN}
open ube ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] Ndom
open ubQ.ub2.ugW (zcop zmap zapply)
variable {U:Finset K}{P S:K->K[X]}{r t u g:K[X]}{ix loss:ℕ}
namespace udI
noncomputable section
variable (a:udI D U P S r t u g ix loss)
variable {M:Finset L}
namespace Ledger
variable {C:Finset I}(b:Ledger U D P S r t u g ix C)(w:Ground M U D P S r t u g)
def tCut50(D:ubN)(t:K[X]):=
 t.natDegree-(EuclideanDomain.gcd t (D.gj 0)).natDegree
noncomputable def gramBand78 (D:ubN):ℤ:=if 105900<=D.n0+D.n1+D.n3 then 500 else 504
def uij(D:ubN)(r t u:K[X])(ix loss c:ℕ)(s:ℤ):Prop:=
 330408028000000-1100000000*((D.W_F:ℤ)-5242874)-3050000000*(D.n0:ℤ)-1420000000*(D.n1:ℤ)+
  1329750000*(D.n3:ℤ)+
  7000000*((D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+
  8000000000*(r.natDegree:ℤ)+9500000000*(t.natDegree:ℤ)+8400000000*(ix:ℤ)+1100000000*(u.natDegree:ℤ)+
  8100000000*(loss:ℤ)<=820250000*(D.n0:ℤ)+20000000*(back49 D r t u:ℤ)+1400000000*(tCut50 D t:ℤ)+s*10000000000+12000000000*(c:ℤ)+2580250000*(ucL D t:ℤ)+1000*boostPivot79 D r t u ix
variable {s:ℤ}(ct:ChartNative47 D)(ok:∀j∈U,∃l c:ℕ,
  uij D r t u ix l c s /\2560<=l/\
  c+(S j).natDegree<=r.natDegree/\1479061<=good D P S t j C+l)
variable (fm:∀j∈U,1479061<=good D P S t j C+loss)
variable (cn:C.card=D.n0)
include a w ct ok fm cn
theorem uAeO(j:K)(hj:j∈U):
  b.bill M j+8100000000*(max 0 ((good D P S t j C:ℤ)+2560-1479061)) <=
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
 obtain⟨l,c,z,l0,c1,c2⟩:=ok j hj
 have gd50:=natDegree_le_of_dvd (EuclideanDomain.dvd_gcd a.gt a.gc)
  (ne_zero_of_dvd_ne_zero a.tn (EuclideanDomain.gcd_dvd_left t (D.gj 0)))
 have cap50:=natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left t (D.gj 0)) a.tn
 unfold uij tCut50 at z
 unfold bill bad width
 lia
theorem side48(shade:s=uwJ D.n0 D.n1 D.n3)(cap:∀i,D.k i<=3)(loC:∀i∈C,D.k i=0)(j:K)(hj:j∈U)
  (k:K)(hk:k∈U)(ne:j≠k):
  gram (b.sites M) (b.row76 (choosePivot79 D r t u ix)) j k<=10000*(s*10000000000-7000000*(bad D:ℤ)) /\
  (u9h.uFit48 (bad D)<good D P S t j C->u9h.uFit48 (bad D)<good D P S t k C ->
   gram (b.sites M) (b.row76 (choosePivot79 D r t u ix)) j k <=-100000000000000):=by
 have jp:=b.uAeO a w ct ok fm cn j hj
 have kp:=b.uAeO a w ct ok fm cn k hk
 have pair:=b.pair a w j hj k hk ne
 have sv:bad D<=42000->s=515:=by
  intro h;rw[shade];unfold uwJ;unfold bad at h;split_ifs<;>omega
 have ad:=b.adjustPivot79 a w ct cap loC cn j hj k hk s sv jp kp
 unfold bill width at jp kp ad
 unfold width at pair
 rw[gs] at ad
 constructor
 ·split at ad<;>omega
 intro hj hk
 have su:s<=515:=by rw[shade];unfold uwJ;split_ifs<;>decide
 have mid:42000<bad D->s<=504:=by
  intro e
  rw[shade]
  unfold uwJ
  unfold bad at e
  split_ifs<;>omega
 unfold u9h.uFit48 at hj hk
 split_ifs at hj hk ad<;>omega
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
local notation (priority:=high) "X" => Polynomial.X
variable {D:ubN}
open ube ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] Ndom
section
variable {U:Finset K}{P S:K->K[X]}{r t u g:K[X]}{ix loss:ℕ}
namespace udI
noncomputable section
variable (a:udI D U P S r t u g ix loss)
variable {M:Finset L}
namespace Ledger
variable {C:Finset I}(b:Ledger U D P S r t u g ix C)(w:Ground M U D P S r t u g)
def uAWb(D:ubN)(span:ℕ)(s:ℤ)(B:ℕ):Prop :=
 ∃ (N:ℕ),(targets D).card<=N /\
 ∃ (l m e:ℤ)(h k p:ℝ),m<=832100/\s<=516/\2*l+(bad D:ℤ)<=871000 /\
  (H D:ℤ)+4*((D.n0:ℤ)+D.n1)+span+s<=m+2*1479061+1048575 /\
  s*10000<=e*10000+7*(bad D:ℤ) /\
  umd.level B l e m h k p N
include a b w
theorem mass51(cap:∀i,D.k i<=3)(loC:∀i∈C,D.k i=0)(cl:C.card<=D.n0)(wide:2560<=loss)(ct:ChartNative47 D)(s:ℤ)(B:ℕ)
  (qt:uAWb D (3*(r.natDegree+t.natDegree+ix)+2*loss) s B)
  (fm:∀j∈U,1479061<=good D P S t j C+loss)
  (ok:rate D r t u ix loss s C.card) :
  U.card<=B+8322:=by
 obtain⟨N,bound,l,m,e,h,k,p,ml,sl,dl,tl,el,lv⟩:=qt
 let V:=U.filter fun j=>good D P S t j C<=1480000
 let W:=U.filter fun j=>¬good D P S t j C<=1480000
 have split:V.card+W.card=U.card:=Finset.card_filter_add_card_filter_not ..
 have up (j:K)(hj:j∈U):gram (b.sites M) (b.row76 (choose76 D r t u ix C.card 8)) j j<=m*100000000000000:=by
  have jp:=b.fee_bound a w ct ok fm j hj
  have js:1479061<=good D P S t j C+loss:=fm j hj
  have er:=(b.right w j hj).2
  have sd:=(a.base j hj).2.1
  unfold bill width at jp
  unfold heightH cover at er
  have ad:=b.adjust76 a w ct cap loC cl j hj j hj 8 (by decide)
  rw[if_pos (show (8:ℤ)=8 from rfl)] at ad
  rw[gs] at ad
  clear*-ad jp js er sd tl wide
  split at ad<;>omega
 have edge:=b.side a w ct ok fm cap loC cl wide
 have hi:W.card<=8322:=by
  apply u3i.high W (b.sites M) (b.row76 (choose76 D r t u ix C.card 8))
  ·intro i hi
   exact le_trans (up i (Finset.mem_filter.mp hi).1) (by clear*-ml;omega)
  intro i hi j hj ne
  obtain⟨im,ip⟩:=Finset.mem_filter.mp hi
  obtain⟨jm,jp⟩:=Finset.mem_filter.mp hj
  exact(edge i im j jm ne).2 sl (not_le.mp ip) (not_le.mp jp)
 have lo:V.card<=B:=by
  apply umd.scale V _ (b.row76 (choose76 D r t u ix C.card 8)) _ (b.sub w) bound (l*100000000000000) (e*100000000000000)
    (m*100000000000000) B (a:=h) (b:=k) (p:=p)
  ·simpa only [Int.cast_mul,Int.cast_ofNat,mul_div_cancel_right₀ _ (by norm_num:(100000000000000:ℝ)≠0)] using lv
  ·intro i hi
   rw[b.diag76 a]
   have bd:=b.diag i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
   clear*-bd dl
   omega
  ·exact fun i hi=>up i (Finset.mem_filter.mp hi).1
  intro i hi j hj ne
  exact le_trans (edge i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 ne).1 (by clear*-el;omega)
 omega
end Ledger
end
end udI
theorem uCR6(ct:ChartNative47 D)(cap:∀i,D.k i<=3)
  (U:Finset K)(P:K->K[X])(inj:Set.InjOn P U)(deg:∀y∈U,(P y).natDegree<=1048575)
  (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative/\D.f1.eval (P y)≠0)
  (loss:ℕ)(C:Finset I)(loC:∀i∈C,D.k i=0)
  (fits:∀y∈U,1479061<=((uff D (P y) 1 1)\C).card+loss)
  (s:ℤ)(B:ℕ)(qt:udI.Ledger.uAWb D (2*loss) s B)
  (ok:udI.Ledger.rate D 1 1 1 0 loss s C.card)(cl:C.card<=D.n0)(wide:2560<=loss) :
  U.card<=B+8322:=by
 have a:=udI.scalar inj deg graph (loss:=loss) (fun y hy=>(fits y hy).trans (Nat.add_le_add_right (Finset.card_le_card Finset.sdiff_subset) _))
 obtain⟨e⟩:=a.ledger ct cap (udI.ready_zero ct) C loC
 obtain⟨M,w⟩:=udI.ground (U:=U) (D:=D) (P:=P) (S:=fun _=>1)
  (r:=1) (t:=1) (u:=1) (g:=1)
 exact e.mass51 a w cap loC cl wide ct s B (by simpa only [natDegree_one,zero_add,mul_zero] using qt)
  (by simpa only [udI.Ledger.good,one_mul] using fits) (by simpa only [natDegree_one] using ok)
end
section
open ubQ.ub2.ugW (zcop zmap zapply)
variable {U:Finset K}{P S:K->K[X]}{r t u g:K[X]}{ix loss:ℕ}
namespace udI
noncomputable section
variable (a:udI D U P S r t u g ix loss)
variable {M:Finset L}
namespace Ledger
variable {C:Finset I}(b:Ledger U D P S r t u g ix C)(w:Ground M U D P S r t u g)
open umd (level c1 c2 c3 c4 cap)
private theorem uDBK{span:ℕ}(ar:Area D)(bound:uz2 (H D) D.n0 D.n1 D.n3 span) :
  ∃ (N:ℕ),(targets D).card+u9h.extra80 (bad D)<=N /\
  ∃ (l m e:ℤ)(h k p:ℝ),m<=832100/\uwJ D.n0 D.n1 D.n3<=516 /\
   10000000000*l<=10423369728000000+1640250000*(u9h.extra80 (bad D):ℤ)-4970250000*(bad D:ℤ)-4100000000*(u9h.uFit48 (bad D):ℤ) /\
   10000*((H D:ℤ)+4*((D.n0:ℤ)+D.n1)+span+uwJ D.n0 D.n1 D.n3)<=
    10000*(m+2*1479061+1048575)+7*(bad D:ℤ) /\
   uwJ D.n0 D.n1 D.n3*10000<=e+7*(bad D:ℤ) /\
   umd.level (uColorLimit (bad D)-1720000) l ((e:ℝ)/10000) m h k p N:=by
 have top:=ar.ok.2
 have ex:=bad_cap ar
 have rg:(targets D).card+bad D<=2097152:=by
  have u:(targets D).card<=(regular D).card:=Finset.card_image_le
  have v:=sumsR D
  unfold bad
  omega
 obtain⟨low,hi⟩:=u9h.uCRD bound (by omega)
 have su:uwJ D.n0 D.n1 D.n3<=515:=by unfold uwJ;split_ifs<;>decide
 have edge:119001<=D.n0+D.n1+D.n3->uwJ D.n0 D.n1 D.n3<=499:=by
  intro h;unfold uwJ;rw[if_pos h]
 have band78:105900<=D.n0+D.n1+D.n3->uwJ D.n0 D.n1 D.n3<=500:=by
  intro h;unfold uwJ;split_ifs<;>omega
 have late:119000<=D.n0+D.n1+D.n3->uwJ D.n0 D.n1 D.n3<=500:=by
  intro h;unfold uwJ;split_ifs<;>omega
 have mid:42000<D.n0+D.n1+D.n3->uwJ D.n0 D.n1 D.n3<=504:=by
  intro h;unfold uwJ;split_ifs<;>omega
 obtain⟨N,u,l,m,e,a,b,p,ml,sl,dl,tl,el,lv⟩:=
  u9h.uCeq (y:=(targets D).card+u9h.extra80 (bad D)) low hi (by unfold bad at ex;omega) (by unfold bad at *;omega) su mid band78 late edge
 refine⟨N,u,l,m,e,a,b,p,ml,sl,dl,?_,el,lv⟩
 push_cast at tl
 exact tl
private theorem addSites80{span:ℕ}(bound:uz2 (H D) D.n0 D.n1 D.n3 span)
 (st:ucL D t<=10000) :
 ∃A:Finset I,A.card=u9h.extra80 (bad D) /\
  ∀i∈A,D.k i=1/\i∈live76 D t/\42000<bad D:=by
 by_cases hi:98000<=bad D
 ·have big:70000<=D.n1:=by unfold uz2 at bound;unfold bad at hi;omega
  let O:=Finset.univ.filter fun i=>D.k i=1
  let P:=Finset.univ.filter fun i=>D.k i=1/\t.eval (BinaryIRSProfile.domain i)=0
  have sz:O.card=D.n1:=by rw[<-sums1];unfold O;rw[Finset.card_filter];exact Finset.sum_congr rfl fun _ _=>by unfold one flag;split_ifs<;>rfl
  have ps:P.card<=10000:=by simpa [P,ucL] using st
  have ss:P⊆O:=fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
  have num:u9h.extra80 (bad D)<=(O\P).card:=by
   rw[Finset.card_sdiff_of_subset ss,u9h.extra80,if_pos hi]
   omega
  obtain⟨A,sub,eq⟩:=Finset.exists_subset_card_eq num
  refine⟨A,eq,?_⟩
  intro i h
  obtain⟨oi,pi⟩:=Finset.mem_sdiff.mp (sub h)
  have k:=(Finset.mem_filter.mp oi).2
  exact⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,
   fun he=>pi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,he⟩)⟩,by omega⟩
 exact⟨∅,by simp [u9h.extra80,hi],by simp⟩
private def targets80(D:ubN)(A:Finset I):=targets D∪A.image (target D)
variable {A:Finset I}
 (sel:∀i∈A,D.k i=1/\i∈live76 D t/\42000<bad D)
include sel w in
private theorem subset80(cap:∀i,D.k i<=3):targets80 D A⊆b.sites M:=by
 apply Finset.union_subset (b.sub w)
 intro k hk
 obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp hk
 have hm:x i∈M:=w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
 have ss:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hm)
 exact Finset.mem_sigma.mpr ⟨ss,(b.tag76 cap i (sel i hi).2.1).1⟩
include sel a in
private theorem diagonal80(cap:∀i,D.k i<=3)(lo:∀i∈C,D.k i=0)
 (j:K)(hj:j∈U)(fit:good D P S t j C<=u9h.uFit48 (bad D)) :
 10000*(10423369728000000+1640250000*(A.card:ℤ)-4970250000*(bad D:ℤ)-4100000000*(u9h.uFit48 (bad D):ℤ))<=
   gram (targets80 D A) (b.row76 (choosePivot79 D r t u ix)) j j:=by
 have dis:Disjoint (regular D) A:=by
  refine Finset.disjoint_left.mpr ?_
  intro i hi h
  have q:=(Finset.mem_filter.mp hi).2
  have k:=(sel i h).1
  omega
 have dis':Disjoint (targets D) (A.image (target D)):=by
  refine Finset.disjoint_left.mpr ?_
  intro k hk hk'
  obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp hk
  obtain⟨l,hl,e⟩:=Finset.mem_image.mp hk'
  exact Finset.disjoint_left.mp dis hi ((target_inj D e) ▸ hl)
 let f:=b.row76 (choosePivot79 D r t u ix)
 have gr:gram (targets80 D A) f j j=gram (targets D) f j j+gram (A.image (target D)) f j j:=
  Finset.sum_union dis'
 rw[gr]
 have diag:gram (targets D) f j j=10000*gram (targets D) b.row j j:=b.diag76 a _ _
 rw[diag]
 have sz:=sumsR D
 have g:=Finset.sum_le_sum (s:=regular D) fun i hi=>(b.mark i hi).2.2 j hj
 have step (i:I)(hi:i∈A):
   16402500000000<=f j (target D i)*f j (target D i)+41000000000000*(kept50 D P S t j C i:ℤ):=by
  obtain⟨k,hv,high⟩:=sel i hi
  have zero:choosePivot79 D r t u ix=0:=by simp[choosePivot79,boostPivot79,choose76,boost76,high]
  have wt:=(b.tag76 cap i hv).2.1 k
  have hit:=b.cost76 cap lo j hj i hv
  have eq:f j (target D i)=100*(100000*b.hit76 j (target D i)-b.wt76 (target D i)):=by
   unfold f row76 row uc7.value hit76 wt76
   rw[zero]
   split<;>ring
  rw[eq]
  by_cases hh:b.hit76 j (target D i)=0
  ·rw[hh]
   have n:=Int.natCast_nonneg (kept50 D P S t j C i)
   nlinarith only[wt,n]
  have one:b.hit76 j (target D i)=1:=by unfold hit76 at hh ⊢;split<;>simp_all only [if_true,if_false,not_true_eq_false]
  have sq:=mul_self_nonneg (100*(100000*b.hit76 j (target D i)-b.wt76 (target D i)))
  omega
 have aux:=Finset.sum_le_sum step
 have hits:(∑i∈regular D∪A,kept50 D P S t j C i)<=good D P S t j C:=by
  rw[<-fits_sum]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
 have hits':(∑i∈regular D∪A,(kept50 D P S t j C i:ℤ))<=(u9h.uFit48 (bad D):ℤ):=by
  exact_mod_cast hits.trans fit
 rw[Finset.sum_union dis] at hits'
 rw[Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,<-Finset.mul_sum] at g aux
 unfold gram targets
 rw[Finset.sum_image (target_inj D).injOn,Finset.sum_image (target_inj D).injOn,bad]
 change _<=10000*(∑i∈regular D,(b.d (some (x i))).value j [y D i]*(b.d (some (x i))).value j [y D i])+_
 clear*-sz g aux hits'
 unfold bad at hits'
 omega
include a b w
theorem mass48(st:ucL D t<=10000)(wide:2560<=loss)(cap:∀i,D.k i<=3)(loC:∀i∈C,D.k i=0)(ct:ChartNative47 D)(ar:Area D)
  (span:uz2 (H D) D.n0 D.n1 D.n3 (3*(r.natDegree+t.natDegree+ix)+2*loss))
  (cn:C.card=D.n0)(s:ℤ)(B:ℕ)(hs:s=uwJ D.n0 D.n1 D.n3)(hb:B=uColorLimit (bad D)-890000)
  (fm:∀j∈U,1479061<=good D P S t j C+loss)
  (ok:∀j∈U,∃l c:ℕ,
  uij D r t u ix l c s /\2560<=l/\
  c+(S j).natDegree<=r.natDegree/\1479061<=good D P S t j C+l):
  U.card<=B+7651:=by
 subst s B
 obtain⟨N,bound,l,m,e,h,k,p,ml,sl,dl,tl,el,lv⟩:=uDBK ar (span)
 let V:=U.filter fun j=>good D P S t j C<=u9h.uFit48 (bad D)
 let W:=U.filter fun j=>¬good D P S t j C<=u9h.uFit48 (bad D)
 have split:V.card+W.card=U.card:=Finset.card_filter_add_card_filter_not ..
 have up (j:K)(hj:j∈U):gram (b.sites M) (b.row76 (choosePivot79 D r t u ix)) j j<=m*100000000000000:=by
  have jp:=b.uAeO a w ct ok fm cn j hj
  have js:1479061<=good D P S t j C+loss:=fm j hj
  have er:=(b.right w j hj).2
  have sd:=(a.base j hj).2.1
  have sv:bad D<=42000->uwJ D.n0 D.n1 D.n3=515:=by
   intro h;unfold uwJ;unfold bad at h;split_ifs<;>omega
  have ad:=b.adjustPivot79 a w ct cap loC cn j hj j hj _ sv jp jp
  unfold bill width at jp ad
  unfold heightH cover at er
  rw[gs] at ad
  clear*-ad jp js er sd tl wide
  have x:=le_max_left (0:ℤ) (good D P S t j C-1476501)
  rw[show (good D P S t j C:ℤ)+2560-1479061=good D P S t j C-1476501 by ring] at jp
  push_cast at tl jp ad
  split at ad<;>linarith
 have edge:=b.side48 a w ct ok fm cn rfl cap loC
 have sc (i j:K):
   gram (b.sites M) (fun k a=>10*(b.row76 (choosePivot79 D r t u ix)) k a) i j=100*gram (b.sites M) (b.row76 (choosePivot79 D r t u ix)) i j:=by
  unfold gram
  rw[Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _=>by ring
 have hi:W.card<=832101:=by
  apply u3i.high W (b.sites M) (fun k a=>10*(b.row76 (choosePivot79 D r t u ix)) k a)
  ·intro i hi
   rw[sc]
   have h:=up i (Finset.mem_filter.mp hi).1
   clear*-h ml
   omega
  intro i hi j hj ne
  rw[sc]
  obtain⟨im,ip⟩:=Finset.mem_filter.mp hi
  obtain⟨jm,jp⟩:=Finset.mem_filter.mp hj
  have h:=(edge i im j jm ne).2 (not_le.mp ip) (not_le.mp jp)
  omega
 obtain⟨A,ac,sel⟩:=addSites80 span st
 have asz:(targets80 D A).card<=N:=(Finset.card_union_le _ _).trans
  ((Nat.add_le_add_left Finset.card_image_le _).trans (by omega))
 have lo:V.card<=uColorLimit (bad D)-1720000:=by
  apply umd.scale V _ (b.row76 (choosePivot79 D r t u ix)) _ (b.subset80 w sel cap) asz (l*100000000000000) (e*10000000000)
    (m*100000000000000) (uColorLimit (bad D)-1720000) (a:=h) (b:=k) (p:=p)
  ·push_cast
   rw[show (e:ℝ)*10000000000/100000000000000=(e:ℝ)/10000 by ring]
   simpa only[mul_div_cancel_right₀ _ (by norm_num:(100000000000000:ℝ)≠0)] using lv
  ·intro i hi
   have bd:=b.diagonal80 a sel cap loC i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
   rw[ac] at bd
   clear*-bd dl
   omega
  ·exact fun i hi=>up i (Finset.mem_filter.mp hi).1
  intro i hi j hj ne
  exact le_trans (edge i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 ne).1 (by clear*-el;omega)
 have budgetPos:1720000<=uColorLimit (bad D):=by unfold uColorLimit;split_ifs<;>decide
 omega
end Ledger
end
end udI
section
theorem uBAG(ct:ChartNative47 D)(tp:uh7 D t)
  (res50:∀n:ugW.Normal D t,u3g D t n.G)
  (b:ugW D U P S r t u ix loss)
  (pair:∀i∈U,∀j∈U,i≠j->IsCoprime t (P i*S j+P j*S i)):
  ∃V⊆U,U.card<=V.card+4*t.natDegree /\
   ∃ (A B:K->K[X])(g:K[X]),udI D V A B r t u g ix loss /\
   (∀i∈V,∃d:K[X],P i=d*A i/\S i=d*B i) /\
   ∀i∈V,(EuclideanDomain.gcd (S i) (P i)).natDegree+(B i).natDegree<=r.natDegree /\
   uff D (P i) (S i*t) t⊆uff D (A i) (B i*t) t:=by
 obtain⟨n⟩:=ugW.uAi7 ct tp
 obtain⟨V,sub,sz,tm⟩:=n.trim U P S (fun i hi=>(b.base i hi).2.2.2.2.1) pair
 choose! A B d pa sb cop using fun i (hi:i∈V)=>uAAk (P i) (S i) (b.base i (sub hi)).1
 have dn (i:K)(hi:i∈V):d i≠0/\B i≠0:=by
  have h:=(b.base i (sub hi)).1
  rw[sb i hi] at h
  exact⟨left_ne_zero_of_mul h,right_ne_zero_of_mul h⟩
 have dd (i:K)(hi:i∈V):(d i).natDegree+(B i).natDegree=r.natDegree:=by
  rw[<-natDegree_mul (dn i hi).1 (dn i hi).2,<-sb i hi,(b.base i (sub hi)).2.1]
 have dl (i:K)(hi:i∈V):d i∣S i:=⟨_,sb i hi⟩
 have hn (i:K)(hi:i∈V):liftH D (P i) (S i*t)=(d i)^4*liftH D (A i) (B i*t):=by
  rw[pa i hi,sb i hi,mul_assoc,hmul47]
 have cr (i:K)(hi:i∈V):IsCoprime (d i) r:=
  (b.base i (sub hi)).2.2.2.2.2.of_isCoprime_of_dvd_left (dl i hi)
 refine⟨V,sub,sz,A,B,n.G,⟨b.rn,b.tn,b.un,n.gn,b.ur,n.gt,b.rt,b.rc,b.clear,b.res,
  res50 n,⟨_,n.c⟩,?_,cop,?_,?_,?_,?_,?_,?_⟩,fun i hi=>⟨_,pa i hi,sb i hi⟩,?_⟩
 ·intro i hi
  obtain⟨_,_,p,q,w,h⟩:=b.base i (sub hi)
  have div:B i∣S i:=⟨d i,(sb i hi).trans (mul_comm _ _)⟩
  exact⟨(dn i hi).2,by have:=dd i hi;omega,p.of_isCoprime_of_dvd_left div,
   q.of_isCoprime_of_dvd_left div,w.of_isCoprime_of_dvd_left div,h.of_isCoprime_of_dvd_left div⟩
 ·intro i hi
  by_cases z:A i=0
  ·simp[z]
  have h:=b.deg i (sub hi)
  rw[pa i hi,natDegree_mul (dn i hi).1 z] at h
  have:=dd i hi
  omega
 ·intro i hi
  obtain⟨g,pn,_⟩:=b.graph i (sub hi)
  rw[pa i hi,sb i hi,mul_assoc,uAHv] at g
  rw[hn i hi] at pn
  exact⟨(mul_eq_zero.mp g).resolve_left (pow_ne_zero _ (dn i hi).1),right_ne_zero_of_mul pn⟩
 ·intro i hi
  obtain⟨_,_,M,e,mc⟩:=b.graph i (sub hi)
  exact take47 (dn i hi).1 (cr i hi)
   ((cr i hi).pow_right.of_isCoprime_of_dvd_right b.ur) ((hn i hi).symm.trans e) mc
 ·intro i hi
  have cp:IsCoprime (d i) t:=(b.base i (sub hi)).2.2.2.2.1.of_isCoprime_of_dvd_left (dl i hi)
  exact take47 (dn i hi).1 cp (cp.of_isCoprime_of_dvd_right n.gt)
   ((hn i hi).symm.trans (n.hform (P i) (S i))) (tm i hi).symm
 ·intro i hi
  have h:=(b.base i (sub hi)).2.2.1.of_isCoprime_of_dvd_left (dl i hi)
  apply(b.many i (sub hi)).trans
  apply Nat.add_le_add_right
  apply Finset.card_le_card
  intro k hk
  obtain⟨mem,w,e⟩:=Finset.mem_filter.mp hk
  refine Finset.mem_filter.mpr ⟨mem,w,?_⟩
  rw[pa i hi,sb i hi,mul_assoc,eval_mul,eval_mul] at e
  apply mul_left_cancel₀ (usH h k)
  rw[e]
  ring
 ·intro i hi j hj ne
  obtain⟨nz,v⟩:=b.pair i (sub hi) j (sub hj) ne
  have eq:P i*S j+P j*S i=d i*d j*(A i*B j+A j*B i):=by
   rw[pa i hi,sb i hi,pa j hj,sb j hj]
   ring
  rw[eq] at nz v
  exact⟨right_ne_zero_of_mul nz,((cr i hi).mul_left (cr j hj)).symm.dvd_of_dvd_mul_left v⟩
 ·intro i hi
  constructor
  ·have h:EuclideanDomain.gcd (S i) (P i)∣d i:=by
    obtain⟨l,r,E⟩:=cop i hi
    have h1:=EuclideanDomain.gcd_dvd_left (S i) (P i)
    have h2:=EuclideanDomain.gcd_dvd_right (S i) (P i)
    have r0:=dvd_add (dvd_mul_of_dvd_right h2 l) (dvd_mul_of_dvd_right h1 r)
    convert r0 using 1
    rw[pa i hi,sb i hi]
    linear_combination -(d i)*E
   exact(Nat.add_le_add_right (natDegree_le_of_dvd h (dn i hi).1) _).trans (dd i hi).le
  ·have h:=(b.base i (sub hi)).2.2.1.of_isCoprime_of_dvd_left (dl i hi)
   intro k hk
   obtain⟨mem,w,e⟩:=Finset.mem_filter.mp hk
   refine Finset.mem_filter.mpr ⟨mem,w,?_⟩
   rw[pa i hi,sb i hi,mul_assoc,eval_mul,eval_mul] at e
   apply mul_left_cancel₀ (usH h k)
   rw[e]
   ring
end
section
theorem uDK2(wide:2560<=loss)(ct:ChartNative47 D)(cap:∀i,D.k i<=3)(ar:Area D)
  (p:ugW D U P S r t u ix loss)
  (tp:uh7 D t)(res50:∀n:ugW.Normal D t,u3g D t n.G)
  (pair:∀i∈U,∀j∈U,i≠j->IsCoprime t (P i*S j+P j*S i))
  (small:t.natDegree+ix<=10000)
  (span:uz2 (H D) D.n0 D.n1 D.n3 (3*(r.natDegree+t.natDegree+ix)+2*loss))
  (ha:(D.gj 2).natDegree+4*ix+5242874<=D.W_F)
  (hb:(D.gj 1).natDegree+2*ix+2+5242874<=2097152+D.W_F)
  (s:ℤ)(B:ℕ)(sl:s=uwJ D.n0 D.n1 D.n3)(ts:B=uColorLimit (udI.Ledger.bad D)-890000)
  (excl50:Finset I)(cn:excl50.card=D.n0)(zero:∀i∈excl50,D.k i=0)
  (ok:∀i∈U,∃l:ℕ,udI.Ledger.uij D r t u ix l
   (EuclideanDomain.gcd (S i) (P i)).natDegree s /\
   2560<=l/\l<=loss/\1479061<=((uff D (P i) (S i*t) t)\excl50).card+l):
  U.card<=B+47651:=by
 obtain⟨V,sub,sz,A,C,h,a,_,clean⟩:=uBAG ct tp res50 p pair
 obtain⟨e⟩:=a.ledger ct cap (udI.uAhO ct (by omega) ha hb) excl50 zero
 obtain⟨M,w⟩:=udI.ground (U:=V) (D:=D) (P:=A) (S:=C)
  (r:=r) (t:=t) (u:=u) (g:=h)
 have news(i:K)(hi:i∈V): ∃l c:ℕ,udI.Ledger.uij D r t u ix l c s /\2560<=l/\
   c+(C i).natDegree<=r.natDegree/\l<=loss/\1479061<=udI.Ledger.good D A C t i excl50+l:=by
  obtain⟨l,pay,l0,fee,fit⟩:=ok i (sub hi)
  refine⟨l,_,pay,l0,(clean i hi).1,fee,fit.trans (Nat.add_le_add_right (Finset.card_le_card ?_) _)⟩
  exact Finset.sdiff_subset_sdiff (clean i hi).2 (Finset.Subset.refl _)
 have main:=e.mass48 a w ((ulf D tp.tn).trans (by omega)) wide cap zero ct ar span cn s B sl ts (fun i hi=>by
  obtain⟨_,_,_,_,_,fee,fit⟩:=news i hi
  exact fit.trans (Nat.add_le_add_left fee _)) (fun i hi=>by
  obtain⟨l,c,price,l0,de,_,fit⟩:=news i hi
  exact⟨l,c,price,l0,de,fit⟩)
 omega
