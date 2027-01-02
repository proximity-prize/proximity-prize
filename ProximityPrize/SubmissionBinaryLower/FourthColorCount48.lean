import ProximityPrize.SubmissionBinaryLower.FourthPoleTaper48
import ProximityPrize.SubmissionBinaryLower.UnitDiagonal72
import ProximityPrize.SubmissionBinaryLower.TJoin60
set_option Elab.async false
set_option linter.all false
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.Ew.Ns
open umd (level c1 c2 c3 c4 cap)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5300
def uwJ(n m v:ℕ):ℤ:=if 120301<=n+m+v then 499 else if 120300<=n+m+v then 500 else if 105900<=n+m+v then 500 else if 42000<n+m+v then 504 else 515
def uz2(H n m v width:ℕ):Prop:=
 (n+m+v<=42000/\(width<=40000 \/
   1000*(H+4*(n+m)+width)<=4564000000+2680*(n+m+v))) \/
 (1000*(H+4*(n+m)+width)<=4562100000+2341*(n+m+v)/\(98000<=n+m+v->70000<=m))
def aik(z:ℕ):ℕ:=if z<=42000 then 187000000000000000 else 208000000000000000
namespace u9h
lemma lZq{wf n m v r t i j:ℕ}
 (b:1000*((wf:ℤ)-5242874)+1278*(2*(n:ℤ)+(m:ℤ))<=319555000+1210*(v:ℤ))
 (e:n+m<=20272)(c:n+m+v<=24100)(Di:j<=t)
 (a:139*r+187*t+90*n+183*i<=1640000):
 uz2 (wf-1048574) n m v (3*(r+t+i)+2*(2560+n+j)):=by
 left
 refine⟨by omega,?_⟩
 have d:187*(3*(r+t+i)+2*(2560+n+j))+76*n<=9157440:=by omega
 clear a Di
 omega
lemma mlL(t n m v d r u h i j c w back jS:ℤ)
 (p:12*r+18*h+18*i+11*v+5*j+2097166<=7*t+8*(n+m))
 (s:u<=r)(l:j<=h)(o:w<=n)(dt:d<=t)
 (a:1000000*t+2460846*n+1230349*m-1146553*v-75293*d < 298224000000)
 (g:120300<=n+m+v)
 (n0:0<=n)(x:0<=v)(h0:0<=h)(k:0<=i)(q:0<=r)
 (e:0<=c)(b:0<=back)(f:0<=jS):
 331056028000000-1100000000*t-3050000000*n-1420000000*m+
  1329750000*v+7000000*(n+m+v)+8000000000*r+9500000000*h+8400000000*i+
  1100000000*u+8100000000*(2560+w+j) <=
  820250000*n+20000000*back+1400000000*jS+
  (if 120301<=n+m+v then 499 else 500)*10000000000+
  12000000000*c+2580250000*j:=by
 split<;>linarith
lemma i6j(t n m v d r h i j:ℤ)(e:0<=j)
 (sh:1000*t+1300*(2*n+m)<=320796000+1197*v)
 (g:12*r+18*h+18*i+11*v+5*j+2097166<=7*t+8*(n+m))
 (f:j<=h)(dt:d<=t)
 (a:1000000*t+2460846*n+1230349*m-1146553*v-75293*d < 298224000000)
 (n0:0<=n)(m0:0<=m)(l:0<=v)(h0:0<=h)(c:0<=i)(k:0<=r):
 1000*(t+4194300+4*(n+m)+3*(r+h+i)+2*(2560+n+j)) <=
  4562100000+2341*(n+m+v)/\(98000<=n+m+v->70000<=m):=by
 constructor
 ·linarith
 ·intro b;linarith
lemma lZe{H n m v width:ℕ}(w:uz2 H n m v width)
 (top:1000*(H+4*(n+m))<=4517000000+2680*(n+m+v)):
 (n+m+v<=42000->1000*(H+4*(n+m)+width)<=4564000000+2680*(n+m+v)) /\
 (42000<n+m+v->1000*(H+4*(n+m)+width)<=4562100000+2341*(n+m+v)):=by
 unfold uz2 at w
 constructor<;>intro h<;>omega
def aiN(z:ℕ):ℕ:=if 98000<=z then 60000 else 0
private def aiH(z:ℕ):ℕ:=if 98000<=z then 1477360 else if z<=42000 then 1477517 else 1477461
private def uik(B N:ℕ)(d m e a b p:ℤ):Prop:=
 0<d/\0<=e/\0<=m/\0<=a/\0<=b/\(N+2:ℤ)*p<=3*d^2/\
 0<=2*a*10000-e/\0<=(a^2+2*b+p)*10000-2*a*e/\
 0<=2*a*b*10000-e*(a^2+2*b)+p*(2*a*10000-e)/\
 0<=b^2*10000-2*a*b*e+p*((a^2+2*b+p)*10000-2*a*e)/\
 (N:ℤ)*(m*(m^2+a*m+b)^2)*10000<(B:ℤ)*
  ((2*a*b*10000-e*(a^2+2*b)+p*(2*a*10000-e))*d^2-N*e*b^2)
private lemma aZO{B:ℕ}(N:ℕ)(d m e a b p:ℤ)(h:uik B N d m e a b p):
 level B d ((e:ℝ)/10000) m a b p N:=by
 obtain⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,rR⟩:=h
 unfold level cap c1 c2 c3 c4
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact_mod_cast h0
 ·exact div_nonneg (by exact_mod_cast h1) (by norm_num)
 ·exact_mod_cast h2
 ·exact_mod_cast h3
 ·exact_mod_cast h4
 ·exact_mod_cast h5
 ·have c:=Int.cast_nonneg (R:=ℝ) h6
  push_cast at c
  linarith only[c]
 ·have c:=Int.cast_nonneg (R:=ℝ) h7
  push_cast at c
  linarith only[c]
 ·have c:=Int.cast_nonneg (R:=ℝ) h8
  push_cast at c
  linarith only[c]
 ·have c:=Int.cast_nonneg (R:=ℝ) h9
  push_cast at c
  linarith only[c]
 ·have c:=(Int.cast_lt (R:=ℝ)).mpr rR
  push_cast at c
  norm_num
  linarith only[c]
lemma l9G{z x y:ℕ}{s:ℤ}
 (b:z<=42000->1000*x<=4564000000+2680*z)
 (d:42000<z->1000*x<=4562100000+2341*z)
 (wq:z<=122083)(ws:y+z<=2097152+aiN z)
 (wp:s<=515)(o:42000<z->s<=504)
 (n:105900<=z->s<=500)(wr:120300<=z->s<=500)(q:120301<=z->s<=499):
 ∃ (N:ℕ),y<=N /\
  ∃ (l m e:ℤ)(h k p:ℝ),m<=850000/\s<=516 /\
   10000000000*l<=10423369728000000+1640250000*aiN z-4970250000*z-4100000000*aiH z /\
   10000*((x:ℤ)+s)<=10000*(m+2*1478981+1048575)+7*z /\
   s*10000<=e+7*(z:ℤ) /\
   umd.level (aik z-1750000) l ((e:ℝ)/10000) m h k p N:=by
 by_cases wl:z<=1824
 ·skip
  have j:=b (by omega)
  have g:aiH z=1477517:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=0:=by unfold aiN;split_ifs<;>omega
  refine⟨2097152,by omega,435648,562867,5150000,533,3244,271495,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 186999999998250000 2097152 435648 562867 5150000 533 3244 271495:=by unfold uik;decide+kernel
  have c:aik z-1750000=186999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 by_cases wm:z<=3799
 ·skip
  have j:=b (by omega)
  have g:aiH z=1477517:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=0:=by unfold aiN;split_ifs<;>omega
  refine⟨2095327,by omega,434666,568159,5137225,533,3421,270508,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 186999999998250000 2095327 434666 568159 5137225 533 3421 270508:=by unfold uik;decide+kernel
  have c:aik z-1750000=186999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 by_cases wn:z<=5914
 ·skip
  have j:=b (by omega)
  have g:aiH z=1477517:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=0:=by unfold aiN;split_ifs<;>omega
  refine⟨2093352,by omega,433615,573826,5123400,533,3618,269455,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 186999999998250000 2093352 433615 573826 5123400 533 3618 269455:=by unfold uik;decide+kernel
  have c:aik z-1750000=186999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 by_cases wo:z<=8154
 ·skip
  have j:=b (by omega)
  have g:aiH z=1477517:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=0:=by unfold aiN;split_ifs<;>omega
  refine⟨2091237,by omega,432502,579827,5108595,533,3838,268345,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 186999999998250000 2091237 432502 579827 5108595 533 3838 268345:=by unfold uik;decide+kernel
  have c:aik z-1750000=186999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 by_cases C:z<=10494
 ·skip
  have j:=b (by omega)
  have g:aiH z=1477517:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=0:=by unfold aiN;split_ifs<;>omega
  refine⟨2088997,by omega,431339,586097,5092915,533,4082,267190,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 186999999998250000 2088997 431339 586097 5092915 533 4082 267190:=by unfold uik;decide+kernel
  have c:aik z-1750000=186999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 by_cases D:z<=12910
 ·skip
  have j:=b (by omega)
  have g:aiH z=1477517:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=0:=by unfold aiN;split_ifs<;>omega
  refine⟨2086657,by omega,430138,592570,5076535,533,4344,266002,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 186999999998250000 2086657 430138 592570 5076535 533 4344 266002:=by unfold uik;decide+kernel
  have c:aik z-1750000=186999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 by_cases E:z<=15369
 ·skip
  have j:=b (by omega)
  have g:aiH z=1477517:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=0:=by unfold aiN;split_ifs<;>omega
  refine⟨2084241,by omega,428916,599158,5059623,532,4627,264799,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 186999999998250000 2084241 428916 599158 5059623 532 4627 264799:=by unfold uik;decide+kernel
  have c:aik z-1750000=186999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 by_cases G:z<=17836
 ·skip
  have j:=b (by omega)
  have g:aiH z=1477517:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=0:=by unfold aiN;split_ifs<;>omega
  refine⟨2081782,by omega,427690,605769,5042410,533,4928,263599,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 186999999998250000 2081782 427690 605769 5042410 533 4928 263599:=by unfold uik;decide+kernel
  have c:aik z-1750000=186999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 by_cases H:z<=20274
 ·skip
  have j:=b (by omega)
  have g:aiH z=1477517:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=0:=by unfold aiN;split_ifs<;>omega
  refine⟨2079315,by omega,426478,612301,5025141,533,5241,262418,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 186999999998250000 2079315 426478 612301 5025141 533 5241 262418:=by unfold uik;decide+kernel
  have c:aik z-1750000=186999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 by_cases J:z<=22650
 ·skip
  have j:=b (by omega)
  have g:aiH z=1477517:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=0:=by unfold aiN;split_ifs<;>omega
  refine⟨2076877,by omega,425297,618667,5008075,533,5562,261273,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 186999999998250000 2076877 425297 618667 5008075 533 5562 261273:=by unfold uik;decide+kernel
  have c:aik z-1750000=186999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 by_cases M:z<=24934
 ·skip
  have j:=b (by omega)
  have g:aiH z=1477517:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=0:=by unfold aiN;split_ifs<;>omega
  refine⟨2074501,by omega,424162,624787,4991443,533,5886,260178,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 186999999998250000 2074501 424162 624787 4991443 533 5886 260178:=by unfold uik;decide+kernel
  have c:aik z-1750000=186999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 by_cases O:z<=27099
 ·skip
  have j:=b (by omega)
  have g:aiH z=1477517:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=0:=by unfold aiN;split_ifs<;>omega
  refine⟨2072217,by omega,423086,630587,4975455,533,6208,259145,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 186999999998250000 2072217 423086 630587 4975455 533 6208 259145:=by unfold uik;decide+kernel
  have c:aik z-1750000=186999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 by_cases P:z<=29121
 ·skip
  have j:=b (by omega)
  have g:aiH z=1477517:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=0:=by unfold aiN;split_ifs<;>omega
  refine⟨2070052,by omega,422081,636005,4960300,534,6525,258185,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 186999999998250000 2070052 422081 636005 4960300 534 6525 258185:=by unfold uik;decide+kernel
  have c:aik z-1750000=186999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 by_cases Q:z<=30990
 ·skip
  have j:=b (by omega)
  have g:aiH z=1477517:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=0:=by unfold aiN;split_ifs<;>omega
  refine⟨2068030,by omega,421152,641012,4946146,534,6827,257301,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 186999999998250000 2068030 421152 641012 4946146 534 6827 257301:=by unfold uik;decide+kernel
  have c:aik z-1750000=186999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 by_cases R:z<=32694
 ·skip
  have j:=b (by omega)
  have g:aiH z=1477517:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=0:=by unfold aiN;split_ifs<;>omega
  refine⟨2066161,by omega,420305,645577,4933063,534,7116,256499,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 186999999998250000 2066161 420305 645577 4933063 534 7116 256499:=by unfold uik;decide+kernel
  have c:aik z-1750000=186999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 by_cases S:z<=34233
 ·skip
  have j:=b (by omega)
  have g:aiH z=1477517:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=0:=by unfold aiN;split_ifs<;>omega
  refine⟨2064457,by omega,419540,649701,4921135,535,7384,255777,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 186999999998250000 2064457 419540 649701 4921135 535 7384 255777:=by unfold uik;decide+kernel
  have c:aik z-1750000=186999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 by_cases T:z<=35609
 ·skip
  have j:=b (by omega)
  have g:aiH z=1477517:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=0:=by unfold aiN;split_ifs<;>omega
  refine⟨2062918,by omega,418856,653388,4910362,535,7632,255134,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 186999999998250000 2062918 418856 653388 4910362 535 7632 255134:=by unfold uik;decide+kernel
  have c:aik z-1750000=186999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 by_cases U:z<=36829
 ·skip
  have j:=b (by omega)
  have g:aiH z=1477517:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=0:=by unfold aiN;split_ifs<;>omega
  refine⟨2061542,by omega,418250,656656,4900730,535,7858,254566,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 186999999998250000 2061542 418250 656656 4900730 535 7858 254566:=by unfold uik;decide+kernel
  have c:aik z-1750000=186999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 by_cases V:z<=37903
 ·skip
  have j:=b (by omega)
  have g:aiH z=1477517:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=0:=by unfold aiN;split_ifs<;>omega
  refine⟨2060322,by omega,417716,659534,4892190,536,8060,254066,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 186999999998250000 2060322 417716 659534 4892190 536 8060 254066:=by unfold uik;decide+kernel
  have c:aik z-1750000=186999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 by_cases W:z<=38843
 ·skip
  have j:=b (by omega)
  have g:aiH z=1477517:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=0:=by unfold aiN;split_ifs<;>omega
  refine⟨2059248,by omega,417249,662052,4884672,536,8242,253631,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 186999999998250000 2059248 417249 662052 4884672 536 8242 253631:=by unfold uik;decide+kernel
  have c:aik z-1750000=186999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 by_cases i:z<=39658
 ·skip
  have j:=b (by omega)
  have g:aiH z=1477517:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=0:=by unfold aiN;split_ifs<;>omega
  refine⟨2058308,by omega,416843,664235,4878092,536,8403,253253,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 186999999998250000 2058308 416843 664235 4878092 536 8403 253253:=by unfold uik;decide+kernel
  have c:aik z-1750000=186999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 by_cases F:z<=40363
 ·skip
  have j:=b (by omega)
  have g:aiH z=1477517:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=0:=by unfold aiN;split_ifs<;>omega
  refine⟨2057493,by omega,416493,666124,4872387,537,8544,252928,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 186999999998250000 2057493 416493 666124 4872387 537 8544 252928:=by unfold uik;decide+kernel
  have c:aik z-1750000=186999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 by_cases wa:z<=40969
 ·skip
  have j:=b (by omega)
  have g:aiH z=1477517:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=0:=by unfold aiN;split_ifs<;>omega
  refine⟨2056788,by omega,416192,667747,4867452,537,8667,252649,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 186999999998250000 2056788 416192 667747 4867452 537 8667 252649:=by unfold uik;decide+kernel
  have c:aik z-1750000=186999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 by_cases wb:z<=41488
 ·skip
  have j:=b (by omega)
  have g:aiH z=1477517:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=0:=by unfold aiN;split_ifs<;>omega
  refine⟨2056182,by omega,415934,669138,4863210,537,8774,252410,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 186999999998250000 2056182 415934 669138 4863210 537 8774 252410:=by unfold uik;decide+kernel
  have c:aik z-1750000=186999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 by_cases wc:z<=41933
 ·skip
  have j:=b (by omega)
  have g:aiH z=1477517:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=0:=by unfold aiN;split_ifs<;>omega
  refine⟨2055663,by omega,415713,670330,4859577,537,8865,252206,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 186999999998250000 2055663 415713 670330 4859577 537 8865 252206:=by unfold uik;decide+kernel
  have c:aik z-1750000=186999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 by_cases wd:z<=42000
 ·skip
  have j:=b (by omega)
  have g:aiH z=1477517:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=0:=by unfold aiN;split_ifs<;>omega
  refine⟨2055218,by omega,415679,670510,4856462,538,9059,252219,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 186999999998250000 2055218 415679 670510 4856462 538 9059 252219:=by unfold uik;decide+kernel
  have c:aik z-1750000=186999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 by_cases we:z<=57721
 ·have r:s<=504:=o (by omega)
  have j:=d (by omega)
  have g:aiH z=1477461:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=0:=by unfold aiN;split_ifs<;>omega
  refine⟨2055151,by omega,407889,691163,4745993,533,9877,242862,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 207999999998250000 2055151 407889 691163 4745993 533 9877 242862:=by unfold uik;decide+kernel
  have c:aik z-1750000=207999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 by_cases wf:z<=70727
 ·have r:s<=504:=o (by omega)
  have j:=d (by omega)
  have g:aiH z=1477461:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=0:=by unfold aiN;split_ifs<;>omega
  refine⟨2039430,by omega,401424,721599,4635946,539,12849,237038,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 207999999998250000 2039430 401424 721599 4635946 539 12849 237038:=by unfold uik;decide+kernel
  have c:aik z-1750000=207999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 by_cases wg:z<=80779
 ·have r:s<=504:=o (by omega)
  have j:=d (by omega)
  have g:aiH z=1477461:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=0:=by unfold aiN;split_ifs<;>omega
  refine⟨2026424,by omega,396428,745122,4544904,546,15676,232658,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 207999999998250000 2026424 396428 745122 4544904 546 15676 232658:=by unfold uik;decide+kernel
  have c:aik z-1750000=207999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 by_cases wh:z<=88164
 ·have r:s<=504:=o (by omega)
  have j:=d (by omega)
  have g:aiH z=1477461:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=0:=by unfold aiN;split_ifs<;>omega
  refine⟨2016372,by omega,392758,762403,4474540,553,18102,229509,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 207999999998250000 2016372 392758 762403 4474540 553 18102 229509:=by unfold uik;decide+kernel
  have c:aik z-1750000=207999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 by_cases wi:z<=93397
 ·have r:s<=504:=o (by omega)
  have j:=d (by omega)
  have g:aiH z=1477461:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=0:=by unfold aiN;split_ifs<;>omega
  refine⟨2008987,by omega,390157,774649,4422845,559,20025,227312,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 207999999998250000 2008987 390157 774649 4422845 559 20025 227312:=by unfold uik;decide+kernel
  have c:aik z-1750000=207999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 by_cases wj:z<=97017
 ·have r:s<=504:=o (by omega)
  have j:=d (by omega)
  have g:aiH z=1477461:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=0:=by unfold aiN;split_ifs<;>omega
  refine⟨2003754,by omega,388358,783119,4386214,564,21462,225808,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 207999999998250000 2003754 388358 783119 4386214 564 21462 225808:=by unfold uik;decide+kernel
  have c:aik z-1750000=207999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 by_cases wk:z<=97999
 ·have r:s<=504:=o (by omega)
  have j:=d (by omega)
  have g:aiH z=1477461:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=0:=by unfold aiN;split_ifs<;>omega
  refine⟨2000134,by omega,387870,785416,4360874,571,23197,225649,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 207999999998250000 2000134 387870 785416 4360874 571 23197 225649:=by unfold uik;decide+kernel
  have c:aik z-1750000=207999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 by_cases t:z<=105167
 ·have r:s<=504:=o (by omega)
  have j:=d (by omega)
  have g:aiH z=1477360:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=60000:=by unfold aiN;split_ifs<;>omega
  refine⟨2059152,by omega,394190,802195,4354000,576,24324,226382,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 207999999998250000 2059152 394190 802195 4354000 576 24324 226382:=by unfold uik;decide+kernel
  have c:aik z-1750000=207999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 by_cases u:z<=105899
 ·have r:s<=504:=o (by omega)
  have j:=d (by omega)
  have g:aiH z=1477360:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=60000:=by unfold aiN;split_ifs<;>omega
  refine⟨2051984,by omega,393826,803904,4303824,593,28608,226754,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 207999999998250000 2051984 393826 803904 4303824 593 28608 226754:=by unfold uik;decide+kernel
  have c:aik z-1750000=207999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 by_cases v:z<=113414
 ·have r:s<=500:=n (by omega)
  have j:=d (by omega)
  have g:aiH z=1477360:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=60000:=by unfold aiN;split_ifs<;>omega
  refine⟨2051252,by omega,390091,821492,4258700,589,28487,222553,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 207999999998250000 2051252 390091 821492 4258700 589 28487 222553:=by unfold uik;decide+kernel
  have c:aik z-1750000=207999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 by_cases w:z<=118176
 ·have r:s<=500:=n (by omega)
  have j:=d (by omega)
  have g:aiH z=1477360:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=60000:=by unfold aiN;split_ifs<;>omega
  refine⟨2043737,by omega,387724,832635,4206095,599,31118,220668,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 207999999998250000 2043737 387724 832635 4206095 599 31118 220668:=by unfold uik;decide+kernel
  have c:aik z-1750000=207999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 by_cases A:z<=120300
 ·have r:s<=500:=n (by omega)
  have j:=d (by omega)
  have g:aiH z=1477360:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=60000:=by unfold aiN;split_ifs<;>omega
  refine⟨2038975,by omega,386668,837604,4172761,607,33341,219981,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 207999999998250000 2038975 386668 837604 4172761 607 33341 219981:=by unfold uik;decide+kernel
  have c:aik z-1750000=207999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 by_cases B:z<=122083
 ·have r:s<=499:=q (by omega)
  have j:=d (by omega)
  have g:aiH z=1477360:=by unfold aiH;split_ifs<;>omega
  have f:aiN z=60000:=by unfold aiN;split_ifs<;>omega
  refine⟨2036851,by omega,385782,841775,4147893,612,34782,219202,by decide,by omega,by omega,by omega,by omega,?_⟩
  have a:uik 207999999998250000 2036851 385782 841775 4147893 612 34782 219202:=by unfold uik;decide+kernel
  have c:aik z-1750000=207999999998250000:=by unfold aik;split_ifs<;>omega
  rw[c]
  exact_mod_cast aZO _ _ _ _ _ _ _ a
 omega
end u9h
end ProximityPrize.SubmissionBinaryLower.Ew.Ns
end EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.Ew.Ns
open Polynomial ubi NQ lY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open TK
open scoped Classical BigOperators
section
set_option maxHeartbeats 350000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
open jZ ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] jF
open ubQ.ub2.ugW (amh VH aum)
variable {U:Finset K}{P S:K->K[X]}{r t u g:K[X]}{ix Di:ℕ}
namespace ME
noncomputable section
variable (a:ME D U P S r t u g ix Di)
variable {M:Finset L}
namespace UM
variable {C:Finset I}(b:UM U D P S r t u g ix C)(w:atu M U D P S r t u g)
def ce6(D:kA)(t:K[X]):=
 t.natDegree-(EuclideanDomain.gcd t (D.gj 0)).natDegree
noncomputable def aCC (D:kA):ℤ:=if 105900<=D.n0+D.n1+D.n3 then 500 else 504
def uij(D:kA)(r t u:K[X])(ix Di c:ℕ)(s:ℤ):Prop:=
 331056028000000-1100000000*((D.W_F:ℤ)-5242874)-3050000000*(D.n0:ℤ)-1420000000*(D.n1:ℤ)+
  1329750000*(D.n3:ℤ)+
  7000000*((D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+
  8000000000*(r.natDegree:ℤ)+9500000000*(t.natDegree:ℤ)+8400000000*(ix:ℤ)+1100000000*(u.natDegree:ℤ)+
  8100000000*(Di:ℤ)<=820250000*(D.n0:ℤ)+20000000*(aK8 D r t u:ℤ)+1400000000*(ce6 D t:ℤ)+s*10000000000+12000000000*(c:ℤ)+2580250000*(Df D t:ℤ)+1000*aOK D r t u ix
variable {s:ℤ}(ct:adH D)(ok:∀j∈U,∃l c:ℕ,
  uij D r t u ix l c s /\2560<=l/\
  c+(S j).natDegree<=r.natDegree/\1478981<=good D P S t j C+l)
variable (fm:∀j∈U,1478981<=good D P S t j C+Di)
variable (cn:C.card=D.n0)
include a w ct ok fm cn
lemma fq4(j:K)(e:j∈U):
  b.OZ M j+8100000000*(max 0 ((good D P S t j C:ℤ)+2560-1478981)) <=
   s*10000000000-7000000*(jR D:ℤ)+1000*aOK D r t u ix:=by
 have h:=b.a9w w ct
 have g:=(b.right w j e).1
 have k:=D.hWF_lo
 norm_num[wY] at k
 unfold R TK.H at h
 unfold aLF cover TK.H at g
 have lc:=b.lc
 have m:=natDegree_le_of_dvd a.gt a.tn
 have n:=(a.base j e).2.1
 obtain⟨l,c,z,l0,c1,c2⟩:=ok j e
 have f:=natDegree_le_of_dvd (EuclideanDomain.dvd_gcd a.gt a.gc)
  (ne_zero_of_dvd_ne_zero a.tn (EuclideanDomain.gcd_dvd_left t (D.gj 0)))
 have d:=natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left t (D.gj 0)) a.tn
 unfold uij ce6 at z
 unfold OZ jR width
 lia
lemma jcf(c:s=uwJ D.n0 D.n1 D.n3)(cap:∀i,D.k i<=3)(l:∀i∈C,D.k i=0)(j:K)(d:j∈U)
  (k:K)(f:k∈U)(p:j≠k):
  gram (b.GA M) (b.aIY (bl0 D r t u ix)) j k<=10000*(s*10000000000-7000000*(jR D:ℤ)) /\
  (u9h.aiH (jR D)<good D P S t j C->u9h.aiH (jR D)<good D P S t k C ->
   gram (b.GA M) (b.aIY (bl0 D r t u ix)) j k <=-100000000000000):=by
 have m:=b.fq4 a w ct ok fm cn j d
 have n:=b.fq4 a w ct ok fm cn k f
 have pair:=b.pair a w j d k f p
 have q:jR D<=42000->s=515:=by
  intro h;rw[c];unfold uwJ;unfold jR at h;split_ifs<;>omega
 have g:=b.fFT a w ct cap l cn j d k f s q m n
 unfold OZ width at m n g
 unfold width at pair
 rw[gs] at g
 constructor
 ·split at g<;>omega
 intro d f
 have v:s<=515:=by rw[c];unfold uwJ;split_ifs<;>decide
 have o:42000<jR D->s<=504:=by
  intro e
  rw[c]
  unfold uwJ
  unfold jR at e
  split_ifs<;>omega
 unfold u9h.aiH at d f
 split_ifs at d f g<;>omega
end UM
end
end ME
end
section
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
open jZ ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] jF
section
variable {U:Finset K}{P S:K->K[X]}{r t u g:K[X]}{ix Di:ℕ}
namespace ME
noncomputable section
variable (a:ME D U P S r t u g ix Di)
variable {M:Finset L}
namespace UM
variable {C:Finset I}(b:UM U D P S r t u g ix C)(w:atu M U D P S r t u g)
def ehr(D:kA)(c:ℕ)(s:ℤ)(B:ℕ):Prop:=
 ∃ (N:ℕ),(targets D).card<=N /\
 ∃ (l m e:ℤ)(h k p:ℝ),m<=850000/\s<=516/\2*l+(jR D:ℤ)<=873180 /\
  (H D:ℤ)+4*((D.n0:ℤ)+D.n1)+c+s<=m+2*1478981+1048575 /\
  s*10000<=e*10000+7*(jR D:ℤ) /\
  umd.level B l e m h k p N
include a b w
lemma btH(cap:∀i,D.k i<=3)(n:∀i∈C,D.k i=0)(z:C.card<=D.n0)(g:2560<=Di)(v:adH D)(s:ℤ)(B:ℕ)
  (O:ehr D (3*(r.natDegree+t.natDegree+ix)+2*Di) s B)
  (x:∀j∈U,1478981<=good D P S t j C+Di)
  (E:rate D r t u ix Di s C.card):
  U.card<=B+8501:=by
 obtain⟨N,bound,l,m,e,h,k,p,ml,sl,dl,tl,el,lv⟩:=O
 let V:=U.filter fun j=>good D P S t j C<=1477425
 let W:=U.filter fun j=>¬good D P S t j C<=1477425
 have split:V.card+W.card=U.card:=Finset.card_filter_add_card_filter_not ..
 have G (j:K)(d:j∈U):gram (b.GA M) (b.aIY (bhV D r t u ix C.card 8)) j j<=m*100000000000000:=by
  have q:=b.bZz a w v E x j d
  have J:1478981<=good D P S t j C+Di:=x j d
  have A:=(b.right w j d).2
  have Q:=(a.base j d).2.1
  unfold OZ width at q
  unfold aLF cover at A
  have o:=b.cRg a w v cap n z j d j d 8 (by decide)
  rw[if_pos (show (8:ℤ)=8 from rfl)] at o
  rw[gs] at o
  clear*-o q J A Q tl g
  split at o<;>omega
 have f:=b.side a w v E x cap n z g
 have c:W.card<=8501:=by
  apply u3i.high W (b.GA M) (b.aIY (bhV D r t u ix C.card 8))
  ·intro i c
   exact le_trans (G i (Finset.mem_filter.mp c).1) (by clear*-ml;omega)
  intro i c j d y
  obtain⟨im,ip⟩:=Finset.mem_filter.mp c
  obtain⟨jm,q⟩:=Finset.mem_filter.mp d
  exact(f i im j jm y).2 sl (not_le.mp ip) (not_le.mp q)
 have R:V.card<=B:=by
  apply umd.scale V _ (b.aIY (bhV D r t u ix C.card 8)) _ (b.sub w) bound (l*100000000000000) (e*100000000000000)
    (m*100000000000000) B (a:=h) (b:=k) (p:=p)
  ·simpa only[Int.cast_mul,Int.cast_ofNat,mul_div_cancel_right₀ _ (by norm_num:(100000000000000:ℝ)≠0)] using lv
  ·intro i c
   rw[b.eBu a]
   have H:=b.diag i (Finset.mem_filter.mp c).1 (Finset.mem_filter.mp c).2
   clear*-H dl
   omega
  ·exact fun i c=>G i (Finset.mem_filter.mp c).1
  intro i c j d y
  exact le_trans (f i (Finset.mem_filter.mp c).1 j (Finset.mem_filter.mp d).1 y).1 (by clear*-el;omega)
 omega
end UM
end
end ME
lemma lY8(h:adH D)(cap:∀i,D.k i<=3)
  (U:Finset K)(P:K->K[X])(j:Set.InjOn P U)(deg:∀y∈U,(P y).natDegree<=1048575)
  (c:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative/\D.f1.eval (P y)≠0)
  (Di:ℕ)(C:Finset I)(d:∀i∈C,D.k i=0)
  (b:∀y∈U,1478981<=((uff D (P y) 1 1)\C).card+Di)
  (s:ℤ)(B:ℕ)(o:ME.UM.ehr D (2*Di) s B)
  (n:ME.UM.rate D 1 1 1 0 Di s C.card)(l:C.card<=D.n0)(f:2560<=Di):
  U.card<=B+8501:=by
 have a:=ME.scalar j deg c (Di:=Di) (fun y m=>(b y m).trans (Nat.add_le_add_right (Finset.card_le_card Finset.sdiff_subset) _))
 obtain⟨e⟩:=a.dG9 h cap (ME.fOP h) C d
 obtain⟨M,w⟩:=ME.ground (U:=U) (D:=D) (P:=P) (S:=fun _=>1)
  (r:=1) (t:=1) (u:=1) (g:=1)
 exact e.btH a w cap d l f h s B (by simpa only[natDegree_one,zero_add,mul_zero] using o)
  (by simpa only[ME.UM.good,one_mul] using b) (by simpa only[natDegree_one] using n)
end
section
open ubQ.ub2.ugW (amh VH aum)
variable {U:Finset K}{P S:K->K[X]}{r t u g:K[X]}{ix Di:ℕ}
namespace ME
noncomputable section
variable (a:ME D U P S r t u g ix Di)
variable {M:Finset L}
namespace UM
variable {C:Finset I}(b:UM U D P S r t u g ix C)(w:atu M U D P S r t u g)
open umd (level c1 c2 c3 c4 cap)
private lemma nUK{d:ℕ}(n:aTr D)(bound:uz2 (H D) D.n0 D.n1 D.n3 d):
  ∃ (N:ℕ),(targets D).card+u9h.aiN (jR D)<=N /\
  ∃ (l m e:ℤ)(h k p:ℝ),m<=850000/\uwJ D.n0 D.n1 D.n3<=516 /\
   10000000000*l<=10423369728000000+1640250000*(u9h.aiN (jR D):ℤ)-4970250000*(jR D:ℤ)-4100000000*(u9h.aiH (jR D):ℤ) /\
   10000*((H D:ℤ)+4*((D.n0:ℤ)+D.n1)+d+uwJ D.n0 D.n1 D.n3)<=
    10000*(m+2*1478981+1048575)+7*(jR D:ℤ) /\
   uwJ D.n0 D.n1 D.n3*10000<=e+7*(jR D:ℤ) /\
   umd.level (aik (jR D)-1750000) l ((e:ℝ)/10000) m h k p N:=by
 have r:=n.ok.2
 have o:=iUW n
 have s:(targets D).card+jR D<=2097152:=by
  have u:(targets D).card<=(regular D).card:=Finset.card_image_le
  have v:=aGG D
  unfold jR
  omega
 obtain⟨low,hi⟩:=u9h.lZe bound (by omega)
 have q:uwJ D.n0 D.n1 D.n3<=515:=by unfold uwJ;split_ifs<;>decide
 have f:120301<=D.n0+D.n1+D.n3->uwJ D.n0 D.n1 D.n3<=499:=by
  intro h;unfold uwJ;rw[if_pos h]
 have c:105900<=D.n0+D.n1+D.n3->uwJ D.n0 D.n1 D.n3<=500:=by
  intro h;unfold uwJ;split_ifs<;>omega
 have g:120300<=D.n0+D.n1+D.n3->uwJ D.n0 D.n1 D.n3<=500:=by
  intro h;unfold uwJ;split_ifs<;>omega
 have j:42000<D.n0+D.n1+D.n3->uwJ D.n0 D.n1 D.n3<=504:=by
  intro h;unfold uwJ;split_ifs<;>omega
 obtain⟨N,u,l,m,e,a,b,p,ml,sl,dl,tl,el,lv⟩:=
  u9h.l9G (y:=(targets D).card+u9h.aiN (jR D)) low hi (by unfold jR at o;omega) (by unfold jR at *;omega) q j c g f
 refine⟨N,u,l,m,e,a,b,p,ml,sl,dl,?_,el,lv⟩
 push_cast at tl
 exact tl
private lemma nub{b:ℕ}(bound:uz2 (H D) D.n0 D.n1 D.n3 b)
 (g:Df D t<=10000):
 ∃A:Finset I,A.card=u9h.aiN (jR D) /\
  ∀i∈A,D.k i=1/\i∈live76 D t/\42000<jR D:=by
 by_cases a:98000<=jR D
 ·have d:70000<=D.n1:=by unfold uz2 at bound;unfold jR at a;omega
  let O:=Finset.univ.filter fun i=>D.k i=1
  let P:=Finset.univ.filter fun i=>D.k i=1/\t.eval (BinaryIRSProfile.domain i)=0
  have l:O.card=D.n1:=by rw[<-b5a];unfold O;rw[Finset.card_filter];exact Finset.sum_congr rfl fun _ _=>by unfold one flag;split_ifs<;>rfl
  have j:P.card<=10000:=by simpa [P,Df] using g
  have f:P⊆O:=fun i a=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp a).2.1⟩
  have c:u9h.aiN (jR D)<=(O\P).card:=by
   rw[Finset.card_sdiff_of_subset f,u9h.aiN,if_pos a]
   omega
  obtain⟨A,sub,eq⟩:=Finset.exists_subset_card_eq c
  refine⟨A,eq,?_⟩
  intro i h
  obtain⟨oi,pi⟩:=Finset.mem_sdiff.mp (sub h)
  have k:=(Finset.mem_filter.mp oi).2
  exact⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,
   fun e=>pi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,e⟩)⟩,by omega⟩
 exact⟨∅,by simp[u9h.aiN,a],by simp⟩
private def hXY(D:kA)(A:Finset I):=targets D∪A.image (target D)
variable {A:Finset I}
 (sel:∀i∈A,D.k i=1/\i∈live76 D t/\42000<jR D)
include sel w in
private lemma iPe(cap:∀i,D.k i<=3):hXY D A⊆b.GA M:=by
 apply Finset.union_subset (b.sub w)
 intro k c
 obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp c
 have d:x i∈M:=w.FU (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
 have e:some (x i)∈MA M:=Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ d)
 exact Finset.mem_sigma.mpr ⟨e,(b.bSO cap i (sel i hi).2.1).1⟩
include sel a in
private lemma iyT(cap:∀i,D.k i<=3)(T:∀i∈C,D.k i=0)
 (j:K)(M:j∈U)(G:good D P S t j C<=u9h.aiH (jR D)):
 10000*(10423369728000000+1640250000*(A.card:ℤ)-4970250000*(jR D:ℤ)-4100000000*(u9h.aiH (jR D):ℤ))<=
   gram (hXY D A) (b.aIY (bl0 D r t u ix)) j j:=by
 have v:Disjoint (regular D) A:=by
  refine Finset.disjoint_left.mpr ?_
  intro i m h
  have q:=(Finset.mem_filter.mp m).2
  have k:=(sel i h).1
  omega
 have z:Disjoint (targets D) (A.image (target D)):=by
  refine Finset.disjoint_left.mpr ?_
  intro k R H
  obtain⟨i,m,rfl⟩:=Finset.mem_image.mp R
  obtain⟨l,hl,e⟩:=Finset.mem_image.mp H
  exact Finset.disjoint_left.mp v m ((ctT D e) ▸ hl)
 let f:=b.aIY (bl0 D r t u ix)
 have O:gram (hXY D A) f j j=gram (targets D) f j j+gram (A.image (target D)) f j j:=
  Finset.sum_union z
 rw[O]
 have p:gram (targets D) f j j=10000*gram (targets D) b.row j j:=b.eBu a _ _
 rw[p]
 have W:=aGG D
 have g:=Finset.sum_le_sum (s:=regular D) fun i m=>(b.HO i m).2.2 j M
 have E (i:I)(m:i∈A):
   16402500000000<=f j (target D i)*f j (target D i)+41000000000000*(avJ D P S t j C i:ℤ):=by
  obtain⟨k,hv,high⟩:=sel i m
  have zero:bl0 D r t u ix=0:=by simp[bl0,aOK,bhV,aLD,high]
  have F:=(b.bSO cap i hv).2.1 k
  have Q:=b.a5R cap T j M i hv
  have N:f j (target D i)=100*(100000*b.bn6 j (target D i)-b.bgN (target D i)):=by
   unfold f aIY row KA.value bn6 bgN
   rw[zero]
   split<;>ring
  rw[N]
  by_cases J:b.bn6 j (target D i)=0
  ·rw[J]
   have n:=Int.natCast_nonneg (avJ D P S t j C i)
   nlinarith only[F,n]
  have V:b.bn6 j (target D i)=1:=by unfold bn6 at J ⊢;split<;>simp_all only[if_true,if_false,not_true_eq_false]
  have sq:=mul_self_nonneg (100*(100000*b.bn6 j (target D i)-b.bgN (target D i)))
  omega
 have o:=Finset.sum_le_sum E
 have B:(∑i∈regular D∪A,avJ D P S t j C i)<=good D P S t j C:=by
  rw[<-bsL]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
 have c:(∑i∈regular D∪A,(avJ D P S t j C i:ℤ))<=(u9h.aiH (jR D):ℤ):=by
  exact_mod_cast B.trans G
 rw[Finset.sum_union v] at c
 rw[Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,<-Finset.mul_sum] at g o
 unfold gram targets
 rw[Finset.sum_image (ctT D).injOn,Finset.sum_image (ctT D).injOn,jR]
 change _<=10000*(∑i∈regular D,(b.d (some (x i))).value j [y D i]*(b.d (some (x i))).value j [y D i])+_
 clear*-W g o c
 unfold jR at c
 omega
include a b w
lemma i9L(st:Df D t<=10000)(z:2560<=Di)(cap:∀i,D.k i<=3)(v:∀i∈C,D.k i=0)(J:adH D)(ar:aTr D)
  (o:uz2 (H D) D.n0 D.n1 D.n3 (3*(r.natDegree+t.natDegree+ix)+2*Di))
  (G:C.card=D.n0)(s:ℤ)(B:ℕ)(hs:s=uwJ D.n0 D.n1 D.n3)(hb:B=aik (jR D)-890000)
  (O:∀j∈U,1478981<=good D P S t j C+Di)
  (F:∀j∈U,∃l c:ℕ,
  uij D r t u ix l c s /\2560<=l/\
  c+(S j).natDegree<=r.natDegree/\1478981<=good D P S t j C+l):
  U.card<=B+7651:=by
 subst s B
 obtain⟨N,bound,l,m,e,h,k,p,ml,sl,dl,tl,el,lv⟩:=nUK ar (o)
 let V:=U.filter fun j=>good D P S t j C<=u9h.aiH (jR D)
 let W:=U.filter fun j=>¬good D P S t j C<=u9h.aiH (jR D)
 have split:V.card+W.card=U.card:=Finset.card_filter_add_card_filter_not ..
 have up (j:K)(f:j∈U):gram (b.GA M) (b.aIY (bl0 D r t u ix)) j j<=m*100000000000000:=by
  have n:=b.fq4 a w J F O G j f
  have js:1478981<=good D P S t j C+Di:=O j f
  have T:=(b.right w j f).2
  have sd:=(a.base j f).2.1
  have sv:jR D<=42000->uwJ D.n0 D.n1 D.n3=515:=by
   intro h;unfold uwJ;unfold jR at h;split_ifs<;>omega
  have y:=b.fFT a w J cap v G j f j f _ sv n n
  unfold OZ width at n y
  unfold aLF cover at T
  rw[gs] at y
  clear*-y n js T sd tl z
  have x:=le_max_left (0:ℤ) (good D P S t j C-1476421)
  rw[show (good D P S t j C:ℤ)+2560-1478981=good D P S t j C-1476421 by ring] at n
  push_cast at tl n y
  split at y<;>linarith
 have g:=b.jcf a w J F O G rfl cap v
 have sc (i j:K):
   gram (b.GA M) (fun k a=>10*(b.aIY (bl0 D r t u ix)) k a) i j=100*gram (b.GA M) (b.aIY (bl0 D r t u ix)) i j:=by
  unfold gram
  rw[Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _=>by ring
 have d:W.card<=850001:=by
  apply u3i.high W (b.GA M) (fun k a=>10*(b.aIY (bl0 D r t u ix)) k a)
  ·intro i d
   rw[sc]
   have h:=up i (Finset.mem_filter.mp d).1
   clear*-h ml
   omega
  intro i d j f Q
  rw[sc]
  obtain⟨im,ip⟩:=Finset.mem_filter.mp d
  obtain⟨jm,n⟩:=Finset.mem_filter.mp f
  have h:=(g i im j jm Q).2 (not_le.mp ip) (not_le.mp n)
  omega
 obtain⟨A,ac,sel⟩:=nub o st
 have E:(hXY D A).card<=N:=(Finset.card_union_le _ _).trans
  ((Nat.add_le_add_left Finset.card_image_le _).trans (by omega))
 have lo:V.card<=aik (jR D)-1750000:=by
  apply umd.scale V _ (b.aIY (bl0 D r t u ix)) _ (b.iPe w sel cap) E (l*100000000000000) (e*10000000000)
    (m*100000000000000) (aik (jR D)-1750000) (a:=h) (b:=k) (p:=p)
  ·push_cast
   rw[show (e:ℝ)*10000000000/100000000000000=(e:ℝ)/10000 by ring]
   simpa only[mul_div_cancel_right₀ _ (by norm_num:(100000000000000:ℝ)≠0)] using lv
  ·intro i d
   have R:=b.iyT a sel cap v i (Finset.mem_filter.mp d).1 (Finset.mem_filter.mp d).2
   rw[ac] at R
   clear*-R dl
   omega
  ·exact fun i d=>up i (Finset.mem_filter.mp d).1
  intro i d j f Q
  exact le_trans (g i (Finset.mem_filter.mp d).1 j (Finset.mem_filter.mp f).1 Q).1 (by clear*-el;omega)
 have q:1750000<=aik (jR D):=by unfold aik;split_ifs<;>decide
 omega
end UM
end
end ME
section
lemma hN4(O:adH D)(tp:uh7 D t)
  (o:∀n:ugW.Normal D t,u3g D t n.G)
  (b:ugW D U P S r t u ix Di)
  (pair:∀i∈U,∀j∈U,i≠j->IsCoprime t (P i*S j+P j*S i)):
  ∃V⊆U,U.card<=V.card+4*t.natDegree /\
   ∃ (A B:K->K[X])(g:K[X]),ME D V A B r t u g ix Di /\
   (∀i∈V,∃d:K[X],P i=d*A i/\S i=d*B i) /\
   ∀i∈V,(EuclideanDomain.gcd (S i) (P i)).natDegree+(B i).natDegree<=r.natDegree /\
   uff D (P i) (S i*t) t⊆uff D (A i) (B i*t) t:=by
 obtain⟨n⟩:=ugW.ftN O tp
 obtain⟨V,sub,sz,tm⟩:=n.trim U P S (fun i a=>(b.base i a).2.2.2.2.1) pair
 choose! A B d pa sb XA using fun i (a:i∈V)=>cLq (P i) (S i) (b.base i (sub a)).1
 have m (i:K)(a:i∈V):d i≠0/\B i≠0:=by
  have h:=(b.base i (sub a)).1
  rw[sb i a] at h
  exact⟨left_ne_zero_of_mul h,right_ne_zero_of_mul h⟩
 have C (i:K)(a:i∈V):(d i).natDegree+(B i).natDegree=r.natDegree:=by
  rw[<-natDegree_mul (m i a).1 (m i a).2,<-sb i a,(b.base i (sub a)).2.1]
 have x (i:K)(a:i∈V):d i∣S i:=⟨_,sb i a⟩
 have J (i:K)(a:i∈V):acq D (P i) (S i*t)=(d i)^4*acq D (A i) (B i*t):=by
  rw[pa i a,sb i a,mul_assoc,f9Z]
 have s (i:K)(a:i∈V):IsCoprime (d i) r:=
  (b.base i (sub a)).2.2.2.2.2.of_isCoprime_of_dvd_left (x i a)
 refine⟨V,sub,sz,A,B,n.G,⟨b.rn,b.tn,b.un,n.gn,b.ur,n.gt,b.rt,b.rc,b.clear,b.res,
  o n,⟨_,n.c⟩,?_,XA,?_,?_,?_,?_,?_,?_⟩,fun i a=>⟨_,pa i a,sb i a⟩,?_⟩
 ·intro i a
  obtain⟨_,_,p,q,w,h⟩:=b.base i (sub a)
  have f:B i∣S i:=⟨d i,(sb i a).trans (mul_comm _ _)⟩
  exact⟨(m i a).2,by have:=C i a;omega,p.of_isCoprime_of_dvd_left f,
   q.of_isCoprime_of_dvd_left f,w.of_isCoprime_of_dvd_left f,h.of_isCoprime_of_dvd_left f⟩
 ·intro i a
  by_cases z:A i=0
  ·simp[z]
  have h:=b.deg i (sub a)
  rw[pa i a,natDegree_mul (m i a).1 z] at h
  have:=C i a
  omega
 ·intro i a
  obtain⟨g,pn,_⟩:=b.graph i (sub a)
  rw[pa i a,sb i a,mul_assoc,djN] at g
  rw[J i a] at pn
  exact⟨(mul_eq_zero.mp g).resolve_left (pow_ne_zero _ (m i a).1),right_ne_zero_of_mul pn⟩
 ·intro i a
  obtain⟨_,_,M,e,mc⟩:=b.graph i (sub a)
  exact dH6 (m i a).1 (s i a)
   ((s i a).pow_right.of_isCoprime_of_dvd_right b.ur) ((J i a).symm.trans e) mc
 ·intro i a
  have N:IsCoprime (d i) t:=(b.base i (sub a)).2.2.2.2.1.of_isCoprime_of_dvd_left (x i a)
  exact dH6 (m i a).1 N (N.of_isCoprime_of_dvd_right n.gt)
   ((J i a).symm.trans (n.aXr (P i) (S i))) (tm i a).symm
 ·intro i a
  have h:=(b.base i (sub a)).2.2.1.of_isCoprime_of_dvd_left (x i a)
  have W:=b.many i (sub a)
  have F:1478981<=(uff D (P i) (S i*t) t).card+Di:=by clear*-W;omega
  apply F.trans
  apply Nat.add_le_add_right
  apply Finset.card_le_card
  intro k H
  obtain⟨mem,w,e⟩:=Finset.mem_filter.mp H
  refine Finset.mem_filter.mpr ⟨mem,w,?_⟩
  rw[pa i a,sb i a,mul_assoc,eval_mul,eval_mul] at e
  apply mul_left_cancel₀ (usH h k)
  rw[e]
  ring
 ·intro i a j y ne
  obtain⟨nz,v⟩:=b.pair i (sub a) j (sub y) ne
  have Q:P i*S j+P j*S i=d i*d j*(A i*B j+A j*B i):=by
   rw[pa i a,sb i a,pa j y,sb j y]
   ring
  rw[Q] at nz v
  exact⟨right_ne_zero_of_mul nz,((s i a).mul_left (s j y)).symm.dvd_of_dvd_mul_left v⟩
 ·intro i a
  constructor
  ·have h:EuclideanDomain.gcd (S i) (P i)∣d i:=by
    obtain⟨l,r,E⟩:=XA i a
    have R:=EuclideanDomain.gcd_dvd_left (S i) (P i)
    have T:=EuclideanDomain.gcd_dvd_right (S i) (P i)
    have r0:=dvd_add (dvd_mul_of_dvd_right T l) (dvd_mul_of_dvd_right R r)
    convert r0 using 1
    rw[pa i a,sb i a]
    linear_combination -(d i)*E
   exact(Nat.add_le_add_right (natDegree_le_of_dvd h (m i a).1) _).trans (C i a).le
  ·have h:=(b.base i (sub a)).2.2.1.of_isCoprime_of_dvd_left (x i a)
   intro k H
   obtain⟨mem,w,e⟩:=Finset.mem_filter.mp H
   refine Finset.mem_filter.mpr ⟨mem,w,?_⟩
   rw[pa i a,sb i a,mul_assoc,eval_mul,eval_mul] at e
   apply mul_left_cancel₀ (usH h k)
   rw[e]
   ring
end
section
lemma mlM(v:2560<=Di)(x:adH D)(cap:∀i,D.k i<=3)(J:aTr D)
  (p:ugW D U P S r t u ix Di)
  (E:uh7 D t)(m:∀n:ugW.Normal D t,u3g D t n.G)
  (o:∀i∈U,∀j∈U,i≠j->IsCoprime t (P i*S j+P j*S i))
  (y:t.natDegree+ix<=10000)
  (q:uz2 (H D) D.n0 D.n1 D.n3 (3*(r.natDegree+t.natDegree+ix)+2*Di))
  (O:(D.gj 2).natDegree+4*ix+5242874<=D.W_F)
  (Q:(D.gj 1).natDegree+2*ix+2+5242874<=2097152+D.W_F)
  (s:ℤ)(B:ℕ)(T:s=uwJ D.n0 D.n1 D.n3)(W:B=aik (ME.UM.jR D)-890000)
  (b:Finset I)(N:b.card=D.n0)(zero:∀i∈b,D.k i=0)
  (R:∀i∈U,∃l:ℕ,ME.UM.uij D r t u ix l
   (EuclideanDomain.gcd (S i) (P i)).natDegree s /\
   2560<=l/\l<=Di/\1478981<=((uff D (P i) (S i*t) t)\b).card+l):
  U.card<=B+47651:=by
 obtain⟨V,sub,sz,A,C,h,a,_,clean⟩:=hN4 x E m p o
 obtain⟨e⟩:=a.dG9 x cap (ME.fti x (by omega) O Q) b zero
 obtain⟨M,w⟩:=ME.ground (U:=V) (D:=D) (P:=A) (S:=C)
  (r:=r) (t:=t) (u:=u) (g:=h)
 have d(i:K)(f:i∈V): ∃l c:ℕ,ME.UM.uij D r t u ix l c s /\2560<=l/\
   c+(C i).natDegree<=r.natDegree/\l<=Di/\1478981<=ME.UM.good D A C t i b+l:=by
  obtain⟨l,pay,l0,kO,fit⟩:=R i (sub f)
  refine⟨l,_,pay,l0,(clean i f).1,kO,fit.trans (Nat.add_le_add_right (Finset.card_le_card ?_) _)⟩
  exact Finset.sdiff_subset_sdiff (clean i f).2 (Finset.Subset.refl _)
 have z:=e.i9L a w ((ulf D E.tn).trans (by omega)) v cap zero x J q N s B T W (fun i f=>by
  obtain⟨_,_,_,_,_,kO,fit⟩:=d i f
  exact fit.trans (Nat.add_le_add_left kO _)) (fun i f=>by
  obtain⟨l,c,MS,l0,de,_,fit⟩:=d i f
  exact⟨l,c,MS,l0,de,fit⟩)
 omega
