import ProximityPrize.SubmissionBinaryLower.FourthPoleTaper48
import ProximityPrize.SubmissionBinaryLower.UnitDiagonal72
set_option Elab.async false
set_option linter.all false
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open umd (level c1 c2 c3 c4 cap)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5300
def uwJ (n m v:ℕ):ℤ:=if 101500<=n+m+v then 498 else if 42000<n+m+v then 502 else 510
def uz2 (H n m v width:ℕ):Prop:=
 (n+m+v<=42000/\(width<=40000\/
  1000*(H+4*(n+m)+width)<=4552300000+2680*(n+m+v)))\/
 1000*(H+4*(n+m)+width)<=4550340000+2359*(n+m+v)
namespace u9h
theorem kPw {wf n m v r t i j:ℕ}
 (short:1000*((wf:ℤ)-5242874)+1300*(2*(n:ℤ)+(m:ℤ))<=317102000+1197*(v:ℤ))
 (few:n+m<=19000) (third:v<=21400) (loss:j<=t)
 (budget:150*r+230*t+90*n+183*i<=1640000):
 uz2 (wf-1048574) n m v (3*(r+t+i)+2*(2161+n+j)):=by
 left
 refine ⟨by omega,Or.inr ?_⟩
 have width:23*(3*(r+t+i)+2*(2161+n+j))<=919406+n:=by omega
 clear budget loss
 omega
theorem kPx (t n m v d r u h i j c w back cut:ℤ)
 (nd:12*r+18*h+18*i+11*v+5*j+2097166<=7*t+8*(n+m))
 (ur:u<=r) (jl:j<=h) (ln:w<=n) (dt:d<=t)
 (low:1000000*t+2446384*n+1223102*m-1143624*v-74742*d < 294306000000)
 (hi:101500<=n+m+v)
 (n0:0<=n) (v0:0<=v) (h0:0<=h) (i0:0<=i) (r0:0<=r)
 (c0:0<=c) (bk:0<=back) (cu:0<=cut) :
 330408028000000-1100000000*t-3050000000*n-1420000000*m+
  1329750000*v+7000000*(n+m+v)+8000000000*r+9500000000*h+8400000000*i+
  1100000000*u+8100000000*(2161+w+j)<=
  820250000*n+20000000*back+1400000000*cut+498*10000000000+
  12000000000*c+2580250000*j:=by
 linarith
theorem kPu (t n m v d r h i j:ℤ)
 (nd:12*r+18*h+18*i+11*v+5*j+2097166<=7*t+8*(n+m))
 (jl:j<=h) (dt:d<=t)
 (low:1000000*t+2446384*n+1223102*m-1143624*v-74742*d < 294306000000)
 (n0:0<=n) (m0:0<=m) (v0:0<=v) (h0:0<=h) (i0:0<=i) (r0:0<=r) :
 1000*(t+4194300+4*(n+m)+3*(r+h+i)+2*(2161+n+j))<=
  4550340000+2359*(n+m+v):=by
 linarith
theorem znm {H n m v width:ℕ} (w:uz2 H n m v width)
 (top:1000*(H+4*(n+m))<=4512295000+2680*(n+m+v)) :
 (n+m+v<=42000->1000*(H+4*(n+m)+width)<=4552300000+2680*(n+m+v))/\
 (42000<n+m+v->1000*(H+4*(n+m)+width)<=4550340000+2359*(n+m+v)):=by
 unfold uz2 at w
 constructor <;> intro h <;> omega
private def uik (N:ℕ) (d m e a b p:ℤ):Prop:=
 0<d/\0<=e/\0<=m/\0<=a/\0<=b/\(N+2:ℤ)*p<=3*d^2/\
 0<=2*a*10000-e/\0<=(a^2+2*b+p)*10000-2*a*e/\
 0<=2*a*b*10000-e*(a^2+2*b)+p*(2*a*10000-e)/\
 0<=b^2*10000-2*a*b*e+p*((a^2+2*b+p)*10000-2*a*e)/\
 (N:ℤ)*(m*(m^2+a*m+b)^2)*10000<0x2985b825cff7f06*
  ((2*a*b*10000-e*(a^2+2*b)+p*(2*a*10000-e))*d^2-N*e*b^2)
private theorem a7 (N:ℕ) (d m e a b p:ℤ) (h:uik N d m e a b p):
 level 0x2985b825cff7f06 d ((e:ℝ)/10000) m a b p N:=by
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
theorem znE {z x y:ℕ} {s:ℤ}
 (lower:z<=42000->1000*x<=4552300000+2680*z)
 (upper:42000<z->1000*x<=4550340000+2359*z)
 (high:z<=102100) (cnt:y+z<=2097152)
 (shade:s<=510) (mid:42000<z->s<=502) (endShade:101500<=z->s<=498):
 ∃ (N:ℕ),y<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=786000/\s<=516/\2*l+z<=872794/\
   (x:ℤ)+s<=m+2*1479061+1048575/\
   s*10000<=e+7*(z:ℤ)/\
   umd.level 0x2985b825cff7f06 l ((e:ℝ)/10000) m h k p N:=by
 by_cases h8864:z<=8864
 ·have hs:s<=510:=shade
  have hx:=lower (by omega)
  refine ⟨2097152,by omega,431965,569868,5100000,530,3400,266924,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 2097152 431965 569868 5100000 530 3400 266924:=by unfold uik;decide +kernel
  exact_mod_cast a7 _ _ _ _ _ _ _ chk
 by_cases h18042:z<=18042
 ·have hs:s<=510:=shade
  have hx:=lower (by omega)
  refine ⟨2088287,by omega,427376,594465,5037945,530,4400,262392,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 2088287 427376 594465 5037945 530 4400 262392:=by unfold uik;decide +kernel
  exact_mod_cast a7 _ _ _ _ _ _ _ chk
 by_cases h27056:z<=27056
 ·have hs:s<=510:=shade
  have hx:=lower (by omega)
  refine ⟨2079109,by omega,422869,618623,4973699,529,5500,258021,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 2079109 422869 618623 4973699 529 5500 258021:=by unfold uik;decide +kernel
  exact_mod_cast a7 _ _ _ _ _ _ _ chk
 by_cases h35442:z<=35442
 ·have hs:s<=510:=shade
  have hx:=lower (by omega)
  refine ⟨2070095,by omega,418676,641097,4910601,531,6600,254030,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 2070095 418676 641097 4910601 531 6600 254030:=by unfold uik;decide +kernel
  exact_mod_cast a7 _ _ _ _ _ _ _ chk
 by_cases h42000:z<=42000
 ·have hs:s<=510:=shade
  have hx:=lower (by omega)
  refine ⟨2061709,by omega,415397,658673,4851899,525,2500,251084,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 2061709 415397 658673 4851899 525 2500 251084:=by unfold uik;decide +kernel
  exact_mod_cast a7 _ _ _ _ _ _ _ chk
 by_cases h58764:z<=58764
 ·have hs:s<=502:=mid (by omega)
  have hx:=upper (by omega)
  refine ⟨2055151,by omega,407015,682769,4725993,534,10480,241823,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 2055151 407015 682769 4725993 534 10480 241823:=by unfold uik;decide +kernel
  exact_mod_cast a7 _ _ _ _ _ _ _ chk
 by_cases h72211:z<=72211
 ·have hs:s<=502:=mid (by omega)
  have hx:=upper (by omega)
  refine ⟨2038387,by omega,400291,714490,4608645,541,13660,235822,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 2038387 400291 714490 4608645 541 13660 235822:=by unfold uik;decide +kernel
  exact_mod_cast a7 _ _ _ _ _ _ _ chk
 by_cases h82255:z<=82255
 ·have hs:s<=502:=mid (by omega)
  have hx:=upper (by omega)
  refine ⟨2024940,by omega,395269,738184,4514516,550,16840,231469,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 2024940 395269 738184 4514516 550 16840 231469:=by unfold uik;decide +kernel
  exact_mod_cast a7 _ _ _ _ _ _ _ chk
 by_cases h89384:z<=89384
 ·have hs:s<=502:=mid (by omega)
  have hx:=upper (by omega)
  refine ⟨2014896,by omega,391705,755001,4444208,558,19500,228447,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 2014896 391705 755001 4444208 558 19500 228447:=by unfold uik;decide +kernel
  exact_mod_cast a7 _ _ _ _ _ _ _ chk
 by_cases h94272:z<=94272
 ·have hs:s<=502:=mid (by omega)
  have hx:=upper (by omega)
  refine ⟨2007767,by omega,389261,766532,4394305,563,21000,226406,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 2007767 389261 766532 4394305 563 21000 226406:=by unfold uik;decide +kernel
  exact_mod_cast a7 _ _ _ _ _ _ _ chk
 by_cases h97550:z<=97550
 ·have hs:s<=502:=mid (by omega)
  have hx:=upper (by omega)
  refine ⟨2002879,by omega,387622,774265,4360089,568,22700,225052,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 2002879 387622 774265 4360089 568 22700 225052:=by unfold uik;decide +kernel
  exact_mod_cast a7 _ _ _ _ _ _ _ chk
 by_cases h99715:z<=99715
 ·have hs:s<=502:=mid (by omega)
  have hx:=upper (by omega)
  refine ⟨1999601,by omega,386539,779372,4337143,572,23820,224163,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 1999601 386539 779372 4337143 572 23820 224163:=by unfold uik;decide +kernel
  exact_mod_cast a7 _ _ _ _ _ _ _ chk
 by_cases h101130:z<=101130
 ·have hs:s<=502:=mid (by omega)
  have hx:=upper (by omega)
  refine ⟨1997436,by omega,385832,782710,4321988,574,24460,223585,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 1997436 385832 782710 4321988 574 24460 223585:=by unfold uik;decide +kernel
  exact_mod_cast a7 _ _ _ _ _ _ _ chk
 by_cases h102052:z<=102052
 ·have hs:s<=502:=mid (by omega)
  have hx:=upper (by omega)
  refine ⟨1996021,by omega,385371,784885,4312083,576,25000,223210,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 1996021 385371 784885 4312083 576 25000 223210:=by unfold uik;decide +kernel
  exact_mod_cast a7 _ _ _ _ _ _ _ chk
 by_cases h102100:z<=102100
 ·have hs:s<=502:=mid (by omega)
  have hx:=upper (by omega)
  refine ⟨1995099,by omega,385347,784998,4305629,578,25500,223285,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:uik 1995099 385347 784998 4305629 578 25500 223285:=by unfold uik;decide +kernel
  exact_mod_cast a7 _ _ _ _ _ _ _ chk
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
variable {U:Finset K} {P S:K->K[X]} {r t u g:K[X]} {ix loss:ℕ}
namespace udI
noncomputable section
variable (a:udI D U P S r t u g ix loss)
variable {M:Finset L}
namespace Ledger
variable {C:Finset I} (b:Ledger U D P S r t u g ix C) (w:Ground M U D P S r t u g)
def kPq (D:ubN) (t:K[X]):=
 t.natDegree-(EuclideanDomain.gcd t (D.gj 0)).natDegree
def uij (D:ubN) (r t u:K[X]) (ix loss c:ℕ) (s:ℤ):Prop:=
 330408028000000-1100000000*((D.W_F:ℤ)-5242874)-3050000000*(D.n0:ℤ)-1420000000*(D.n1:ℤ)+
  1329750000*(D.n3:ℤ)+
  7000000*((D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+
  8000000000*(r.natDegree:ℤ)+9500000000*(t.natDegree:ℤ)+8400000000*(ix:ℤ)+1100000000*(u.natDegree:ℤ)+
  8100000000*(loss:ℤ)<=820250000*(D.n0:ℤ)+20000000*(kyZ D r t u:ℤ)+1400000000*(kPq D t:ℤ)+s*10000000000+12000000000*(c:ℤ)+2580250000*(ucL D t:ℤ)
variable {s:ℤ} (ct:ChartNative47 D) (ok:∀j∈U,∃l c:ℕ,
 uij D r t u ix l c s/\2161<=l/\
 c+(S j).natDegree<=r.natDegree/\1479061<=good D P S t j C+l)
variable (fm:∀j∈U,1479061<=good D P S t j C+loss)
variable (cn:C.card=D.n0)
include a w ct ok fm cn
theorem uAeO (j:K) (hj:j∈U):
  b.bill M j+8100000000*(max 0 ((good D P S t j C:ℤ)+2161-1479061))<=
   s*10000000000-7000000*(bad D:ℤ):=by
 have sp:=b.left49 w ct
 have er:=(b.right w j hj).1
 have sz:=D.hWF_lo
 norm_num[wY] at sz
 unfold R N47.H at sp
 unfold kdQ cover N47.H at er
 have lc:=b.lc
 have gd:=natDegree_le_of_dvd a.gt a.tn
 have sd:=(a.base j hj).2.1
 obtain ⟨l,c,z,l0,c1,c2⟩:=ok j hj
 have gd50:=natDegree_le_of_dvd (EuclideanDomain.dvd_gcd a.gt a.gc)
  (ne_zero_of_dvd_ne_zero a.tn (EuclideanDomain.gcd_dvd_left t (D.gj 0)))
 have cap50:=natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left t (D.gj 0)) a.tn
 unfold uij kPq at z
 unfold bill bad width
 lia
theorem side48 (wide:2161<=loss) (j:K) (hj:j∈U) (k:K) (hk:k∈U) (ne:j≠k):
  gram (b.sites M) b.row j k<=s*10000000000-7000000*(bad D:ℤ)/\
  (s<=516->1477900< good D P S t j C->1477900< good D P S t k C →
   gram (b.sites M) b.row j k<= -0xe8d4a51000):=by
 have jp:=b.uAeO a w ct ok fm cn j hj
 have kp:=b.uAeO a w ct ok fm cn k hk
 have js:1479061<=good D P S t j C+loss:=fm j hj
 have ks:1479061<=good D P S t k C+loss:=fm k hk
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
local notation (priority:=high) "X" => Polynomial.X
variable {D:ubN}
open ube ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] Ndom
section
variable {U:Finset K} {P S:K->K[X]} {r t u g:K[X]} {ix loss:ℕ}
namespace udI
noncomputable section
variable (a:udI D U P S r t u g ix loss)
variable {M:Finset L}
namespace Ledger
variable {C:Finset I} (b:Ledger U D P S r t u g ix C) (w:Ground M U D P S r t u g)
def kPt (D:ubN) (span:ℕ) (s:ℤ) (B:ℕ):Prop:=
 ∃ (N:ℕ),(targets D).card<=N/\
 ∃ (l m e:ℤ) (h k p:ℝ),m<=786000/\s<=516/\2*l+(bad D:ℤ)<=871000/\
  (H D:ℤ)+4*((D.n0:ℤ)+D.n1)+span+s<=m+2*1479061+1048575/\
  s*10000<=e*10000+7*(bad D:ℤ)/\
  umd.level B l e m h k p N
include a b w
theorem mass51 (ct:ChartNative47 D) (s:ℤ) (B:ℕ)
  (qt:kPt D (3*(r.natDegree+t.natDegree+ix)+2*loss) s B)
  (fm:∀j∈U,1479061<=good D P S t j C+loss)
  (ok:rate D r t u ix loss s C.card) :
  U.card<=B+7861:=by
 obtain ⟨N,bound,l,m,e,h,k,p,ml,sl,dl,tl,el,lv⟩:=qt
 let V:=U.filter fun j=>good D P S t j C<=1480000
 let W:=U.filter fun j=>¬good D P S t j C<=1480000
 have split:V.card+W.card=U.card:=Finset.card_filter_add_card_filter_not ..
 have up (j:K) (hj:j∈U):gram (b.sites M) b.row j j<=m*10000000000:=by
  have jp:=b.fee_bound a w ct ok fm j hj
  have js:1479061<=good D P S t j C+loss:=fm j hj
  have er:=(b.right w j hj).2
  have sd:=(a.base j hj).2.1
  unfold bill width at jp
  unfold kdQ cover at er
  rw[gs]
  clear * - jp js er sd tl
  omega
 have edge:=b.side a w ct ok fm
 have hi:W.card<=7861:=by
  apply u3i.high W (b.sites M) b.row
  ·intro i hi
   exact le_trans (up i (Finset.mem_filter.mp hi).1) (by clear * - ml;omega)
  intro i hi j hj ne
  obtain ⟨im,ip⟩:=Finset.mem_filter.mp hi
  obtain ⟨jm,jp⟩:=Finset.mem_filter.mp hj
  exact (edge i im j jm ne).2 sl (not_le.mp ip) (not_le.mp jp)
 have lo:V.card<=B:=by
  apply umd.scale V _ b.row _ (b.sub w) bound (l*10000000000) (e*10000000000)
    (m*10000000000) B (a:=h) (b:=k) (p:=p)
  ·simpa only [Int.cast_mul,Int.cast_ofNat,mul_div_cancel_right₀ _ (by norm_num:(10000000000:ℝ)≠0)] using lv
  ·intro i hi
   exact le_trans (by clear * - dl;omega) (b.diag i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
  ·exact fun i hi=>up i (Finset.mem_filter.mp hi).1
  intro i hi j hj ne
  exact le_trans (edge i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 ne).1 (by clear * - el;omega)
 omega
end Ledger
end
end udI
theorem kPy (ct:ChartNative47 D) (cap:∀i,D.k i<=3)
  (U:Finset K) (P:K->K[X]) (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree<=1048575)
  (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative/\D.f1.eval (P y)≠0)
  (loss:ℕ) (C:Finset I) (loC:∀i∈C,D.k i=0)
  (fits:∀y∈U,1479061<=((uff D (P y) 1 1)\C).card+loss)
  (s:ℤ) (B:ℕ) (qt:udI.Ledger.kPt D (2*loss) s B)
  (ok:udI.Ledger.rate D 1 1 1 0 loss s C.card) :
  U.card<=B+7861:=by
 have a:=udI.scalar inj deg graph (loss:=loss) (fun y hy=>(fits y hy).trans (Nat.add_le_add_right (Finset.card_le_card Finset.sdiff_subset) _))
 obtain ⟨e⟩:=a.ledger ct cap (udI.ready_zero ct) C loC
 obtain ⟨M,w⟩:=udI.ground (U:=U) (D:=D) (P:=P) (S:=fun _=>1)
  (r:=1) (t:=1) (u:=1) (g:=1)
 exact e.mass51 a w ct s B (by simpa only [natDegree_one,zero_add,mul_zero] using qt)
  (by simpa only [udI.Ledger.good,one_mul] using fits) (by simpa only [natDegree_one] using ok)
end
section
open ubQ.ub2.ugW (zcop zmap zapply)
variable {U:Finset K} {P S:K->K[X]} {r t u g:K[X]} {ix loss:ℕ}
namespace udI
noncomputable section
variable (a:udI D U P S r t u g ix loss)
variable {M:Finset L}
namespace Ledger
variable {C:Finset I} (b:Ledger U D P S r t u g ix C) (w:Ground M U D P S r t u g)
open umd (level c1 c2 c3 c4 cap)
private theorem a8 {span:ℕ} (ar:Area D) (bound:uz2 (H D) D.n0 D.n1 D.n3 span) :
  ∃ (N:ℕ),(targets D).card<=N/\
  ∃ (l m e:ℤ) (h k p:ℝ),m<=786000/\((uwJ D.n0 D.n1 D.n3):ℤ)<=516/\2*l+(bad D:ℤ)<=872794/\
   (H D:ℤ)+4*((D.n0:ℤ)+D.n1)+span+(uwJ D.n0 D.n1 D.n3)<=m+2*1479061+1048575/\
   (uwJ D.n0 D.n1 D.n3)*10000<=e+7*(bad D:ℤ)/\
   umd.level 0x2985b825cff7f06 l ((e:ℝ)/10000) m h k p N:=by
 have top:=ar.ok.2
 have ex:=bad_cap ar
 have rg:(targets D).card+bad D<=2097152:=by
  have u:(targets D).card<=(regular D).card:=Finset.card_image_le
  have v:=YSr D
  unfold bad
  omega
 obtain ⟨low,hi⟩:=u9h.znm bound (by omega)
 have su:uwJ D.n0 D.n1 D.n3<=510:=by unfold uwJ;split_ifs<;>decide
 have edge:101500<=D.n0+D.n1+D.n3->uwJ D.n0 D.n1 D.n3<=498:=by
  intro h;unfold uwJ;rw[if_pos h]
 have mid:42000<D.n0+D.n1+D.n3->uwJ D.n0 D.n1 D.n3<=502:=by
  intro h;unfold uwJ;split_ifs<;>omega
 obtain ⟨N,u,l,m,e,a,b,p,ml,sl,dl,tl,el,lv⟩:=
  u9h.znE low hi (by unfold bad at ex;omega) rg su mid edge
 refine ⟨N,u,l,m,e,a,b,p,ml,sl,dl,?_,el,lv⟩
 push_cast at tl
 exact tl
include a b w
theorem mass48 (wide:2161<=loss) (ct:ChartNative47 D) (ar:Area D)
  (span:uz2 (H D) D.n0 D.n1 D.n3 (3*(r.natDegree+t.natDegree+ix)+2*loss))
  (cn:C.card=D.n0) (s:ℤ) (B:ℕ) (hs:s=uwJ D.n0 D.n1 D.n3) (hb:B=0x2985b825cff8000)
  (fm:∀j∈U,1479061<=good D P S t j C+loss)
  (ok:∀j∈U,∃l c:ℕ,
  uij D r t u ix l c s/\2161<=l/\
  c+(S j).natDegree<=r.natDegree/\1479061<=good D P S t j C+l):
  U.card<=B+7651:=by
 subst s B
 obtain ⟨N,bound,l,m,e,h,k,p,ml,sl,dl,tl,el,lv⟩:=a8 ar (span)
 let V:=U.filter fun j=>good D P S t j C<=1477900
 let W:=U.filter fun j=>¬good D P S t j C<=1477900
 have split:V.card+W.card=U.card:=Finset.card_filter_add_card_filter_not ..
 have up (j:K) (hj:j∈U):gram (b.sites M) b.row j j<=m*10000000000:=by
  have jp:=b.uAeO a w ct ok fm cn j hj
  have js:1479061<=good D P S t j C+loss:=fm j hj
  have er:=(b.right w j hj).2
  have sd:=(a.base j hj).2.1
  unfold bill width at jp
  unfold kdQ cover at er
  rw[gs]
  clear * - jp js er sd tl
  omega
 have edge:=b.side48 a w ct ok fm cn wide
 have hi:W.card<=7861:=by
  apply u3i.high W (b.sites M) b.row
  ·intro i hi
   exact le_trans (up i (Finset.mem_filter.mp hi).1) (by clear * - ml;omega)
  intro i hi j hj ne
  obtain ⟨im,ip⟩:=Finset.mem_filter.mp hi
  obtain ⟨jm,jp⟩:=Finset.mem_filter.mp hj
  exact (edge i im j jm ne).2 sl (not_le.mp ip) (not_le.mp jp)
 have lo:V.card<=0x2985b825cff7f06:=by
  apply umd.scale V _ b.row _ (b.sub w) bound (l*10000000000) (e*1000000)
    (m*10000000000) 0x2985b825cff7f06 (a:=h) (b:=k) (p:=p)
  ·push_cast
   rw[show (e:ℝ)*1000000/10000000000=(e:ℝ)/10000 by ring]
   simpa only[mul_div_cancel_right₀ _ (by norm_num:(10000000000:ℝ)≠0)] using lv
  ·intro i hi
   exact le_trans (by clear * - dl;omega) (b.uAtS i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
  ·exact fun i hi=>up i (Finset.mem_filter.mp hi).1
  intro i hi j hj ne
  exact le_trans (edge i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 ne).1 (by clear * - el;omega)
 omega
end Ledger
end
end udI
section
theorem kPv (ct:ChartNative47 D) (tp:uh7 D t)
  (a9:∀n:ugW.Normal D t,u3g D t n.G)
  (b:ugW D U P S r t u ix loss)
  (pair:∀i∈U,∀j∈U,i≠j->IsCoprime t (P i*S j+P j*S i)):
  ∃V⊆U,U.card<=V.card+4*t.natDegree/\
   ∃ (A B:K->K[X]) (g:K[X]),udI D V A B r t u g ix loss/\
   (∀i∈V,∃d:K[X],P i=d*A i/\S i=d*B i)/\
   ∀i∈V,(EuclideanDomain.gcd (S i) (P i)).natDegree+(B i).natDegree<=r.natDegree/\
   uff D (P i) (S i*t) t⊆uff D (A i) (B i*t) t:=by
 obtain ⟨n⟩:=ugW.keo ct tp
 obtain ⟨V,sub,sz,tm⟩:=n.trim U P S (fun i hi=>(b.base i hi).2.2.2.2.1) pair
 choose! A B d pa sb cop using fun i (hi:i∈V)=>uAAk (P i) (S i) (b.base i (sub hi)).1
 have dn (i:K) (hi:i∈V):d i≠0/\B i≠0:=by
  have h:=(b.base i (sub hi)).1
  rw[sb i hi] at h
  exact ⟨left_ne_zero_of_mul h,right_ne_zero_of_mul h⟩
 have dd (i:K) (hi:i∈V):(d i).natDegree+(B i).natDegree=r.natDegree:=by
  rw[←natDegree_mul (dn i hi).1 (dn i hi).2,←sb i hi,(b.base i (sub hi)).2.1]
 have dl (i:K) (hi:i∈V):d i∣S i:=⟨_,sb i hi⟩
 have hn (i:K) (hi:i∈V):YSa D (P i) (S i*t)=(d i)^4*YSa D (A i) (B i*t):=by
  rw[pa i hi,sb i hi,mul_assoc,kei]
 have cr (i:K) (hi:i∈V):IsCoprime (d i) r:=
  (b.base i (sub hi)).2.2.2.2.2.of_isCoprime_of_dvd_left (dl i hi)
 refine ⟨V,sub,sz,A,B,n.G,⟨b.rn,b.tn,b.un,n.gn,b.ur,n.gt,b.rt,b.rc,b.clear,b.res,
  a9 n,⟨_,n.c⟩,?_,cop,?_,?_,?_,?_,?_,?_⟩,fun i hi=>⟨_,pa i hi,sb i hi⟩,?_⟩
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
  rw[pa i hi,sb i hi,mul_assoc,kAa] at g
  rw[hn i hi] at pn
  exact ⟨(mul_eq_zero.mp g).resolve_left (pow_ne_zero _ (dn i hi).1),right_ne_zero_of_mul pn⟩
 ·intro i hi
  obtain ⟨_,_,M,e,mc⟩:=b.graph i (sub hi)
  exact kea (dn i hi).1 (cr i hi)
   ((cr i hi).pow_right.of_isCoprime_of_dvd_right b.ur) ((hn i hi).symm.trans e) mc
 ·intro i hi
  have cp:IsCoprime (d i) t:=(b.base i (sub hi)).2.2.2.2.1.of_isCoprime_of_dvd_left (dl i hi)
  exact kea (dn i hi).1 cp (cp.of_isCoprime_of_dvd_right n.gt)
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
theorem kPz (wide:2161<=loss) (ct:ChartNative47 D) (cap:∀i,D.k i<=3) (ar:Area D)
  (p:ugW D U P S r t u ix loss)
  (tp:uh7 D t) (ab:∀n:ugW.Normal D t,u3g D t n.G)
  (pair:∀i∈U,∀j∈U,i≠j->IsCoprime t (P i*S j+P j*S i))
  (small:t.natDegree+ix<=10000)
  (span:uz2 (H D) D.n0 D.n1 D.n3 (3*(r.natDegree+t.natDegree+ix)+2*loss))
  (ha:(D.gj 2).natDegree+4*ix+5242874<=D.W_F)
  (hb:(D.gj 1).natDegree+2*ix+2+5242874<=2097152+D.W_F)
  (s:ℤ) (B:ℕ) (sl:s=uwJ D.n0 D.n1 D.n3) (ts:B=0x2985b825cff8000)
  (a9:Finset I) (cn:a9.card=D.n0) (zero:∀i∈a9,D.k i=0)
  (ok:∀i∈U,∃l:ℕ,udI.Ledger.uij D r t u ix l
   (EuclideanDomain.gcd (S i) (P i)).natDegree s/\
   2161<=l/\l<=loss/\1479061<=((uff D (P i) (S i*t) t)\a9).card+l):
  U.card<=B+47651:=by
 obtain ⟨V,sub,sz,A,C,h,a,_,clean⟩:=kPv ct tp ab p pair
 obtain ⟨e⟩:=a.ledger ct cap (udI.keq ct (by omega) ha hb) a9 zero
 obtain ⟨M,w⟩:=udI.ground (U:=V) (D:=D) (P:=A) (S:=C)
  (r:=r) (t:=t) (u:=u) (g:=h)
 have news(i:K)(hi:i∈V): ∃l c:ℕ,udI.Ledger.uij D r t u ix l c s/\2161<=l/\
   c+(C i).natDegree<=r.natDegree/\l<=loss/\1479061<=udI.Ledger.good D A C t i a9+l:=by
  obtain ⟨l,pay,l0,fee,fit⟩:=ok i (sub hi)
  refine ⟨l,_,pay,l0,(clean i hi).1,fee,fit.trans (Nat.add_le_add_right (Finset.card_le_card ?_) _)⟩
  exact Finset.sdiff_subset_sdiff (clean i hi).2 (Finset.Subset.refl _)
 have main:=e.mass48 a w wide ct ar span cn s B sl ts (fun i hi=>by
  obtain ⟨_,_,_,_,_,fee,fit⟩:=news i hi
  exact fit.trans (Nat.add_le_add_left fee _)) (fun i hi=>by
  obtain ⟨l,c,price,l0,de,_,fit⟩:=news i hi
  exact ⟨l,c,price,l0,de,fit⟩)
 omega
