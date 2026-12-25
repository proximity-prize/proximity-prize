import ProximityPrize.SubmissionBinaryLower.FourthPoleTaper48

set_option linter.all false

section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Sphere51 (level c1 c2 c3 c4 cap)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5300
/-- A pencil at the high end of the count range uses a smaller
pairwise allowance. The two inequalities below use the same node budget. -/
def unitShade65 (n m v:ℕ):ℤ:=if 76700 ≤ n+m+v then 489 else 510

def Window63 (H n m v width:ℕ):Prop:=
 (n+m+v≤42000 ∧ width≤40000) ∨
 1000*(H+4*(n+m)+width)≤4536678000+2365*(n+m+v)

namespace Next65
theorem shadeHigh65 (t n m v d r u h i j c w back cut : ℤ)
  (nd : 12*r+18*h+18*i+11*v+5*j+2097166 ≤ 7*t+8*(n+m))
  (ur : u ≤ r) (jl : j ≤ h) (ln : w ≤ n) (dt : d ≤ t)
  (low : 1000000*t+2446384*n+1223102*m-1143624*v-74742*d < 290157000000)
  (hi : 76700 ≤ n+m+v)
  (n0 : 0 ≤ n) (v0 : 0 ≤ v) (h0 : 0 ≤ h) (i0 : 0 ≤ i) (r0 : 0 ≤ r)
  (c0 : 0 ≤ c) (bk : 0≤back) (cu : 0≤cut) :
  330408028000000-1100000000*t-3050000000*n-1420000000*m+
   1329750000*v+7000000*(n+m+v)+8000000000*r+9500000000*h+8400000000*i+
   1100000000*u+8100000000*(1601+w+j) ≤
   820250000*n+20000000*back+1400000000*cut+489*10000000000+
   12000000000*c+2580250000*j := by
  linarith

theorem diag65 (t n m v d r h i j : ℤ)
  (nd : 12*r+18*h+18*i+11*v+5*j+2097166 ≤ 7*t+8*(n+m))
  (jl : j ≤ h) (dt : d ≤ t)
  (low : 1000000*t+2446384*n+1223102*m-1143624*v-74742*d < 290157000000)
  (n0 : 0 ≤ n) (m0 : 0 ≤ m) (v0 : 0 ≤ v) (h0 : 0 ≤ h) (i0 : 0 ≤ i) (r0 : 0 ≤ r) :
  1000*(t+4194300+4*(n+m)+3*(r+h+i)+2*(1601+n+j)) ≤
    4536678000+2365*(n+m+v) := by
  linarith

/-- Separate bounds on the diagonal before counting the Gram rows. -/
theorem joined65 {H n m v width:ℕ} (w:Window63 H n m v width)
 (top:1000*(H+4*(n+m))≤4507442000+2692*(n+m+v)) :
 (n+m+v≤42000 → 1000*(H+4*(n+m)+width)≤4547442000+2692*(n+m+v)) ∧
 (42000<n+m+v → 1000*(H+4*(n+m)+width)≤4536678000+2365*(n+m+v)):=by
 unfold Window63 at w
 constructor <;> intro h <;> omega

private def Check65 (N:ℕ) (d m e a b p:ℤ):Prop:=
 0<d∧0≤e∧0 ≤ m∧0≤a∧0 ≤ b∧(N+2:ℤ)*p≤3*d^2∧
 0≤2*a*10000-e∧0≤(a^2+2*b+p)*10000-2*a*e∧
 0≤2*a*b*10000-e*(a^2+2*b)+p*(2*a*10000-e)∧
 0 ≤ b^2*10000-2*a*b*e+p*((a^2+2*b+p)*10000-2*a*e)∧
 (N:ℤ)*(m*(m^2+a*m+b)^2)*10000<166400000000000000*
   ((2*a*b*10000-e*(a^2+2*b)+p*(2*a*10000-e))*d^2-N*e*b^2)
private theorem step65 (N:ℕ) (d m e a b p:ℤ) (h:Check65 N d m e a b p):
 level 166400000000000000 d ((e:ℝ)/10000) m a b p N:=by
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
 (lower:z≤42000 → 1000*x≤4547442000+2692*z)
 (upper:42000<z → 1000*x≤4536678000+2365*z)
 (high:z≤78697) (cnt:y+z≤2097152)
 (shade:s≤510) (endShade:76700≤z → s≤489):
 ∃ (N:ℕ),y≤N ∧
  ∃ (l m e:ℤ) (h k p:ℝ),m≤725000∧s≤516∧2*l+z≤871000 ∧
   (x:ℤ)+s ≤ m+2*1479061+1048575 ∧
   s*10000≤e+7*(z:ℤ) ∧
   Sphere51.level 166400000000000000 l ((e:ℝ)/10000) m h k p N:=by
 have bound:1000*x≤4547442000+2692*z:=by
  by_cases h:z≤42000
  ·exact lower h
  have := upper (by omega)
  omega
 by_cases h6800:z≤6800
 ·refine ⟨2097152,by omega,432100,559560,5100000,529,3317,267091,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2097152 432100 559560 5100000 529 3317 267091:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h13810:z≤13810
 ·refine ⟨2090351,by omega,428595,578431,5052393,530,4307,263630,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2090351 428595 578431 5052393 530 4307 263630:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h20740:z≤20740
 ·refine ⟨2083341,by omega,425130,597087,5003323,530,5144,260257,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2083341 425130 597087 5003323 530 5144 260257:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h27306:z≤27306
 ·refine ⟨2076411,by omega,421847,614762,4954813,530,5971,257109,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2076411 421847 614762 4954813 530 5971 257109:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h33276:z≤33276
 ·refine ⟨2069845,by omega,418862,630833,4908851,532,7099,254287,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2069845 418862 630833 4908851 532 7099 254287:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h38500:z≤38500
 ·refine ⟨2063875,by omega,416250,644897,4867061,534,8158,251852,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2063875 416250 644897 4867061 534 8158 251852:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h42000:z≤42000
 ·refine ⟨2058651,by omega,414500,654319,4830493,498,2583,250372,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2058651 414500 654319 4830493 498 2583 250372:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 have above:=upper (by omega)
 by_cases h49044:z≤49044
 ·refine ⟨2055151,by omega,410978,646480,4805993,530,8448,246555,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2055151 410978 646480 4805993 530 8448 246555:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h55101:z≤55101
 ·refine ⟨2048107,by omega,407949,660804,4756685,533,9794,243769,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2048107 407949 660804 4756685 533 9794 243769:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h60134:z≤60134
 ·refine ⟨2042050,by omega,405433,672707,4714286,534,10684,241486,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2042050 405433 672707 4714286 534 10684 241486:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h64199:z≤64199
 ·refine ⟨2037017,by omega,403400,682321,4679055,537,11797,239661,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2037017 403400 682321 4679055 537 11797 239661:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h67408:z≤67408
 ·refine ⟨2032952,by omega,401796,689910,4650600,539,12626,238234,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2032952 401796 689910 4650600 539 12626 238234:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h69896:z≤69896
 ·refine ⟨2029743,by omega,400552,695795,4628137,540,13183,237136,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2029743 400552 695795 4628137 540 13183 237136:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h71798:z≤71798
 ·refine ⟨2027255,by omega,399601,700293,4610721,541,13654,236301,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2027255 399601 700293 4610721 541 13654 236301:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h73238:z≤73238
 ·refine ⟨2025353,by omega,398881,703698,4597407,543,14227,235671,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2025353 398881 703698 4597407 543 14227 235671:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h74320:z≤74320
 ·refine ⟨2023913,by omega,398340,706257,4587327,544,14573,235199,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2023913 398340 706257 4587327 544 14573 235199:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h75128:z≤75128
 ·refine ⟨2022831,by omega,397936,708168,4579753,545,14875,234848,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2022831 397936 708168 4579753 545 14875 234848:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h75728:z≤75728
 ·refine ⟨2022023,by omega,397636,709587,4574097,545,14974,234588,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2022023 397636 709587 4574097 545 14974 234588:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h76172:z≤76172
 ·refine ⟨2021423,by omega,397414,710637,4569897,545,15047,234395,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2021423 397414 710637 4569897 545 15047 234395:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h76500:z≤76500
 ·refine ⟨2020979,by omega,397250,711413,4566789,545,15101,234253,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2020979 397250 711413 4566789 545 15101 234253:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 by_cases h76699:z≤76699
 ·refine ⟨2020651,by omega,397150,711884,4564493,537,13775,234173,by decide,by omega,by omega,by omega,by omega,?_⟩
  have chk:Check65 2020651 397150 711884 4564493 537 13775 234173:=by unfold Check65;decide +kernel
  exact_mod_cast step65 _ _ _ _ _ _ _ chk
 have below:=endShade (by omega)
 refine ⟨2020452,by omega,396151,716588,4353100,411,0,233020,by decide,by omega,by omega,by omega,by omega,?_⟩
 have chk:Check65 2020452 396151 716588 4353100 411 0 233020:=by unfold Check65;decide +kernel
 exact_mod_cast step65 _ _ _ _ _ _ _ chk
end Next65
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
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
variable {D:KerD45Data}
open B6430Wall1R B6407NativePlace B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
attribute [local irreducible] Ndom
open B6407NativePlace.Fourth47.Projective47 (zcop zmap zapply)
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}
namespace Graph47
noncomputable section
variable (a:Graph47 D U P S r t u g ix loss)
variable {M:Finset L}
namespace Ledger
variable {C:Finset I} (b:Ledger U D P S r t u g ix C) (w:Ground M U D P S r t u g)
def tCut50 (D:KerD45Data) (t:K[X]):=
 t.natDegree-(EuclideanDomain.gcd t (D.gj 0)).natDegree
def shade49 (D:KerD45Data) (r t u:K[X]) (ix loss c:ℕ) (s:ℤ):Prop:=
 330408028000000-1100000000*((D.W_F:ℤ)-5242874)-3050000000*(D.n0:ℤ)-1420000000*(D.n1:ℤ)+
  1329750000*(D.n3:ℤ)+
  7000000*((D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+
  8000000000*(r.natDegree:ℤ)+9500000000*(t.natDegree:ℤ)+8400000000*(ix:ℤ)+1100000000*(u.natDegree:ℤ)+
  8100000000*(loss:ℤ)≤820250000*(D.n0:ℤ)+20000000*(back49 D r t u:ℤ)+1400000000*(tCut50 D t:ℤ)+s*10000000000+12000000000*(c:ℤ)+2580250000*(Tloss47 D t:ℤ)
variable {s:ℤ} (ct:ChartNative47 D) (ok:∀j∈U,∃l c:ℕ,
  shade49 D r t u ix l c s ∧
  c+(S j).natDegree≤ r.natDegree∧1479061≤ good D P S t j C+l)
variable (fm:∀j∈U,1479061≤ good D P S t j C+loss)
variable (cn:C.card=D.n0)
include a w ct ok fm cn
theorem fee_bound48 (j:K) (hj:j∈U):
  b.bill M j+8100000000*(max 0 ((good D P S t j C:ℤ)-1479061)) ≤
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
 obtain ⟨l,c,z,c1,c2⟩:=ok j hj
 have gd50:=natDegree_le_of_dvd (EuclideanDomain.dvd_gcd a.gt a.gc)
  (ne_zero_of_dvd_ne_zero a.tn (EuclideanDomain.gcd_dvd_left t (D.gj 0)))
 have cap50:=natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left t (D.gj 0)) a.tn
 unfold shade49 tCut50 at z
 unfold bill bad width
 lia
theorem side48 (j:K) (hj:j∈U) (k:K) (hk:k∈U) (ne:j≠k):
  gram (b.sites M) b.row j k≤ s*10000000000-7000000*(bad D:ℤ) ∧
  (s≤516→1480000< good D P S t j C→1480000< good D P S t k C →
   gram (b.sites M) b.row j k ≤ -1000000000000):=by
 have jp:=b.fee_bound48 a w ct ok fm cn j hj
 have kp:=b.fee_bound48 a w ct ok fm cn k hk
 have js:1479061≤ good D P S t j C+loss:=fm j hj
 have ks:1479061≤ good D P S t k C+loss:=fm k hk
 have pair:=b.pair a w j hj k hk ne
 unfold bill width at jp kp
 unfold width at pair
 rw[gs]
 lia
end Ledger
end
end Graph47
end
section
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
open B6430Wall1R B6407NativePlace B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
attribute [local irreducible] Ndom
section
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}
namespace Graph47
noncomputable section
variable (a:Graph47 D U P S r t u g ix loss)
variable {M:Finset L}
namespace Ledger
variable {C:Finset I} (b:Ledger U D P S r t u g ix C) (w:Ground M U D P S r t u g)
/- The graph and its two pieces use the ledger of gunjoh001, PR844.
  Keep both diagonal bounds on the lower piece. -/
def quote51 (D:KerD45Data) (span:ℕ) (s:ℤ) (B:ℕ):Prop :=
 ∃ (N:ℕ),(targets D).card≤N ∧
 ∃ (l m e:ℤ) (h k p:ℝ),m≤725000∧s≤516∧2*l+(bad D:ℤ)≤871000 ∧
  (H D:ℤ)+4*((D.n0:ℤ)+D.n1)+span+s≤ m+2*1479061+1048575 ∧
  s*10000≤e*10000+7*(bad D:ℤ) ∧
  Sphere51.level B l e m h k p N
include a b w
theorem mass51 (ct:ChartNative47 D) (s:ℤ) (B:ℕ)
  (qt:quote51 D (3*(r.natDegree+t.natDegree+ix)+2*loss) s B)
  (fm:∀j∈U,1479061≤good D P S t j C+loss)
  (ok:rate D r t u ix loss s C.card) :
  U.card≤B+7251:=by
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
 have hi:W.card≤7251:=by
  apply Quintic47.high W (b.sites M) b.row
  ·intro i hi
   exact le_trans (up i (Finset.mem_filter.mp hi).1) (by clear * - ml; omega)
  intro i hi j hj ne
  obtain ⟨im,ip⟩:=Finset.mem_filter.mp hi
  obtain ⟨jm,jp⟩:=Finset.mem_filter.mp hj
  exact (edge i im j jm ne).2 sl (not_le.mp ip) (not_le.mp jp)
 have lo:V.card≤B:=by
  apply Sphere51.scale V _ b.row _ (b.sub w) bound (l*10000000000) (e*10000000000)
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
end Graph47
theorem layer51 (ct:ChartNative47 D) (cap:∀i,D.k i≤3)
  (U:Finset K) (P:K→ K[X]) (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
  (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
  (loss:ℕ) (C:Finset I) (loC:∀i∈C,D.k i=0)
  (fits:∀y∈U,1479061≤((fitsProjective47 D (P y) 1 1)\C).card+loss)
  (s:ℤ) (B:ℕ) (qt:Graph47.Ledger.quote51 D (2*loss) s B)
  (ok:Graph47.Ledger.rate D 1 1 1 0 loss s C.card) :
  U.card≤ B+7251:=by
 have a:=Graph47.scalar inj deg graph (loss:=loss) (fun y hy=>(fits y hy).trans (Nat.add_le_add_right (Finset.card_le_card Finset.sdiff_subset) _))
 obtain ⟨e⟩:=a.ledger ct cap (Graph47.ready_zero ct) C loC
 obtain ⟨M,w⟩:=Graph47.ground (U:=U) (D:=D) (P:=P) (S:=fun _=>1)
  (r:=1) (t:=1) (u:=1) (g:=1)
 exact e.mass51 a w ct s B (by simpa only [natDegree_one,zero_add,mul_zero] using qt)
  (by simpa only [Graph47.Ledger.good,one_mul] using fits) (by simpa only [natDegree_one] using ok)
end
section
open B6407NativePlace.Fourth47.Projective47 (zcop zmap zapply)
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}
namespace Graph47
noncomputable section
variable (a:Graph47 D U P S r t u g ix loss)
variable {M:Finset L}
namespace Ledger
variable {C:Finset I} (b:Ledger U D P S r t u g ix C) (w:Ground M U D P S r t u g)
open Sphere51 (level c1 c2 c3 c4 cap)
private theorem quoteFirst51 {span:ℕ} (ar:Area D) (bound:Window63 (H D) D.n0 D.n1 D.n3 span) :
  ∃ (N:ℕ),(targets D).card≤N ∧
  ∃ (l m e:ℤ) (h k p:ℝ),m≤725000∧((unitShade65 D.n0 D.n1 D.n3):ℤ)≤516∧2*l+(bad D:ℤ)≤871000 ∧
   (H D:ℤ)+4*((D.n0:ℤ)+D.n1)+span+(unitShade65 D.n0 D.n1 D.n3)≤m+2*1479061+1048575 ∧
   (unitShade65 D.n0 D.n1 D.n3)*10000≤e+7*(bad D:ℤ) ∧
   Sphere51.level 166400000000000000 l ((e:ℝ)/10000) m h k p N:=by
 have top:=ar.ok.2
 have ex:=bad_cap ar
 have rg:(targets D).card+bad D≤2097152:=by
  have u:(targets D).card≤(regular D).card:=Finset.card_image_le
  have v:=sumsR D
  unfold bad
  omega
 obtain ⟨low,hi⟩:=Next65.joined65 bound (by omega)
 have su:unitShade65 D.n0 D.n1 D.n3≤510:=by unfold unitShade65;split<;>decide
 have edge:76700≤D.n0+D.n1+D.n3 → unitShade65 D.n0 D.n1 D.n3≤489:=by
  intro h;unfold unitShade65;rw[if_pos h]
 obtain ⟨N,u,l,m,e,a,b,p,ml,sl,dl,tl,el,lv⟩:=
  Next65.panel65 low hi (by unfold bad at ex;omega) rg su edge
 refine ⟨N,u,l,m,e,a,b,p,ml,sl,dl,?_,el,lv⟩
 push_cast at tl
 exact tl
include a b w
theorem mass48 (ct:ChartNative47 D) (ar:Area D)
  (span:Window63 (H D) D.n0 D.n1 D.n3 (3*(r.natDegree+t.natDegree+ix)+2*loss))
  (cn:C.card=D.n0) (s:ℤ) (B:ℕ) (hs:s=unitShade65 D.n0 D.n1 D.n3) (hb:B=166400000000000000)
  (fm:∀j∈U,1479061≤ good D P S t j C+loss)
  (ok:∀j∈U,∃l c:ℕ,
  shade49 D r t u ix l c s ∧
  c+(S j).natDegree≤ r.natDegree∧1479061≤ good D P S t j C+l):
  U.card≤ B+7251:=by
 subst s B
 obtain ⟨N,bound,l,m,e,h,k,p,ml,sl,dl,tl,el,lv⟩:=quoteFirst51 ar (span)
 let V:=U.filter fun j=>good D P S t j C≤1480000
 let W:=U.filter fun j=>¬good D P S t j C≤1480000
 have split:V.card+W.card=U.card:=Finset.card_filter_add_card_filter_not ..
 have up (j:K) (hj:j∈U):gram (b.sites M) b.row j j≤ m*10000000000:=by
  have jp:=b.fee_bound48 a w ct ok fm cn j hj
  have js:1479061≤good D P S t j C+loss:=fm j hj
  have er:=(b.right w j hj).2
  have sd:=(a.base j hj).2.1
  unfold bill width at jp
  unfold heightH cover at er
  rw[gs]
  clear * - jp js er sd tl
  omega
 have edge:=b.side48 a w ct ok fm cn
 have hi:W.card≤7251:=by
  apply Quintic47.high W (b.sites M) b.row
  ·intro i hi
   exact le_trans (up i (Finset.mem_filter.mp hi).1) (by clear * - ml; omega)
  intro i hi j hj ne
  obtain ⟨im,ip⟩:=Finset.mem_filter.mp hi
  obtain ⟨jm,jp⟩:=Finset.mem_filter.mp hj
  exact (edge i im j jm ne).2 sl (not_le.mp ip) (not_le.mp jp)
 have lo:V.card≤166400000000000000:=by
  apply Sphere51.scale V _ b.row _ (b.sub w) bound (l*10000000000) (e*1000000)
    (m*10000000000) 166400000000000000 (a:=h) (b:=k) (p:=p)
  ·push_cast
   rw[show (e:ℝ)*1000000/10000000000=(e:ℝ)/10000 by ring]
   simpa only[mul_div_cancel_right₀ _ (by norm_num:(10000000000:ℝ)≠0)] using lv
  ·intro i hi
   exact le_trans (by clear * - dl; omega) (b.diag i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
  ·exact fun i hi=>up i (Finset.mem_filter.mp hi).1
  intro i hi j hj ne
  exact le_trans (edge i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 ne).1 (by clear * - el; omega)
 omega
end Ledger
end
end Graph47
section
theorem normalizeGraph48 (ct:ChartNative47 D) (tp:TInput47 D t)
  (res50:∀n:Projective47.Normal D t,Power52 D t n.G)
  (b:Projective47 D U P S r t u ix loss)
  (pair:∀i∈U,∀j∈U,i≠j→ IsCoprime t (P i*S j+P j*S i)):
  ∃V⊆U,U.card≤ V.card+4*t.natDegree ∧
   ∃ (A B:K→ K[X]) (g:K[X]),Graph47 D V A B r t u g ix loss ∧
   (∀i∈V,∃d:K[X],P i=d*A i∧S i=d*B i) ∧
   ∀i∈V,(EuclideanDomain.gcd (S i) (P i)).natDegree+(B i).natDegree≤ r.natDegree ∧
   fitsProjective47 D (P i) (S i*t) t⊆fitsProjective47 D (A i) (B i*t) t:=by
 obtain ⟨n⟩:=Projective47.normal47 ct tp
 obtain ⟨V,sub,sz,tm⟩:=n.trim U P S (fun i hi=>(b.base i hi).2.2.2.2.1) pair
 choose! A B d pa sb cop using fun i (hi:i∈V)=>factor47 (P i) (S i) (b.base i (sub hi)).1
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
  rw[pa i hi,sb i hi,mul_assoc,scale_lift47] at g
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
  apply mul_left_cancel₀ (grid_unit47 h k)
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
   apply mul_left_cancel₀ (grid_unit47 h k)
   rw[e]
   ring
end
section
theorem shade_count49 (ct:ChartNative47 D) (cap:∀i,D.k i≤3) (ar:Area D)
  (p:Projective47 D U P S r t u ix loss)
  (tp:TInput47 D t) (res50:∀n:Projective47.Normal D t,Power52 D t n.G)
  (pair:∀i∈U,∀j∈U,i≠j→ IsCoprime t (P i*S j+P j*S i))
  (small:t.natDegree+ix≤10000)
  (span:Window63 (H D) D.n0 D.n1 D.n3 (3*(r.natDegree+t.natDegree+ix)+2*loss))
  (ha:(D.gj 2).natDegree+4*ix+5242874≤ D.W_F)
  (hb:(D.gj 1).natDegree+2*ix+2+5242874≤2097152+D.W_F)
  (s:ℤ) (B:ℕ) (sl:s=unitShade65 D.n0 D.n1 D.n3) (ts:B=166400000000000000)
  (excl50:Finset I) (cn:excl50.card=D.n0) (zero:∀i∈excl50,D.k i=0)
  (ok:∀i∈U,∃l:ℕ,Graph47.Ledger.shade49 D r t u ix l
   (EuclideanDomain.gcd (S i) (P i)).natDegree s ∧
   l≤ loss∧1479061≤((fitsProjective47 D (P i) (S i*t) t)\excl50).card+l):
  U.card≤ B+47251:=by
 obtain ⟨V,sub,sz,A,C,h,a,_,clean⟩:=normalizeGraph48 ct tp res50 p pair
 obtain ⟨e⟩:=a.ledger ct cap (Graph47.infReady47 ct (by omega) ha hb) excl50 zero
 obtain ⟨M,w⟩:=Graph47.ground (U:=V) (D:=D) (P:=A) (S:=C)
  (r:=r) (t:=t) (u:=u) (g:=h)
 have news(i:K)(hi:i∈V): ∃l c:ℕ,Graph47.Ledger.shade49 D r t u ix l c s ∧
   c+(C i).natDegree≤ r.natDegree∧l≤ loss∧1479061≤ Graph47.Ledger.good D A C t i excl50+l:=by
  obtain ⟨l,pay,fee,fit⟩:=ok i (sub hi)
  refine ⟨l,_,pay,(clean i hi).1,fee,fit.trans (Nat.add_le_add_right (Finset.card_le_card ?_) _)⟩
  exact Finset.sdiff_subset_sdiff (clean i hi).2 (Finset.Subset.refl _)
 have main:=e.mass48 a w ct ar span cn s B sl ts (fun i hi=>by
  obtain ⟨_,_,_,_,fee,fit⟩:=news i hi
  exact fit.trans (Nat.add_le_add_left fee _)) (fun i hi=>by
  obtain ⟨l,c,price,de,_,fit⟩:=news i hi
  exact ⟨l,c,price,de,fit⟩)
 omega
