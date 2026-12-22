import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTangentCoeff47



set_option Elab.async false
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
 329760028000000-1100000000*((D.W_F:ℤ)-5242874)-3050000000*(D.n0:ℤ)-1420000000*(D.n1:ℤ)+
  1329750000*(D.n3:ℤ)+
  7000000*((D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+
  8000000000*(r.natDegree:ℤ)+9500000000*(t.natDegree:ℤ)+8400000000*(ix:ℤ)+1100000000*(u.natDegree:ℤ)+
  8100000000*(loss:ℤ)≤820250000*(D.n0:ℤ)+20000000*(back49 D r t u:ℤ)+1400000000*(tCut50 D t:ℤ)+s*10000000000+12000000000*(c:ℤ)+2580250000*(Tloss47 D t:ℤ)
variable {s:ℤ} (ct:ChartNative47 D) (ok:∀j∈U,∃l c:ℕ,
  shade49 D r t u ix l c s ∧
  c+(S j).natDegree≤ r.natDegree∧1479141≤ good D P S t j C+l)
variable (fm:∀j∈U,1479141≤ good D P S t j C+loss)
variable (cn:C.card=D.n0)
include a w ct ok fm cn
theorem fee_bound48 (j:K) (hj:j∈U):
  b.bill M j+8100000000*(max 0 ((good D P S t j C:ℤ)-1479141)) ≤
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
 have js:1479141≤ good D P S t j C+loss:=fm j hj
 have ks:1479141≤ good D P S t k C+loss:=fm k hk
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
set_option maxHeartbeats 3200000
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
 ∃ (l m e:ℤ) (h k p:ℝ),m≤725000∧s≤516∧2*l+(bad D:ℤ)≤871000 ∧
  (H D:ℤ)+4*((D.n0:ℤ)+D.n1)+span+s≤ m+2*1479141+1048575 ∧
  s*10000≤e*10000+7*(bad D:ℤ) ∧
  Sphere51.level B l e m h k p
include a b w
theorem mass51 (ct:ChartNative47 D) (s:ℤ) (B:ℕ)
  (qt:quote51 D (3*(r.natDegree+t.natDegree+ix)+2*loss) s B)
  (fm:∀j∈U,1479141≤good D P S t j C+loss)
  (ok:rate D r t u ix loss s C.card) :
  U.card≤B+7251:=by
 obtain ⟨l,m,e,h,k,p,ml,sl,dl,tl,el,lv⟩:=qt
 let V:=U.filter fun j=>good D P S t j C≤1480000
 let W:=U.filter fun j=>¬good D P S t j C≤1480000
 have split:V.card+W.card=U.card:=Finset.card_filter_add_card_filter_not ..
 have up (j:K) (hj:j∈U):gram (b.sites M) b.row j j≤ m*10000000000:=by
  have jp:=b.fee_bound a w ct ok fm j hj
  have js:1479141≤good D P S t j C+loss:=fm j hj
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
  have reg:(regular D).card≤2097152:=by
   simpa only [Finset.card_univ,BinaryIRSProfile.card_index] using Finset.card_le_card (Finset.subset_univ (regular D))
  have bound:(targets D).card≤2097152:=Finset.card_image_le.trans reg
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
  (fits:∀y∈U,1479141≤((fitsProjective47 D (P y) 1 1)\C).card+loss)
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
private theorem quoteFirst51 {span:ℕ} (ar:Area D) (bound:span≤24200) :
  ∃ (N:ℕ),(targets D).card≤N ∧
  ∃ (l m e:ℤ) (h k p:ℝ),m≤725000∧(510:ℤ)≤516∧2*l+(bad D:ℤ)≤871000 ∧
   (H D:ℤ)+4*((D.n0:ℤ)+D.n1)+span+510≤m+2*1479141+1048575 ∧
   510*10000≤e*10000+7*(bad D:ℤ) ∧
   Sphere51.level 137000000000000000 l e m h k p N:=by
 have top:=ar.ok.2
 change _≤4502500000+2690*bad D at top
 have ex:=bad_cap ar
 have rg:(targets D).card+bad D≤2097152:=by
  have u:(targets D).card≤(regular D).card:=Finset.card_image_le
  have v:=sumsR D
  unfold bad
  omega
 by_cases gap6767:bad D≤6767
 ·refine ⟨2097152,by omega,432116,538557,510,531,3649,267110,by decide,by decide,by omega,by omega,by omega,?_⟩
  norm_num[level,c1,c2,c3,c4,cap]
 by_cases gap12788:bad D≤12788
 ·refine ⟨2090384,by omega,429106,554753,506,531,4311,264255,by decide,by decide,by omega,by omega,by omega,?_⟩
  norm_num[level,c1,c2,c3,c4,cap]
 by_cases gap18478:bad D≤18478
 ·refine ⟨2084363,by omega,426261,570059,502,531,5030,261516,by decide,by decide,by omega,by omega,by omega,?_⟩
  norm_num[level,c1,c2,c3,c4,cap]
 by_cases gap23915:bad D≤23915
 ·refine ⟨2078673,by omega,423542,584685,498,532,5813,258897,by decide,by decide,by omega,by omega,by omega,?_⟩
  norm_num[level,c1,c2,c3,c4,cap]
 by_cases gap29122:bad D≤29122
 ·refine ⟨2073236,by omega,420939,598692,494,533,6661,256395,by decide,by decide,by omega,by omega,by omega,?_⟩
  norm_num[level,c1,c2,c3,c4,cap]
 by_cases gap34112:bad D≤34112
 ·refine ⟨2068029,by omega,418444,612115,490,534,7573,254003,by decide,by decide,by omega,by omega,by omega,?_⟩
  norm_num[level,c1,c2,c3,c4,cap]
 by_cases gap37887:bad D≤37887
 ·refine ⟨2063039,by omega,416556,622270,487,535,8328,252324,by decide,by decide,by omega,by omega,by omega,?_⟩
  norm_num[level,c1,c2,c3,c4,cap]
 by_cases gap41399:bad D≤41399
 ·refine ⟨2059264,by omega,414800,631717,484,537,9095,250660,by decide,by decide,by omega,by omega,by omega,?_⟩
  norm_num[level,c1,c2,c3,c4,cap]
 by_cases gap43822:bad D≤43822
 ·refine ⟨2055752,by omega,413589,638235,482,538,9654,249624,by decide,by decide,by omega,by omega,by omega,?_⟩
  norm_num[level,c1,c2,c3,c4,cap]
 by_cases gap46060:bad D≤46060
 ·refine ⟨2053329,by omega,412470,644255,480,539,10203,248569,by decide,by decide,by omega,by omega,by omega,?_⟩
  norm_num[level,c1,c2,c3,c4,cap]
 by_cases gap48237:bad D≤48237
 ·refine ⟨2051091,by omega,411381,650111,478,540,10764,247528,by decide,by decide,by omega,by omega,by omega,?_⟩
  norm_num[level,c1,c2,c3,c4,cap]
 by_cases gap49448:bad D≤49448
 ·refine ⟨2048914,by omega,410776,653369,477,541,11081,247062,by decide,by decide,by omega,by omega,by omega,?_⟩
  norm_num[level,c1,c2,c3,c4,cap]
 by_cases gap50524:bad D≤50524
 ·refine ⟨2047703,by omega,410238,656263,476,542,11376,246561,by decide,by decide,by omega,by omega,by omega,?_⟩
  norm_num[level,c1,c2,c3,c4,cap]
 refine ⟨2046627,by omega,409758,658843,475,543,11706,246114,by decide,by decide,by omega,by omega,by omega,?_⟩
 norm_num[level,c1,c2,c3,c4,cap]
include a b w
theorem mass48 (ct:ChartNative47 D) (ar:Area D)
  (span:3*(r.natDegree+t.natDegree+ix)+2*loss≤ 24200)
  (cn:C.card=D.n0) (s:ℤ) (B:ℕ) (hs:s=510) (hb:B=137000000000000000)
  (fm:∀j∈U,1479141≤ good D P S t j C+loss)
  (ok:∀j∈U,∃l c:ℕ,
  shade49 D r t u ix l c s ∧
  c+(S j).natDegree≤ r.natDegree∧1479141≤ good D P S t j C+l):
  U.card≤ B+7251:=by
 subst s B
 obtain ⟨N,bound,l,m,e,h,k,p,ml,sl,dl,tl,el,lv⟩:=quoteFirst51 ar (span)
 let V:=U.filter fun j=>good D P S t j C≤1480000
 let W:=U.filter fun j=>¬good D P S t j C≤1480000
 have split:V.card+W.card=U.card:=Finset.card_filter_add_card_filter_not ..
 have up (j:K) (hj:j∈U):gram (b.sites M) b.row j j≤ m*10000000000:=by
  have jp:=b.fee_bound48 a w ct ok fm cn j hj
  have js:1479141≤good D P S t j C+loss:=fm j hj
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
 have lo:V.card≤137000000000000000:=by
  apply Sphere51.scale V _ b.row _ (b.sub w) bound (l*10000000000) (e*10000000000)
    (m*10000000000) 137000000000000000 (a:=h) (b:=k) (p:=p)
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
  (small:t.natDegree+ix≤9000)
  (span:3*(r.natDegree+t.natDegree+ix)+2*loss≤ 24200)
  (ha:(D.gj 2).natDegree+4*ix+5242874≤ D.W_F)
  (hb:(D.gj 1).natDegree+2*ix+2+5242874≤2097152+D.W_F)
  (s:ℤ) (B:ℕ) (sl:s=510) (ts:B=137000000000000000)
  (excl50:Finset I) (cn:excl50.card=D.n0) (zero:∀i∈excl50,D.k i=0)
  (ok:∀i∈U,∃l:ℕ,Graph47.Ledger.shade49 D r t u ix l
   (EuclideanDomain.gcd (S i) (P i)).natDegree s ∧
   l≤ loss∧1479141≤((fitsProjective47 D (P i) (S i*t) t)\excl50).card+l):
  U.card≤ B+45000:=by
 obtain ⟨V,sub,sz,A,C,h,a,_,clean⟩:=normalizeGraph48 ct tp res50 p pair
 obtain ⟨e⟩:=a.ledger ct cap (Graph47.infReady47 ct (by omega) ha hb) excl50 zero
 obtain ⟨M,w⟩:=Graph47.ground (U:=V) (D:=D) (P:=A) (S:=C)
  (r:=r) (t:=t) (u:=u) (g:=h)
 have news(i:K)(hi:i∈V): ∃l c:ℕ,Graph47.Ledger.shade49 D r t u ix l c s ∧
   c+(C i).natDegree≤ r.natDegree∧l≤ loss∧1479141≤ Graph47.Ledger.good D A C t i excl50+l:=by
  obtain ⟨l,pay,fee,fit⟩:=ok i (sub hi)
  refine ⟨l,_,pay,(clean i hi).1,fee,fit.trans (Nat.add_le_add_right (Finset.card_le_card ?_) _)⟩
  exact Finset.sdiff_subset_sdiff (clean i hi).2 (Finset.Subset.refl _)
 have main:=e.mass48 a w ct ar span cn s B sl ts (fun i hi=>by
  obtain ⟨_,_,_,_,fee,fit⟩:=news i hi
  exact fit.trans (Nat.add_le_add_left fee _)) (fun i hi=>by
  obtain ⟨l,c,price,de,_,fit⟩:=news i hi
  exact ⟨l,c,price,de,fit⟩)
 omega
