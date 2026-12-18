import ProximityPrize.SubmissionBinaryLower.FourthColorBill48
import ProximityPrize.SubmissionBinaryLower.Sphere51Ledger
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 3200000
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
open Sphere51 (level c1 c2 c3 c4 cap)
private theorem quoteFirst51 {span:ℕ} (ar:Area D) (bound:span≤20000) :
  quote51 D span 510 137000000000000000 := by
 have top:=ar.ok.2
 change _ ≤ 4497965000+2690*bad D at top
 have ex:=ar.exc
 change bad D≤24350 at ex
 by_cases test0:bad D≤5000
 ·refine ⟨433000,525068,510,534,4244,268204,by decide,by decide,by omega,by omega,by omega,?_⟩
  norm_num [level,c1,c2,c3,c4,cap]
 by_cases test1:bad D≤9500
 ·refine ⟨430750,537173,507,532,4396,265424,by decide,by decide,by omega,by omega,by omega,?_⟩
  norm_num [level,c1,c2,c3,c4,cap]
 by_cases test2:bad D≤13500
 ·refine ⟨428750,547933,504,531,4715,262965,by decide,by decide,by omega,by omega,by omega,?_⟩
  norm_num [level,c1,c2,c3,c4,cap]
 by_cases test3:bad D≤16500
 ·refine ⟨427250,556003,501,532,5376,261128,by decide,by decide,by omega,by omega,by omega,?_⟩
  norm_num [level,c1,c2,c3,c4,cap]
 by_cases test4:bad D≤19100
 ·refine ⟨425950,562997,499,531,5612,259542,by decide,by decide,by omega,by omega,by omega,?_⟩
  norm_num [level,c1,c2,c3,c4,cap]
 by_cases test5:bad D≤21500
 ·refine ⟨424750,569453,497,531,5917,258081,by decide,by decide,by omega,by omega,by omega,?_⟩
  norm_num [level,c1,c2,c3,c4,cap]
 by_cases test6:bad D≤23500
 ·refine ⟨423750,574833,495,532,6361,256868,by decide,by decide,by omega,by omega,by omega,?_⟩
  norm_num [level,c1,c2,c3,c4,cap]
 refine ⟨423325,577120,494,532,6637,256353,by decide,by decide,by omega,by omega,by omega,?_⟩
 norm_num [level,c1,c2,c3,c4,cap]
include a b w
theorem mass48 (ct:ChartNative47 D) (ar:Area D)
  (span:3*(r.natDegree+t.natDegree+ix)+2*loss≤ min 20000 (12000+2*(D.n0+D.n1)))
  (cn:C.card=D.n0) (s:ℤ) (B:ℕ) (hs:s=510) (hb:B=137000000000000000)
  (fm:∀j∈U,1479141≤ good D P S t j C+loss)
  (ok:∀j∈U,∃l c:ℕ,
  shade49 D r t u ix l c s ∧
  c+(S j).natDegree≤ r.natDegree∧1479141≤ good D P S t j C+l):
  U.card≤ B+7251:=by
 have qt:quote51 D (3*(r.natDegree+t.natDegree+ix)+2*loss) s B:=by
  rw [hs,hb]
  exact quoteFirst51 ar (le_trans span (min_le_left _ _))
 obtain ⟨l,m,e,h,k,p,ml,sl,dl,tl,el,lv⟩:=qt
 let V:=U.filter fun j=>good D P S t j C≤1480000
 let W:=U.filter fun j=>¬good D P S t j C≤1480000
 have split:V.card+W.card=U.card:=Finset.card_filter_add_card_filter_not ..
 have up (j:K) (hj:j∈U) : gram (b.sites M) b.row j j≤ m*10000000000:=by
  have jp:=b.fee_bound48 a w ct ok fm cn j hj
  have js:1479141≤good D P S t j C+loss:=fm j hj
  have er:=(b.right w j hj).2
  have sd:=(a.base j hj).2.1
  unfold bill width at jp
  unfold heightH cover at er
  rw [gs]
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
 have lo:V.card≤B:=by
  have reg:(regular D).card≤2097152:=by
   simpa only [Finset.card_univ,BinaryIRSProfile.card_index] using Finset.card_le_card (Finset.subset_univ (regular D))
  have bound:(targets D).card≤2097152:=Finset.card_image_le.trans reg
  apply Sphere51.scale V _ b.row _ (b.sub w) bound (l*10000000000) (e*10000000000)
    (m*10000000000) B (a:=h) (b:=k) (p:=p)
  ·simpa only [Int.cast_mul,Int.cast_ofNat,mul_div_cancel_right₀ _ (by norm_num : (10000000000:ℝ)≠0)] using lv
  ·intro i hi
   exact le_trans (by clear * - dl; omega) (b.diag i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
  ·exact fun i hi=>up i (Finset.mem_filter.mp hi).1
  intro i hi j hj ne
  exact le_trans (edge i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 ne).1 (by clear * - el; omega)
 omega
end Ledger
end
end Graph47
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
