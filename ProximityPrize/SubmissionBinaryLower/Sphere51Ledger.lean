import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTangentCoeff47
import ProximityPrize.SubmissionBinaryLower.Sphere51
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
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}
namespace Graph47
noncomputable section
variable (a:Graph47 D U P S r t u g ix loss)
variable {M:Finset L}
namespace Ledger
variable {C:Finset I} (b:Ledger U D P S r t u g ix C) (w:Ground M U D P S r t u g)
/- The graph and its two pieces use the ledger of gunjoh001, PR844.
  Keep both diagonal bounds on the lower piece. -/
def quote51 (D:KerD45Data) (span:ℕ) (s:ℤ) (B:ℕ) : Prop :=
 ∃ (l m e:ℤ) (h k p:ℝ), m≤725000 ∧ s≤516 ∧ 2*l+(bad D:ℤ)≤871000 ∧
  (H D:ℤ)+4*((D.n0:ℤ)+D.n1)+span+s≤ m+2*1479141+1048575 ∧
  s*10000≤e*10000+7*(bad D:ℤ) ∧
  Sphere51.level B l e m h k p
include a b w
theorem mass51 (ct:ChartNative47 D) (s:ℤ) (B:ℕ)
  (qt:quote51 D (3*(r.natDegree+t.natDegree+ix)+2*loss) s B)
  (fm:∀j∈U,1479141≤good D P S t j C+loss)
  (ok:rate D r t u ix loss s C.card) :
  U.card≤B+7251 := by
 obtain ⟨l,m,e,h,k,p,ml,sl,dl,tl,el,lv⟩:=qt
 let V:=U.filter fun j=>good D P S t j C≤1480000
 let W:=U.filter fun j=>¬good D P S t j C≤1480000
 have split:V.card+W.card=U.card:=Finset.card_filter_add_card_filter_not ..
 have up (j:K) (hj:j∈U) : gram (b.sites M) b.row j j≤ m*10000000000:=by
  have jp:=b.fee_bound a w ct ok fm j hj
  have js:1479141≤good D P S t j C+loss:=fm j hj
  have er:=(b.right w j hj).2
  have sd:=(a.base j hj).2.1
  unfold bill width at jp
  unfold heightH cover at er
  rw [gs]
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
theorem layer51 (ct:ChartNative47 D) (cap:∀i,D.k i≤3)
  (U:Finset K) (P:K→ K[X]) (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
  (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative ∧ D.f1.eval (P y)≠0)
  (loss:ℕ) (C:Finset I) (loC:∀i∈C,D.k i=0)
  (fits:∀y∈U,1479141≤((fitsProjective47 D (P y) 1 1)\C).card+loss)
  (s:ℤ) (B:ℕ) (qt:Graph47.Ledger.quote51 D (2*loss) s B)
  (ok:Graph47.Ledger.rate D 1 1 1 0 loss s C.card) :
  U.card≤ B+7251 := by
 have a:=Graph47.scalar inj deg graph (loss:=loss) (fun y hy=>(fits y hy).trans (Nat.add_le_add_right (Finset.card_le_card Finset.sdiff_subset) _))
 obtain ⟨e⟩:=a.ledger ct cap (Graph47.ready_zero ct) C loC
 obtain ⟨M,w⟩:=Graph47.ground (U:=U) (D:=D) (P:=P) (S:=fun _=>1)
  (r:=1) (t:=1) (u:=1) (g:=1)
 exact e.mass51 a w ct s B (by simpa only [natDegree_one,zero_add,mul_zero] using qt)
  (by simpa only [Graph47.Ledger.good,one_mul] using fits) (by simpa only [natDegree_one] using ok)
open Sphere51 (level c1 c2 c3 c4 cap)
/- The available scalar credit depends on n0.  Use the largest fee only
  in the smallest range, where the multiplicity of a tag is also small. -/
set_option maxHeartbeats 12800000
theorem Area.price52 (ar:Area D) (l c:ℕ) (lm:4*l≤D.n0) (sz:4*l≤c):
  ∃s:ℤ,Graph47.Ledger.quote51 D (2*(l+480)) s 3649999999980000 ∧
   Graph47.Ledger.rate D 1 1 1 0 (l+480) s c:=by
 have ht:=ar.ok.2
 have ps:=ar.unit_price52
 have hx:HeightSlack47 D 0=0:=by unfold HeightSlack47;omega
 have exc:=ar.exc
 unfold Graph47.Ledger.quote51 Graph47.Ledger.bad Graph47.Ledger.rate
 simp only [hx,natDegree_one]
 by_cases h0:D.n0+D.n1+D.n3≤3500
 ·refine ⟨407,⟨433750,501890,407,962,122256,269134,by decide,by decide,by omega,by omega,by omega,?_⟩,by omega⟩
  norm_num [level,c1,c2,c3,c4,Sphere51.cap]
 by_cases h1:D.n0+D.n1+D.n3≤7500
 ·refine ⟨392,⟨431750,512650,390,1097,161083,266658,by decide,by decide,by omega,by omega,by omega,?_⟩,by omega⟩
  norm_num [level,c1,c2,c3,c4,Sphere51.cap]
 by_cases h2:D.n0+D.n1+D.n3≤12000
 ·refine ⟨374,⟨429500,524755,369,1347,233097,263886,by decide,by decide,by omega,by omega,by omega,?_⟩,by omega⟩
  norm_num [level,c1,c2,c3,c4,Sphere51.cap]
 by_cases h3:D.n0+D.n1+D.n3≤17500
 ·refine ⟨353,⟨426750,539550,345,1862,381761,260518,by decide,by decide,by omega,by omega,by omega,?_⟩,by omega⟩
  norm_num [level,c1,c2,c3,c4,Sphere51.cap]
 refine ⟨329,⟨423325,557977,317,3603,885683,256353,by decide,by decide,by omega,by omega,by omega,?_⟩,by omega⟩
 norm_num [level,c1,c2,c3,c4,Sphere51.cap]
theorem Area.price53_32 (ar:Area D) (l c:ℕ) (lm:4*l≤D.n0) (sz:32*l≤c) (hn:320000000000≤1540020000*D.n0):
  ∃s:ℤ,Graph47.Ledger.quote51 D (2*(l+480)) s 2199999999980000 ∧
   Graph47.Ledger.rate D 1 1 1 0 (l+480) s c:=by
 have ht:=ar.ok.2
 have ps:=ar.unit_price52
 have hx:HeightSlack47 D 0=0:=by unfold HeightSlack47;omega
 have exc:=ar.exc
 unfold Graph47.Ledger.quote51 Graph47.Ledger.bad Graph47.Ledger.rate
 simp only [hx,natDegree_one]
 by_cases h0:D.n0+D.n1+D.n3≤3500
 ·refine ⟨375,⟨433750,501890,375,1322,226439,269134,by decide,by decide,by omega,by omega,by omega,?_⟩,by omega⟩
  norm_num [level,c1,c2,c3,c4,Sphere51.cap]
 by_cases h1:D.n0+D.n1+D.n3≤7500
 ·refine ⟨360,⟨431750,512650,358,1620,313415,266658,by decide,by decide,by omega,by omega,by omega,?_⟩,by omega⟩
  norm_num [level,c1,c2,c3,c4,Sphere51.cap]
 by_cases h2:D.n0+D.n1+D.n3≤12000
 ·refine ⟨342,⟨429500,524755,337,2315,516357,263886,by decide,by decide,by omega,by omega,by omega,?_⟩,by omega⟩
  norm_num [level,c1,c2,c3,c4,Sphere51.cap]
 by_cases h3:D.n0+D.n1+D.n3≤17500
 ·refine ⟨321,⟨426750,539550,313,4884,1268307,260518,by decide,by decide,by omega,by omega,by omega,?_⟩,by omega⟩
  norm_num [level,c1,c2,c3,c4,Sphere51.cap]
 refine ⟨297,⟨423325,557977,285,7917,2000000,256353,by decide,by decide,by omega,by omega,by omega,?_⟩,by omega⟩
 norm_num [level,c1,c2,c3,c4,Sphere51.cap]
theorem Area.price53_52 (ar:Area D) (l c:ℕ) (lm:4*l≤D.n0) (sz:32*l≤c) (hn:520000000000≤1540020000*D.n0):
  ∃s:ℤ,Graph47.Ledger.quote51 D (2*(l+480)) s 1459999999980000 ∧
   Graph47.Ledger.rate D 1 1 1 0 (l+480) s c:=by
 have ht:=ar.ok.2
 have ps:=ar.unit_price52
 have hx:HeightSlack47 D 0=0:=by unfold HeightSlack47;omega
 have exc:=ar.exc
 unfold Graph47.Ledger.quote51 Graph47.Ledger.bad Graph47.Ledger.rate
 simp only [hx,natDegree_one]
 by_cases h0:D.n0+D.n1+D.n3≤3500
 ·refine ⟨355,⟨433750,501890,355,1754,353550,269134,by decide,by decide,by omega,by omega,by omega,?_⟩,by omega⟩
  norm_num [level,c1,c2,c3,c4,Sphere51.cap]
 by_cases h1:D.n0+D.n1+D.n3≤7500
 ·refine ⟨340,⟨431750,512650,338,2370,534256,266658,by decide,by decide,by omega,by omega,by omega,?_⟩,by omega⟩
  norm_num [level,c1,c2,c3,c4,Sphere51.cap]
 by_cases h2:D.n0+D.n1+D.n3≤12000
 ·refine ⟨322,⟨429500,524755,317,4452,1147368,263886,by decide,by decide,by omega,by omega,by omega,?_⟩,by omega⟩
  norm_num [level,c1,c2,c3,c4,Sphere51.cap]
 by_cases h3:D.n0+D.n1+D.n3≤17500
 ·refine ⟨301,⟨426750,539550,293,7715,2000000,260518,by decide,by decide,by omega,by omega,by omega,?_⟩,by omega⟩
  norm_num [level,c1,c2,c3,c4,Sphere51.cap]
 refine ⟨277,⟨423325,557977,265,8515,2000000,256353,by decide,by decide,by omega,by omega,by omega,?_⟩,by omega⟩
 norm_num [level,c1,c2,c3,c4,Sphere51.cap]
theorem Area.price53_81 (ar:Area D) (l c:ℕ) (lm:4*l≤D.n0) (sz:32*l≤c) (hn:810000000000≤1540020000*D.n0):
  ∃s:ℤ,Graph47.Ledger.quote51 D (2*(l+480)) s 799999999980000 ∧
   Graph47.Ledger.rate D 1 1 1 0 (l+480) s c:=by
 have ht:=ar.ok.2
 have ps:=ar.unit_price52
 have hx:HeightSlack47 D 0=0:=by unfold HeightSlack47;omega
 have exc:=ar.exc
 unfold Graph47.Ledger.quote51 Graph47.Ledger.bad Graph47.Ledger.rate
 simp only [hx,natDegree_one]
 by_cases h0:D.n0+D.n1+D.n3≤3500
 ·refine ⟨326,⟨433750,501890,326,3531,882033,269134,by decide,by decide,by omega,by omega,by omega,?_⟩,by omega⟩
  norm_num [level,c1,c2,c3,c4,Sphere51.cap]
 by_cases h1:D.n0+D.n1+D.n3≤7500
 ·refine ⟨311,⟨431750,512650,309,8330,2307196,266658,by decide,by decide,by omega,by omega,by omega,?_⟩,by omega⟩
  norm_num [level,c1,c2,c3,c4,Sphere51.cap]
 by_cases h2:D.n0+D.n1+D.n3≤12000
 ·refine ⟨293,⟨429500,524755,288,7861,2000000,263886,by decide,by decide,by omega,by omega,by omega,?_⟩,by omega⟩
  norm_num [level,c1,c2,c3,c4,Sphere51.cap]
 by_cases h3:D.n0+D.n1+D.n3≤17500
 ·refine ⟨272,⟨426750,539550,264,8563,2000000,260518,by decide,by decide,by omega,by omega,by omega,?_⟩,by omega⟩
  norm_num [level,c1,c2,c3,c4,Sphere51.cap]
 refine ⟨248,⟨423325,557977,236,9561,2000000,256353,by decide,by decide,by omega,by omega,by omega,?_⟩,by omega⟩
 norm_num [level,c1,c2,c3,c4,Sphere51.cap]
theorem layered51 (ct:ChartNative47 D) (cap:∀i,D.k i≤3) (ar:Area D)
  (U:Finset K) (P:K→ K[X]) (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
  (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative ∧ D.f1.eval (P y)≠0)
  (m l:ℕ) (C:Finset I) (loC:∀i∈C,D.k i=0) (size:m*l≤C.card)
  (fits:∀y∈U,1479141≤((fitsProjective47 D (P y) 1 1)\C).card+(l+480))
  (sel:m=4∨m=32) (ml:m*l≤D.n0):
  U.card≤(if m=4 then 3650000000000000 else if D.n0≤210 then 3650000000000000 else if D.n0≤340 then 2200000000000000 else if D.n0≤530 then 1460000000000000 else if D.n0≤860 then 800000000000000 else 90000010000):=by
 by_cases paid:m=4 ∨ D.n0≤210
 ·have le:4*l≤m*l:=Nat.mul_le_mul_right l (by omega)
  obtain ⟨s,q,b⟩:=ar.price52 l C.card (le.trans ml) (le.trans size)
  refine le_trans (layer51 ct cap U P inj deg graph _ C loC fits _ _ q b) ?_
  split_ifs <;> omega
 have hm:m=32:=by omega
 subst m
 by_cases h32:D.n0≤340
 ·obtain ⟨s,q,b⟩:=ar.price53_32 l C.card (by omega) size (by omega)
  refine le_trans (layer51 ct cap U P inj deg graph _ C loC fits _ _ q b) ?_
  split_ifs <;> omega
 by_cases h52:D.n0≤530
 ·obtain ⟨s,q,b⟩:=ar.price53_52 l C.card (by omega) size (by omega)
  refine le_trans (layer51 ct cap U P inj deg graph _ C loC fits _ _ q b) ?_
  split_ifs <;> omega
 by_cases h81:D.n0≤860
 ·obtain ⟨s,q,b⟩:=ar.price53_81 l C.card (by omega) size (by omega)
  refine le_trans (layer51 ct cap U P inj deg graph _ C loC fits _ _ q b) ?_
  split_ifs <;> omega
 have large:860<D.n0:=by omega
 have few:U.card≤LayerBound47 12:=by
  refine layer47 ct cap ar U P inj deg graph 12 (l+480) (32*l) C loC size fits ?_ ?_
  ·have :=ar.low
   omega
  have b:=ar.unit_price52
  unfold LayerBudget47
  rw [show LayerCap47 12=277 by decide]
  clear * - b ml large
  omega
 change U.card≤90000010000 at few
 split_ifs <;> omega
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
