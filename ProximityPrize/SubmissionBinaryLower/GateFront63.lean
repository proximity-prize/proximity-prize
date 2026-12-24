import ProximityPrize.SubmissionBinaryLower.GateForced53
import ProximityPrize.SubmissionBinaryLower.GateShort41B
import ProximityPrize.SubmissionBinaryLower.GroupOfStrongFourthGates6430
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BLarge0X42
open B6401Params (wY)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401FactorBound (G_val)
open B6402ResidualGap (charge)
open B6407MixedGradedShear (resultantOrder)
open scoped BigOperators Classical
set_option maxRecDepth 6500
local notation "I" => BinaryIRSProfile.Index
noncomputable def orderCount (k:I→ℕ) (j:ℕ):ℕ:=
 (Finset.univ.filter fun i=> k i=j).card
def shortBand (WF:ℕ) (k:I→ℕ):Prop:=
 WF<5550079∧1000*(WF-5242874)+1310*(2*orderCount k 0+orderCount k 1)≤310202242+1195*orderCount k 3
theorem sum_indicator (k:I→ℕ) (Az:Finset I) (j:ℕ) (c:ℤ):
  (∑ i∈Az,if k i=j then c else 0)=((Az.filter fun i=> k i=j).card:ℤ)*c:=by
 rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
theorem third_filter (k:I→ℕ) (Az:Finset I) (forced: ∀ i,k i=3→i∈Az):
  Az.filter (fun i=> k i=3)=Finset.univ.filter (fun i=> k i=3):=by
 ext i
 simp only[Finset.mem_filter,Finset.mem_univ,true_and]
 exact ⟨And.right,fun h=> ⟨forced i h,h⟩⟩
theorem gap_eq_charge (WF:ℕ) (k:I→ℕ) (Az:Finset I):
  G_val WF k Az=(WF:ℤ)-1048574 - ∑ i∈Az,charge (k i):=by
 have hsum:(∑ i∈Az,charge (k i)) =
   (((Az.filter fun i=> k i=1).card+3*(Az.filter fun i=> k i=2).card +
    5*(Az.filter fun i=> 3≤ k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> k i=0).card:ℤ):=by
  have term (i:I):charge (k i)=(if k i=1 then (1:ℤ) else 0) +
    (if k i=2 then 3 else 0)+(if 3≤ k i then 5 else 0)-(if k i=0 then 1 else 0):=by
   unfold charge
   split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast
  ring
 unfold G_val
 rw[hsum,show ((wY-1:ℕ):ℤ)=1048574 by decide]
 ring
theorem profile_room (WF:ℕ) (lo:5242874≤ WF) (k:I→ℕ) (cap: ∀ i,k i≤3)
  (Az:Finset I) (many:1477860≤ Az.card) (forced: ∀ i,k i=3→i∈Az)
  (gap:72501≤ G_val WF k Az):
  311781+2*orderCount k 3≤ WF-5242874+4*orderCount k 0+2*orderCount k 1:=by
 have term (i:I):charge (k i)=3-(if k i=0 then 4 else 0) -
   (if k i=1 then 2 else 0)+(if k i=3 then 2 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge]
 have hsum:(∑ i∈Az,charge (k i)) =
   3*(Az.card:ℤ)-4*((Az.filter fun i=> k i=0).card:ℤ) -
    2*((Az.filter fun i=> k i=1).card:ℤ)+2*(orderCount k 3:ℤ):=by
  simp only[term,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
   sum_indicator,third_filter k Az forced,orderCount]
  ring
 have count_le (j:ℕ):(Az.filter fun i=> k i=j).card≤ orderCount k j:=by
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have h₀:=count_le 0
 have h₁:=count_le 1
 rw[gap_eq_charge,hsum] at gap
 omega
end ProximityPrize.SubmissionBinaryLower.BLarge0X42
namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open B6401Params (wY)
open B6407H16Total (exceptionalCount)
open B6401FactorBound (G_val)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6407MixedTotal (regular three)
open B6407GateOrdinary (count DeterminantGate)
open B6407SmallGateOrdinary (Geometry DerivativeGate)
open B6430StrongFourthGates
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 16000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem charge_regular_6430 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f).card+3*(three f).card =
  B6407LabelAlphabet.charge f:=by
 unfold B6407LabelAlphabet.charge
 have eq:(Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f) =
   B6407LabelAlphabet.exceptions f:=by
  ext i
  simp only[B6407LabelAlphabet.exceptions,regular,Finset.mem_filter,Finset.mem_univ,true_and]
  tauto
 rw[eq]
 rfl
def coarse43Witness (q:ℕ):B6407IntFarkas.CapWitness:=
 ⟨true,230,10088978842,80,486,428799,2351832902,(if q=1 then 12438714592 else 23702585363),0,0⟩
def regular43Witness (q:ℕ):B6407IntFarkas.CapWitness:=
 ⟨true,701,10685444567,235,186,429099,7186879939,(if q=1 then 17870227354 else 32148138150),0,0⟩
def fourth43Witness (q:ℕ):B6407IntFarkas.CapWitness:=
 ⟨true,873,10572615499,226,154,429131,8945530253,(if q=1 then 19516048600 else 34560451860),0,0⟩
def short43Witness (q:ℕ):B6407IntFarkas.CapWitness:=
 ⟨true,1019,10668947124,234,137,429148,10437018660,(if q=1 then 21103868632 else 36990350912),0,0⟩
def short41bWitness (q:ℕ):B6407IntFarkas.CapWitness:=
 ⟨true,1081,10588161175,251,133,429152,11072832025,(if q=1 then 21658896048 else 37782503862),0,0⟩
def peak43Witness (q:ℕ):B6407IntFarkas.CapWitness:=
 ⟨true,440,10175353069,295,286,428999,4508564078,(if q=1 then 14681819995 else 27110495986),0,0⟩
def plane43Witness (q:ℕ):B6407IntFarkas.CapWitness:=
 ⟨true,934,10792673637,276,152,429133,9573360087,(if q=1 then 20363936572 else 35942330451),0,0⟩
def forced43Witness (q:ℕ):B6407IntFarkas.CapWitness:=
 ⟨true,230,10886176222,90,487,428798,2358069730,(if q=1 then 13242148800 else 25306340510),0,0⟩
private theorem pay_coarse_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Gate1Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5659000000000000000*q-500000000*q):=by
 obtain ⟨Q,qn,qd,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q S P Az (5656000000000000000*q):=
  SliceTicket.lineOrder Q 3000 11456 (2401101725*q) 12611464499 59625000
   (coarse43Witness q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt van deficit
 refine ⟨∅,1,fun _=> S,fun _=> 5656000000000000000*q,fun _=> Finset.Subset.refl _,?_,fun _=> ticket,?_⟩
 ·exact fun z hz=> Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 ·rw[Fin.sum_univ_one,Finset.card_empty,zero_add];omega
private theorem pay_regular_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Regular41.Gate2Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5659000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5656000000000000000*q):=
  SliceTicket.lineOrder Q 9513 36664 (785632653*q) 39235624715 183327000
   (regular43Witness q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5656000000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private theorem pay_fourth_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Fourth41.Gate2Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5659000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5656000000000000000*q):=
  SliceTicket.lineOrder Q 8042 35153 (632146677*q) 37334544527 228324000
   (fourth43Witness q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5656000000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private theorem pay_short_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Short41.Gate2Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5659000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5656000000000000000*q):=
  SliceTicket.lineOrder Q 7880 36572 (541797061*q) 39008356607 266484000
   (short43Witness q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5656000000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private theorem pay_short41b_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Short41B.Gate2Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5659000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5656000000000000000*q):=
  SliceTicket.lineOrder Q 7880 38956 (510675506*q) 41525426399 282750000
   (short41bWitness q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5656000000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private theorem pay_peak_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Peak42.Gate2Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5659000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5656000000000000000*q):=
  SliceTicket.lineOrder Q 13331 44489 (1252321981*q) 46902072863 114798000
   (peak43Witness q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5656000000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private theorem pay_plane_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Gate2Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5659000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5656000000000000000*q):=
  SliceTicket.lineOrder Q 10811 42917 (590658337*q) 46543482215 244383000
   (plane43Witness q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5656000000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private theorem pay_forced_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Forced53.Gate2Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5659000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5656000000000000000*q):=
  SliceTicket.lineOrder Q 3936 14417 (2398402547*q) 15308704127 59784000
   (forced43Witness q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5656000000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private theorem gate41_caps (wf x y v:ℕ)
  (lo:5242874≤ wf) (hv:v≤79200) (ht:v≤ wf-5242874)
  (refined:1000*(wf-5242874)+1360*(x+y)≤321321000+1051*v)
  (peak:1000*(wf-5242874)+1334*(x+y)≤372231000+333*v):
  wf≤5641478∧x+y≤236266+2*v:=by omega
private theorem gate41_numeric (wf x y z v:ℕ)
  (lo:5242874≤ wf) (hv:v≤79200) (ht:v≤ wf-5242874)
  (part:2097152=x+y+z+v)
  (refined:1000*(wf-5242874)+1360*(x+y)≤321321000+1051*v)
  (peak:1000*(wf-5242874)+1334*(x+y)≤372231000+333*v)
  (fourth:1000*(wf-5242874)+1317*(x+y)≤312344919+1142*v)
  (low46:1000*(wf-5242874)+1310*(2*x+y)≤310202242+1195*v)
  (pl:wf-5242874+2*(x+y)≤501248):
  (3*wf-8*1048575+1<2*(z*2+v*5)) ∧
  (wf-5242874+2*(x+y)<501249) ∧
  (wf-5242874+2*(x+y)<501249) ∧
  (wf-5242874+(x+y)<524288) ∧
  (5*(wf-5242874)+6*(x+y)<2*1048576) ∧
  (3*(wf-5242874)+4*(x+y)<1048576+2*v):=by
 refine ⟨?_,?_,?_,?_,?_,?_⟩<;>omega
private theorem gate41_geometry {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i≤3) (lo:5242874≤ f.WF)
  (hv:count f.k 3≤79200) (ht:count f.k 3≤ f.WF-5242874)
  (refined:1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1) ≤
   321321000+1051*count f.k 3)
  (peak:1000*(f.WF-5242874)+1334*(count f.k 0+count f.k 1)≤372231000+333*count f.k 3)
  (fourth:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤312344919+1142*count f.k 3)
  (short:1000*(f.WF-5242874)+1310*(2*count f.k 0+count f.k 1)≤310202242+1195*count f.k 3)
  (short41b:1000*(f.WF-5242874)+1289*(2*count f.k 0+count f.k 1)≤309384512+1209*count f.k 3)
  (pl:f.WF-5242874+2*(count f.k 0+count f.k 1)≤501248)
  (plane52:f.WF-5242874+4*count f.k 0+2*count f.k 1+2*count f.k 3≤586475)
  (form:∀ {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az),
    (∀ i,d.D.k i≤3) → B6407NativePlace.FourthForm47 d.D):
  Geometry f∧DerivativeGate f:=by
 have part:=B6407GateOrdinary.sum_by_k (Finset.univ:Finset I) f.k kcap (fun _=> 1)
 simp only[Finset.sum_const,smul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at part
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at part
 obtain ⟨det,p₀,p₁,h,r,derivative⟩:=gate41_numeric _ _ _ _ _ lo hv ht part refined peak fourth short pl
 refine ⟨⟨?_,form,p₀,p₁,refined,short,short41b,by omega,h,r,plane52⟩,derivative⟩
 unfold DeterminantGate
 rw[B6407GateOrdinary.determinant_sum f.k kcap]
 exact det
private theorem gate41_n3 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i≤3) {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az):
  count f.k 3≤ f.WF-5242874:=by
 rw[← (B6407GateOrdinary.same_counts d kcap).2.2.2,← d.weight]
 have bound:=d.D.n3_2nt_le
 change d.D.n3+2*d.D.nt≤ d.D.W_F+1-5242875 at bound
 omega
theorem gate_front63 {u₀ u₁:I→ K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (lower:5242874≤ f.WF) (upper:f.WF<5872020)
  (seed:wYZ q f.F≤1902) (height:mixed q f.F≤42*q)
  (charge:B6407LabelAlphabet.charge f<237600)
  (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap44: ∀ z∈S,G_val f.WF f.k (Az z)<(if BLarge0X42.shortBand f.WF f.k then 72501 else 79501)):
  FamilyPayment u₀ u₁ q S P Az (5659000000000000000*q-500000000*q) ∨
   ((∀ z∈S,G_val f.WF f.k (Az z)<72501)∧ResidualWindow f ∧
    (∀ i,f.k i≤3) ∧
    1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤312344919+1142*count f.k 3 ∧
    1000*(f.WF-5242874)+1289*(2*count f.k 0+count f.k 1)≤309384512+1209*count f.k 3 ∧
    f.WF-5242874+2*(count f.k 0+count f.k 1)≤501248 ∧
    ((∀ {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az),
    (∀ i,d.D.k i≤3) → B6407NativePlace.FourthForm47 d.D) → Geometry f∧DerivativeGate f)):=by
 have kcap (i:I):f.k i≤3:=
  BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have height':mixed q f.F≤42*q:=by omega
 have ev:(Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f).card +
   3*(three f).card≤237599:=by rw[charge_regular_6430];omega
 have vCap:(three f).card≤79200:=by omega
 have hdegS (z:K) (hz:z∈S):(P z).natDegree≤ wY:=by
  obtain ⟨d⟩:=native z hz;exact d.message ▸ d.D.hPdeg
 have hvanS (z:K) (hz:z∈S):evalContact (evalZContact f.F z) (P z)=0:=by
  obtain ⟨d⟩:=native z hz;rw[← d.message,← d.contact];unfold B6407Table4Common.KerD45Data.F;exact d.D.hFvan
 have hmanyS (z:K) (hz:z∈S):1477860≤(Az z).card:=by
  obtain ⟨d⟩:=native z hz;rw[← d.fitSet];exact d.D.hAz_card
 have hagreeS (z:K) (hz:z∈S) (i:I):
   i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=by
  obtain ⟨d⟩:=native z hz;rw[← d.fitSet,d.fullFits,d.message,d.received]
 have hforcedS (z:K) (hz:z∈S):three f ⊆ Az z:=by
  intro i hi;obtain ⟨d⟩:=native z hz;rw[← d.fitSet]
  exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
 have hgapS (z:K) (hz:z∈S):G_val f.WF f.k (Az z)≤79500:=by
  have h:=gap44 z hz;split at h<;>omega
 have hgap0 (z:K) (hz:z∈S):0≤ G_val f.WF f.k (Az z):=by
  obtain ⟨d⟩:=native z hz
  rw[← d.fitSet,← d.weight,← d.orders,gap_native]
  have h1:=d.D.a1_3a2_5a3_le
  have h2:=d.D.hWF_lo
  norm_num[wY] at h1 h2
  omega
 by_cases hasSeed:S.Nonempty
 case neg=>
  left
  have emp:=Finset.not_nonempty_iff_eq_empty.mp hasSeed
  refine ⟨∅,0,Fin.elim0,Fin.elim0,fun i=> i.elim0,?_,fun i=> i.elim0,?_⟩<;>simp[emp]
 obtain ⟨z,hz⟩:=hasSeed
 obtain ⟨d⟩:=native z hz
 have vn:=gate41_n3 f kcap d
 rcases gate1_either_cert_or_bounds hq f lower upper.le height' kcap vCap vn S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgapS with paid | ⟨coarseW,coarseP⟩
 ·exact Or.inl (pay_coarse_6441 hq paid)
 rcases Regular41.gate2_either_cert_or_plane hq f lower coarseW height' kcap vn coarseP ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid | refined
 ·exact Or.inl (pay_regular_6441 hq paid)
 rcases Peak42.gate2_either_cert_or_plane hq f lower coarseW height' kcap vn coarseP ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid | peak
 ·exact Or.inl (pay_peak_6441 hq paid)
 have v3:count f.k 3≤79200:=vCap
 obtain ⟨hw,hpp⟩:=gate41_caps _ _ _ _ lower v3 vn refined peak
 rcases Fourth41.gate2_either_cert_or_failure63 hq f lower hw height' kcap vn hpp ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid | ⟨fourth,_⟩
 ·exact Or.inl (pay_fourth_6441 hq paid)
 rcases Short41.gate2_either_cert_or_failure63 hq f lower hw height' kcap vn hpp ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid | ⟨short,_⟩
 ·exact Or.inl (pay_short_6441 hq paid)
 have closed (z:K) (hz:z∈S):G_val f.WF f.k (Az z)<72501:=by
  have hg:=gap44 z hz
  by_cases hw44:BLarge0X42.shortBand f.WF f.k
  ·simpa only [if_pos hw44] using hg
  by_contra! h
  have fit: ∀ i,f.k i=3→i∈Az z:=fun i hi=>
   hforcedS z hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
  have room:=BLarge0X42.profile_room f.WF lower f.k kcap (Az z) (hmanyS z hz) fit h
  change 311781+2*count f.k 3≤ f.WF-5242874 +
   4*count f.k 0+2*count f.k 1 at room
  apply hw44
  exact ⟨by clear * - room short; omega,short⟩
 have hgapS_closed (z:K) (hz:z∈S):G_val f.WF f.k (Az z)≤72500:=by
  have:=closed z hz;omega
 rcases Short41B.gate2_either_cert_or_failure63 hq f lower hw height' kcap vn hpp ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS_closed with paid | ⟨short41b,_⟩
 ·exact Or.inl (pay_short41b_6441 hq paid)
 rcases gate2_either_cert_or_failure63 hq f lower hw height' kcap vn hpp ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid | ⟨plane52,_⟩
 ·exact Or.inl (pay_plane_6441 hq paid)
 have pl:f.WF-5242874+2*(count f.k 0+count f.k 1)≤501248:=
  gate2_pl_refined63 _ _ _ _ vn refined plane52
 rcases Forced53.gate2_either_cert_or_failure63 hq f lower hw height' kcap vn hpp ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid | ⟨forced53,_⟩
 ·exact Or.inl (pay_forced_6441 hq paid)
 have window:ResidualWindow f:=⟨lower,upper,hw,seed,height,charge⟩
 exact Or.inr ⟨closed,window,kcap,fourth,short41b,pl,
   gate41_geometry f kcap lower v3 vn refined peak fourth short short41b pl forced53⟩
end
section
open B6401Params (wY Ndom)
open B6407TerminalResultant (planeMap planeValue)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6407Table4Common
open B6407HybridP64 (A BadOn6407)
open B6401FactorBound (G_val)
open B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407LowTangent
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def highFitWitness (q:ℕ):B6407IntFarkas.CapWitness:=
 ⟨true,69,1750453099,185,1596,427689,707586680,(if q=1 then 2492399516 else 4559150140),0,0⟩
private theorem highFit_sum6_int (n:ℕ) (A B C D:ℤ):
  6*(∑ j∈Finset.range n,(A-B*j)*(C-D*j))=
   6*n*A*C-3*n*(n-1)*(A*D+B*C)+n*(n-1)*(2*n-1)*B*D:=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw[Finset.sum_range_succ,mul_add,ih]
  push_cast
  ring
private theorem highFit_sum6 (n A B C D:ℕ) (hB: ∀ j< n,B*j≤ A) (hD: ∀ j< n,D*j≤ C):
  6*((∑ j∈Finset.range n,(A-B*j)*(C-D*j):ℕ):ℤ)=
   6*n*A*C-3*n*(n-1)*(A*D+B*C)+n*(n-1)*(2*n-1)*B*D:=by
 have eq:((∑ j∈Finset.range n,(A-B*j)*(C-D*j):ℕ):ℤ)=
   ∑ j∈Finset.range n,((A:ℤ)-B*j)*((C:ℤ)-D*j):=by
  rw[Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have jn:=Finset.mem_range.mp hj
  rw[Nat.cast_mul,Nat.cast_sub (hB j jn),Nat.cast_sub (hD j jn),Nat.cast_mul,Nat.cast_mul]
 rw[eq,highFit_sum6_int]
private theorem highFit_budget (q:ℕ) (hq:q=1∨q=2):
  Fintype.card (B6407GradedTailInterpolation.OrdRows (fun _:I=> 3412) q (11033417*q))<
   Fintype.card (B6407GradedTailSource.Columns 1048575 q 5060013059 (11033417*q) 4825):=by
 rw[B6407GradedTailInterpolation.ord_row_count,B6407GradedTailSource.column_count]
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryIRSProfile.card_index]
 have qe (j:ℕ) (h:j≤ 4825):q*j≤ 11033417*q:=by rw[mul_comm 11033417];exact Nat.mul_le_mul_left q (h.trans (by omega))
 have early (j:ℕ) (h:j< 3412):q*j≤ 11033417*q:=qe j (h.le.trans (by omega))
 have w (j:ℕ) (h:j< 4826):1048575*j≤ 5060013059:=by omega
 have hc:=highFit_sum6 4826 5060013060 1048575 (11033417*q+1) q
  (fun j hj=> (w j hj).trans (Nat.le_succ _)) (fun j hj=> (qe j (by omega)).trans (Nat.le_succ _))
 have ho:=highFit_sum6 3412 3412 1 (11033417*q+1) q
  (by intro j hj;simpa using hj.le) (fun j hj=> (early j hj).trans (Nat.le_succ _))
 have cols (j:ℕ) (hj:j∈Finset.range 4826):
   (5060013060-1048575*j)*(11033417*q+1-q*j)=(5060013059-1048575*j+1)*(11033417*q-q*j+1):=by
  have h:=Finset.mem_range.mp hj
  have hh:=w j h
  have qq:=qe j (by omega)
  rw[show 5060013060-1048575*j=5060013059-1048575*j+1 by omega,
    show 11033417*q+1-q*j=11033417*q-q*j+1 by omega]
 have orders (j:ℕ) (hj:j∈Finset.range 3412):
   (3412-1*j)*(11033417*q+1-q*j)=(3412-j)*(11033417*q-q*j+1):=by
  have e:=early j (Finset.mem_range.mp hj)
  rw[one_mul,show 11033417*q+1-q*j=11033417*q-q*j+1 by omega]
 rw[Finset.sum_congr rfl cols] at hc
 rw[Finset.sum_congr rfl orders] at ho
 apply (Int.ofNat_lt).mp
 rw[Nat.cast_mul]
 generalize (↑(∑ j∈Finset.range 4826,(5060013059-1048575*j+1)*(11033417*q-q*j+1)):ℤ)=v at hc ⊢
 generalize (↑(∑ j∈Finset.range 3412,(3412-j)*(11033417*q-q*j+1)):ℤ)=u at ho ⊢
 rcases hq with rfl|rfl<;>norm_num at hc ho ⊢<;>omega
theorem highFit_payment {u₀ u₁:I→ K} {q:ℕ} (hq:q=1∨q=2)
  (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I)
  (pd: ∀ z∈S,(P z).natDegree≤ wY) (pa: ∀ z∈S,1483005≤(Az z).card)
  (fits: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i):
  FamilyPayment u₀ u₁ q S P Az (10000000000000000*q):=by
 classical
 have qw:q*4825≤ 11033417*q:=by omega
 have fee:Fintype.card (B6407GradedTailInterpolation.OrdRows (fun _:I=> 3412) q (11033417*q))+
   (∅ :Finset I).card*(∑ l:Fin 0,(0-l.val))*(2*(11033417*q+1)+0*(4825+1)) <
   Fintype.card (B6407GradedTailSource.Columns wY q 5060013059 (11033417*q) 4825):=by
  rw[show wY=1048575 from rfl]
  simpa only [Finset.card_empty,zero_mul,add_zero] using highFit_budget q hq
 let y:=B6407HybridP64.linePow u₀ u₁ q
 obtain ⟨G,Gn,Gd,Gz,Gspace,Gwt,Gord,_⟩:=
  B6407GradedTailInterpolation.interpolate (w:=wY) (q:=q) (W:=5060013059) (T:=11033417*q) (d:=4825) (s:=0) (H:=0)
   BinaryIRSProfile.domain y (B6407HybridP64.linePow_natDegree_le _ _ _)
   (fun _=> 3412) (∅ :Finset I) (fun _=> 1)
   (by simp) (by simp) (by norm_num [wY]) qw (by norm_num) (by simp) fee
 have roots (z:K) (hz:z∈S):BCHKSSubstitutionVanish.triEval G z (P z)=0:=by
  refine B6407GradedTailRoot.capture BinaryIRSProfile.domain y G z (P z) 3412 0 5060013059
   (Az z) ∅ ∅ (by simp) (fun _=> 1) ?_ ?_ (by simp) (by simp) (Gspace z (P z) (pd z hz)) ?_
  ·intro i hi
   rw[show (y i).eval z=u₀ i+z^q*u₁ i from B6407HybridP64.eval_linePow ..]
   exact fits z hz i hi
  ·simpa only [ite_self,Nat.mul_zero,Nat.add_zero] using Gord
  ·simp only[zero_mul,add_zero]
   exact (by norm_num:5060013059< 3412*1483005).trans_le (Nat.mul_le_mul_left _ (pa z hz))
 have deficit (z:K) (hz:z∈S):
   (P64Caps.Weighted.weightedSupportDegree G wY:ℤ) -
    (∑ i∈Az z,(P64LineOrder.lineOrd G (BinaryIRSProfile.domain i) (y i):ℤ)) +
    2*(1706:ℤ)*((Az z).card-(A:ℤ))≤17554739:=by
  have lo (i:I):3412≤ P64LineOrder.lineOrd G (BinaryIRSProfile.domain i) (y i):=
   (P64LineOrder.ordGE_iff Gn _ _ _).mp (Gord i)
  have hsum:((Az z).card:ℤ)*3412≤ ∑ i∈Az z,(P64LineOrder.lineOrd G (BinaryIRSProfile.domain i) (y i):ℤ):=by
   calc
    ((Az z).card:ℤ)*3412 = ∑ _i∈Az z,(3412:ℤ):=by simp
    _≤ _:=Finset.sum_le_sum fun i _=>by exact_mod_cast lo i
  have hA:(A:ℤ)=1477860:=by decide
  omega
 have ticket:SliceTicket u₀ u₁ q S P Az (10000000000000000*q):=
  SliceTicket.lineOrder G 1706 4825 (11033417*q) 5060013059 17554739
   (highFitWitness q) (by rcases hq with rfl|rfl<;>decide +kernel) Gn Gd Gz Gwt roots deficit
 refine ⟨∅,1,fun _=> S,fun _=> 10000000000000000*q,fun _=> Finset.Subset.refl _,?_,fun _=> ticket,?_⟩
 ·exact fun z hz=> Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 ·rw[Fin.sum_univ_one,Finset.card_empty,zero_add]
theorem dense_after_gates_6430 {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az)
  (deriv:B6407SmallGateOrdinary.DerivativeGate f)
  (gap:G_val f.WF f.k Az<72501):
  2*(f.WF:ℤ)-6*wY+2< B6407Density.density f.k Az:=by
 have cap (i:I):f.k i≤3:=
  BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have counts:=B6407GateOrdinary.same_counts d cap
 have a3:=B6407GateOrdinary.forced_a3 d cap
 unfold B6407SmallGateOrdinary.DerivativeGate at deriv
 rw[←d.weight,←counts.1,←counts.2.1] at deriv
 rw[←d.fitSet,←d.weight,←d.orders,gap_native] at gap
 rw[←d.fitSet,←d.weight,←d.orders]
 have de:B6407Density.density d.D.k d.D.Az =
   (d.D.a1:ℤ)+2*d.D.a2+4*d.D.a3+d.D.n2+2*d.D.n3:=by
  have one (i:I):min (d.D.k i) 3=1↔d.D.k i=1:=by omega
  have two (i:I):min (d.D.k i) 3=2↔d.D.k i=2:=by omega
  have three (i:I):min (d.D.k i) 3=3↔3≤ d.D.k i:=by omega
  unfold B6407Density.density BinaryLargeGap.fittedCount B6402OrderProfile.count
   KerD45Data.a1 KerD45Data.a2 KerD45Data.a3 KerD45Data.n2 KerD45Data.n3
  simp only[one,two,three]
 rw[de]
 have ns:=d.D.n_sum_eq_N
 have az:=d.D.a_sum_eq_card
 have many:=d.D.hAz_card
 change 1477860≤ d.D.Az.card at many
 change d.D.n0+d.D.n1+d.D.n2+d.D.n3=2097152 at ns
 push_cast at gap
 norm_num[wY]
 omega
end
end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
