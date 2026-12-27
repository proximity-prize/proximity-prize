import ProximityPrize.SubmissionBinaryLower.GridData72
import ProximityPrize.SubmissionBinaryLower.EighthGuardExtra72
import ProximityPrize.SubmissionBinaryLower.GateShort63
import ProximityPrize.SubmissionBinaryLower.TailFinish65
import ProximityPrize.SubmissionBinaryLower.GroupOfLarge0X42Profiles6430

set_option linter.all false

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
 ⟨true,252,3366278486,240,464,428101,2593714163,(if q=1 then 5957895497 else 10620006566),0,0⟩
def regular43Witness (q:ℕ):B6407IntFarkas.CapWitness:=
 ⟨true,772,10489045539,240,172,428393,7930205201,(if q=1 then 18417153588 else 32870328174),0,0⟩
def fourth43Witness (q:ℕ):B6407IntFarkas.CapWitness:=
 ⟨true,1101,11378657417,240,130,428435,11304910007,(if q=1 then 22681470272 else 39711615503),0,0⟩
def short43Witness (q:ℕ):B6407IntFarkas.CapWitness:=
 ⟨true,1305,11782638797,240,114,428451,13403792530,(if q=1 then 25184334175 else 43667904937),0,0⟩
def short41bWitness (q:ℕ):B6407IntFarkas.CapWitness:=
 ⟨true,1271,11509869227,240,117,428448,13050801576,(if q=1 then 24558573651 else 42592877415),0,0⟩
def peak43Witness (q:ℕ):B6407IntFarkas.CapWitness:=
 ⟨true,462,14322639395,240,267,428298,4747630869,(if q=1 then 19068173112 else 35763681809),0,0⟩
def plane43Witness (q:ℕ):B6407IntFarkas.CapWitness:=
 ⟨true,1162,13156832598,240,125,428440,11935981483,(if q=1 then 25090716929 else 44214585798),0,0⟩
private theorem pay_coarse_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Gate1Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q):=by
 obtain ⟨Q,qn,qd,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q S P Az (5936200000000000000*q):=
  SliceTicket.lineOrder Q 3000 11452 (2288596689*q) 12623784499 65700000
   (coarse43Witness q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt van deficit
 refine ⟨∅,1,fun _=> S,fun _=> 5936200000000000000*q,fun _=> Finset.Subset.refl _,?_,fun _=> ticket,?_⟩
 ·exact fun z hz=> Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 ·rw[Fin.sum_univ_one,Finset.card_empty,zero_add];omega
private theorem pay_regular_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Regular41.Gate2Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5936200000000000000*q):=
  SliceTicket.lineOrder Q 9513 36638 (748416315*q) 39333895995 202005600
   (regular43Witness q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5936200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private theorem pay_fourth_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Fourth41.Gate2Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5936200000000000000*q):=
  SliceTicket.lineOrder Q 9147 40089 (524969328*q) 42670166699 288204000
   (fourth43Witness q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5936200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private theorem pay_short_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Short41.Gate2Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5936200000000000000*q):=
  SliceTicket.lineOrder Q 8731 41386 (442748574*q) 44184889331 341815200
   (short43Witness q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5936200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private theorem pay_short41b_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Short41B.Gate2Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5936200000000000000*q):=
  SliceTicket.lineOrder Q 7944 40452 (454729567*q) 43162121171 332798400
   (short41bWitness q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5936200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private def short63Witness (q:ℕ):B6407IntFarkas.CapWitness:=
 ⟨true,1186,10841157359,240,123,428442,12176389496,(if q=1 then 23015449703 else 39943830776),0,0⟩
private theorem pay_short63 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Short63.Gate2Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5936200000000000000*q):=
  SliceTicket.lineOrder Q 7531 38304 (487398809*q) 40654304599 310464000
   (short63Witness q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5936200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private theorem pay_peak_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Peak42.Gate2Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5936200000000000000*q):=
  SliceTicket.lineOrder Q 15626 51091 (1250026254*q) 53709891107 120712800
   (peak43Witness q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5936200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private theorem pay_plane_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Gate2Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5936200000000000000*q):=
  SliceTicket.lineOrder Q 11094 45477 (497185752*q) 49338210643 304322400
   (plane43Witness q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5936200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private theorem plane_projection66 (t x y:ℕ)
  (plane:1000*t+5000*x+2000*y≤518825000):
  t+2*(x+y)≤518825:=by omega
private theorem gate41_caps (wf x y v:ℕ)
  (lo:5242874≤ wf) (hv:v≤89600) (ht:v≤ wf-5242874)
  (refined:1000*(wf-5242874)+1360*(x+y)≤329792000+1053*v)
  (peak:1000*(wf-5242874)+1334*(x+y)≤416475000):
  wf≤5660000∧x+y≤243000+2*v:=by omega
private theorem gate41_numeric (wf x y z v:ℕ)
  (lo:5242874≤ wf) (hv:v≤89600) (ht:v≤ wf-5242874)
  (part:2097152=x+y+z+v)
  (refined:1000*(wf-5242874)+1360*(x+y)≤329792000+1053*v)
  (peak:1000*(wf-5242874)+1334*(x+y)≤416475000)
  (fourth:1000*(wf-5242874)+1317*(x+y)≤318477000+1145*v)
  (low46:1000*(wf-5242874)+1302*(2*x+y)≤315373000+1197*v)
  (pl:wf-5242874+2*(x+y)≤518825)
  (strict:1000*(wf-5242874)+1360*(x+y)<329792001+1053*v):
  (3*wf-8*1048575+1<2*(z*2+v*5)) ∧
  (wf-5242874+2*(x+y)<518826) ∧
  (wf-5242874+2*(x+y)<518826) ∧
  (wf-5242874+(x+y)<524288) ∧
  (5*(wf-5242874)+6*(x+y)<2*1048576) ∧
  (1000*(wf-5242874)+1360*(x+y)<329792001+1053*v):=by
 refine ⟨?_,?_,?_,?_,?_,?_⟩<;>omega
/-- The gate conclusions actually certified at the 64.72 threshold. -/
structure Geometry72 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Prop where
 determinant:DeterminantGate f
 save:2097163+11*count f.k 3≤7*(f.WF-5242874)+8*(count f.k 0+count f.k 1) →
   26*(f.WF-5242874)+30*(count f.k 0+count f.k 1)+2*(exceptionalCount f+count f.k 3)≤8388648+32*count f.k 3
 plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)<518826
 plane6408:(f.WF-5242874)+2*(count f.k 0+count f.k 1)<518826
 middle38:1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)≤329792000+1053*count f.k 3
 short39:1000*(f.WF-5242874)+1302*(2*count f.k 0+count f.k 1)≤315373000+1197*count f.k 3
 short41b:1000*(f.WF-5242874)+1280*(2*count f.k 0+count f.k 1)≤314511000+1210*count f.k 3
 short63:1000*(f.WF-5242874)+1268*(2*count f.k 0+count f.k 1)≤314895000+1186*count f.k 3
 tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤318477000+1145*count f.k 3
 height:(f.WF-5242874)+(count f.k 0+count f.k 1)<524288
 ramification:5*(f.WF-5242874)+6*(count f.k 0+count f.k 1)<2*1048576
 peak72:f.WF-5242874≤416475
def DerivativeGate72 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Prop :=
 1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)<329792001+1053*count f.k 3
private theorem gate41_geometry {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i≤3) (lo:5242874≤ f.WF)
  (hv:count f.k 3≤89600) (ht:count f.k 3≤ f.WF-5242874)
  (refined:1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1) ≤
   329792000+1053*count f.k 3)
  (peak:1000*(f.WF-5242874)+1334*(count f.k 0+count f.k 1)≤416475000)
  (fourth:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤318477000+1145*count f.k 3)
  (short:1000*(f.WF-5242874)+1302*(2*count f.k 0+count f.k 1)≤315373000+1197*count f.k 3)
  (short41b:1000*(f.WF-5242874)+1280*(2*count f.k 0+count f.k 1)≤314511000+1210*count f.k 3)
  (short63:1000*(f.WF-5242874)+1268*(2*count f.k 0+count f.k 1)≤314895000+1186*count f.k 3)
  (pl:f.WF-5242874+2*(count f.k 0+count f.k 1)≤518825)
  (strict:1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)<329792001+1053*count f.k 3)
  (save:2097163+11*count f.k 3≤7*(f.WF-5242874)+8*(count f.k 0+count f.k 1) →
   26*(f.WF-5242874)+30*(count f.k 0+count f.k 1)+2*(exceptionalCount f+count f.k 3)≤8388648+32*count f.k 3):
  B6407LabelAlphabet.charge f<268800→Geometry72 f∧DerivativeGate72 f:=by
 intro charge
 have part:=B6407GateOrdinary.sum_by_k (Finset.univ:Finset I) f.k kcap (fun _=> 1)
 simp only[Finset.sum_const,smul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at part
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at part
 obtain ⟨det,p₀,p₁,h,r,derivative⟩:=gate41_numeric _ _ _ _ _ lo hv ht part refined peak fourth short pl strict
 refine ⟨⟨?_,save,p₀,p₁,refined,short,short41b,short63,fourth,h,r,by omega⟩,derivative⟩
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
theorem gates_or_payment_6430 {u₀ u₁:I→ K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (lower:5242874≤ f.WF) (upper:f.WF<5872020)
  (seed:wYZ q f.F≤1902) (height:mixed q f.F≤42*q)
  (charge:B6407LabelAlphabet.charge f<268800)
  (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap44: ∀ z∈S,G_val f.WF f.k (Az z)<(if BLarge0X42.shortBand f.WF f.k then 79201 else 87601)):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q) ∨
   ((∀ z∈S,G_val f.WF f.k (Az z)<79201)∧ResidualWindow f∧Geometry72 f∧DerivativeGate72 f ∧
    f.WF-5242874+2*(count f.k 0+count f.k 1)≤518825):=by
 have kcap (i:I):f.k i≤3:=
  BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have height':mixed q f.F≤42*q:=by omega
 have ev:(Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f).card +
   3*(three f).card≤268799:=by rw[charge_regular_6430];omega
 have vCap:(three f).card≤89600:=by omega
 have hdegS (z:K) (hz:z∈S):(P z).natDegree≤ wY:=by
  obtain ⟨d⟩:=native z hz;exact d.message ▸ d.D.hPdeg
 have hvanS (z:K) (hz:z∈S):evalContact (evalZContact f.F z) (P z)=0:=by
  obtain ⟨d⟩:=native z hz;rw[← d.message,← d.contact];unfold B6407Table4Common.KerD45Data.F;exact d.D.hFvan
 have hmanyS (z:K) (hz:z∈S):1477140≤(Az z).card:=by
  obtain ⟨d⟩:=native z hz;rw[← d.fitSet];exact d.D.hAz_card
 have hagreeS (z:K) (hz:z∈S) (i:I):
   i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=by
  obtain ⟨d⟩:=native z hz;rw[← d.fitSet,d.fullFits,d.message,d.received]
 have hforcedS (z:K) (hz:z∈S):three f ⊆ Az z:=by
  intro i hi;obtain ⟨d⟩:=native z hz;rw[← d.fitSet]
  exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
 have hgapS (z:K) (hz:z∈S):G_val f.WF f.k (Az z)≤87600:=by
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
 have v3:count f.k 3≤89600:=vCap
 obtain ⟨hw,hpp⟩:=gate41_caps _ _ _ _ lower v3 vn refined peak
 rcases Fourth41.gate2_either_cert_or_plane hq f lower hw height' kcap vn hpp ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid | fourth
 ·exact Or.inl (pay_fourth_6441 hq paid)
 rcases Short41.gate2_either_cert_or_plane hq f lower hw height' kcap vn hpp ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid | short
 ·exact Or.inl (pay_short_6441 hq paid)
 have closed (z:K) (hz:z∈S):G_val f.WF f.k (Az z)<79201:=by
  have hg:=gap44 z hz
  by_cases hw44:BLarge0X42.shortBand f.WF f.k
  ·simpa only [if_pos hw44] using hg
  by_contra! h
  have fit: ∀ i,f.k i=3→i∈Az z:=fun i hi=>
   hforcedS z hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
  have room:=BLarge0X42.profile_room f.WF lower f.k kcap (Az z) (hmanyS z hz) fit h
  change 316321+2*count f.k 3≤ f.WF-5242874 +
   4*count f.k 0+2*count f.k 1 at room
  apply hw44
  constructor
  ·clear * - room short
   omega
  ·change 1000*(f.WF-5242874)+1302*(2*count f.k 0+count f.k 1)≤315373000+1197*count f.k 3
   clear * - short
   omega
 have hgapS_closed (z:K) (hz:z∈S):G_val f.WF f.k (Az z)≤79200:=by
  have:=closed z hz;omega
 have strict:1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)<329792001+1053*count f.k 3:=by
  clear * - refined
  omega
 rcases Short41B.gate2_either_cert_or_plane hq f lower hw height' kcap vn hpp ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS_closed with paid | short41b
 ·exact Or.inl (pay_short41b_6441 hq paid)
 rcases Short63.gate2_either_cert_or_plane hq f lower hw height' kcap vn hpp ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS_closed with paid | short63
 ·exact Or.inl (pay_short63 hq paid)
 rcases gate2_either_cert_or_plane hq f lower hw height' kcap vn hpp ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid | plane52
 ·exact Or.inl (pay_plane_6441 hq paid)
 have pl:f.WF-5242874+2*(count f.k 0+count f.k 1)≤518825:=
  plane_projection66 _ _ _ plane52
 have window:ResidualWindow f:=⟨lower,upper,hw.trans (by decide),seed,height,charge⟩
 by_cases save:2097163+11*count f.k 3≤7*(f.WF-5242874)+8*(count f.k 0+count f.k 1) →
   26*(f.WF-5242874)+30*(count f.k 0+count f.k 1)+2*(exceptionalCount f+count f.k 3)≤8388648+32*count f.k 3
 ·have geom:=gate41_geometry f kcap lower v3 vn refined peak fourth short short41b short63 pl strict save charge
  exact Or.inr ⟨closed,window,geom.1,geom.2,pl⟩
 obtain ⟨up,more⟩:=not_imp.mp save
 obtain ⟨A0,n,parts,bill,sub,cov,tickets,tot⟩:=early_tail48 hq window pl fourth native closed kcap up more
 refine Or.inl ⟨A0,n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold coreBudget6430 escapeReserve denominatorReserve
 omega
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
section
def Tame47 (D:KerD45Data):Prop:=
 1000000*((D.W_F:ℤ)-5242874)+2416768*(D.n0:ℤ)+1208279*(D.n1:ℤ)-
  1107703*(D.n3:ℤ)-74453*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+
   33295*(B6407H16Total.nativeExceptional D:ℤ)<292183789608 ∧
 (10000000*((D.W_F:ℤ)-5242874)+22114247*(D.n0:ℤ)+11055568*(D.n1:ℤ)-11050377*(D.n3:ℤ)-
  1111269*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)<2805127363175 ∧
  (((AlphaTerminalLog6430.narrowSites65 D).card:ℤ)≤32000 →
   0≤672722418-((D.W_F:ℤ)-5242874)-2756*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)
     -2416*((D.n0:ℤ)+(D.n1:ℤ))+4836*(D.n3:ℤ)+2142*((AlphaTerminalLog6430.narrowSites65 D).card:ℤ) →
   10000000*((D.W_F:ℤ)-5242874)+22402251*(D.n0:ℤ)+11199603*(D.n1:ℤ)-11194708*(D.n3:ℤ)-
     1056106*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+
     1321508*((AlphaTerminalLog6430.narrowSites65 D).card:ℤ)<2818405633208)) ∧
 AlphaTerminalLog6430.sharpGuard72 (((D.W_F:ℤ)-5242874:ℤ):ℚ) D.n0 D.n1 D.n3 (B6407H16Total.nativeExceptional D)
  (B6407ScaledShearPullback.denominator (D.gj 2)).natDegree (AlphaTerminalLog6430.narrowSites65 D).card ∧
 AlphaTerminalLog6430.offGuardRaw72 (((D.W_F:ℤ)-5242874:ℤ):ℚ) D.n0 D.n1 D.n3 (B6407H16Total.nativeExceptional D)
    (AlphaTerminalLog6430.narrowSites65 D).card (AlphaTerminalLog6430.narrowOne71 D).card
    (AlphaTerminalLog6430.offGrid72 D).card
def GTame47 {D:KerD45Data} (s:KerD45Syzygy D):Prop:=B6407NativePlace.GInput47 s∧Tame47 D
open B6407NativePlace in
def Labels47 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q) (P:K→ K[X]) (Az:K→ Finset I)
  (test: ∀ {D:KerD45Data},KerD45Syzygy D→Prop) (z:K):Prop:=
 ∃ d:NativeAt f z (P z) (Az z),∃ s:KerD45Syzygy d.D,test s
open B6407NativePlace in
def Separate49:Prop:=
 ∀ {u₀ u₁:I→ K} {q:ℕ},q=1∨q=2 → ∀ f:Model u₀ u₁ q,ResidualWindow f →
  ∀ (P:K→ K[X]) (Az:K→ Finset I) (V:Finset K),1000≤ V.card →
   (∀ z∈V,Labels47 f P Az (@GTame47) z) → ∀ z,¬ Labels47 f P Az (@AbInput47) z
open B6407NativePlace in
def ScalarLaw51:Prop:=
 ∀ {u:I→ K} (f:Model u (fun _=>0) 1) (U:Finset K) (P:K→ K[X]) (Az:K→ Finset I),
  5242874≤f.WF → (∀z y,evalZContact f.F z=evalZContact f.F y) → 21000000000<U.card →
  (∀z∈U,G_val f.WF f.k (Az z)<79201) →
  (∀z∈U,∃d:NativeAt f z (P z) (Az z),∃s:KerD45Syzygy d.D,
   (∀i,d.D.k i≤3)∧(GTame47 s∨AbInput47 s)) →
  (U.image P).card<8000000000000001
def highFitWitness (q:ℕ):B6407IntFarkas.CapWitness:=
 if q=1 then ⟨true,79,1295335293,250,1405,427160,815491154,2265532943,0,0⟩
 else ⟨true,79,462619748,700,1461,427104,815597780,2265532943,0,0⟩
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
    2*(1706:ℤ)*((Az z).card-(A:ℤ))≤20011379:=by
  have lo (i:I):3412≤ P64LineOrder.lineOrd G (BinaryIRSProfile.domain i) (y i):=
   (P64LineOrder.ordGE_iff Gn _ _ _).mp (Gord i)
  have hsum:((Az z).card:ℤ)*3412≤ ∑ i∈Az z,(P64LineOrder.lineOrd G (BinaryIRSProfile.domain i) (y i):ℤ):=by
   calc
    ((Az z).card:ℤ)*3412 = ∑ _i∈Az z,(3412:ℤ):=by simp
    _≤ _:=Finset.sum_le_sum fun i _=>by exact_mod_cast lo i
  have hA:(A:ℤ)=1477140:=by decide
  omega
 have ticket:SliceTicket u₀ u₁ q S P Az (10000000000000000*q):=
  SliceTicket.lineOrder G 1706 4825 (11033417*q) 5060013059 20011379
   (highFitWitness q) (by rcases hq with rfl|rfl<;>decide +kernel) Gn Gd Gz Gwt roots deficit
 refine ⟨∅,1,fun _=> S,fun _=> 10000000000000000*q,fun _=> Finset.Subset.refl _,?_,fun _=> ticket,?_⟩
 ·exact fun z hz=> Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 ·rw[Fin.sum_univ_one,Finset.card_empty,zero_add]
open B6407NativePlace in
def Close47:Prop:=Separate49∧ScalarLaw51 ∧
 ∀ {u₀ u₁:I→ K} {q:ℕ},q=1∨q=2 → ∀ f:Model u₀ u₁ q,ResidualWindow f →
  ∀ (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I),
   (∀ z∈S,Nonempty (NativeAt f z (P z) (Az z))) →
   (∀ z∈S,G_val f.WF f.k (Az z)<79201) →
  (∃nn:ℕ,∀ z∈S,∀ d:NativeAt f z (P z) (Az z),(denominator (d.D.gj 2)).natDegree=nn) →
  (∀z∈S,BadOn6407 u₀ u₁ (Az z)) →
  ∀ W:Finset K,W ⊆ S→10000000000000000≤ W.card →
  ∀ cap:ℕ,(((∀ z∈W,Labels47 f P Az (@GTame47) z)∧cap=5929000000000000000) ∨
   ((∀ z∈W,Labels47 f P Az (@AbInput47) z)∧cap=5929000000000000000)) →
  FamilyPayment u₀ u₁ q W P Az (cap*q)
end
section
def JetLabel47:Prop:=
 ∀ {u₀ u₁:I→ K} {q:ℕ},q=1∨q=2 → ∀ f:Model u₀ u₁ q,
  ResidualWindow f→Geometry72 f→DerivativeGate72 f →
  (f.WF-5242874+2*(B6407GateOrdinary.count f.k 0+B6407GateOrdinary.count f.k 1)≤518825) →
  ∀ (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I),
   (∀ z∈S,Nonempty (NativeAt f z (P z) (Az z))) →
   (∀ z∈S,G_val f.WF f.k (Az z)<79201) →
  (428600≤ f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1 →
    ∀ z∈S,G_val f.WF f.k (Az z)+(((Az z).card-1477140:ℕ):ℤ)<((if 540000≤ f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1 then (38500-((min 8300 (3*((f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1)-540000)/10):ℕ):ℤ)-(B6407GateOrdinary.count f.k 3:ℤ)/204) else (54600-(B6407GateOrdinary.count f.k 3:ℤ)/40-((min 17300 (((f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1)-428600)/5):ℕ):ℤ)))-(B6407GateOrdinary.count f.k 3:ℤ)/3)) →
   (∀ z∈S,2*(f.WF:ℤ)-6*wY+2< B6407Density.density f.k (Az z)) →
   ∀ z∈S,∀ d:NativeAt f z (P z) (Az z),LowRepresentative d →
    ∀ s:KerD45Syzygy d.D,
     (d.D.gj 1≠0 → ∃ p qWr r:K[X],qWr≠0 ∧
      p^2=(d.D.gj 2*d.D.gj 0).derivative∧qWr^2=(d.D.gj 2*d.D.gj 1).derivative ∧
      r^2=(d.D.gj 1*d.D.gj 0).derivative) →
     ∀ den:K[X][X],IsReduced ((f.F.coeff 1).coeff 4) den →
     (∀ z∈S,∀ d:NativeAt f z (P z) (Az z),
      (denominator (d.D.gj 2)).natDegree=den.natDegree) →
     CubicJetsStable f z→MiddleStable f z → StableGrid72 f d.D →
     FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) ∨
      GTame47 s∨B6407NativePlace.AbInput47 s
def JetStabilizedPricing:Prop:=StableOffGrid72∧JetLabel47∧Close47
private theorem widen {u₀ u₁:I→ K} {q:ℕ} {S E:Finset K}
  {P:K→ K[X]} {Az:K→ Finset I} {cap total:ℕ}
  (p:FamilyPayment u₀ u₁ q (S\E) P Az cap)
  (r:E.card+cap≤ total):FamilyPayment u₀ u₁ q S P Az total:=by
 classical
 obtain ⟨E',n,parts,cost,sub,cov,price,num⟩:=p
 refine ⟨E∪E',n,parts,cost,fun i=> (sub i).trans Finset.sdiff_subset,?_,price,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ (Finset.mem_union_left _ he)
  ·rcases Finset.mem_union.mp (cov (Finset.mem_sdiff.mpr ⟨hz,he⟩)) with h|h
   ·exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
   ·exact Finset.mem_union_right _ h
 ·have h:=Finset.card_union_le E E'
  omega
open B6407NativePlace in
theorem mergeJet47 (core:JetStabilizedPricing)
  {u₀ u₁:I→ K} {q:ℕ} (hq:q=1∨q=2) (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<79201)
  (stable49:(∃nn:ℕ,∀ z∈S,∀ d:NativeAt f z (P z) (Az z),(denominator (d.D.gj 2)).natDegree=nn))
  (bad:∀z∈S,BadOn6407 u₀ u₁ (Az z))
  (W:Finset K) (sub:W ⊆ S)
  (highPay:FamilyPayment u₀ u₁ q (S \ W) P Az (10000000000000000*q))
  (each: ∀ z∈W,
   FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) ∨
   Labels47 f P Az (@GTame47) z∨Labels47 f P Az (@AbInput47) z):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=by
 classical
 by_contra notpaid
 let V:=W.filter (Labels47 f P Az (@GTame47))
 have sw:V ⊆ W:=Finset.filter_subset _ _
 have val (J:Finset K) (inc:J ⊆ W) (cap:ℕ)
   (cases:((∀z∈J,Labels47 f P Az (@GTame47) z)∧cap=5929000000000000000) ∨
    ((∀z∈J,Labels47 f P Az (@AbInput47) z)∧cap=5929000000000000000)):
   FamilyPayment u₀ u₁ q J P Az (cap*q):=by
  by_cases large:10000000000000000≤ J.card
  ·exact core.2.2.2.2 hq f window S P Az native gap stable49 bad J (inc.trans sub) large cap cases
  apply small_payment47
  rcases cases with ⟨_,rfl⟩|⟨_,rfl⟩<;>omega
 have b:=val V sw 5929000000000000000 (.inl ⟨fun _ hz=> (Finset.mem_filter.mp hz).2,rfl⟩)
 have size:=Finset.card_sdiff_add_card_eq_card sw
 have av: ∀ z∈W \ V,Labels47 f P Az (@AbInput47) z:=by
  intro z hz
  obtain ⟨inc,exc⟩:=Finset.mem_sdiff.mp hz
  exact ((each z inc).resolve_left notpaid).resolve_left
   (fun p=> exc (Finset.mem_filter.mpr ⟨inc,p⟩))
 have c:=val (W \ V) Finset.sdiff_subset 5929000000000000000 (.inr ⟨av,rfl⟩)
 apply notpaid
 have payW:FamilyPayment u₀ u₁ q W P Az (5929000000000000000*q+1000*q):=by
  by_cases large:1000≤ V.card
  ·have gs: ∀z∈V,Labels47 f P Az (@GTame47) z:=fun _ hz=> (Finset.mem_filter.mp hz).2
   have empty:W \ V = ∅ :=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    exact fun z hz=> core.2.2.1 hq f window P Az V large gs z (av z hz)
   exact combine47 sw b (small_payment47 (by rw[empty,Finset.card_empty];omega))
  ·rw[Nat.add_comm]
   exact combine47 sw (small_payment47 (by omega)) c
 apply widen (E:=∅) (cap:=5929000000000000000*q+1000*q+10000000000000000*q)
 ·rw[Finset.sdiff_empty]
  exact combine47 sub payW highPay
 ·rw[Finset.card_empty]
  unfold escapeReserve denominatorReserve
  omega
open B6407NativePlace in
theorem labelOr47 {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  {P:K→ K[X]} {Az:K→ Finset I} {z:K} (d:NativeAt f z (P z) (Az z))
  (s:KerD45Syzygy d.D) {p:Prop} (hyp:p∨GTame47 s∨AbInput47 s):
  p∨Labels47 f P Az (@GTame47) z∨Labels47 f P Az (@AbInput47) z:=by
 rcases hyp with h|h|h
 ·exact .inl h
 ·exact .inr (.inl ⟨d,s,h⟩)
 ·exact .inr (.inr ⟨d,s,h⟩)
open B6402MixedDegree in
theorem fit_load_of_low_gap72 (D:KerD45Data) (upper:D.W_F<5872020)
  (gap:B6401FactorBound.G_val D.W_F D.k D.Az<79201):
  2*D.W_F-6*wY+2<∑ i∈D.Az,2*D.k i:=by
 have g:=B6401FactorBound.sum_2k_sub_1_le_G_val D.W_F D.k D.Az
 have h:=D.hWF_lo
 have many:=D.hAz_card
 change 1477140≤ D.Az.card at many
 rw[Finset.sum_sub_distrib,Finset.sum_const] at g
 simp only[nsmul_eq_mul,Nat.cast_id,mul_one] at g
 have cast:((∑ i∈D.Az,2*D.k i:ℕ):ℤ)=∑ i∈D.Az,2*(D.k i:ℤ):=by
  push_cast
  rfl
 rw[←cast] at g
 norm_num[wY] at h g ⊢
 omega
open B6402MixedDegree in
theorem remove_escapes_of_low_gap72 {u₀ u₁:I→ K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (seed:wYZ q f.F≤1902) (upper:f.WF<5872020)
  (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I)
  (d: ∀ z∈S,NativeAt f z (P z) (Az z))
  (detLoad:3*f.WF-8*wY+1<2*(∑ i:I,KerD45Data.detOrd (f.k i)))
  (gap: ∀ z∈S,B6401FactorBound.G_val f.WF f.k (Az z)<79201)
  (pd: ∀ z∈S,(P z).natDegree≤ wY)
  (agree: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  ∃ E:Finset K,E.card≤20000000000*q ∧
   ∀ z (hz:z∈S),z∉E → ¬EscapeUZero (d z hz).D:=by
 by_cases live:S.Nonempty
 ·obtain ⟨z,hz⟩:=live
  refine remove_escapes hq f seed S P Az d detLoad ?_ pd agree bad
  refine ⟨z,hz,?_⟩
  apply fit_load_of_low_gap72
  ·rw[(d z hz).weight]
   exact upper
  ·rw[(d z hz).weight,(d z hz).orders,(d z hz).fitSet]
   exact gap z hz
 ·exact ⟨∅,by simp,fun z hz _=> (live ⟨z,hz⟩).elim⟩
theorem dense_after_gates_6430 {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az)
  (deriv:DerivativeGate72 f)
  (gap:G_val f.WF f.k Az<79201):
  2*(f.WF:ℤ)-6*wY+2< B6407Density.density f.k Az:=by
 have cap (i:I):f.k i≤3:=
  BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have counts:=B6407GateOrdinary.same_counts d cap
 have a3:=B6407GateOrdinary.forced_a3 d cap
 unfold DerivativeGate72 at deriv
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
 change 1477140≤ d.D.Az.card at many
 change d.D.n0+d.D.n1+d.D.n2+d.D.n3=2097152 at ns
 push_cast at gap
 norm_num[wY]
 omega
theorem native_small_payment_6430 (core:JetStabilizedPricing)
  {u₀ u₁:I→ K} {q:ℕ} (hq:q=1∨q=2) (f:Model u₀ u₁ q)
  (lower:5242874≤ f.WF) (upper:f.WF<5872020)
  (seed:wYZ q f.F≤1902) (height:B6402MixedDegree.mixed q f.F≤42*q)
  (charge:B6407LabelAlphabet.charge f<268800)
  (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
  (gap44: ∀ z∈S,G_val f.WF f.k (Az z)<(if BLarge0X42.shortBand f.WF f.k then 79201 else 87601))
  (gap49:428600≤ f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1 →
   ∀ z∈S,G_val f.WF f.k (Az z)+(((Az z).card-1477140:ℕ):ℤ)<((if 540000≤ f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1 then (38500-((min 8300 (3*((f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1)-540000)/10):ℕ):ℤ)-(B6407GateOrdinary.count f.k 3:ℤ)/204) else (54600-(B6407GateOrdinary.count f.k 3:ℤ)/40-((min 17300 (((f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1)-428600)/5):ℕ):ℤ)))-(B6407GateOrdinary.count f.k 3:ℤ)/3)):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q):=by
 classical
 rcases gates_or_payment_6430 hq f lower upper seed height charge S P Az native gap44 with paid|⟨gap,window,geometry,derivativeGate,plane⟩
 ·exact paid
 have dense (z:K) (hz:z∈S):=dense_after_gates_6430 (Classical.choice (native z hz)) derivativeGate (gap z hz)
 let D (z:K) (hz:z∈S):=Classical.choice (native z hz)
 have pd (z:K) (hz:z∈S):(P z).natDegree≤ wY:=by
  rw[←(D z hz).message]
  exact (D z hz).D.hPdeg
 have agree (z:K) (hz:z∈S) (i:I) (hi:i∈Az z):
   (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=by
  rw[←(D z hz).message,←(D z hz).received i]
  apply ((D z hz).fullFits i).mp
  rwa [(D z hz).fitSet]
 obtain ⟨EE,escapeLoss,avoids⟩:=remove_escapes_of_low_gap72 hq f window.seed window.upper S P Az D geometry.determinant gap pd agree bad
 have WFhi:f.WF≤5660000:=window.weightCap
 have hht106:B6402MixedDegree.mixed q f.F<106*q:=window.height.trans_lt (by omega)
 obtain ⟨den,ED,red,denLoss,stays⟩:=stable_denominator_small f WFhi hht106
 obtain ⟨EJ,jetLoss,cleanJet⟩:=stable_cubic_jets f hht106.le
 obtain ⟨EM,midLoss,cleanMid⟩:=stable_middle f hht106.le
 obtain ⟨EG,gridLoss,cleanGrid⟩:=core.1 f WFhi window.height
 let E:=EE∪(ED∪(EJ∪(EM∪EG)))
 have loss:E.card≤ escapeReserve q+denominatorReserve q:=by
  have card:=(Finset.card_union_le EE (ED∪(EJ∪(EM∪EG)))).trans
   (Nat.add_le_add_left ((Finset.card_union_le ED (EJ∪(EM∪EG))).trans
    (Nat.add_le_add_left ((Finset.card_union_le EJ (EM∪EG)).trans (Nat.add_le_add_left (Finset.card_union_le EM EG) EJ.card)) ED.card)) EE.card)
  change E.card≤_ at card
  unfold escapeReserve denominatorReserve at *
  omega
 let U:=S\E
 have back (z:K) (h:z∈U):z∈S:=(Finset.mem_sdiff.mp h).1
 have room:escapeReserve q+denominatorReserve q≤5940000000000000000*q-500000000*q:=by
  unfold escapeReserve denominatorReserve
  omega
 apply widen (E:=E) (cap:=5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q)
 ·let W:=U.filter fun z=> (Az z).card<1483005
  have sw:W ⊆ U:=Finset.filter_subset _ _
  apply mergeJet47 core hq f window U P Az (fun z hz=> native z (back z hz))
   (fun z hz=> gap z (back z hz))
   ⟨den.natDegree,fun z hz d=> stays z
     (fun he=> (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_right _ (Finset.mem_union_left _ he))) (P z) (Az z) d⟩
   (fun z hz=>bad z (back z hz)) W sw
  ·have all (z:K) (hz:z∈ U \ W):1483005≤(Az z).card:=by
    obtain ⟨inc,exc⟩:=Finset.mem_sdiff.mp hz
    exact Nat.le_of_not_gt (fun lt=> exc (Finset.mem_filter.mpr ⟨inc,lt⟩))
   exact highFit_payment hq (U \ W) P Az
    (fun z hz=> pd z (back z (Finset.mem_sdiff.mp hz).1)) all
    (fun z hz=> agree z (back z (Finset.mem_sdiff.mp hz).1))
  ·intro z hzW
   obtain ⟨h,sz⟩:=Finset.mem_filter.mp hzW
   have zS:=back z h
   let r:=D z zS
   have rLow:=make_low_representative window r sz (gap z zS) (dense z zS)
   have dt:3*r.D.W_F-8*wY+1<2*(∑ i:I,KerD45Data.detOrd (r.D.k i)):=by
    rw[r.weight,r.orders]
    exact geometry.determinant
   have ft:2*r.D.W_F-6*wY+2<∑ i∈r.D.Az,2*r.D.k i:=
    fit_load_of_low_gap72 r.D (r.weight.symm ▸ window.upper)
     (by rw[r.weight,r.orders,r.fitSet];exact gap z zS)
   obtain ⟨s⟩:=(native_plane_or_escape r.D dt ft).resolve_left
    (avoids z zS (fun he=> (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ he)))
   have cap (i:I):f.k i≤3:=r.orders ▸ rLow.orderCap i
   have cs:=B6407GateOrdinary.same_counts r cap
   have affineLoad:r.D.W_F+1-5*wY+2*(r.D.n0+r.D.n1)<518826:=by
    rw[r.weight,cs.1,cs.2.1]
    have pl:=geometry.plane
    norm_num[wY]
    omega
   apply labelOr47 r s
   exact core.2.1 hq f window geometry derivativeGate plane U P Az (fun z hz=> native z (back z hz))
    (fun z hz=> gap z (back z hz))
    (fun wide z hz=> gap49 wide z (back z hz))
    (fun z hz=> dense z (back z hz)) z h r rLow s
    (fun bn=> B6407NativePlace.Fourth47.roots72 bn affineLoad)
    den red (fun z hz d=> stays z
     (fun he=> (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_right _ (Finset.mem_union_left _ he))) (P z) (Az z) d)
    (cleanJet z (fun he=> (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ he)))))
    (cleanMid z (fun he=> (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ he))))))
    (cleanGrid z (fun he=> (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ he))))) (P z) (Az z) r)
 ·unfold escapeReserve denominatorReserve at *
  omega
