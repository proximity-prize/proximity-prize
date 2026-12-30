import ProximityPrize.SubmissionBinaryLower.Z45OuterExteriorJetCap1_6430
import ProximityPrize.SubmissionBinaryLower.OuterNative72
import ProximityPrize.SubmissionBinaryLower.GateHighPeak72
import ProximityPrize.SubmissionBinaryLower.GateShort63
import ProximityPrize.SubmissionBinaryLower.TailFinish65
import ProximityPrize.SubmissionBinaryLower.GroupOfLarge0X42Profiles6430
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open ubl (wY)
open ucu (exceptionalCount)
open udD (G_val)
open ubi ubw ucZ ucK
open udj (regular three)
open ucg (count DeterminantGate)
open ujF (Geometry DerivativeGate)
open ueX
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 16000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem uBci {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
  (Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f).card+3*(three f).card =
  uc1.charge f:=by
 unfold uc1.charge
 have eq:(Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f) =
   uc1.exceptions f:=by
  ext i
  simp only[uc1.exceptions,regular,Finset.mem_filter,Finset.mem_univ,true_and]
  tauto
 rw[eq]
 rfl
def uBd4 (q:ℕ):udo.CapWitness:=
 ⟨true,409,11325993482,110,281,427804,4205184933,(if q=1 then 15529081263 else 28956655764),0,0⟩
def uDG2 (q:ℕ):udo.CapWitness:=
 ⟨true,878,11133305304,243,155,427930,9016413332,(if q=1 then 20147621484 else 35788165505),0,0⟩
def uCGR (q:ℕ):udo.CapWitness:=
 ⟨true,1110,11119224841,235,128,427957,11416437361,(if q=1 then 22533565050 else 39360037869),0,0⟩
def uDLw (q:ℕ):udo.CapWitness:=
 ⟨true,1292,10918431922,242,115,427970,13308953743,(if q=1 then 24225288513 else 41797227476),0,0⟩
def uDLv (q:ℕ):udo.CapWitness:=
 ⟨true,1356,11160069866,250,112,427973,13939834316,(if q=1 then 25097807030 else 43226828627),0,0⟩
def uCnm (q:ℕ):udo.CapWitness:=
 ⟨true,470,10939305943,299,270,427815,4829124977,(if q=1 then 15766333768 else 29119251103),0,0⟩
def uCrS (q:ℕ):udo.CapWitness:=
 ⟨true,1165,10969338579,272,128,427957,11971280497,(if q=1 then 22938521924 else 39892541095),0,0⟩
private theorem uChe {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (paid:uAn6 u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q):=by
 obtain ⟨Q,qn,qd,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q S P Az (5936200000000000000*q):=
  SliceTicket.lineOrder Q 4622 17633 (1411524679*q) 19466554555 106745000
   (uBd4 q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt van deficit
 refine ⟨∅,1,fun _=> S,fun _=> 5936200000000000000*q,fun _=> Finset.Subset.refl _,?_,fun _=> ticket,?_⟩
 .exact fun z hz=> Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 .rw[Fin.sum_univ_one,Finset.card_empty,zero_add];omega
private theorem uChk {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (paid:uAZB.uj2 u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5936200000000000000*q):=
  SliceTicket.lineOrder Q 10198 39340 (658235200*q) 42271897085 229492500
   (uDG2 q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5936200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 .intro z hz
  by_cases he:z∈E
  .exact Finset.mem_union_left _ he
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 .rw[Fin.sum_univ_one];omega
private theorem uChf {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (paid:uAn5.uj2 u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5936200000000000000*q):=
  SliceTicket.lineOrder Q 8738 38297 (519846844*q) 40828578933 290727500
   (uCGR q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5936200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 .intro z hz
  by_cases he:z∈E
  .exact Finset.mem_union_left _ he
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 .rw[Fin.sum_univ_one];omega
private theorem uChn {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (paid:uAZE.uj2 u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5936200000000000000*q):=
  SliceTicket.lineOrder Q 8110 38628 (445915041*q) 41285386131 339012500
   (uDLw q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5936200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 .intro z hz
  by_cases he:z∈E
  .exact Finset.mem_union_left _ he
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 .rw[Fin.sum_univ_one];omega
private theorem uChl {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (paid:uAZF.uj2 u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5936200000000000000*q):=
  SliceTicket.lineOrder Q 7971 40797 (425723797*q) 43594241951 355107900
   (uDLv q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5936200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 .intro z hz
  by_cases he:z∈E
  .exact Finset.mem_union_left _ he
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 .rw[Fin.sum_univ_one];omega
private theorem kSlice9 {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (paid:uAZK9.uj2 u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5936200000000000000*q):=
  SliceTicket.lineOrder Q 7644 39968 (423445596*q) 42722485551 357023800
   (uAZK9.priceWitness q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5936200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 .intro z hz
  by_cases he:z∈E
  .exact Finset.mem_union_left _ he
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 .rw[Fin.sum_univ_one];omega
private def uD1v (q:ℕ):udo.CapWitness:=
 ⟨true,1281,10903196387,244,116,427969,13156231628,(if q=1 then 24057330863 else 41537673773),0,0⟩
private theorem uCho {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (paid:Wr72.uj2 u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5936200000000000000*q):=
  SliceTicket.lineOrder Q 7662 38985 (451091184*q) 41568495533 335115900
   (uD1v q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5936200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 .intro z hz
  by_cases he:z∈E
  .exact Finset.mem_union_left _ he
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 .rw[Fin.sum_univ_one];omega
private def uCNm (q:ℕ):udo.CapWitness:=
 ⟨true,1225,10869441480,237,119,427966,12581582947,(if q=1 then 23448927275 else 40608188425),0,0⟩
private theorem uChh {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (paid:uAYt.uj2 u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5936200000000000000*q):=
  SliceTicket.lineOrder Q 7483 37999 (471700623*q) 40251104035 320455100
   (uCNm q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5936200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 .intro z hz
  by_cases he:z∈E
  .exact Finset.mem_union_left _ he
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 .rw[Fin.sum_univ_one];omega
private def uDL0 (q:ℕ):udo.CapWitness:=
 ⟨true,1262,10819155173,242,117,427968,12966859146,(if q=1 then 23783917167 else 41085531366),0,0⟩
private theorem uChm {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (paid:uAZG.uj2 u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5936200000000000000*q):=
  SliceTicket.lineOrder Q 7526 38490 (457681875*q) 40909904361 330284500
   (uDL0 q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5936200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 .intro z hz
  by_cases he:z∈E
  .exact Finset.mem_union_left _ he
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 .rw[Fin.sum_univ_one];omega
private theorem uChi {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (paid:uAY8.uj2 u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5936200000000000000*q):=
  SliceTicket.lineOrder Q 14815 48647 (1228980140*q) 51107133503 122655000
   (uCnm q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5936200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 .intro z hz
  by_cases he:z∈E
  .exact Finset.mem_union_left _ he
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 .rw[Fin.sum_univ_one];omega
private theorem uChj {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (paid:uj2 u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5936200000000000000*q):=
  SliceTicket.lineOrder Q 10445 42915 (495735807*q) 46619652621 304880000
   (uCrS q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5936200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 .intro z hz
  by_cases he:z∈E
  .exact Finset.mem_union_left _ he
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 .rw[Fin.sum_univ_one];omega
private theorem uCrU (t x y:ℕ)
  (plane:1000*t+5000*x+2000*y<=531401000):
  t+2*(x+y)<=531401:=by omega
private theorem uCH5 (wf x y v:ℕ)
  (lo:5242874<= wf) (hv:v<=96471) (ht:v<= wf-5242874)
  (refined:1000*(wf-5242874)+1360*(x+y)<=334947000+1053*v)
  (peak:1000*(wf-5242874)+1334*(x+y)<=428636000):
  wf<=5671510/\x+y<=246400+2*v:=by omega
private theorem uCH8 (wf x y z v:ℕ)
  (lo:5242874<= wf) (hv:v<=96471) (ht:v<= wf-5242874)
  (part:2097152=x+y+z+v)
  (refined:1000*(wf-5242874)+1360*(x+y)<=334947000+1053*v)
  (peak:1000*(wf-5242874)+1334*(x+y)<=428636000)
  (fourth:1000*(wf-5242874)+1317*(x+y)<=322680000+1145*v)
  (low46:1000*(wf-5242874)+1300*(2*x+y)<=318958000+1197*v)
  (pl:wf-5242874+2*(x+y)<=531401)
  (strict:1000*(wf-5242874)+1360*(x+y)<334947001+1053*v):
  (3*wf-8*1048575+1<2*(z*2+v*5)) /\
  (wf-5242874+2*(x+y)<531402) /\
  (wf-5242874+2*(x+y)<531402) /\
  (wf-5242874+(x+y)<524288) /\
  (1000*(wf-5242874)+1360*(x+y)<334947001+1053*v):=by
 refine ⟨?_,?_,?_,?_,?_⟩<;>omega
private theorem uCH6 {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i<=3) (lo:5242874<= f.WF)
  (hv:count f.k 3<=96471) (ht:count f.k 3<= f.WF-5242874)
  (refined:1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1) <=
   334947000+1053*count f.k 3)
  (peak:1000*(f.WF-5242874)+1334*(count f.k 0+count f.k 1)<=428636000)
  (fourth:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (short:1000*(f.WF-5242874)+1300*(2*count f.k 0+count f.k 1)<=318958000+1197*count f.k 3)
  (short41b:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=317877000+1210*count f.k 3)
  (shortK9:10000*(f.WF-5242874)+12712*(2*count f.k 0+count f.k 1)<=3178094000+12117*count f.k 3)
  (short63:1000*(f.WF-5242874)+1266*(2*count f.k 0+count f.k 1)<=318269000+1186*count f.k 3)
  (wr72:1000*(f.WF-5242874)+1275*(2*count f.k 0+count f.k 1)<=317987000+1200*count f.k 3)
  (highPeak72:1000*(f.WF-5242874)+1240*(2*count f.k 0+count f.k 1)<=318920000+1170*count f.k 3)
  (pl:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401)
  (strict:1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)<334947001+1053*count f.k 3)
  (save:2097163+11*count f.k 3<=7*(f.WF-5242874)+8*(count f.k 0+count f.k 1) ->
   (962698*(f.WF-5242874)+1283490*(count f.k 0+count f.k 1)+135650*(exceptionalCount f+count f.k 3)<=329734000000+1010960*count f.k 3 /\
    932403*(f.WF-5242874)+1200595*(count f.k 0+count f.k 1)+47809*(exceptionalCount f+count f.k 3)<=300165000000+1104227*count f.k 3 /\
    945591*(f.WF-5242874)+1241726*(count f.k 0+count f.k 1)+71386*(exceptionalCount f+count f.k 3)<=308826541114+1098115*count f.k 3 /\
    ubQ.ub2.Jet73.WideSave ((f.WF:ℤ)-5242874) ((count f.k 0:ℤ)+count f.k 1) (count f.k 3) ((exceptionalCount f:ℤ)+count f.k 3))):
  uc1.charge f<289413->Geometry f/\DerivativeGate f:=by
 intro charge
 have part:=ucg.sum_by_k (Finset.univ:Finset I) f.k kcap (fun _=> 1)
 simp only[Finset.sum_const,smul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at part
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at part
 obtain ⟨det,p₀,p₁,h,derivative⟩:=uCH8 _ _ _ _ _ lo hv ht part refined peak fourth short pl strict
 refine ⟨⟨?_,ubQ.ub2.uCZS charge short41b short63 wr72 pl save,p₀,p₁,refined,short,short41b,wr72,highPeak72,short63,fourth,h,shortK9⟩,derivative⟩
 unfold DeterminantGate
 rw[ucg.uAtR f.k kcap]
 exact det
private theorem uCH7 {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i<=3) {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az):
  count f.k 3<= f.WF-5242874:=by
 rw[<- (ucg.ueQ d kcap).2.2.2,<- d.weight]
 have bound:=d.D.uA9K
 change d.D.n3+2*d.D.nt<= d.D.W_F+1-5242875 at bound
 omega
theorem uAwC {u₀ u₁:I-> K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (lower:5242874<= f.WF) (upper:f.WF<5872020)
  (seed:wYZ q f.F<=1902) (height:mixed q f.F<=42*q)
  (charge:uc1.charge f<289413)
  (S:Finset K) (P:K-> K[X]) (Az:K-> Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap44: ∀ z∈S,G_val f.WF f.k (Az z)<(if ul9.shortBand f.WF f.k then 83301 else 92501)):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q) \/
   ((∀ z∈S,G_val f.WF f.k (Az z)<83301)/\ResidualWindow f/\Geometry f/\DerivativeGate f /\
    f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401):=by
 have kcap (i:I):f.k i<=3:=
  BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have height':mixed q f.F<=42*q:=by omega
 have ev:(Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f).card +
   3*(three f).card<=289412:=by rw[uBci];omega
 have vCap:(three f).card<=96471:=by omega
 have hdegS (z:K) (hz:z∈S):(P z).natDegree<= wY:=by
  obtain ⟨d⟩:=native z hz;exact d.message ▸ d.D.hPdeg
 have hvanS (z:K) (hz:z∈S):evalContact (ubu f.F z) (P z)=0:=by
  obtain ⟨d⟩:=native z hz;rw[<- d.message,<- d.contact];unfold ubY.ubN.F;exact d.D.hFvan
 have hmanyS (z:K) (hz:z∈S):1476660<=(Az z).card:=by
  obtain ⟨d⟩:=native z hz;rw[<- d.fitSet];exact d.D.hAz_card
 have hagreeS (z:K) (hz:z∈S) (i:I):
   i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=by
  obtain ⟨d⟩:=native z hz;rw[<- d.fitSet,d.fullFits,d.message,d.received]
 have hforcedS (z:K) (hz:z∈S):three f ⊆ Az z:=by
  intro i hi;obtain ⟨d⟩:=native z hz;rw[<- d.fitSet]
  exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
 have hgapS (z:K) (hz:z∈S):G_val f.WF f.k (Az z)<=92500:=by
  have h:=gap44 z hz;split at h<;>omega
 have hgap0 (z:K) (hz:z∈S):0<= G_val f.WF f.k (Az z):=by
  obtain ⟨d⟩:=native z hz
  rw[<- d.fitSet,<- d.weight,<- d.orders,gap_native]
  have h1:=d.D.uAZT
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
 have vn:=uCH7 f kcap d
 rcases uCH0 hq f lower upper.le height' kcap vCap vn S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgapS with paid | ⟨coarseW,coarseP⟩
 .exact Or.inl (uChe hq paid)
 rcases uAZB.usB hq f lower coarseW height' kcap vn coarseP ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid | refined
 .exact Or.inl (uChk hq paid)
 rcases uAY8.usB hq f lower coarseW height' kcap vn coarseP ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid | peak
 .exact Or.inl (uChi hq paid)
 have v3:count f.k 3<=96471:=vCap
 obtain ⟨hw,hpp0⟩:=uCH5 _ _ _ _ lower v3 vn refined peak
 rcases uAn5.usB hq f lower hw height' kcap vn hpp0 ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid | fourth
 .exact Or.inl (uChf hq paid)
 have hpp:count f.k 0+count f.k 1<=245000+2*count f.k 3:=by omega
 rcases uAZE.usB hq f lower hw height' kcap vn hpp ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid | short
 .exact Or.inl (uChn hq paid)
 have closed (z:K) (hz:z∈S):G_val f.WF f.k (Az z)<83301:=by
  have hg:=gap44 z hz
  by_cases hw44:ul9.shortBand f.WF f.k
  .simpa only [if_pos hw44] using hg
  by_contra! h
  have fit: ∀ i,f.k i=3→i∈Az z:=fun i hi=>
   hforcedS z hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
  have room:=ul9.u2k f.WF lower f.k kcap (Az z) (hmanyS z hz) fit h
  change 318981+2*count f.k 3<= f.WF-5242874 +
   4*count f.k 0+2*count f.k 1 at room
  apply hw44
  constructor
  .clear * - room short
   omega
  .change 1000*(f.WF-5242874)+1300*(2*count f.k 0+count f.k 1)<=318958000+1197*count f.k 3
   clear * - short
   omega
 have hgapS_closed (z:K) (hz:z∈S):G_val f.WF f.k (Az z)<=83300:=by
  have:=closed z hz;omega
 have strict:1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)<334947001+1053*count f.k 3:=by
  clear * - refined
  omega
 rcases uAZF.usB hq f lower hw height' kcap vn hpp ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS_closed with paid | short41b
 .exact Or.inl (uChl hq paid)
 rcases uAZK9.usB hq f lower hw height' kcap vn hpp ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS_closed with paid | shortK9
 .exact Or.inl (kSlice9 hq paid)
 rcases Wr72.usB hq f lower hw height' kcap vn hpp ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS_closed with paid | wr72
 .exact Or.inl (uCho hq paid)
 rcases uAYt.usB hq f lower hw height' kcap vn hpp ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS_closed with paid | highPeak72
 .exact Or.inl (uChh hq paid)
 rcases uAZG.usB hq f lower hw height' kcap vn hpp ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS_closed with paid | short63
 .exact Or.inl (uChm hq paid)
 rcases usB hq f lower hw height' kcap vn hpp ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid | plane52
 .exact Or.inl (uChj hq paid)
 have pl:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531401:=
  uCrU _ _ _ plane52
 have window:ResidualWindow f:=⟨lower,upper,hw.trans (by decide),seed,height,charge⟩
 by_cases save:2097163+11*count f.k 3<=7*(f.WF-5242874)+8*(count f.k 0+count f.k 1) ->
   (962698*(f.WF-5242874)+1283490*(count f.k 0+count f.k 1)+135650*(exceptionalCount f+count f.k 3)<=329734000000+1010960*count f.k 3 /\
    932403*(f.WF-5242874)+1200595*(count f.k 0+count f.k 1)+47809*(exceptionalCount f+count f.k 3)<=300165000000+1104227*count f.k 3 /\
    945591*(f.WF-5242874)+1241726*(count f.k 0+count f.k 1)+71386*(exceptionalCount f+count f.k 3)<=308826541114+1098115*count f.k 3 /\
    ubQ.ub2.Jet73.WideSave ((f.WF:ℤ)-5242874) ((count f.k 0:ℤ)+count f.k 1) (count f.k 3) ((exceptionalCount f:ℤ)+count f.k 3))
 .have geom:=uCH6 f kcap lower v3 vn refined peak fourth short short41b shortK9 short63 wr72 highPeak72 pl strict save charge
  exact Or.inr ⟨closed,window,geom.1,geom.2,pl⟩
 obtain ⟨up,more⟩:=not_imp.mp save
 obtain ⟨A0,n,parts,bill,sub,cov,tickets,tot⟩:=uB72 hq window pl fourth native closed kcap up more
 refine Or.inl ⟨A0,n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT escapeReserve denominatorReserve
 omega
end
section
open ubl (wY Ndom)
open ucB (planeMap planeValue)
open ubi ubw ucZ ubY
open ubx (A ufs)
open udD (G_val)
open udR ucF uby
open uqb
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
def Tame47 (D:ubN):Prop:=
 1000000*((D.W_F:ℤ)-5242874)+2416768*(D.n0:ℤ)+1208279*(D.n1:ℤ)-
  1107703*(D.n3:ℤ)-74453*((uby.denominator (D.gj 2)).natDegree:ℤ)+
   33295*(ucu.nativeExceptional D:ℤ)<295979000000
def unx {D:ubN} (s:ubh D):Prop:=ubQ.uqd s/\Tame47 D
open ubQ in
def upe {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q) (P:K-> K[X]) (Az:K-> Finset I)
  (test: ∀ {D:ubN},ubh D->Prop) (z:K):Prop:=
 ∃ d:NativeAt f z (P z) (Az z),∃ s:ubh d.D,test s
open ubQ in
def uBSh:Prop:=
 ∀ {u₀ u₁:I-> K} {q:ℕ},q=1\/q=2 -> ∀ f:Model u₀ u₁ q,ResidualWindow f ->
  ∀ (P:K-> K[X]) (Az:K-> Finset I) (V:Finset K),1000<= V.card ->
   (∀ z∈V,upe f P Az (@unx) z) -> ∀ z,¬ upe f P Az (@ui1) z
open ubQ in
def uAom:Prop:=
 ∀ {u:I-> K} (f:Model u (fun _=>0) 1) (U:Finset K) (P:K-> K[X]) (Az:K-> Finset I),
  5242874<=f.WF -> (∀z y,ubu f.F z=ubu f.F y) -> 21000000000<U.card ->
  (∀z∈U,G_val f.WF f.k (Az z)<83301) ->
  (∀z∈U,∃d:NativeAt f z (P z) (Az z),∃s:ubh d.D,
   (∀i,d.D.k i<=3)/\(unx s\/ui1 s)) ->
  (U.image P).card<8000000000000001
def uCNi (q:ℕ):udo.CapWitness:=
 ⟨true,81,431203493,751,1432,426653,831280758,(if q=1 then 1260387099 else 2106192045),0,0⟩
private theorem uCNl (n:ℕ) (A B C D:ℤ):
  6*(∑ j∈Finset.range n,(A-B*j)*(C-D*j))=
   6*n*A*C-3*n*(n-1)*(A*D+B*C)+n*(n-1)*(2*n-1)*B*D:=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw[Finset.sum_range_succ,mul_add,ih]
  push_cast
  ring
private theorem uAzr (n A B C D:ℕ) (hB: ∀ j< n,B*j<= A) (hD: ∀ j< n,D*j<= C):
  6*((∑ j∈Finset.range n,(A-B*j)*(C-D*j):ℕ):ℤ)=
   6*n*A*C-3*n*(n-1)*(A*D+B*C)+n*(n-1)*(2*n-1)*B*D:=by
 have eq:((∑ j∈Finset.range n,(A-B*j)*(C-D*j):ℕ):ℤ)=
   ∑ j∈Finset.range n,((A:ℤ)-B*j)*((C:ℤ)-D*j):=by
  rw[Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have jn:=Finset.mem_range.mp hj
  rw[Nat.cast_mul,Nat.cast_sub (hB j jn),Nat.cast_sub (hD j jn),Nat.cast_mul,Nat.cast_mul]
 rw[eq,uCNl]
private theorem uCNj (q:ℕ) (hq:q=1\/q=2):
  Fintype.card (uwO.OrdRows (fun _:I=> 3412) q (11488521*q))<
   Fintype.card (utQ.Columns 1048575 q 5060013059 (11488521*q) 4825):=by
 rw[uwO.uBAR,utQ.uAr7]
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryIRSProfile.card_index]
 have qe (j:ℕ) (h:j<= 4825):q*j<= 11488521*q:=by rw[mul_comm 11488521];exact Nat.mul_le_mul_left q (h.trans (by omega))
 have early (j:ℕ) (h:j< 3412):q*j<= 11488521*q:=qe j (h.le.trans (by omega))
 have w (j:ℕ) (h:j< 4826):1048575*j<= 5060013059:=by omega
 have hc:=uAzr 4826 5060013060 1048575 (11488521*q+1) q
  (fun j hj=> (w j hj).trans (Nat.le_succ _)) (fun j hj=> (qe j (by omega)).trans (Nat.le_succ _))
 have ho:=uAzr 3412 3412 1 (11488521*q+1) q
  (by intro j hj;simpa using hj.le) (fun j hj=> (early j hj).trans (Nat.le_succ _))
 have cols (j:ℕ) (hj:j∈Finset.range 4826):
   (5060013060-1048575*j)*(11488521*q+1-q*j)=(5060013059-1048575*j+1)*(11488521*q-q*j+1):=by
  have h:=Finset.mem_range.mp hj
  have hh:=w j h
  have qq:=qe j (by omega)
  rw[show 5060013060-1048575*j=5060013059-1048575*j+1 by omega,
    show 11488521*q+1-q*j=11488521*q-q*j+1 by omega]
 have orders (j:ℕ) (hj:j∈Finset.range 3412):
   (3412-1*j)*(11488521*q+1-q*j)=(3412-j)*(11488521*q-q*j+1):=by
  have e:=early j (Finset.mem_range.mp hj)
  rw[one_mul,show 11488521*q+1-q*j=11488521*q-q*j+1 by omega]
 rw[Finset.sum_congr rfl cols] at hc
 rw[Finset.sum_congr rfl orders] at ho
 apply (Int.ofNat_lt).mp
 rw[Nat.cast_mul]
 generalize (↑(∑ j∈Finset.range 4826,(5060013059-1048575*j+1)*(11488521*q-q*j+1)):ℤ)=v at hc ⊢
 generalize (↑(∑ j∈Finset.range 3412,(3412-j)*(11488521*q-q*j+1)):ℤ)=u at ho ⊢
 rcases hq with rfl|rfl<;>norm_num at hc ho ⊢<;>omega
theorem uCNk {u₀ u₁:I-> K} {q:ℕ} (hq:q=1\/q=2)
  (S:Finset K) (P:K-> K[X]) (Az:K-> Finset I)
  (pd: ∀ z∈S,(P z).natDegree<= wY) (pa: ∀ z∈S,1483005<=(Az z).card)
  (fits: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i):
  FamilyPayment u₀ u₁ q S P Az (10000000000000000*q):=by
 classical
 have qw:q*4825<= 11488521*q:=by omega
 have fee:Fintype.card (uwO.OrdRows (fun _:I=> 3412) q (11488521*q))+
   (∅ :Finset I).card*(∑ l:Fin 0,(0-l.val))*(2*(11488521*q+1)+0*(4825+1)) <
   Fintype.card (utQ.Columns wY q 5060013059 (11488521*q) 4825):=by
  rw[show wY=1048575 from rfl]
  simpa only [Finset.card_empty,zero_mul,add_zero] using uCNj q hq
 let y:=ubx.linePow u₀ u₁ q
 obtain ⟨G,Gn,Gd,Gz,Gspace,Gwt,Gord,_⟩:=
  uwO.interpolate (w:=wY) (q:=q) (W:=5060013059) (T:=11488521*q) (d:=4825) (s:=0) (H:=0)
   BinaryIRSProfile.domain y (ubx.ugF _ _ _)
   (fun _=> 3412) (∅ :Finset I) (fun _=> 1)
   (by simp) (by simp) (by norm_num [wY]) qw (by norm_num) (by simp) fee
 have roots (z:K) (hz:z∈S):BCHKSSubstitutionVanish.triEval G z (P z)=0:=by
  refine uAQS.capture BinaryIRSProfile.domain y G z (P z) 3412 0 5060013059
   (Az z) ∅ ∅ (by simp) (fun _=> 1) ?_ ?_ (by simp) (by simp) (Gspace z (P z) (pd z hz)) ?_
  .intro i hi
   rw[show (y i).eval z=u₀ i+z^q*u₁ i from ubx.udz ..]
   exact fits z hz i hi
  .simpa only [ite_self,Nat.mul_zero,Nat.add_zero] using Gord
  .simp only[zero_mul,add_zero]
   exact (by norm_num:5060013059< 3412*1483005).trans_le (Nat.mul_le_mul_left _ (pa z hz))
 have deficit (z:K) (hz:z∈S):
   (ucT.Weighted.ubm G wY:ℤ) -
    (∑ i∈Az z,(ucV.lineOrd G (BinaryIRSProfile.domain i) (y i):ℤ)) +
    2*(1706:ℤ)*((Az z).card-(A:ℤ))<=21649139:=by
  have lo (i:I):3412<= ucV.lineOrd G (BinaryIRSProfile.domain i) (y i):=
   (ucV.ordGE_iff Gn _ _ _).mp (Gord i)
  have hsum:((Az z).card:ℤ)*3412<= ∑ i∈Az z,(ucV.lineOrd G (BinaryIRSProfile.domain i) (y i):ℤ):=by
   calc
    ((Az z).card:ℤ)*3412 = ∑ _i∈Az z,(3412:ℤ):=by simp
    _<= _:=Finset.sum_le_sum fun i _=>by exact_mod_cast lo i
  have hA:(A:ℤ)=1476660:=by decide
  omega
 have ticket:SliceTicket u₀ u₁ q S P Az (10000000000000000*q):=
  SliceTicket.lineOrder G 1706 4825 (11488521*q) 5060013059 21649139
   (uCNi q) (by rcases hq with rfl|rfl<;>decide +kernel) Gn Gd Gz Gwt roots deficit
 refine ⟨∅,1,fun _=> S,fun _=> 10000000000000000*q,fun _=> Finset.Subset.refl _,?_,fun _=> ticket,?_⟩
 .exact fun z hz=> Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 .rw[Fin.sum_univ_one,Finset.card_empty,zero_add]
open ubQ in
def uAQj:Prop:=uBSh/\uAom /\
 ∀ {u₀ u₁:I-> K} {q:ℕ},q=1\/q=2 -> ∀ f:Model u₀ u₁ q,ResidualWindow f ->
  ∀ (S:Finset K) (P:K-> K[X]) (Az:K-> Finset I),
   (∀ z∈S,Nonempty (NativeAt f z (P z) (Az z))) ->
   (∀ z∈S,G_val f.WF f.k (Az z)<83301) ->
  (∃nn:ℕ,∀ z∈S,∀ d:NativeAt f z (P z) (Az z),(denominator (d.D.gj 2)).natDegree=nn) ->
  (∀z∈S,ufs u₀ u₁ (Az z)) ->
  ∀ W:Finset K,W ⊆ S->10000000000000000<= W.card ->
  ∀ cap:ℕ,(((∀ z∈W,upe f P Az (@unx) z)/\cap=5929000000000000000) \/
   ((∀ z∈W,upe f P Az (@ui1) z)/\cap=5929000000000000000)) ->
  FamilyPayment u₀ u₁ q W P Az (cap*q)
end
section
def uAn8:Prop:=
 ∀ {u₀ u₁:I-> K} {q:ℕ},q=1\/q=2 -> ∀ f:Model u₀ u₁ q,
  ResidualWindow f->ujF.Geometry f->ujF.DerivativeGate f ->
  (f.WF-5242874+2*(ucg.count f.k 0+ucg.count f.k 1)<=531401) ->
  ∀ (S:Finset K) (P:K-> K[X]) (Az:K-> Finset I),
   (∀ z∈S,Nonempty (NativeAt f z (P z) (Az z))) ->
   (∀ z∈S,G_val f.WF f.k (Az z)<83301) ->
  (430000<= f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1 ->
    ∀ z∈S,G_val f.WF f.k (Az z)+(((Az z).card-1476660:ℕ):ℤ)<((if 541200<= f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1 then (44000-((min 8300 (3*((f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1)-541200)/10):ℕ):ℤ)-(ucg.count f.k 3:ℤ)/204) else (54600-(ucg.count f.k 3:ℤ)/40-((min 16800 (((f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1)-430000)/5):ℕ):ℤ)))-(ucg.count f.k 3:ℤ)/3)) ->
   (∀ z∈S,2*(f.WF:ℤ)-6*wY+2< u3U.density f.k (Az z)) ->
   ∀ z∈S,∀ d:NativeAt f z (P z) (Az z),LowRepresentative d ->
    ∀ s:ubh d.D,
     (d.D.gj 1≠0 -> ∃ p qWr r:K[X],qWr≠0 /\
      p^2=(d.D.gj 2*d.D.gj 0).derivative/\qWr^2=(d.D.gj 2*d.D.gj 1).derivative /\
      r^2=(d.D.gj 1*d.D.gj 0).derivative) ->
     ∀ den:K[X][X],IsReduced ((f.F.coeff 1).coeff 4) den ->
     (∀ z∈S,∀ d:NativeAt f z (P z) (Az z),
      (denominator (d.D.gj 2)).natDegree=den.natDegree) ->
     CubicJetsStable f z->MiddleStable f z ->uiU.Ready f S ->
     FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) \/
      unx s\/ubQ.ui1 s
def JetStabilizedPricing:Prop:=uAn8/\uAQj
private theorem widen {u₀ u₁:I-> K} {q:ℕ} {S E:Finset K}
  {P:K-> K[X]} {Az:K-> Finset I} {cap total:ℕ}
  (p:FamilyPayment u₀ u₁ q (S\E) P Az cap)
  (r:E.card+cap<= total):FamilyPayment u₀ u₁ q S P Az total:=by
 classical
 obtain ⟨E',n,parts,cost,sub,cov,price,num⟩:=p
 refine ⟨E∪E',n,parts,cost,fun i=> (sub i).trans Finset.sdiff_subset,?_,price,?_⟩
 .intro z hz
  by_cases he:z∈E
  .exact Finset.mem_union_left _ (Finset.mem_union_left _ he)
  .rcases Finset.mem_union.mp (cov (Finset.mem_sdiff.mpr ⟨hz,he⟩)) with h|h
   .exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
   .exact Finset.mem_union_right _ h
 .have h:=Finset.card_union_le E E'
  omega
open ubQ in
theorem uCXH (core:JetStabilizedPricing)
  {u₀ u₁:I-> K} {q:ℕ} (hq:q=1\/q=2) (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (S:Finset K) (P:K-> K[X]) (Az:K-> Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83301)
  (stable49:(∃nn:ℕ,∀ z∈S,∀ d:NativeAt f z (P z) (Az z),(denominator (d.D.gj 2)).natDegree=nn))
  (bad:∀z∈S,ufs u₀ u₁ (Az z))
  (W:Finset K) (sub:W ⊆ S)
  (highPay:FamilyPayment u₀ u₁ q (S \ W) P Az (10000000000000000*q))
  (each: ∀ z∈W,
   FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) \/
   upe f P Az (@unx) z\/upe f P Az (@ui1) z):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=by
 classical
 by_contra notpaid
 let V:=W.filter (upe f P Az (@unx))
 have sw:V ⊆ W:=Finset.filter_subset _ _
 have val (J:Finset K) (inc:J ⊆ W) (cap:ℕ)
   (cases:((∀z∈J,upe f P Az (@unx) z)/\cap=5929000000000000000) \/
    ((∀z∈J,upe f P Az (@ui1) z)/\cap=5929000000000000000)):
   FamilyPayment u₀ u₁ q J P Az (cap*q):=by
  by_cases large:10000000000000000<= J.card
  .exact core.2.2.2 hq f window S P Az native gap stable49 bad J (inc.trans sub) large cap cases
  apply uwE
  rcases cases with ⟨_,rfl⟩|⟨_,rfl⟩<;>omega
 have b:=val V sw 5929000000000000000 (.inl ⟨fun _ hz=> (Finset.mem_filter.mp hz).2,rfl⟩)
 have size:=Finset.card_sdiff_add_card_eq_card sw
 have av: ∀ z∈W \ V,upe f P Az (@ui1) z:=by
  intro z hz
  obtain ⟨inc,exc⟩:=Finset.mem_sdiff.mp hz
  exact ((each z inc).resolve_left notpaid).resolve_left
   (fun p=> exc (Finset.mem_filter.mpr ⟨inc,p⟩))
 have c:=val (W \ V) Finset.sdiff_subset 5929000000000000000 (.inr ⟨av,rfl⟩)
 apply notpaid
 have payW:FamilyPayment u₀ u₁ q W P Az (5929000000000000000*q+1000*q):=by
  by_cases large:1000<= V.card
  .have gs: ∀z∈V,upe f P Az (@unx) z:=fun _ hz=> (Finset.mem_filter.mp hz).2
   have empty:W \ V = ∅ :=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    exact fun z hz=> core.2.1 hq f window P Az V large gs z (av z hz)
   exact uAES sw b (uwE (by rw[empty,Finset.card_empty];omega))
  .rw[Nat.add_comm]
   exact uAES sw (uwE (by omega)) c
 apply widen (E:=∅) (cap:=5929000000000000000*q+1000*q+10000000000000000*q)
 .rw[Finset.sdiff_empty]
  exact uAES sub payW highPay
 .rw[Finset.card_empty]
  unfold escapeReserve denominatorReserve
  omega
open ubQ in
theorem uCRx {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {P:K-> K[X]} {Az:K-> Finset I} {z:K} (d:NativeAt f z (P z) (Az z))
  (s:ubh d.D) {p:Prop} (hyp:p\/unx s\/ui1 s):
  p\/upe f P Az (@unx) z\/upe f P Az (@ui1) z:=by
 rcases hyp with h|h|h
 .exact .inl h
 .exact .inr (.inl ⟨d,s,h⟩)
 .exact .inr (.inr ⟨d,s,h⟩)
theorem uAs9 {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az)
  (deriv:ujF.DerivativeGate f)
  (gap:G_val f.WF f.k Az<83301):
  2*(f.WF:ℤ)-6*wY+2< u3U.density f.k Az:=by
 have cap (i:I):f.k i<=3:=
  BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have counts:=ucg.ueQ d cap
 have a3:=ucg.u7M d cap
 unfold ujF.DerivativeGate at deriv
 rw[<-d.weight,<-counts.1,<-counts.2.1] at deriv
 rw[<-d.fitSet,<-d.weight,<-d.orders,gap_native] at gap
 rw[<-d.fitSet,<-d.weight,<-d.orders]
 have de:u3U.density d.D.k d.D.Az =
   (d.D.a1:ℤ)+2*d.D.a2+4*d.D.a3+d.D.n2+2*d.D.n3:=by
  have one (i:I):min (d.D.k i) 3=1↔d.D.k i=1:=by omega
  have two (i:I):min (d.D.k i) 3=2↔d.D.k i=2:=by omega
  have three (i:I):min (d.D.k i) 3=3↔3<= d.D.k i:=by omega
  unfold u3U.density BinaryLargeGap.fittedCount u9O.count
   ubN.a1 ubN.a2 ubN.a3 ubN.n2 ubN.n3
  simp only[one,two,three]
 rw[de]
 have ns:=d.D.n_sum_eq_N
 have az:=d.D.u9z
 have many:=d.D.hAz_card
 change 1476660<= d.D.Az.card at many
 change d.D.n0+d.D.n1+d.D.n2+d.D.n3=2097152 at ns
 push_cast at gap
 norm_num[wY]
 omega
theorem uCal (core:JetStabilizedPricing)
  {u₀ u₁:I-> K} {q:ℕ} (hq:q=1\/q=2) (f:Model u₀ u₁ q)
  (lower:5242874<= f.WF) (upper:f.WF<5872020)
  (seed:wYZ q f.F<=1902) (height:ucK.mixed q f.F<=42*q)
  (charge:uc1.charge f<289413)
  (S:Finset K) (P:K-> K[X]) (Az:K-> Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (bad: ∀ z∈S,ufs u₀ u₁ (Az z))
  (gap44: ∀ z∈S,G_val f.WF f.k (Az z)<(if ul9.shortBand f.WF f.k then 83301 else 92501))
  (gap49:430000<= f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1 ->
   ∀ z∈S,G_val f.WF f.k (Az z)+(((Az z).card-1476660:ℕ):ℤ)<((if 541200<= f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1 then (44000-((min 8300 (3*((f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1)-541200)/10):ℕ):ℤ)-(ucg.count f.k 3:ℤ)/204) else (54600-(ucg.count f.k 3:ℤ)/40-((min 16800 (((f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1)-430000)/5):ℕ):ℤ)))-(ucg.count f.k 3:ℤ)/3)):
  FamilyPayment u₀ u₁ q S P Az (5940000000000000000*q-500000000*q):=by
 classical
 rcases uAwC hq f lower upper seed height charge S P Az native gap44 with paid|⟨gap,window,geometry,derivativeGate,plane⟩
 .exact paid
 have dense (z:K) (hz:z∈S):=uAs9 (Classical.choice (native z hz)) derivativeGate (gap z hz)
 let D (z:K) (hz:z∈S):=Classical.choice (native z hz)
 have pd (z:K) (hz:z∈S):(P z).natDegree<= wY:=by
  rw[<-(D z hz).message]
  exact (D z hz).D.hPdeg
 have agree (z:K) (hz:z∈S) (i:I) (hi:i∈Az z):
   (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=by
  rw[<-(D z hz).message,<-(D z hz).received i]
  apply ((D z hz).fullFits i).mp
  rwa [(D z hz).fitSet]
 obtain ⟨EE,escapeLoss,avoids⟩:=uDHM hq f window.seed window.upper S P Az D geometry.determinant gap pd agree bad
 have WFhi:f.WF<=5671510:=window.weightCap
 have hht106:ucK.mixed q f.F<106*q:=window.height.trans_lt (by omega)
 obtain ⟨den,ED,red,denLoss,stays⟩:=uAmW f WFhi hht106
 obtain ⟨EJ,jetLoss,cleanJet⟩:=uBOS f hht106.le
 obtain ⟨EM,midLoss,cleanMid⟩:=uBOT f hht106.le
 obtain ⟨EO,outerLoss,outer⟩:=uiU.ready f WFhi window.height
 let E:=EE∪(ED∪(EJ∪(EM∪EO)))
 have loss:E.card<= escapeReserve q+denominatorReserve q:=by
  have c:=Finset.card_union_le EE (ED∪(EJ∪(EM∪EO)))
  have c1:=Finset.card_union_le ED (EJ∪(EM∪EO))
  have c2:=Finset.card_union_le EJ (EM∪EO)
  have c3:=Finset.card_union_le EM EO
  change E.card<=_ at c
  unfold escapeReserve denominatorReserve at *
  omega
 let U:=S\E
 have back (z:K) (h:z∈U):z∈S:=(Finset.mem_sdiff.mp h).1
 have room:escapeReserve q+denominatorReserve q<=5940000000000000000*q-500000000*q:=by
  unfold escapeReserve denominatorReserve
  omega
 apply widen (E:=E) (cap:=5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q)
 .let W:=U.filter fun z=> (Az z).card<1483005
  have sw:W ⊆ U:=Finset.filter_subset _ _
  apply uCXH core hq f window U P Az (fun z hz=> native z (back z hz))
   (fun z hz=> gap z (back z hz))
   ⟨den.natDegree,fun z hz d=> stays z
     (fun he=> (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_right _ (Finset.mem_union_left _ he))) (P z) (Az z) d⟩
   (fun z hz=>bad z (back z hz)) W sw
  .have all (z:K) (hz:z∈ U \ W):1483005<=(Az z).card:=by
    obtain ⟨inc,exc⟩:=Finset.mem_sdiff.mp hz
    exact Nat.le_of_not_gt (fun lt=> exc (Finset.mem_filter.mpr ⟨inc,lt⟩))
   exact uCNk hq (U \ W) P Az
    (fun z hz=> pd z (back z (Finset.mem_sdiff.mp hz).1)) all
    (fun z hz=> agree z (back z (Finset.mem_sdiff.mp hz).1))
  .intro z hzW
   obtain ⟨h,sz⟩:=Finset.mem_filter.mp hzW
   have zS:=back z h
   let r:=D z zS
   have rLow:=uA8h window r sz (gap z zS) (dense z zS)
   have dt:3*r.D.W_F-8*wY+1<2*(∑ i:I,ubN.detOrd (r.D.k i)):=by
    rw[r.weight,r.orders]
    exact geometry.determinant
   have ft:2*r.D.W_F-6*wY+2<∑ i∈r.D.Az,2*r.D.k i:=
    uATU r.D (r.weight.symm ▸ window.upper)
     (by rw[r.weight,r.orders,r.fitSet];exact gap z zS)
   obtain ⟨s⟩:=(uA9o r.D dt ft).resolve_left
    (avoids z zS (fun he=> (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ he)))
   have cap (i:I):f.k i<=3:=r.orders ▸ rLow.orderCap i
   have cs:=ucg.ueQ r cap
   have affineLoad:r.D.W_F+1-5*wY+2*(r.D.n0+r.D.n1)<531402:=by
    rw[r.weight,cs.1,cs.2.1]
    have pl:=geometry.plane
    norm_num[wY]
    omega
   apply uCRx r s
   exact core.1 hq f window geometry derivativeGate plane U P Az (fun z hz=> native z (back z hz))
    (fun z hz=> gap z (back z hz))
    (fun wide z hz=> gap49 wide z (back z hz))
    (fun z hz=> dense z (back z hz)) z h r rLow s
    (fun bn=> ubQ.uABN bn affineLoad)
    den red (fun z hz d=> stays z
     (fun he=> (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_right _ (Finset.mem_union_left _ he))) (P z) (Az z) d)
    (cleanJet z (fun he=> (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ he)))))
    (cleanMid z (fun he=> (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ he))))))
    (outer U (fun w hw he=> (Finset.mem_sdiff.mp hw).2
     (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ he))))))
 .unfold escapeReserve denominatorReserve at *
  omega
