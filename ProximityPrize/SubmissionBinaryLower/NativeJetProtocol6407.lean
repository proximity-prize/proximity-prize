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
theorem qMu {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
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
def qMv (q:ℕ):udo.CapWitness:=
 ⟨true,398,10923144965,114,289,428036,4089836325,(if q=1 then 15010884138 else 27977935800),0,0⟩
def qMw (q:ℕ):udo.CapWitness:=
 ⟨true,854,10985120877,246,159,428166,8764889335,(if q=1 then 19747913060 else 35114510565),0,0⟩
def qMx (q:ℕ):udo.CapWitness:=
 ⟨true,1081,10654970208,245,132,428193,11098761196,(if q=1 then 21751634252 else 37955014279),0,0⟩
def qMy (q:ℕ):udo.CapWitness:=
 ⟨true,1256,11056467315,238,117,428208,12896738585,(if q=1 then 23951108748 else 41454975203),0,0⟩
def qMz (q:ℕ):udo.CapWitness:=
 ⟨true,1311,10762746007,259,116,428209,13464494321,(if q=1 then 24225143176 else 41719170842),0,0⟩
def qMA (q:ℕ):udo.CapWitness:=
 ⟨true,456,10660903134,305,278,428047,4682476223,(if q=1 then 15341282205 else 28342471779),0,0⟩
def qMB (q:ℕ):udo.CapWitness:=
 ⟨true,1142,10356668644,288,132,428193,11726469965,(if q=1 then 22081041457 else 38299985399),0,0⟩
private theorem aj {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (paid:kzz u₀ u₁ q S P Az):
  YNB u₀ u₁ q S P Az (0x526f1e874dd20000*q-500000000*q):=by
 obtain ⟨Q,qn,qd,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q S P Az (0x52619e72dbac8000*q):=
  SliceTicket.lineOrder Q 4621 17632 (1451336784*q) 19456856179 103860000
   (qMv q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt van deficit
 refine ⟨∅,1,fun _=> S,fun _=> 0x52619e72dbac8000*q,fun _=> Finset.Subset.refl _,?_,fun _=> ticket,?_⟩
 ·exact fun z hz=> Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 ·rw[Fin.sum_univ_one,Finset.card_empty,zero_add];omega
private theorem ak {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (paid:uAZB.uj2 u₀ u₁ q S P Az):
  YNB u₀ u₁ q S P Az (0x526f1e874dd20000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (0x52619e72dbac8000*q):=
  SliceTicket.lineOrder Q 10195 39327 (677126971*q) 42224166473 223200000
   (qMw q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 0x52619e72dbac8000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private theorem al {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (paid:uAn5.uj2 u₀ u₁ q S P Az):
  YNB u₀ u₁ q S P Az (0x526f1e874dd20000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (0x52619e72dbac8000*q):=
  SliceTicket.lineOrder Q 8736 38287 (534729819*q) 40788761877 282780000
   (qMx q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 0x52619e72dbac8000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private theorem am {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (paid:uAZE.uj2 u₀ u₁ q S P Az):
  YNB u₀ u₁ q S P Az (0x526f1e874dd20000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (0x52619e72dbac8000*q):=
  SliceTicket.lineOrder Q 8082 38493 (460169963*q) 41116246573 328680000
   (qMy q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 0x52619e72dbac8000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private theorem ao {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (paid:uAZF.uj2 u₀ u₁ q S P Az):
  YNB u₀ u₁ q S P Az (0x526f1e874dd20000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (0x52619e72dbac8000*q):=
  SliceTicket.lineOrder Q 7967 40784 (440757113*q) 43555578957 343171500
   (qMz q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 0x52619e72dbac8000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private def a7 (q:ℕ):udo.CapWitness:=
 ⟨true,1282,11021874563,244,116,428209,13168013630,(if q=1 then 24187791041 else 41792703991),0,0⟩
private theorem a9 {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (paid:Rate75x533.uj2 u₀ u₁ q S P Az):
  YNB u₀ u₁ q S P Az (0x526f1e874dd20000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (0x52619e72dbac8000*q):=
  SliceTicket.lineOrder Q 7601 39477 (450685686*q) 42021103409 335604500
   (a7 q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 0x52619e72dbac8000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private def a8 (q:ℕ):udo.CapWitness:=
 ⟨true,1330,10964872197,253,114,428211,13656822990,(if q=1 then 24619598035 else 42411915825),0,0⟩
private theorem ab {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (paid:Rate75x534.uj2 u₀ u₁ q S P Az):
  YNB u₀ u₁ q S P Az (0x526f1e874dd20000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (0x52619e72dbac8000*q):=
  SliceTicket.lineOrder Q 7797 40562 (434548939*q) 43345699425 348082000
   (a8 q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 0x52619e72dbac8000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private def ap (q:ℕ):udo.CapWitness:=
 ⟨true,1235,10964950567,242,119,428206,12685540246,(if q=1 then 23648393661 else 40955144855),0,0⟩
private theorem aq {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (paid:Wr72.uj2 u₀ u₁ q S P Az):
  YNB u₀ u₁ q S P Az (0x526f1e874dd20000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (0x52619e72dbac8000*q):=
  SliceTicket.lineOrder Q 7646 38910 (467831399*q) 41461324155 323288000
   (ap q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 0x52619e72dbac8000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private def aw (q:ℕ):udo.CapWitness:=
 ⟨true,1183,10508751000,243,123,428202,12149466109,(if q=1 then 22656119957 else 39238631540),0,0⟩
private theorem aA {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (paid:uAYt.uj2 u₀ u₁ q S P Az):
  YNB u₀ u₁ q S P Az (0x526f1e874dd20000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (0x52619e72dbac8000*q):=
  SliceTicket.lineOrder Q 7379 37706 (488481945*q) 39900532929 309603000
   (aw q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 0x52619e72dbac8000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private def aB (q:ℕ):udo.CapWitness:=
 ⟨true,1221,10838012209,242,120,428205,12540483248,(if q=1 then 23376398305 else 40483681728),0,0⟩
private theorem aC {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (paid:uAZG.uj2 u₀ u₁ q S P Az):
  YNB u₀ u₁ q S P Az (0x526f1e874dd20000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (0x52619e72dbac8000*q):=
  SliceTicket.lineOrder Q 7551 38582 (473245080*q) 40981333379 319585000
   (aB q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 0x52619e72dbac8000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private theorem aD {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (paid:uAY8.uj2 u₀ u₁ q S P Az):
  YNB u₀ u₁ q S P Az (0x526f1e874dd20000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (0x52619e72dbac8000*q):=
  SliceTicket.lineOrder Q 14736 48417 (1267475412*q) 50805943339 118980000
   (qMA q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 0x52619e72dbac8000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private theorem aF {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (paid:uj2 u₀ u₁ q S P Az):
  YNB u₀ u₁ q S P Az (0x526f1e874dd20000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (0x52619e72dbac8000*q):=
  SliceTicket.lineOrder Q 10412 42927 (506088963*q) 46605134641 298800000
   (qMB q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 0x52619e72dbac8000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private theorem aG (t x y:ℕ)
 (plane:1000*t+5000*x+2000*y<=525066000):
 t+2*(x+y)<=525066:=by omega
private theorem aH (wf x y v:ℕ)
 (lo:5242874<=wf) (hv:v<=93013) (ht:v<=wf-5242874)
 (refined:1000*(wf-5242874)+1360*(x+y)<=332187000+1053*v)
 (peak:1000*(wf-5242874)+1334*(x+y)<=423126000):
 wf<=5666000/\x+y<=244500+2*v:=by omega
private theorem aI (wf x y z v:ℕ)
  (lo:5242874<=wf) (hv:v<=93013) (ht:v<=wf-5242874)
  (part:2097152=x+y+z+v)
  (refined:1000*(wf-5242874)+1360*(x+y)<=332187000+1053*v)
  (peak:1000*(wf-5242874)+1334*(x+y)<=423126000)
  (fourth:1000*(wf-5242874)+1317*(x+y)<=320563000+1145*v)
  (low46:1000*(wf-5242874)+1300*(2*x+y)<=317102000+1197*v)
  (pl:wf-5242874+2*(x+y)<=525066)
  (strict:1000*(wf-5242874)+1360*(x+y)<332187001+1053*v):
  (3*wf-8*1048575+1<2*(z*2+v*5))/\
  (wf-5242874+2*(x+y)<525067)/\
  (wf-5242874+2*(x+y)<525067)/\
  (wf-5242874+(x+y)<524288)/\
  (1000*(wf-5242874)+1360*(x+y)<332187001+1053*v):=by
 refine ⟨?_,?_,?_,?_,?_⟩<;>omega
private theorem aJ {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i<=3) (lo:5242874<=f.WF)
  (hv:count f.k 3<=93013) (ht:count f.k 3<=f.WF-5242874)
  (refined:1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)<=
   332187000+1053*count f.k 3)
  (peak:1000*(f.WF-5242874)+1334*(count f.k 0+count f.k 1)<=423126000)
  (fourth:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=320563000+1145*count f.k 3)
  (short:1000*(f.WF-5242874)+1300*(2*count f.k 0+count f.k 1)<=317102000+1197*count f.k 3)
  (short41b:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=316179000+1210*count f.k 3)
  (short63:1000*(f.WF-5242874)+1266*(2*count f.k 0+count f.k 1)<=316571000+1186*count f.k 3)
  (wr72:1000*(f.WF-5242874)+1275*(2*count f.k 0+count f.k 1)<=316277000+1200*count f.k 3)
  (highPeak72:1000*(f.WF-5242874)+1240*(2*count f.k 0+count f.k 1)<=317195000+1170*count f.k 3)
  (extra533:1000000*(f.WF-5242874)+2533044*count f.k 0+1266429*count f.k 1<=316263486080+1198065*count f.k 3)
  (extra534:1000000*(f.WF-5242874)+2546147*count f.k 0+1272982*count f.k 1<=316149223844+1212220*count f.k 3)
  (pl:f.WF-5242874+2*(count f.k 0+count f.k 1)<=525066)
  (strict:1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)<332187001+1053*count f.k 3)
  (save:2097163+11*count f.k 3<=7*(f.WF-5242874)+8*(count f.k 0+count f.k 1) →
   (952193*(f.WF-5242874)+1268493*(count f.k 0+count f.k 1)+86172*(exceptionalCount f+count f.k 3)<=311933000000+1095179*count f.k 3/\
    925454*(f.WF-5242874)+1209496*(count f.k 0+count f.k 1)+32911*(exceptionalCount f+count f.k 3)<=293877000000+1143077*count f.k 3/\
    942799*(f.WF-5242874)+1240555*(count f.k 0+count f.k 1)+63086*(exceptionalCount f+count f.k 3)<=304028000000+1113749*count f.k 3)):
  uc1.charge f<279039->Geometry f/\DerivativeGate f:=by
 intro charge
 have part:=ucg.sum_by_k (Finset.univ:Finset I) f.k kcap (fun _=> 1)
 simp only[Finset.sum_const,smul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at part
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at part
 obtain ⟨det,p₀,p₁,h,derivative⟩:=aI _ _ _ _ _ lo hv ht part refined peak fourth short pl strict
 refine ⟨⟨?_,ubQ.ub2.YTT charge short41b short63 wr72 pl save,p₀,p₁,refined,short,short41b,wr72,highPeak72,short63,fourth,extra533,extra534,h⟩,derivative⟩
 unfold DeterminantGate
 rw[ucg.uAtR f.k kcap]
 exact det
private theorem aK {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i<=3) {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az):
  count f.k 3<=f.WF-5242874:=by
 rw[← (ucg.ueQ d kcap).2.2.2,← d.weight]
 have bound:=d.D.uA9K
 change d.D.n3+2*d.D.nt<=d.D.W_F+1-5242875 at bound
 omega
theorem kEf {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (lower:5242874<=f.WF) (upper:f.WF<5872020)
  (seed:wYZ q f.F<=1902) (height:mixed q f.F<=40*q)
  (charge:uc1.charge f<279039)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (aO: ∀ z∈S,G_val f.WF f.k (Az z)<(if ul9.kOZ f.WF f.k then 80501 else 90001)):
  YNB u₀ u₁ q S P Az (0x526f1e874dd20000*q-500000000*q)\/
   ((∀ z∈S,G_val f.WF f.k (Az z)<80501)/\ResidualWindow f/\Geometry f/\DerivativeGate f/\
    f.WF-5242874+2*(count f.k 0+count f.k 1)<=525066):=by
 have kcap (i:I):f.k i<=3:=
  BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have height':mixed q f.F<=42*q:=by omega
 have ev:(Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f).card +
   3*(three f).card<=279038:=by rw[qMu];omega
 have vCap:(three f).card<=93013:=by omega
 have hdegS (z:K) (hz:z∈S):(P z).natDegree<=wY:=by
  obtain ⟨d⟩:=native z hz;exact d.message ▸ d.D.hPdeg
 have hvanS (z:K) (hz:z∈S):Jsy (ubu f.F z) (P z)=0:=by
  obtain ⟨d⟩:=native z hz;rw[← d.message,← d.contact];unfold ubY.ubN.F;exact d.D.hFvan
 have hmanyS (z:K) (hz:z∈S):1476900<=(Az z).card:=by
  obtain ⟨d⟩:=native z hz;rw[← d.fitSet];exact d.D.hAz_card
 have hagreeS (z:K) (hz:z∈S) (i:I):
   i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=by
  obtain ⟨d⟩:=native z hz;rw[← d.fitSet,d.fullFits,d.message,d.received]
 have hforcedS (z:K) (hz:z∈S):three f ⊆ Az z:=by
  intro i hi;obtain ⟨d⟩:=native z hz;rw[← d.fitSet]
  exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
 have hgapS (z:K) (hz:z∈S):G_val f.WF f.k (Az z)<=90000:=by
  have h:=aO z hz;split at h<;>omega
 have hgap0 (z:K) (hz:z∈S):0<=G_val f.WF f.k (Az z):=by
  obtain ⟨d⟩:=native z hz
  rw[← d.fitSet,← d.weight,← d.orders,gap_native]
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
 have vn:=aK f kcap d
 rcases kzE hq f lower upper.le height' kcap vCap vn S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgapS with paid|⟨coarseW,coarseP⟩
 ·exact Or.inl (aj hq paid)
 rcases uAZB.usB hq f lower coarseW height' kcap vn coarseP ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid|refined
 ·exact Or.inl (ak hq paid)
 rcases uAY8.usB hq f lower coarseW height' kcap vn coarseP ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid|peak
 ·exact Or.inl (aD hq paid)
 have v3:count f.k 3<=93013:=vCap
 obtain ⟨hw,aN⟩:=aH _ _ _ _ lower v3 vn refined peak
 rcases uAn5.usB hq f lower hw height' kcap vn aN ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid|fourth
 ·exact Or.inl (al hq paid)
 rcases uAZE.usB hq f lower hw height' kcap vn aN ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid|short
 ·exact Or.inl (am hq paid)
 have closed (z:K) (hz:z∈S):G_val f.WF f.k (Az z)<80501:=by
  have hg:=aO z hz
  by_cases hw44:ul9.kOZ f.WF f.k
  ·simpa only [if_pos hw44] using hg
  by_contra! h
  have fit: ∀ i,f.k i=3->i∈Az z:=fun i hi=>
   hforcedS z hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
  have room:=ul9.u2k f.WF lower f.k kcap (Az z) (hmanyS z hz) fit h
  change 316901+2*count f.k 3<=f.WF-5242874 +
   4*count f.k 0+2*count f.k 1 at room
  apply hw44
  constructor
  ·clear * - room short
   omega
  ·change 1000*(f.WF-5242874)+1300*(2*count f.k 0+count f.k 1)<=317102000+1197*count f.k 3
   clear * - short
   omega
 have hgapS_closed (z:K) (hz:z∈S):G_val f.WF f.k (Az z)<=80500:=by
  have:=closed z hz;omega
 have strict:1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)<332187001+1053*count f.k 3:=by
  clear * - refined
  omega
 rcases uAZF.usB hq f lower hw height' kcap vn aN ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS_closed with paid|short41b
 ·exact Or.inl (ao hq paid)
 rcases Rate75x533.usB hq f lower hw height' kcap vn aN ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS_closed with paid|extra533
 ·exact Or.inl (a9 hq paid)
 rcases Rate75x534.usB hq f lower hw height' kcap vn aN ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS_closed with paid|extra534
 ·exact Or.inl (ab hq paid)
 rcases Wr72.usB hq f lower hw height' kcap vn aN ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS_closed with paid|wr72
 ·exact Or.inl (aq hq paid)
 rcases uAYt.usB hq f lower hw height' kcap vn aN ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS_closed with paid|highPeak72
 ·exact Or.inl (aA hq paid)
 rcases uAZG.usB hq f lower hw height' kcap vn aN ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS_closed with paid|short63
 ·exact Or.inl (aC hq paid)
 rcases usB hq f lower hw height' kcap vn aN ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid|plane52
 ·exact Or.inl (aF hq paid)
 have pl:f.WF-5242874+2*(count f.k 0+count f.k 1)<=525066:=
  aG _ _ _ plane52
 have window:ResidualWindow f:=⟨lower,upper,hw.trans (by decide),seed,height',charge,height⟩
 by_cases save:2097163+11*count f.k 3<=7*(f.WF-5242874)+8*(count f.k 0+count f.k 1) →
   (952193*(f.WF-5242874)+1268493*(count f.k 0+count f.k 1)+86172*(exceptionalCount f+count f.k 3)<=311933000000+1095179*count f.k 3/\
    925454*(f.WF-5242874)+1209496*(count f.k 0+count f.k 1)+32911*(exceptionalCount f+count f.k 3)<=293877000000+1143077*count f.k 3/\
    942799*(f.WF-5242874)+1240555*(count f.k 0+count f.k 1)+63086*(exceptionalCount f+count f.k 3)<=304028000000+1113749*count f.k 3)
 ·have geom:=aJ f kcap lower v3 vn refined peak fourth short short41b short63 wr72 highPeak72 extra533 extra534 pl strict save charge
  exact Or.inr ⟨closed,window,geom.1,geom.2,pl⟩
 obtain ⟨up,more⟩:=not_imp.mp save
 obtain ⟨A0,n,parts,bill,sub,cov,tickets,tot⟩:=K6D hq window pl fourth native closed kcap up more
 refine Or.inl ⟨A0,n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT VSY YQG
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
def kEd (D:ubN):Prop:=
 1000000*((D.W_F:ℤ)-5242874)+2416768*(D.n0:ℤ)+1208279*(D.n1:ℤ)-
  1107703*(D.n3:ℤ)-74453*((uby.denominator (D.gj 2)).natDegree:ℤ)+
   33295*(ucu.nativeExceptional D:ℤ)<294127000000
def unx {D:ubN} (s:ubh D):Prop:=ubQ.uqd s/\kEd D
open ubQ in
def upe {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (P:K->K[X]) (Az:K->Finset I)
  (test: ∀ {D:ubN},ubh D->Prop) (z:K):Prop:=
 ∃ d:NativeAt f z (P z) (Az z),∃ s:ubh d.D,test s
open ubQ in
def qMC:Prop:=
 ∀ {u₀ u₁:I->K} {q:ℕ},q=1\/q=2-> ∀ f:Model u₀ u₁ q,ResidualWindow f →
  ∀ (P:K->K[X]) (Az:K->Finset I) (V:Finset K),1000<=V.card →
   (∀ z∈V,upe f P Az (@unx) z)-> ∀ z,¬ upe f P Az (@ui1) z
open ubQ in
def kEg:Prop:=
 ∀ {u:I->K} (f:Model u (fun _=>0) 1) (U:Finset K) (P:K->K[X]) (Az:K->Finset I),
  5242874<=f.WF->(∀z y,ubu f.F z=ubu f.F y)->21000000000<U.card →
  (∀z∈U,G_val f.WF f.k (Az z)<80501) →
  (∀z∈U,∃d:NativeAt f z (P z) (Az z),∃s:ubh d.D,
   (∀i,d.D.k i<=3)/\(unx s\/ui1 s)) →
  (U.image P).card<8000000000000001
def qMD (q:ℕ):udo.CapWitness:=
 ⟨true,86,530875121,610,1338,426987,880311554,(if q=1 then 1409089523 else 2379081496),0,0⟩
private theorem aL (n:ℕ) (A B C D:ℤ):
  6*(∑ j∈Finset.range n,(A-B*j)*(C-D*j))=
   6*n*A*C-3*n*(n-1)*(A*D+B*C)+n*(n-1)*(2*n-1)*B*D:=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw[Finset.sum_range_succ,mul_add,ih]
  push_cast
  ring
private theorem ai (n A B C D:ℕ) (hB: ∀ j< n,B*j<=A) (hD: ∀ j< n,D*j<=C):
  6*((∑ j∈Finset.range n,(A-B*j)*(C-D*j):ℕ):ℤ)=
   6*n*A*C-3*n*(n-1)*(A*D+B*C)+n*(n-1)*(2*n-1)*B*D:=by
 have eq:((∑ j∈Finset.range n,(A-B*j)*(C-D*j):ℕ):ℤ)=
   ∑ j∈Finset.range n,((A:ℤ)-B*j)*((C:ℤ)-D*j):=by
  rw[Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have jn:=Finset.mem_range.mp hj
  rw[Nat.cast_mul,Nat.cast_sub (hB j jn),Nat.cast_sub (hD j jn),Nat.cast_mul,Nat.cast_mul]
 rw[eq,aL]
private theorem aM (q:ℕ) (hq:q=1\/q=2):
  Fintype.card (uwO.kIe (fun _:I=> 3412) q (11346755*q))<
   Fintype.card (utQ.Columns 1048575 q 5060013059 (11346755*q) 4825):=by
 rw[uwO.kIq,utQ.kIo]
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryIRSProfile.card_index]
 have qe (j:ℕ) (h:j<=4825):q*j<=11346755*q:=by rw[mul_comm 11346755];exact Nat.mul_le_mul_left q (h.trans (by omega))
 have early (j:ℕ) (h:j< 3412):q*j<=11346755*q:=qe j (h.le.trans (by omega))
 have w (j:ℕ) (h:j< 4826):1048575*j<=5060013059:=by omega
 have hc:=ai 4826 5060013060 1048575 (11346755*q+1) q
  (fun j hj=> (w j hj).trans (Nat.le_succ _)) (fun j hj=> (qe j (by omega)).trans (Nat.le_succ _))
 have ho:=ai 3412 3412 1 (11346755*q+1) q
  (by intro j hj;simpa using hj.le) (fun j hj=> (early j hj).trans (Nat.le_succ _))
 have cols (j:ℕ) (hj:j∈Finset.range 4826):
   (5060013060-1048575*j)*(11346755*q+1-q*j)=(5060013059-1048575*j+1)*(11346755*q-q*j+1):=by
  have h:=Finset.mem_range.mp hj
  have hh:=w j h
  have qq:=qe j (by omega)
  rw[show 5060013060-1048575*j=5060013059-1048575*j+1 by omega,
    show 11346755*q+1-q*j=11346755*q-q*j+1 by omega]
 have orders (j:ℕ) (hj:j∈Finset.range 3412):
   (3412-1*j)*(11346755*q+1-q*j)=(3412-j)*(11346755*q-q*j+1):=by
  have e:=early j (Finset.mem_range.mp hj)
  rw[one_mul,show 11346755*q+1-q*j=11346755*q-q*j+1 by omega]
 rw[Finset.sum_congr rfl cols] at hc
 rw[Finset.sum_congr rfl orders] at ho
 apply (Int.ofNat_lt).mp
 rw[Nat.cast_mul]
 generalize (↑(∑ j∈Finset.range 4826,(5060013059-1048575*j+1)*(11346755*q-q*j+1)):ℤ)=v at hc ⊢
 generalize (↑(∑ j∈Finset.range 3412,(3412-j)*(11346755*q-q*j+1)):ℤ)=u at ho ⊢
 rcases hq with rfl|rfl<;>norm_num at hc ho ⊢<;>omega
theorem qME {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (pd: ∀ z∈S,(P z).natDegree<=wY) (pa: ∀ z∈S,1483005<=(Az z).card)
  (fits: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i):
  YNB u₀ u₁ q S P Az (0x2386f26fc10000*q):=by
 classical
 have qw:q*4825<=11346755*q:=by omega
 have fee:Fintype.card (uwO.kIe (fun _:I=> 3412) q (11346755*q))+
   (∅ :Finset I).card*(∑ l:Fin 0,(0-l.val))*(2*(11346755*q+1)+0*(4825+1)) <
   Fintype.card (utQ.Columns wY q 5060013059 (11346755*q) 4825):=by
  rw[show wY=1048575 from rfl]
  simpa only [Finset.card_empty,zero_mul,add_zero] using aM q hq
 let y:=ubx.linePow u₀ u₁ q
 obtain ⟨G,Gn,Gd,Gz,Gspace,Gwt,Gord,_⟩:=
  uwO.interpolate (w:=wY) (q:=q) (W:=5060013059) (T:=11346755*q) (d:=4825) (s:=0) (H:=0)
   BinaryIRSProfile.domain y (ubx.ugF _ _ _)
   (fun _=> 3412) (∅ :Finset I) (fun _=> 1)
   (by simp) (by simp) (by norm_num [wY]) qw (by norm_num) (by simp) fee
 have roots (z:K) (hz:z∈S):BCHKSSubstitutionVanish.triEval G z (P z)=0:=by
  refine uAQS.capture BinaryIRSProfile.domain y G z (P z) 3412 0 5060013059
   (Az z) ∅ ∅ (by simp) (fun _=> 1) ?_ ?_ (by simp) (by simp) (Gspace z (P z) (pd z hz)) ?_
  ·intro i hi
   rw[show (y i).eval z=u₀ i+z^q*u₁ i from ubx.udz ..]
   exact fits z hz i hi
  ·simpa only [ite_self,Nat.mul_zero,Nat.add_zero] using Gord
  ·simp only[zero_mul,add_zero]
   exact (by norm_num:5060013059< 3412*1483005).trans_le (Nat.mul_le_mul_left _ (pa z hz))
 have deficit (z:K) (hz:z∈S):
   (ucT.Weighted.ubm G wY:ℤ) -
    (∑ i∈Az z,(ucV.lineOrd G (BinaryIRSProfile.domain i) (y i):ℤ)) +
    2*(1706:ℤ)*((Az z).card-(A:ℤ))<=21922099:=by
  have lo (i:I):3412<=ucV.lineOrd G (BinaryIRSProfile.domain i) (y i):=
   (ucV.YQC Gn _ _ _).mp (Gord i)
  have hsum:((Az z).card:ℤ)*3412<= ∑ i∈Az z,(ucV.lineOrd G (BinaryIRSProfile.domain i) (y i):ℤ):=by
   calc
    ((Az z).card:ℤ)*3412 = ∑ _i∈Az z,(3412:ℤ):=by simp
    _<=_:=Finset.sum_le_sum fun i _=>by exact_mod_cast lo i
  have hA:(A:ℤ)=1476900:=by decide
  omega
 have ticket:SliceTicket u₀ u₁ q S P Az (0x2386f26fc10000*q):=
  SliceTicket.lineOrder G 1706 4825 (11346755*q) 5060013059 21922099
   (qMD q) (by rcases hq with rfl|rfl<;>decide +kernel) Gn Gd Gz Gwt roots deficit
 refine ⟨∅,1,fun _=> S,fun _=> 0x2386f26fc10000*q,fun _=> Finset.Subset.refl _,?_,fun _=> ticket,?_⟩
 ·exact fun z hz=> Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 ·rw[Fin.sum_univ_one,Finset.card_empty,zero_add]
open ubQ in
def kEe:Prop:=qMC/\kEg/\
 ∀ {u₀ u₁:I->K} {q:ℕ},q=1\/q=2-> ∀ f:Model u₀ u₁ q,ResidualWindow f →
  ∀ (S:Finset K) (P:K->K[X]) (Az:K->Finset I),
   (∀ z∈S,Nonempty (NativeAt f z (P z) (Az z))) →
   (∀ z∈S,G_val f.WF f.k (Az z)<80501) →
  (∃nn:ℕ,∀ z∈S,∀ d:NativeAt f z (P z) (Az z),(denominator (d.D.gj 2)).natDegree=nn) →
  (∀z∈S,ufs u₀ u₁ (Az z)) →
  ∀ W:Finset K,W ⊆ S->0x2386f26fc10000<=W.card →
  ∀ cap:ℕ,(((∀ z∈W,upe f P Az (@unx) z)/\cap=0x52480a16394a8000)\/
   ((∀ z∈W,upe f P Az (@ui1) z)/\cap=0x52480a16394a8000)) →
  YNB u₀ u₁ q W P Az (cap*q)
end
section
def kEh:Prop:=
 ∀ {u₀ u₁:I->K} {q:ℕ},q=1\/q=2-> ∀ f:Model u₀ u₁ q,
  ResidualWindow f->ujF.Geometry f->ujF.DerivativeGate f →
  (f.WF-5242874+2*(ucg.count f.k 0+ucg.count f.k 1)<=525066) →
  ∀ (S:Finset K) (P:K->K[X]) (Az:K->Finset I),
   (∀ z∈S,Nonempty (NativeAt f z (P z) (Az z))) →
   (∀ z∈S,G_val f.WF f.k (Az z)<80501) →
  (428600<=f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1 →
    ∀ z∈S,G_val f.WF f.k (Az z)+(((Az z).card-1476900:ℕ):ℤ)<((if 540000<=f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1 then (41600-((min 8300 (3*((f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1)-540000)/10):ℕ):ℤ)-(ucg.count f.k 3:ℤ)/204) else (54600-(ucg.count f.k 3:ℤ)/40-((min 16800 (((f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1)-428600)/5):ℕ):ℤ)))-(ucg.count f.k 3:ℤ)/3)) →
   (∀ z∈S,2*(f.WF:ℤ)-6*wY+2< u3U.density f.k (Az z)) →
   ∀ z∈S,∀ d:NativeAt f z (P z) (Az z),LowRepresentative d →
    ∀ s:ubh d.D,
     (d.D.gj 1≠0-> ∃ p qWr r:K[X],qWr≠0/\
      p^2=(d.D.gj 2*d.D.gj 0).derivative/\qWr^2=(d.D.gj 2*d.D.gj 1).derivative/\
      r^2=(d.D.gj 1*d.D.gj 0).derivative) →
     ∀ den:K[X][X],YNG ((f.F.coeff 1).coeff 4) den →
     (∀ z∈S,∀ d:NativeAt f z (P z) (Az z),
      (denominator (d.D.gj 2)).natDegree=den.natDegree) →
     Y0b f z->YQT f z->uiU.Ready f S →
     YNB u₀ u₁ q S P Az (0x526f1e874dd20000*q-500000000*q-VSY q-YQG q)\/
      unx s\/ubQ.ui1 s
def kEc:Prop:=kEh/\kEe
private theorem widen {u₀ u₁:I->K} {q:ℕ} {S E:Finset K}
  {P:K->K[X]} {Az:K->Finset I} {cap total:ℕ}
  (p:YNB u₀ u₁ q (S\E) P Az cap)
  (r:E.card+cap<=total):YNB u₀ u₁ q S P Az total:=by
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
open ubQ in
theorem qMF (core:kEc)
  {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2) (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (aN:(∃nn:ℕ,∀ z∈S,∀ d:NativeAt f z (P z) (Az z),(denominator (d.D.gj 2)).natDegree=nn))
  (bad:∀z∈S,ufs u₀ u₁ (Az z))
  (W:Finset K) (sub:W ⊆ S)
  (aO:YNB u₀ u₁ q (S \ W) P Az (0x2386f26fc10000*q))
  (each: ∀ z∈W,
   YNB u₀ u₁ q S P Az (0x526f1e874dd20000*q-500000000*q-VSY q-YQG q)\/
   upe f P Az (@unx) z\/upe f P Az (@ui1) z):
  YNB u₀ u₁ q S P Az (0x526f1e874dd20000*q-500000000*q-VSY q-YQG q):=by
 classical
 by_contra notpaid
 let V:=W.filter (upe f P Az (@unx))
 have sw:V ⊆ W:=Finset.filter_subset _ _
 have val (J:Finset K) (inc:J ⊆ W) (cap:ℕ)
   (cases:((∀z∈J,upe f P Az (@unx) z)/\cap=0x52480a16394a8000)\/
    ((∀z∈J,upe f P Az (@ui1) z)/\cap=0x52480a16394a8000)):
   YNB u₀ u₁ q J P Az (cap*q):=by
  by_cases large:0x2386f26fc10000<=J.card
  ·exact core.2.2.2 hq f window S P Az native gap aN bad J (inc.trans sub) large cap cases
  apply uwE
  rcases cases with ⟨_,rfl⟩|⟨_,rfl⟩<;>omega
 have b:=val V sw 0x52480a16394a8000 (.inl ⟨fun _ hz=> (Finset.mem_filter.mp hz).2,rfl⟩)
 have size:=Finset.card_sdiff_add_card_eq_card sw
 have av: ∀ z∈W \ V,upe f P Az (@ui1) z:=by
  intro z hz
  obtain ⟨inc,exc⟩:=Finset.mem_sdiff.mp hz
  exact ((each z inc).resolve_left notpaid).resolve_left
   (fun p=> exc (Finset.mem_filter.mpr ⟨inc,p⟩))
 have c:=val (W \ V) Finset.sdiff_subset 0x52480a16394a8000 (.inr ⟨av,rfl⟩)
 apply notpaid
 have payW:YNB u₀ u₁ q W P Az (0x52480a16394a8000*q+1000*q):=by
  by_cases large:1000<=V.card
  ·have gs: ∀z∈V,upe f P Az (@unx) z:=fun _ hz=> (Finset.mem_filter.mp hz).2
   have empty:W \ V = ∅ :=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    exact fun z hz=> core.2.1 hq f window P Az V large gs z (av z hz)
   exact JQG sw b (uwE (by rw[empty,Finset.card_empty];omega))
  ·rw[Nat.add_comm]
   exact JQG sw (uwE (by omega)) c
 apply widen (E:=∅) (cap:=0x52480a16394a8000*q+1000*q+0x2386f26fc10000*q)
 ·rw[Finset.sdiff_empty]
  exact JQG sub payW aO
 ·rw[Finset.card_empty]
  unfold VSY YQG
  omega
open ubQ in
theorem qMG {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  {P:K->K[X]} {Az:K->Finset I} {z:K} (d:NativeAt f z (P z) (Az z))
  (s:ubh d.D) {p:Prop} (aN:p\/unx s\/ui1 s):
  p\/upe f P Az (@unx) z\/upe f P Az (@ui1) z:=by
 rcases aN with h|h|h
 ·exact .inl h
 ·exact .inr (.inl ⟨d,s,h⟩)
 ·exact .inr (.inr ⟨d,s,h⟩)
theorem kEi {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az)
  (deriv:ujF.DerivativeGate f)
  (gap:G_val f.WF f.k Az<80501):
  2*(f.WF:ℤ)-6*wY+2< u3U.density f.k Az:=by
 have cap (i:I):f.k i<=3:=
  BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have counts:=ucg.ueQ d cap
 have a3:=ucg.u7M d cap
 unfold ujF.DerivativeGate at deriv
 rw[←d.weight,←counts.1,←counts.2.1] at deriv
 rw[←d.fitSet,←d.weight,←d.orders,gap_native] at gap
 rw[←d.fitSet,←d.weight,←d.orders]
 have de:u3U.density d.D.k d.D.Az =
   (d.D.a1:ℤ)+2*d.D.a2+4*d.D.a3+d.D.n2+2*d.D.n3:=by
  have one (i:I):min (d.D.k i) 3=1↔d.D.k i=1:=by omega
  have two (i:I):min (d.D.k i) 3=2↔d.D.k i=2:=by omega
  have three (i:I):min (d.D.k i) 3=3↔3<=d.D.k i:=by omega
  unfold u3U.density BinaryLargeGap.fittedCount u9O.count
   ubN.a1 ubN.a2 ubN.a3 ubN.n2 ubN.n3
  simp only[one,two,three]
 rw[de]
 have ns:=d.D.n_sum_eq_N
 have az:=d.D.u9z
 have many:=d.D.hAz_card
 change 1476900<=d.D.Az.card at many
 change d.D.n0+d.D.n1+d.D.n2+d.D.n3=2097152 at ns
 push_cast at gap
 norm_num[wY]
 omega
theorem kEj (core:kEc)
  {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2) (f:Model u₀ u₁ q)
  (lower:5242874<=f.WF) (upper:f.WF<5872020)
  (seed:wYZ q f.F<=1902) (height:ucK.mixed q f.F<=40*q)
  (charge:uc1.charge f<279039)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (bad: ∀ z∈S,ufs u₀ u₁ (Az z))
  (aP: ∀ z∈S,G_val f.WF f.k (Az z)<(if ul9.kOZ f.WF f.k then 80501 else 90001))
  (aO:428600<=f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1 →
   ∀ z∈S,G_val f.WF f.k (Az z)+(((Az z).card-1476900:ℕ):ℤ)<((if 540000<=f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1 then (41600-((min 8300 (3*((f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1)-540000)/10):ℕ):ℤ)-(ucg.count f.k 3:ℤ)/204) else (54600-(ucg.count f.k 3:ℤ)/40-((min 16800 (((f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1)-428600)/5):ℕ):ℤ)))-(ucg.count f.k 3:ℤ)/3)):
  YNB u₀ u₁ q S P Az (0x526f1e874dd20000*q-500000000*q):=by
 classical
 rcases kEf hq f lower upper seed height charge S P Az native aP with paid|⟨gap,window,geometry,derivativeGate,plane⟩
 ·exact paid
 have dense (z:K) (hz:z∈S):=kEi (Classical.choice (native z hz)) derivativeGate (gap z hz)
 let D (z:K) (hz:z∈S):=Classical.choice (native z hz)
 have pd (z:K) (hz:z∈S):(P z).natDegree<=wY:=by
  rw[←(D z hz).message]
  exact (D z hz).D.hPdeg
 have agree (z:K) (hz:z∈S) (i:I) (hi:i∈Az z):
   (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=by
  rw[←(D z hz).message,←(D z hz).received i]
  apply ((D z hz).fullFits i).mp
  rwa [(D z hz).fitSet]
 obtain ⟨EE,escapeLoss,avoids⟩:=YK1 hq f window.seed window.upper S P Az D geometry.determinant gap pd agree bad
 have WFhi:f.WF<=5666000:=window.weightCap
 have aN:ucK.mixed q f.F<106*q:=window.height.trans_lt (by omega)
 obtain ⟨den,ED,red,denLoss,stays⟩:=YRh f WFhi aN
 obtain ⟨EJ,jetLoss,cleanJet⟩:=YJW f aN.le
 obtain ⟨EM,midLoss,cleanMid⟩:=YRk f aN.le
 obtain ⟨EO,outerLoss,outer⟩:=uiU.ready f WFhi window.height
 let E:=EE∪(ED∪(EJ∪(EM∪EO)))
 have loss:E.card<=VSY q+YQG q:=by
  have c:=Finset.card_union_le EE (ED∪(EJ∪(EM∪EO)))
  have c1:=Finset.card_union_le ED (EJ∪(EM∪EO))
  have c2:=Finset.card_union_le EJ (EM∪EO)
  have c3:=Finset.card_union_le EM EO
  change E.card<=_ at c
  unfold VSY YQG at *
  omega
 let U:=S\E
 have back (z:K) (h:z∈U):z∈S:=(Finset.mem_sdiff.mp h).1
 have room:VSY q+YQG q<=0x526f1e874dd20000*q-500000000*q:=by
  unfold VSY YQG
  omega
 apply widen (E:=E) (cap:=0x526f1e874dd20000*q-500000000*q-VSY q-YQG q)
 ·let W:=U.filter fun z=> (Az z).card<1483005
  have sw:W ⊆ U:=Finset.filter_subset _ _
  apply qMF core hq f window U P Az (fun z hz=> native z (back z hz))
   (fun z hz=> gap z (back z hz))
   ⟨den.natDegree,fun z hz d=> stays z
     (fun he=> (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_right _ (Finset.mem_union_left _ he))) (P z) (Az z) d⟩
   (fun z hz=>bad z (back z hz)) W sw
  ·have all (z:K) (hz:z∈ U \ W):1483005<=(Az z).card:=by
    obtain ⟨inc,exc⟩:=Finset.mem_sdiff.mp hz
    exact Nat.le_of_not_gt (fun lt=> exc (Finset.mem_filter.mpr ⟨inc,lt⟩))
   exact qME hq (U \ W) P Az
    (fun z hz=> pd z (back z (Finset.mem_sdiff.mp hz).1)) all
    (fun z hz=> agree z (back z (Finset.mem_sdiff.mp hz).1))
  ·intro z hzW
   obtain ⟨h,sz⟩:=Finset.mem_filter.mp hzW
   have zS:=back z h
   let r:=D z zS
   have rLow:=YOm window r sz (gap z zS) (dense z zS)
   have dt:3*r.D.W_F-8*wY+1<2*(∑ i:I,ubN.kuU (r.D.k i)):=by
    rw[r.weight,r.orders]
    exact geometry.determinant
   have ft:2*r.D.W_F-6*wY+2<∑ i∈r.D.Az,2*r.D.k i:=
    YJL r.D (r.weight.symm ▸ window.upper)
     (by rw[r.weight,r.orders,r.fitSet];exact gap z zS)
   obtain ⟨s⟩:=(YOn r.D dt ft).resolve_left
    (avoids z zS (fun he=> (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ he)))
   have cap (i:I):f.k i<=3:=r.orders ▸ rLow.orderCap i
   have cs:=ucg.ueQ r cap
   have affineLoad:r.D.W_F+1-5*wY+2*(r.D.n0+r.D.n1)<525067:=by
    rw[r.weight,cs.1,cs.2.1]
    have pl:=geometry.plane
    norm_num[wY]
    omega
   apply qMG r s
   exact core.1 hq f window geometry derivativeGate plane U P Az (fun z hz=> native z (back z hz))
    (fun z hz=> gap z (back z hz))
    (fun wide z hz=> aO wide z (back z hz))
    (fun z hz=> dense z (back z hz)) z h r rLow s
    (fun bn=> ubQ.ks8 bn affineLoad)
    den red (fun z hz d=> stays z
     (fun he=> (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_right _ (Finset.mem_union_left _ he))) (P z) (Az z) d)
    (cleanJet z (fun he=> (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ he)))))
    (cleanMid z (fun he=> (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ he))))))
    (outer U (fun w hw he=> (Finset.mem_sdiff.mp hw).2
     (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ he))))))
 ·unfold VSY YQG at *
  omega
