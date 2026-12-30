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
open ucu (VF)
open udD (VJ)
open ubi ubw ucZ ucK
open udj (regular three)
open ucg (count HRn)
open ujF (Geometry CLg)
open ueX
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 16000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem RoN {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):
  (Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card+3*(three f).card=
  uc1.charge f:=by
 unfold uc1.charge
 have eq:(Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f)=
   uc1.BO0 f:=by
  ext i
  simp only[uc1.BO0,regular,Finset.mem_filter,Finset.mem_univ,true_and]
  tauto
 rw[eq]
 rfl
def Rof (q:ℕ):udo.AQc:=
 ⟨true,382,10929767550,114,301,427784,4223439626,(if q=1 then 15151110024 else 28191585944),0,0⟩
def Sii (q:ℕ):udo.AQc:=
 ⟨true,833,11042489658,245,162,427923,9055371707,(if q=1 then 20095764213 else 35664971775),0,0⟩
def SFy (q:ℕ):udo.AQc:=
 ⟨true,1055,10797663698,242,134,427951,11465760930,(if q=1 then 22261327476 else 38790900937),0,0⟩
def SlX (q:ℕ):udo.AQc:=
 ⟨true,1229,11055483369,239,119,427966,13366404889,(if q=1 then 24419791106 else 42157507088),0,0⟩
def SlW (q:ℕ):udo.AQc:=
 ⟨true,1278,10814086216,258,118,427967,13888891409,(if q=1 then 24700880473 else 42458446966),0,0⟩
def Sdg (q:ℕ):udo.AQc:=
 ⟨true,446,10830637341,302,283,427802,4850020480,(if q=1 then 15678560669 else 28933257152),0,0⟩
def Sdw (q:ℕ):udo.AQc:=
 ⟨true,1088,10969338579,272,135,427950,12023033194,(if q=1 then 22990274621 else 39970170141),0,0⟩
private theorem LI {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (RA:Msn Kc Kl q S P Az):
  AFe Kc Kl q S P Az (5940000000000000000*q-500000000*q):=by
 obtain ⟨Q,qn,qd,ht,wt,van,AsM⟩:=RA
 have AOE:AaN Kc Kl q S P Az (5936200000000000000*q):=
  AaN.lineOrder Q 4622 17633 (1405425371*q) 19468726579 107205446
   (Rof q) (by rcases hq with rfl|rfl<;>decide+kernel) qn qd ht wt van AsM
 refine ⟨∅,1,fun _=>S,fun _=>5936200000000000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>AOE,?_⟩
 .exact fun z hz=>Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 .rw[Fin.sum_univ_one,Finset.card_empty,zero_add];omega
private theorem Ln {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (RA:uAZB.uj2 Kc Kl q S P Az):
  AFe Kc Kl q S P Az (5940000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,ZJ,ht,wt,van,AsM⟩:=RA
 have AOE:AaN Kc Kl q (S \ E) P Az (5936200000000000000*q):=
  AaN.lineOrder Q 10198 39340 (655403434*q) 42272070755 230482419
   (Sii q) (by rcases hq with rfl|rfl<;>decide+kernel) qn qd ht wt
   (fun z hz=>van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=>AsM z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=>S \ E,fun _=>5936200000000000000*q,fun _=>Finset.sdiff_subset,?_,fun _=>AOE,?_⟩
 .intro z hz
  by_cases he:z∈E
  .exact Finset.mem_union_left _ he
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 .rw[Fin.sum_univ_one];omega
private theorem LL {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (RA:uAn5.uj2 Kc Kl q S P Az):
  AFe Kc Kl q S P Az (5940000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,ZJ,ht,wt,van,AsM⟩:=RA
 have AOE:AaN Kc Kl q (S \ E) P Az (5936200000000000000*q):=
  AaN.lineOrder Q 8738 38297 (517611342*q) 40828704653 291981557
   (SFy q) (by rcases hq with rfl|rfl<;>decide+kernel) qn qd ht wt
   (fun z hz=>van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=>AsM z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=>S \ E,fun _=>5936200000000000000*q,fun _=>Finset.sdiff_subset,?_,fun _=>AOE,?_⟩
 .intro z hz
  by_cases he:z∈E
  .exact Finset.mem_union_left _ he
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 .rw[Fin.sum_univ_one];omega
private theorem Ls {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (RA:uAZE.uj2 Kc Kl q S P Az):
  AFe Kc Kl q S P Az (5940000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,ZJ,ht,wt,van,AsM⟩:=RA
 have AOE:AaN Kc Kl q (S \ E) P Az (5936200000000000000*q):=
  AaN.lineOrder Q 8110 38628 (443997721*q) 41285532731 340474835
   (SlX q) (by rcases hq with rfl|rfl<;>decide+kernel) qn qd ht wt
   (fun z hz=>van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=>AsM z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=>S \ E,fun _=>5936200000000000000*q,fun _=>Finset.sdiff_subset,?_,fun _=>AOE,?_⟩
 .intro z hz
  by_cases he:z∈E
  .exact Finset.mem_union_left _ he
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 .rw[Fin.sum_univ_one];omega
private theorem Lo {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (RA:uAZF.uj2 Kc Kl q S P Az):
  AFe Kc Kl q S P Az (5940000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,ZJ,ht,wt,van,AsM⟩:=RA
 have AOE:AaN Kc Kl q (S \ E) P Az (5936200000000000000*q):=
  AaN.lineOrder Q 7971 40797 (427286597*q) 43594412471 353803422
   (SlW q) (by rcases hq with rfl|rfl<;>decide+kernel) qn qd ht wt
   (fun z hz=>van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=>AsM z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=>S \ E,fun _=>5936200000000000000*q,fun _=>Finset.sdiff_subset,?_,fun _=>AOE,?_⟩
 .intro z hz
  by_cases he:z∈E
  .exact Finset.mem_union_left _ he
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 .rw[Fin.sum_univ_one];omega
private theorem K8 {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (RA:uAZK9.uj2 Kc Kl q S P Az):
  AFe Kc Kl q S P Az (5940000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,ZJ,ht,wt,van,AsM⟩:=RA
 have AOE:AaN Kc Kl q (S \ E) P Az (5936200000000000000*q):=
  AaN.lineOrder Q 7644 39968 (425000031*q) 42722656991 355712284
   (uAZK9.BL9 q) (by rcases hq with rfl|rfl<;>decide+kernel) qn qd ht wt
   (fun z hz=>van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=>AsM z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=>S \ E,fun _=>5936200000000000000*q,fun _=>Finset.sdiff_subset,?_,fun _=>AOE,?_⟩
 .intro z hz
  by_cases he:z∈E
  .exact Finset.mem_union_left _ he
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 .rw[Fin.sum_univ_one];omega
private def M5 (q:ℕ):udo.AQc:=
 ⟨true,1206,11038920823,241,121,427964,13108125664,(if q=1 then 24144949335 else 41736963700),0,0⟩
private theorem Lw {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (RA:Wr72.uj2 Kc Kl q S P Az):
  AFe Kc Kl q S P Az (5940000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,ZJ,ht,wt,van,AsM⟩:=RA
 have AOE:AaN Kc Kl q (S \ E) P Az (5936200000000000000*q):=
  AaN.lineOrder Q 7662 38985 (452746516*q) 41568656453 333884862
   (M5 q) (by rcases hq with rfl|rfl<;>decide+kernel) qn qd ht wt
   (fun z hz=>van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=>AsM z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=>S \ E,fun _=>5936200000000000000*q,fun _=>Finset.sdiff_subset,?_,fun _=>AOE,?_⟩
 .intro z hz
  by_cases he:z∈E
  .exact Finset.mem_union_left _ he
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 .rw[Fin.sum_univ_one];omega
private def LC (q:ℕ):udo.AQc:=
 ⟨true,1153,10733643367,240,125,427960,12535610519,(if q=1 then 23267156734 else 40267633557),0,0⟩
private theorem LP {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (RA:uAYt.uj2 Kc Kl q S P Az):
  AFe Kc Kl q S P Az (5940000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,ZJ,ht,wt,van,AsM⟩:=RA
 have AOE:AaN Kc Kl q (S \ E) P Az (5936200000000000000*q):=
  AaN.lineOrder Q 7483 37999 (473431176*q) 40251257915 319277918
   (LC q) (by rcases hq with rfl|rfl<;>decide+kernel) qn qd ht wt
   (fun z hz=>van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=>AsM z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=>S \ E,fun _=>5936200000000000000*q,fun _=>Finset.sdiff_subset,?_,fun _=>AOE,?_⟩
 .intro z hz
  by_cases he:z∈E
  .exact Finset.mem_union_left _ he
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 .rw[Fin.sum_univ_one];omega
private def M8 (q:ℕ):udo.AQc:=
 ⟨true,1189,10954960468,239,122,427963,12919446623,(if q=1 then 23872309939 else 41286023172),0,0⟩
private theorem Lq {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (RA:uAZG.uj2 Kc Kl q S P Az):
  AFe Kc Kl q S P Az (5940000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,ZJ,ht,wt,van,AsM⟩:=RA
 have AOE:AaN Kc Kl q (S \ E) P Az (5936200000000000000*q):=
  AaN.lineOrder Q 7526 38490 (459361355*q) 40910062961 329071210
   (M8 q) (by rcases hq with rfl|rfl<;>decide+kernel) qn qd ht wt
   (fun z hz=>van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=>AsM z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=>S \ E,fun _=>5936200000000000000*q,fun _=>Finset.sdiff_subset,?_,fun _=>AOE,?_⟩
 .intro z hz
  by_cases he:z∈E
  .exact Finset.mem_union_left _ he
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 .rw[Fin.sum_univ_one];omega
private theorem LR {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (RA:uAY8.uj2 Kc Kl q S P Az):
  AFe Kc Kl q S P Az (5940000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,ZJ,ht,wt,van,AsM⟩:=RA
 have AOE:AaN Kc Kl q (S \ E) P Az (5936200000000000000*q):=
  AaN.lineOrder Q 14815 48647 (1223686221*q) 51107226323 123184074
   (Sdg q) (by rcases hq with rfl|rfl<;>decide+kernel) qn qd ht wt
   (fun z hz=>van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=>AsM z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=>S \ E,fun _=>5936200000000000000*q,fun _=>Finset.sdiff_subset,?_,fun _=>AOE,?_⟩
 .intro z hz
  by_cases he:z∈E
  .exact Finset.mem_union_left _ he
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 .rw[Fin.sum_univ_one];omega
private theorem Lg {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (RA:uj2 Kc Kl q S P Az):
  AFe Kc Kl q S P Az (5940000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,ZJ,ht,wt,van,AsM⟩:=RA
 have AOE:AaN Kc Kl q (S \ E) P Az (5936200000000000000*q):=
  AaN.lineOrder Q 10445 42915 (493601600*q) 46619784461 306195104
   (Sdw q) (by rcases hq with rfl|rfl<;>decide+kernel) qn qd ht wt
   (fun z hz=>van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=>AsM z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=>S \ E,fun _=>5936200000000000000*q,fun _=>Finset.sdiff_subset,?_,fun _=>AOE,?_⟩
 .intro z hz
  by_cases he:z∈E
  .exact Finset.mem_union_left _ he
  .exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 .rw[Fin.sum_univ_one];omega
private theorem Lx (t x y:ℕ)
  (Sk:1000*t+5000*x+2000*y<=531402000):
  t+2*(x+y)<=531402:=by omega
private theorem Kj (wf x y v:ℕ)
  (lo:5242874<=wf) (hv:v<=96471) (ht:v<=wf-5242874)
  (refined:1000*(wf-5242874)+1360*(x+y)<=334947000+1053*v)
  (AY9:1000*(wf-5242874)+1334*(x+y)<=428676000):
  wf<=5671550/\x+y<=246340+2*v:=by omega
private theorem L7 (wf x y z v:ℕ)
  (lo:5242874<=wf) (hv:v<=96471) (ht:v<=wf-5242874)
  (part:2097152=x+y+z+v)
  (refined:1000*(wf-5242874)+1360*(x+y)<=334947000+1053*v)
  (AY9:1000*(wf-5242874)+1334*(x+y)<=428676000)
  (mX:1000*(wf-5242874)+1317*(x+y)<=322680000+1145*v)
  (M9:1000*(wf-5242874)+1300*(2*x+y)<=318958000+1197*v)
  (pl:wf-5242874+2*(x+y)<=531402)
  (strict:1000*(wf-5242874)+1360*(x+y)<334947001+1053*v):
  (3*wf-8*1048575+1<2*(z*2+v*5))/\
  (wf-5242874+2*(x+y)<531403)/\
  (wf-5242874+2*(x+y)<531403)/\
  (wf-5242874+(x+y)<524288)/\
  (1000*(wf-5242874)+1360*(x+y)<334947001+1053*v):=by
 refine ⟨?_,?_,?_,?_,?_⟩<;>omega
private theorem L5 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (US:∀ i,f.k i<=3) (lo:5242874<=f.WF)
  (hv:count f.k 3<=96471) (ht:count f.k 3<=f.WF-5242874)
  (refined:1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)<=
   334947000+1053*count f.k 3)
  (AY9:1000*(f.WF-5242874)+1334*(count f.k 0+count f.k 1)<=428676000)
  (mX:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322680000+1145*count f.k 3)
  (short:1000*(f.WF-5242874)+1300*(2*count f.k 0+count f.k 1)<=318958000+1197*count f.k 3)
  (AAk:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=317876000+1210*count f.k 3)
  (AfW:10000*(f.WF-5242874)+12712*(2*count f.k 0+count f.k 1)<=3178092000+12117*count f.k 3)
  (AP7:1000*(f.WF-5242874)+1266*(2*count f.k 0+count f.k 1)<=318269000+1186*count f.k 3)
  (AM3:1000*(f.WF-5242874)+1275*(2*count f.k 0+count f.k 1)<=317986000+1200*count f.k 3)
  (Azd:1000*(f.WF-5242874)+1240*(2*count f.k 0+count f.k 1)<=318919000+1170*count f.k 3)
  (pl:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531402)
  (strict:1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)<334947001+1053*count f.k 3)
  (save:2097163+11*count f.k 3<=7*(f.WF-5242874)+8*(count f.k 0+count f.k 1) ->
   (973615*(f.WF-5242874)+1313202*(count f.k 0+count f.k 1)+220638*(VF f+count f.k 3)<=355840449397+878199*count f.k 3/\
    932403*(f.WF-5242874)+1200595*(count f.k 0+count f.k 1)+47809*(VF f+count f.k 3)<=300129502880+1104227*count f.k 3/\
    943713*(f.WF-5242874)+1239727*(count f.k 0+count f.k 1)+66033*(VF f+count f.k 3)<=306962424104+1106729*count f.k 3)):
  uc1.charge f<289413->Geometry f/\CLg f:=by
 intro charge
 have part:=ucg.Cib (Finset.univ:Finset I) f.k US (fun _=>1)
 simp only[Finset.sum_const,smul_eq_mul,Finset.card_univ,BinaryLargeGap.AsL,mul_one] at part
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at part
 obtain ⟨det,p₀,AlY,h,derivative⟩:=L7 _ _ _ _ _ lo hv ht part refined AY9 mX short pl strict
 refine ⟨⟨?_,ubQ.ub2.SR1 charge AAk AP7 AM3 pl save,p₀,AlY,refined,short,AAk,AM3,Azd,AP7,mX,h,AfW⟩,derivative⟩
 unfold HRn
 rw[ucg.Mwy f.k US]
 exact det
private theorem L6 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (US:∀ i,f.k i<=3) {z:K} {P:K[X]} {Az:Finset I} (d:yK f z P Az):
  count f.k 3<=f.WF-5242874:=by
 rw[<-(ucg.ueQ d US).2.2.2,<-d.weight]
 have bound:=d.D.Mrr
 change d.D.n3+2*d.D.nt<=d.D.Mg+1-5242875 at bound
 omega
theorem My0 {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (lower:5242874<=f.WF) (upper:f.WF<5872020)
  (AAq:wYZ q f.F<=1902) (height:UT q f.F<=42*q)
  (charge:uc1.charge f<289413)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (K3:∀ z∈S,VJ f.WF f.k (Az z)<(if ul9.Cw6 f.WF f.k then 82995 else 92900)):
  AFe Kc Kl q S P Az (5940000000000000000*q-500000000*q) \/
   ((∀ z∈S,VJ f.WF f.k (Az z)<82995)/\ANY f/\Geometry f/\CLg f/\
    f.WF-5242874+2*(count f.k 0+count f.k 1)<=531402):=by
 have US (i:I):f.k i<=3:=
  BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have K2:UT q f.F<=42*q:=by omega
 have ev:(Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card+
   3*(three f).card<=289412:=by rw[RoN];omega
 have A9d:(three f).card<=96471:=by omega
 have Dbm (z:K) (hz:z∈S):(P z).natDegree<=wY:=by
  obtain ⟨d⟩:=native z hz;exact d.message ▸ d.D.Azg
 have hvanS (z:K) (hz:z∈S):ABm (ZG f.F z) (P z)=0:=by
  obtain ⟨d⟩:=native z hz;rw[<-d.message,<-d.AV0];unfold ubY.Mt.F;exact d.D.A1m
 have hmanyS (z:K) (hz:z∈S):1476660<=(Az z).card:=by
  obtain ⟨d⟩:=native z hz;rw[<-d.ARs];exact d.D.A5a
 have hagreeS (z:K) (hz:z∈S) (i:I):
   i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i:=by
  obtain ⟨d⟩:=native z hz;rw[<-d.ARs,d.BR9,d.message,d.Atw]
 have hforcedS (z:K) (hz:z∈S):three f ⊆ Az z:=by
  intro i hi;obtain ⟨d⟩:=native z hz;rw[<-d.ARs]
  exact d.BO1 i (d.orders ▸ (Finset.mem_filter.mp hi).2)
 have hgapS (z:K) (hz:z∈S):VJ f.WF f.k (Az z)<=92899:=by
  have h:=K3 z hz;split at h<;>omega
 have hgap0 (z:K) (hz:z∈S):0<=VJ f.WF f.k (Az z):=by
  obtain ⟨d⟩:=native z hz
  rw[<-d.ARs,<-d.weight,<-d.orders,FDu]
  have h1:=d.D.Jin
  have h2:=d.D.ARc
  norm_num[wY] at h1 h2
  omega
 by_cases hasSeed:S.Nonempty
 case neg=>
  left
  have emp:=Finset.not_nonempty_iff_eq_empty.mp hasSeed
  refine ⟨∅,0,Fin.elim0,Fin.elim0,fun i=>i.elim0,?_,fun i=>i.elim0,?_⟩<;>simp[emp]
 obtain ⟨z,hz⟩:=hasSeed
 obtain ⟨d⟩:=native z hz
 have vn:=L6 f US d
 rcases SGQ hq f lower upper.le K2 US A9d vn S P Az
   Dbm hvanS hmanyS hagreeS hforcedS hgapS with RA | ⟨coarseW,coarseP⟩
 .exact Or.inl (LI hq RA)
 rcases uAZB.usB hq f lower coarseW K2 US vn coarseP ev A9d S P Az
   Dbm hvanS hmanyS hagreeS hforcedS hgap0 hgapS with RA | refined
 .exact Or.inl (Ln hq RA)
 rcases uAY8.usB hq f lower coarseW K2 US vn coarseP ev A9d S P Az
   Dbm hvanS hmanyS hagreeS hforcedS hgap0 hgapS with RA | AY9
 .exact Or.inl (LR hq RA)
 have v3:count f.k 3<=96471:=A9d
 obtain ⟨hw,hpp0⟩:=Kj _ _ _ _ lower v3 vn refined AY9
 rcases uAn5.usB hq f lower hw K2 US vn hpp0 ev A9d S P Az
   Dbm hvanS hmanyS hagreeS hforcedS hgap0 hgapS with RA | mX
 .exact Or.inl (LL hq RA)
 have hpp:count f.k 0+count f.k 1<=245000+2*count f.k 3:=by omega
 rcases uAZE.usB hq f lower hw K2 US vn hpp ev A9d S P Az
   Dbm hvanS hmanyS hagreeS hforcedS hgap0 hgapS with RA | short
 .exact Or.inl (Ls hq RA)
 have closed (z:K) (hz:z∈S):VJ f.WF f.k (Az z)<82995:=by
  have hg:=K3 z hz
  by_cases hw44:ul9.Cw6 f.WF f.k
  .simpa only [if_pos hw44] using hg
  by_contra! h
  have SP:∀ i,f.k i=3→i∈Az z:=fun i hi=>
   hforcedS z hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
  have vK:=ul9.u2k f.WF lower f.k US (Az z) (hmanyS z hz) SP h
  change 318675+2*count f.k 3<=f.WF-5242874+
   4*count f.k 0+2*count f.k 1 at vK
  apply hw44
  constructor
  .clear * - vK short
   omega
  .change 1000*(f.WF-5242874)+1300*(2*count f.k 0+count f.k 1)<=318958000+1197*count f.k 3
   clear * - short
   omega
 have hgapS_closed (z:K) (hz:z∈S):VJ f.WF f.k (Az z)<=82994:=by
  have:=closed z hz;omega
 have strict:1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1)<334947001+1053*count f.k 3:=by
  clear * - refined
  omega
 rcases uAZF.usB hq f lower hw K2 US vn hpp ev A9d S P Az
   Dbm hvanS hmanyS hagreeS hforcedS hgap0 hgapS_closed with RA | AAk
 .exact Or.inl (Lo hq RA)
 rcases uAZK9.usB hq f lower hw K2 US vn hpp ev A9d S P Az
   Dbm hvanS hmanyS hagreeS hforcedS hgap0 hgapS_closed with RA | AfW
 .exact Or.inl (K8 hq RA)
 rcases Wr72.usB hq f lower hw K2 US vn hpp ev A9d S P Az
   Dbm hvanS hmanyS hagreeS hforcedS hgap0 hgapS_closed with RA | AM3
 .exact Or.inl (Lw hq RA)
 rcases uAYt.usB hq f lower hw K2 US vn hpp ev A9d S P Az
   Dbm hvanS hmanyS hagreeS hforcedS hgap0 hgapS_closed with RA | Azd
 .exact Or.inl (LP hq RA)
 rcases uAZG.usB hq f lower hw K2 US vn hpp ev A9d S P Az
   Dbm hvanS hmanyS hagreeS hforcedS hgap0 hgapS_closed with RA | AP7
 .exact Or.inl (Lq hq RA)
 rcases usB hq f lower hw K2 US vn hpp ev A9d S P Az
   Dbm hvanS hmanyS hagreeS hforcedS hgap0 hgapS with RA | plane52
 .exact Or.inl (Lg hq RA)
 have pl:f.WF-5242874+2*(count f.k 0+count f.k 1)<=531402:=
  Lx _ _ _ plane52
 have Wv:ANY f:=⟨lower,upper,hw.trans (by decide),AAq,height,charge⟩
 by_cases save:2097163+11*count f.k 3<=7*(f.WF-5242874)+8*(count f.k 0+count f.k 1) ->
   (973615*(f.WF-5242874)+1313202*(count f.k 0+count f.k 1)+220638*(VF f+count f.k 3)<=355840449397+878199*count f.k 3/\
    932403*(f.WF-5242874)+1200595*(count f.k 0+count f.k 1)+47809*(VF f+count f.k 3)<=300129502880+1104227*count f.k 3/\
    943713*(f.WF-5242874)+1239727*(count f.k 0+count f.k 1)+66033*(VF f+count f.k 3)<=306962424104+1106729*count f.k 3)
 .have Axq:=L5 f US lower v3 vn refined AY9 mX short AAk AfW AP7 AM3 Azd pl strict save charge
  exact Or.inr ⟨closed,Wv,Axq.1,Axq.2,pl⟩
 obtain ⟨up,ABc⟩:=not_imp.mp save
 obtain ⟨A0,n,parts,AAO,sub,cov,ALi,tot⟩:=M1c hq Wv pl mX native closed US up ABc
 refine Or.inl ⟨A0,n,parts,AAO,sub,cov,ALi,tot.trans ?_⟩
 unfold uhT ASq ASp
 omega
end
section
open ubl (wY LY)
open ucB (KT iV)
open ubi ubw ucZ ubY
open ubx (A ufs)
open udD (VJ)
open udR ucF uby
open uqb
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
def HZa (D:Mt):Prop:=
 1000000*((D.Mg:ℤ)-5242874)+2416768*(D.n0:ℤ)+1208279*(D.n1:ℤ)-
  1107703*(D.n3:ℤ)-74453*((uby.Px (D.gj 2)).natDegree:ℤ)+
   33295*(ucu.sK D:ℤ)<295936000000
def unx {D:Mt} (s:Ra D):Prop:=ubQ.uqd s/\HZa D
open ubQ in
def upe {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q) (P:K->K[X]) (Az:K->Finset I)
  (test:∀ {D:Mt},Ra D->Prop) (z:K):Prop:=
 ∃ d:yK f z (P z) (Az z),∃ s:Ra d.D,test s
open ubQ in
def RhZ:Prop:=
 ∀ {Kc Kl:I->K} {q:ℕ},q=1\/q=2 ->∀ f:Model Kc Kl q,ANY f ->
  ∀ (P:K->K[X]) (Az:K->Finset I) (V:Finset K),1000<=V.card ->
   (∀ z∈V,upe f P Az (@unx) z) ->∀ z,¬ upe f P Az (@ui1) z
open ubQ in
def Ms8:Prop:=
 ∀ {u:I->K} (f:Model u (fun _=>0) 1) (U:Finset K) (P:K->K[X]) (Az:K->Finset I),
  5242874<=f.WF ->(∀z y,ZG f.F z=ZG f.F y) ->21000000000<U.card ->
  (∀z∈U,VJ f.WF f.k (Az z)<82995) ->
  (∀z∈U,∃d:yK f z (P z) (Az z),∃s:Ra d.D,
   (∀i,d.D.k i<=3)/\(unx s\/ui1 s)) ->
  (U.image P).card<8000000000000001
def SLT (q:ℕ):udo.AQc:=
 ⟨true,81,445438547,727,1429,426656,831274927,(if q=1 then 1274616322 else 2134653408),0,0⟩
private theorem L9 (n:ℕ) (A B C D:ℤ):
  6*(∑ j∈Finset.range n,(A-B*j)*(C-D*j))=
   6*n*A*C-3*n*(n-1)*(A*D+B*C)+n*(n-1)*(2*n-1)*B*D:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Finset.sum_range_succ,mul_add,ih]
  push_cast
  ring
private theorem K6 (n A B C D:ℕ) (hB:∀ j<n,B*j<=A) (hD:∀ j<n,D*j<=C):
  6*((∑ j∈Finset.range n,(A-B*j)*(C-D*j):ℕ):ℤ)=
   6*n*A*C-3*n*(n-1)*(A*D+B*C)+n*(n-1)*(2*n-1)*B*D:=by
 have eq:((∑ j∈Finset.range n,(A-B*j)*(C-D*j):ℕ):ℤ)=
   ∑ j∈Finset.range n,((A:ℤ)-B*j)*((C:ℤ)-D*j):=by
  rw[Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have jn:=Finset.mem_range.mp hj
  rw[Nat.cast_mul,Nat.cast_sub (hB j jn),Nat.cast_sub (hD j jn),Nat.cast_mul,Nat.cast_mul]
 rw[eq,L9]
private theorem L8 (q:ℕ) (hq:q=1\/q=2):
  Fintype.card (uwO.EHD (fun _:I=>3412) q (11488521*q))<
   Fintype.card (utQ.B41 1048575 q 5060013059 (11488521*q) 4825):=by
 rw[uwO.M1t,utQ.MvB]
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryIRSProfile.card_index]
 have qe (j:ℕ) (h:j<=4825):q*j<=11488521*q:=by rw[mul_comm 11488521];exact Nat.mul_le_mul_left q (h.trans (by omega))
 have AWy (j:ℕ) (h:j<3412):q*j<=11488521*q:=qe j (h.le.trans (by omega))
 have w (j:ℕ) (h:j<4826):1048575*j<=5060013059:=by omega
 have hc:=K6 4826 5060013060 1048575 (11488521*q+1) q
  (fun j hj=>(w j hj).trans (Nat.le_succ _)) (fun j hj=>(qe j (by omega)).trans (Nat.le_succ _))
 have ho:=K6 3412 3412 1 (11488521*q+1) q
  (by intro j hj;simpa using hj.le) (fun j hj=>(AWy j hj).trans (Nat.le_succ _))
 have DSG (j:ℕ) (hj:j∈Finset.range 4826):
   (5060013060-1048575*j)*(11488521*q+1-q*j)=(5060013059-1048575*j+1)*(11488521*q-q*j+1):=by
  have h:=Finset.mem_range.mp hj
  have hh:=w j h
  have qq:=qe j (by omega)
  rw[show 5060013060-1048575*j=5060013059-1048575*j+1 by omega,
    show 11488521*q+1-q*j=11488521*q-q*j+1 by omega]
 have orders (j:ℕ) (hj:j∈Finset.range 3412):
   (3412-1*j)*(11488521*q+1-q*j)=(3412-j)*(11488521*q-q*j+1):=by
  have e:=AWy j (Finset.mem_range.mp hj)
  rw[one_mul,show 11488521*q+1-q*j=11488521*q-q*j+1 by omega]
 rw[Finset.sum_congr rfl DSG] at hc
 rw[Finset.sum_congr rfl orders] at ho
 apply (Int.ofNat_lt).mp
 rw[Nat.cast_mul]
 generalize (↑(∑ j∈Finset.range 4826,(5060013059-1048575*j+1)*(11488521*q-q*j+1)):ℤ)=v at hc ⊢
 generalize (↑(∑ j∈Finset.range 3412,(3412-j)*(11488521*q-q*j+1)):ℤ)=u at ho ⊢
 rcases hq with rfl|rfl<;>norm_num at hc ho ⊢<;>omega
theorem SLU {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (pd:∀ z∈S,(P z).natDegree<=wY) (pa:∀ z∈S,1483005<=(Az z).card)
  (AGy:∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i):
  AFe Kc Kl q S P Az (10000000000000000*q):=by
 classical
 have qw:q*4825<=11488521*q:=by omega
 have MO:Fintype.card (uwO.EHD (fun _:I=>3412) q (11488521*q))+
   (∅:Finset I).card*(∑ l:Fin 0,(0-l.val))*(2*(11488521*q+1)+0*(4825+1))<
   Fintype.card (utQ.B41 wY q 5060013059 (11488521*q) 4825):=by
  rw[show wY=1048575 from rfl]
  simpa only [Finset.card_empty,zero_mul,add_zero] using L8 q hq
 let y:=ubx.Tg Kc Kl q
 obtain ⟨G,Gn,Gd,Gz,Gspace,Gwt,Gord,_⟩:=
  uwO.interpolate (w:=wY) (q:=q) (W:=5060013059) (T:=11488521*q) (d:=4825) (s:=0) (H:=0)
   BinaryIRSProfile.domain y (ubx.ugF _ _ _)
   (fun _=>3412) (∅:Finset I) (fun _=>1)
   (by simp) (by simp) (by norm_num [wY]) qw (by norm_num) (by simp) MO
 have roots (z:K) (hz:z∈S):BCHKSSubstitutionVanish.triEval G z (P z)=0:=by
  refine uAQS.Bx1 BinaryIRSProfile.domain y G z (P z) 3412 0 5060013059
   (Az z) ∅ ∅ (by simp) (fun _=>1) ?_ ?_ (by simp) (by simp) (Gspace z (P z) (pd z hz)) ?_
  .intro i hi
   rw[show (y i).eval z=Kc i+z^q*Kl i from ubx.udz ..]
   exact AGy z hz i hi
  .simpa only [ite_self,Nat.mul_zero,Nat.add_zero] using Gord
  .simp only[zero_mul,add_zero]
   exact (by norm_num:5060013059<3412*1483005).trans_le (Nat.mul_le_mul_left _ (pa z hz))
 have AsM (z:K) (hz:z∈S):
   (ucT.Weighted.Vi G wY:ℤ) -
    (∑ i∈Az z,(ucV.YJ G (BinaryIRSProfile.domain i) (y i):ℤ))+
    2*(1706:ℤ)*((Az z).card-(A:ℤ))<=21649139:=by
  have lo (i:I):3412<=ucV.YJ G (BinaryIRSProfile.domain i) (y i):=
   (ucV.CRI Gn _ _ _).mp (Gord i)
  have ACa:((Az z).card:ℤ)*3412<=∑ i∈Az z,(ucV.YJ G (BinaryIRSProfile.domain i) (y i):ℤ):=by
   calc
    ((Az z).card:ℤ)*3412=∑ _i∈Az z,(3412:ℤ):=by simp
    _<=_:=Finset.sum_le_sum fun i _=>by exact_mod_cast lo i
  have hA:(A:ℤ)=1476660:=by decide
  omega
 have AOE:AaN Kc Kl q S P Az (10000000000000000*q):=
  AaN.lineOrder G 1706 4825 (11488521*q) 5060013059 21649139
   (SLT q) (by rcases hq with rfl|rfl<;>decide+kernel) Gn Gd Gz Gwt roots AsM
 refine ⟨∅,1,fun _=>S,fun _=>10000000000000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>AOE,?_⟩
 .exact fun z hz=>Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 .rw[Fin.sum_univ_one,Finset.card_empty,zero_add]
open ubQ in
def H9e:Prop:=RhZ/\Ms8/\
 ∀ {Kc Kl:I->K} {q:ℕ},q=1\/q=2 ->∀ f:Model Kc Kl q,ANY f ->
  ∀ (S:Finset K) (P:K->K[X]) (Az:K->Finset I),
   (∀ z∈S,Nonempty (yK f z (P z) (Az z))) ->
   (∀ z∈S,VJ f.WF f.k (Az z)<82995) ->
  (∃nn:ℕ,∀ z∈S,∀ d:yK f z (P z) (Az z),(Px (d.D.gj 2)).natDegree=nn) ->
  (∀z∈S,ufs Kc Kl (Az z)) ->
  ∀ W:Finset K,W ⊆ S->10000000000000000<=W.card ->
  ∀ Kw:ℕ,(((∀ z∈W,upe f P Az (@unx) z)/\Kw=5929000000000000000) \/
   ((∀ z∈W,upe f P Az (@ui1) z)/\Kw=5929000000000000000)) ->
  AFe Kc Kl q W P Az (Kw*q)
end
section
def Msp:Prop:=
 ∀ {Kc Kl:I->K} {q:ℕ},q=1\/q=2 ->∀ f:Model Kc Kl q,
  ANY f->ujF.Geometry f->ujF.CLg f ->
  (f.WF-5242874+2*(ucg.count f.k 0+ucg.count f.k 1)<=531402) ->
  ∀ (S:Finset K) (P:K->K[X]) (Az:K->Finset I),
   (∀ z∈S,Nonempty (yK f z (P z) (Az z))) ->
   (∀ z∈S,VJ f.WF f.k (Az z)<82995) ->
  (428600<=f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1 ->
    ∀ z∈S,VJ f.WF f.k (Az z)+(((Az z).card-1476660:ℕ):ℤ)<((if 541200<=f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1 then (46016-((min 8300 (3*((f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1)-541200)/10):ℕ):ℤ)-(ucg.count f.k 3:ℤ)/204) else (55638-(ucg.count f.k 3:ℤ)/40-((min 16800 (((f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1)-428600)/5):ℕ):ℤ)))-(ucg.count f.k 3:ℤ)/3)) ->
   (∀ z∈S,2*(f.WF:ℤ)-6*wY+2<u3U.EXb f.k (Az z)) ->
   ∀ z∈S,∀ d:yK f z (P z) (Az z),A0F d ->
    ∀ s:Ra d.D,
     (d.D.gj 1≠0 ->∃ p qWr r:K[X],qWr≠0/\
      p^2=(d.D.gj 2*d.D.gj 0).derivative/\qWr^2=(d.D.gj 2*d.D.gj 1).derivative/\
      r^2=(d.D.gj 1*d.D.gj 0).derivative) ->
     ∀ den:K[X][X],IsReduced ((f.F.coeff 1).coeff 4) den ->
     (∀ z∈S,∀ d:yK f z (P z) (Az z),
      (Px (d.D.gj 2)).natDegree=den.natDegree) ->
     IZj f z->DO9 f z ->uiU.A8R f S ->
     AFe Kc Kl q S P Az (5940000000000000000*q-500000000*q-ASq q-ASp q) \/
      unx s\/ubQ.ui1 s
def DY3:Prop:=Msp/\H9e
private theorem K5 {Kc Kl:I->K} {q:ℕ} {S E:Finset K}
  {P:K->K[X]} {Az:K->Finset I} {Kw total:ℕ}
  (p:AFe Kc Kl q (S\E) P Az Kw)
  (r:E.card+Kw<=total):AFe Kc Kl q S P Az total:=by
 classical
 obtain ⟨E',n,parts,cost,sub,cov,X7,num⟩:=p
 refine ⟨E∪E',n,parts,cost,fun i=>(sub i).trans Finset.sdiff_subset,?_,X7,?_⟩
 .intro z hz
  by_cases he:z∈E
  .exact Finset.mem_union_left _ (Finset.mem_union_left _ he)
  .rcases Finset.mem_union.mp (cov (Finset.mem_sdiff.mpr ⟨hz,he⟩)) with h|h
   .exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
   .exact Finset.mem_union_right _ h
 .have h:=Finset.card_union_le E E'
  omega
open ubQ in
theorem SQB (core:DY3)
  {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2) (f:Model Kc Kl q) (Wv:ANY f)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
  (EqX:(∃nn:ℕ,∀ z∈S,∀ d:yK f z (P z) (Az z),(Px (d.D.gj 2)).natDegree=nn))
  (KG:∀z∈S,ufs Kc Kl (Az z))
  (W:Finset K) (sub:W ⊆ S)
  (K7:AFe Kc Kl q (S \ W) P Az (10000000000000000*q))
  (AwS:∀ z∈W,
   AFe Kc Kl q S P Az (5940000000000000000*q-500000000*q-ASq q-ASp q) \/
   upe f P Az (@unx) z\/upe f P Az (@ui1) z):
  AFe Kc Kl q S P Az (5940000000000000000*q-500000000*q-ASq q-ASp q):=by
 classical
 by_contra notpaid
 let V:=W.filter (upe f P Az (@unx))
 have sw:V ⊆ W:=Finset.filter_subset _ _
 have val (J:Finset K) (inc:J ⊆ W) (Kw:ℕ)
   (cases:((∀z∈J,upe f P Az (@unx) z)/\Kw=5929000000000000000) \/
    ((∀z∈J,upe f P Az (@ui1) z)/\Kw=5929000000000000000)):
   AFe Kc Kl q J P Az (Kw*q):=by
  by_cases ZU:10000000000000000<=J.card
  .exact core.2.2.2 hq f Wv S P Az native O1 EqX KG J (inc.trans sub) ZU Kw cases
  apply uwE
  rcases cases with ⟨_,rfl⟩|⟨_,rfl⟩<;>omega
 have b:=val V sw 5929000000000000000 (.inl ⟨fun _ hz=>(Finset.mem_filter.mp hz).2,rfl⟩)
 have size:=Finset.card_sdiff_add_card_eq_card sw
 have av:∀ z∈W \ V,upe f P Az (@ui1) z:=by
  intro z hz
  obtain ⟨inc,ZJ⟩:=Finset.mem_sdiff.mp hz
  exact ((AwS z inc).resolve_left notpaid).resolve_left
   (fun p=>ZJ (Finset.mem_filter.mpr ⟨inc,p⟩))
 have c:=val (W \ V) Finset.sdiff_subset 5929000000000000000 (.inr ⟨av,rfl⟩)
 apply notpaid
 have K9:AFe Kc Kl q W P Az (5929000000000000000*q+1000*q):=by
  by_cases ZU:1000<=V.card
  .have gs:∀z∈V,upe f P Az (@unx) z:=fun _ hz=>(Finset.mem_filter.mp hz).2
   have empty:W \ V=∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    exact fun z hz=>core.2.1 hq f Wv P Az V ZU gs z (av z hz)
   exact G1q sw b (uwE (by rw[empty,Finset.card_empty];omega))
  .rw[Nat.add_comm]
   exact G1q sw (uwE (by omega)) c
 apply K5 (E:=∅) (Kw:=5929000000000000000*q+1000*q+10000000000000000*q)
 .rw[Finset.sdiff_empty]
  exact G1q sub K9 K7
 .rw[Finset.card_empty]
  unfold ASq ASp
  omega
open ubQ in
theorem SNq {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
  {P:K->K[X]} {Az:K->Finset I} {z:K} (d:yK f z (P z) (Az z))
  (s:Ra d.D) {p:Prop} (hyp:p\/unx s\/ui1 s):
  p\/upe f P Az (@unx) z\/upe f P Az (@ui1) z:=by
 rcases hyp with h|h|h
 .exact .inl h
 .exact .inr (.inl ⟨d,s,h⟩)
 .exact .inr (.inr ⟨d,s,h⟩)
theorem Mv2 {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
  {z:K} {P:K[X]} {Az:Finset I} (d:yK f z P Az)
  (deriv:ujF.CLg f)
  (O1:VJ f.WF f.k Az<82995):
  2*(f.WF:ℤ)-6*wY+2<u3U.EXb f.k Az:=by
 have Kw (i:I):f.k i<=3:=
  BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have AET:=ucg.ueQ d Kw
 have a3:=ucg.u7M d Kw
 unfold ujF.CLg at deriv
 rw[<-d.weight,<-AET.1,<-AET.2.1] at deriv
 rw[<-d.ARs,<-d.weight,<-d.orders,FDu] at O1
 rw[<-d.ARs,<-d.weight,<-d.orders]
 have de:u3U.EXb d.D.k d.D.Az=
   (d.D.a1:ℤ)+2*d.D.a2+4*d.D.a3+d.D.n2+2*d.D.n3:=by
  have one (i:I):min (d.D.k i) 3=1↔d.D.k i=1:=by omega
  have two (i:I):min (d.D.k i) 3=2↔d.D.k i=2:=by omega
  have three (i:I):min (d.D.k i) 3=3↔3<=d.D.k i:=by omega
  unfold u3U.EXb BinaryLargeGap.Fkd u9O.count
   Mt.a1 Mt.a2 Mt.a3 Mt.n2 Mt.n3
  simp only[one,two,three]
 rw[de]
 have ns:=d.D.BMA
 have az:=d.D.u9z
 have many:=d.D.A5a
 change 1476660<=d.D.Az.card at many
 change d.D.n0+d.D.n1+d.D.n2+d.D.n3=2097152 at ns
 push_cast at O1
 norm_num[wY]
 omega
theorem SS9 (core:DY3)
  {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2) (f:Model Kc Kl q)
  (lower:5242874<=f.WF) (upper:f.WF<5872020)
  (AAq:wYZ q f.F<=1902) (height:ucK.UT q f.F<=42*q)
  (charge:uc1.charge f<289413)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (KG:∀ z∈S,ufs Kc Kl (Az z))
  (K3:∀ z∈S,VJ f.WF f.k (Az z)<(if ul9.Cw6 f.WF f.k then 82995 else 92900))
  (Frx:428600<=f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1 ->
   ∀ z∈S,VJ f.WF f.k (Az z)+(((Az z).card-1476660:ℕ):ℤ)<((if 541200<=f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1 then (46016-((min 8300 (3*((f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1)-541200)/10):ℕ):ℤ)-(ucg.count f.k 3:ℤ)/204) else (55638-(ucg.count f.k 3:ℤ)/40-((min 16800 (((f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1)-428600)/5):ℕ):ℤ)))-(ucg.count f.k 3:ℤ)/3)):
  AFe Kc Kl q S P Az (5940000000000000000*q-500000000*q):=by
 classical
 rcases My0 hq f lower upper AAq height charge S P Az native K3 with RA|⟨O1,Wv,CiX,CiD,Sk⟩
 .exact RA
 have dense (z:K) (hz:z∈S):=Mv2 (Classical.choice (native z hz)) CiD (O1 z hz)
 let D (z:K) (hz:z∈S):=Classical.choice (native z hz)
 have pd (z:K) (hz:z∈S):(P z).natDegree<=wY:=by
  rw[<-(D z hz).message]
  exact (D z hz).D.Azg
 have agree (z:K) (hz:z∈S) (i:I) (hi:i∈Az z):
   (P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q*Kl i:=by
  rw[<-(D z hz).message,<-(D z hz).Atw i]
  apply ((D z hz).BR9 i).mp
  rwa [(D z hz).ARs]
 obtain ⟨EE,escapeLoss,avoids⟩:=SjR hq f Wv.AAq Wv.upper S P Az D CiX.oA O1 pd agree KG
 have CHi:f.WF<=5671550:=Wv.A2j
 have K4:ucK.UT q f.F<106*q:=Wv.height.trans_lt (by omega)
 obtain ⟨den,ED,red,denLoss,stays⟩:=IEp f CHi K4
 obtain ⟨EJ,jetLoss,cleanJet⟩:=M5r f K4.le
 obtain ⟨EM,midLoss,cleanMid⟩:=M5s f K4.le
 obtain ⟨EO,outerLoss,outer⟩:=uiU.ready f CHi Wv.height
 let E:=EE∪(ED∪(EJ∪(EM∪EO)))
 have XC:E.card<=ASq q+ASp q:=by
  have c:=Finset.card_union_le EE (ED∪(EJ∪(EM∪EO)))
  have c1:=Finset.card_union_le ED (EJ∪(EM∪EO))
  have c2:=Finset.card_union_le EJ (EM∪EO)
  have c3:=Finset.card_union_le EM EO
  change E.card<=_ at c
  unfold ASq ASp at*
  omega
 let U:=S\E
 have back (z:K) (h:z∈U):z∈S:=(Finset.mem_sdiff.mp h).1
 have vK:ASq q+ASp q<=5940000000000000000*q-500000000*q:=by
  unfold ASq ASp
  omega
 apply K5 (E:=E) (Kw:=5940000000000000000*q-500000000*q-ASq q-ASp q)
 .let W:=U.filter fun z=>(Az z).card<1483005
  have sw:W ⊆ U:=Finset.filter_subset _ _
  apply SQB core hq f Wv U P Az (fun z hz=>native z (back z hz))
   (fun z hz=>O1 z (back z hz))
   ⟨den.natDegree,fun z hz d=>stays z
     (fun he=>(Finset.mem_sdiff.mp hz).2 (Finset.mem_union_right _ (Finset.mem_union_left _ he))) (P z) (Az z) d⟩
   (fun z hz=>KG z (back z hz)) W sw
  .have all (z:K) (hz:z∈U \ W):1483005<=(Az z).card:=by
    obtain ⟨inc,ZJ⟩:=Finset.mem_sdiff.mp hz
    exact Nat.le_of_not_gt (fun lt=>ZJ (Finset.mem_filter.mpr ⟨inc,lt⟩))
   exact SLU hq (U \ W) P Az
    (fun z hz=>pd z (back z (Finset.mem_sdiff.mp hz).1)) all
    (fun z hz=>agree z (back z (Finset.mem_sdiff.mp hz).1))
  .intro z hzW
   obtain ⟨h,sz⟩:=Finset.mem_filter.mp hzW
   have zS:=back z h
   let r:=D z zS
   have F8n:=MrQ Wv r sz (O1 z zS) (dense z zS)
   have dt:3*r.D.Mg-8*wY+1<2*(∑ i:I,Mt.CWu (r.D.k i)):=by
    rw[r.weight,r.orders]
    exact CiX.oA
   have ft:2*r.D.Mg-6*wY+2<∑ i∈r.D.Az,2*r.D.k i:=
    IBX r.D (r.weight.symm ▸ Wv.upper)
     (by rw[r.weight,r.orders,r.ARs];exact O1 z zS)
   obtain ⟨s⟩:=(MsA r.D dt ft).resolve_left
    (avoids z zS (fun he=>(Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ he)))
   have Kw (i:I):f.k i<=3:=r.orders ▸ F8n.Ajd i
   have cs:=ucg.ueQ r Kw
   have Ibi:r.D.Mg+1-5*wY+2*(r.D.n0+r.D.n1)<531403:=by
    rw[r.weight,cs.1,cs.2.1]
    have pl:=CiX.Sk
    norm_num[wY]
    omega
   apply SNq r s
   exact core.1 hq f Wv CiX CiD Sk U P Az (fun z hz=>native z (back z hz))
    (fun z hz=>O1 z (back z hz))
    (fun Yw z hz=>Frx Yw z (back z hz))
    (fun z hz=>dense z (back z hz)) z h r F8n s
    (fun bn=>ubQ.GAH bn Ibi)
    den red (fun z hz d=>stays z
     (fun he=>(Finset.mem_sdiff.mp hz).2 (Finset.mem_union_right _ (Finset.mem_union_left _ he))) (P z) (Az z) d)
    (cleanJet z (fun he=>(Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ he)))))
    (cleanMid z (fun he=>(Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ he))))))
    (outer U (fun w hw he=>(Finset.mem_sdiff.mp hw).2
     (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ he))))))
 .unfold ASq ASp at*
  omega
