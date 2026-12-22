import ProximityPrize.SubmissionBinaryLower.GateForced53
import ProximityPrize.SubmissionBinaryLower.TailBridge47
import ProximityPrize.SubmissionBinaryLower.GroupOfLarge0X42Profiles6430




set_option Elab.async false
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
set_option maxHeartbeats 3200000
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
 ⟨true,339,(if q=1 then 2839682693 else 2133293963),(if q=1 then 302 else 402),(if q=1 then 362 else 374),(if q=1 then 429164 else 429152),3466002817,(if q=1 then 2844958902 else 4267557679),0,0⟩
def regular43Witness (q:ℕ):B6407IntFarkas.CapWitness:=
 ⟨true,855,(if q=1 then 7169479616 else 5384802287),(if q=1 then 350 else 466),(if q=1 then 173 else 187),(if q=1 then 429353 else 429339),8749481259,(if q=1 then 7180392191 else 10770939496),0,0⟩
def fourth43Witness (q:ℕ):B6407IntFarkas.CapWitness:=
 ⟨true,1065,(if q=1 then 8909891126 else 6688657764),(if q=1 then 268 else 357),(if q=1 then 137 else 148),(if q=1 then 429389 else 429378),10899734112,(if q=1 then 8937926488 else 13407233195),0,0⟩
def short43Witness (q:ℕ):B6407IntFarkas.CapWitness:=
 ⟨true,1243,(if q=1 then 10395792180 else 7796844135),(if q=1 then 240 else 320),(if q=1 then 119 else 129),(if q=1 then 429407 else 429397),12722329389,(if q=1 then 10428488309 else 15643096758),0,0⟩
def peak43Witness (q:ℕ):B6407IntFarkas.CapWitness:=
 ⟨true,536,(if q=1 then 4503473328 else 3377604996),(if q=1 then 666 else 888),(if q=1 then 288 else 316),(if q=1 then 429238 else 429210),5483144780,(if q=1 then 4503788325 else 6756123202),0,0⟩
def plane43Witness (q:ℕ):B6407IntFarkas.CapWitness:=
 ⟨true,1140,(if q=1 then 9541611415 else 7156208562),(if q=1 then 312 else 416),(if q=1 then 136 else 149),(if q=1 then 429390 else 429377),11667681560,(if q=1 then 9565366283 else 14348483832),0,0⟩
def forced43Witness (q:ℕ):B6407IntFarkas.CapWitness:=
 ⟨true,280,(if q=1 then 2353488503 else 1764056247),(if q=1 then 416 else 555),(if q=1 then 444 else 461),(if q=1 then 429082 else 429065),2861884159,(if q=1 then 2354364275 else 3531686336),0,0⟩
private theorem pay_coarse_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Gate1Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5647000000000000000*q-500000000*q):=by
 obtain ⟨Q,qn,qd,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q S P Az (5645200000000000000*q):=
  SliceTicket.lineOrder Q 3000 12110 (1628683210*q) 13400000000 72345000
   (coarse43Witness q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt van deficit
 refine ⟨∅,1,fun _=> S,fun _=> 5645200000000000000*q,fun _=> Finset.Subset.refl _,?_,fun _=> ticket,?_⟩
 ·exact fun z hz=> Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 ·rw[Fin.sum_univ_one,Finset.card_empty];omega
private theorem pay_regular_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Regular41.Gate2Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5647000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5645200000000000000*q):=
  SliceTicket.lineOrder Q 9513 36665 (645123478*q) 39208142481 183327000
   (regular43Witness q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5645200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private theorem pay_fourth_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Fourth41.Gate2Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5647000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5645200000000000000*q):=
  SliceTicket.lineOrder Q 8042 35163 (517848460*q) 37310239955 228324000
   (fourth43Witness q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5645200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private theorem pay_short_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Short41.Gate2Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5647000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5645200000000000000*q):=
  SliceTicket.lineOrder Q 7880 36583 (443650740*q) 38984393311 266484000
   (short43Witness q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5645200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private theorem pay_peak_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Peak42.Gate2Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5647000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5645200000000000000*q):=
  SliceTicket.lineOrder Q 13331 44493 (1029432201*q) 46864327805 114798000
   (peak43Witness q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5645200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private theorem pay_plane_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Gate2Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5647000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5645200000000000000*q):=
  SliceTicket.lineOrder Q 10811 42933 (483744928*q) 46515370645 244383000
   (plane43Witness q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5645200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private theorem pay_forced_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Forced53.Gate2Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5647000000000000000*q-500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5645200000000000000*q):=
  SliceTicket.lineOrder Q 3936 14421 (1972470201*q) 15297698223 59784000
   (forced43Witness q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5645200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
private theorem gate41_caps (wf x y v:ℕ)
  (lo:5242874≤ wf) (hv:v≤75650) (ht:v≤ wf-5242874)
  (refined:1000*(wf-5242874)+1360*(x+y)≤318550000+1051*v)
  (peak:1000*(wf-5242874)+1334*(x+y)≤367050000+333*v):
  wf≤5637500∧x+y≤234800+2*v:=by omega
private theorem gate41_numeric (wf x y z v:ℕ)
  (lo:5242874≤ wf) (hv:v≤75650) (ht:v≤ wf-5242874)
  (part:2097152=x+y+z+v)
  (refined:1000*(wf-5242874)+1360*(x+y)≤318550000+1051*v)
  (peak:1000*(wf-5242874)+1334*(x+y)≤367050000+333*v)
  (fourth:1000*(wf-5242874)+1317*(x+y)≤310170000+1142*v)
  (low46:1000*(wf-5242874)+1310*(2*x+y)≤308200000+1195*v)
  (pl:wf-5242874+2*(x+y)≤496600):
  (3*wf-8*1048575+1<2*(z*2+v*5)) ∧
  (wf-5242874+2*(x+y)<496601) ∧
  (wf-5242874+2*(x+y)<496601) ∧
  (wf-5242874+(x+y)<524288) ∧
  (5*(wf-5242874)+6*(x+y)<2*1048576) ∧
  (3*(wf-5242874)+4*(x+y)<1048576+2*v):=by
 refine ⟨?_,?_,?_,?_,?_,?_⟩<;>omega
private theorem gate41_geometry {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i≤3) (lo:5242874≤ f.WF)
  (hv:count f.k 3≤75650) (ht:count f.k 3≤ f.WF-5242874)
  (refined:1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1) ≤
   318550000+1051*count f.k 3)
  (peak:1000*(f.WF-5242874)+1334*(count f.k 0+count f.k 1)≤367050000+333*count f.k 3)
  (fourth:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤310170000+1142*count f.k 3)
  (short:1000*(f.WF-5242874)+1310*(2*count f.k 0+count f.k 1)≤308200000+1195*count f.k 3)
  (pl:f.WF-5242874+2*(count f.k 0+count f.k 1)≤496600)
  (plane52:f.WF-5242874+4*count f.k 0+2*count f.k 1+2*count f.k 3≤574800)
  (save:2097163+11*count f.k 3≤7*(f.WF-5242874)+8*(count f.k 0+count f.k 1) →
   954*(f.WF-5242874)+1272*(count f.k 0+count f.k 1)+93*(exceptionalCount f+count f.k 3)≤301900000+1100*count f.k 3):
  B6407LabelAlphabet.charge f<226950→Geometry f∧DerivativeGate f:=by
 intro charge
 have part:=B6407GateOrdinary.sum_by_k (Finset.univ:Finset I) f.k kcap (fun _=> 1)
 simp only[Finset.sum_const,smul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at part
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at part
 obtain ⟨det,p₀,p₁,h,r,derivative⟩:=gate41_numeric _ _ _ _ _ lo hv ht part refined peak fourth short pl
 refine ⟨⟨?_,B6407NativePlace.Fourth47.native47 charge short pl save,p₀,p₁,refined,short,by omega,h,r,plane52⟩,derivative⟩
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
  (charge:B6407LabelAlphabet.charge f<226950)
  (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap44: ∀ z∈S,G_val f.WF f.k (Az z)<(if BLarge0X42.shortBand f.WF f.k then 72501 else 79501)):
  FamilyPayment u₀ u₁ q S P Az (5647000000000000000*q-500000000*q) ∨
   ((∀ z∈S,G_val f.WF f.k (Az z)<72501)∧ResidualWindow f∧Geometry f∧DerivativeGate f ∧
    f.WF-5242874+2*(count f.k 0+count f.k 1)≤496600):=by
 have kcap (i:I):f.k i≤3:=
  BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have height':mixed q f.F≤42*q:=by omega
 have ev:(Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f).card +
   3*(three f).card≤226949:=by rw[charge_regular_6430];omega
 have vCap:(three f).card≤75650:=by omega
 have hdegS (z:K) (hz:z∈S):(P z).natDegree≤ wY:=by
  obtain ⟨d⟩:=native z hz;exact d.message ▸ d.D.hPdeg
 have hvanS (z:K) (hz:z∈S):evalContact (evalZContact f.F z) (P z)=0:=by
  obtain ⟨d⟩:=native z hz;rw[← d.message,← d.contact];unfold B6407Table4Common.KerD45Data.F;exact d.D.hFvan
 have hmanyS (z:K) (hz:z∈S):1478101≤(Az z).card:=by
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
 have v3:count f.k 3≤75650:=vCap
 obtain ⟨hw,hpp⟩:=gate41_caps _ _ _ _ lower v3 vn refined peak
 rcases Fourth41.gate2_either_cert_or_plane hq f lower hw height' kcap vn hpp ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid | fourth
 ·exact Or.inl (pay_fourth_6441 hq paid)
 rcases Short41.gate2_either_cert_or_plane hq f lower hw height' kcap vn hpp ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid | short
 ·exact Or.inl (pay_short_6441 hq paid)
 rcases gate2_either_cert_or_plane hq f lower hw height' kcap vn hpp ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid | plane52
 ·exact Or.inl (pay_plane_6441 hq paid)
 have pl:f.WF-5242874+2*(count f.k 0+count f.k 1)≤496600:=by omega
 rcases Forced53.gate2_either_cert_or_plane hq f lower hw height' kcap vn hpp ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid | forced53
 ·exact Or.inl (pay_forced_6441 hq paid)
 have closed (z:K) (hz:z∈S):G_val f.WF f.k (Az z)<72501:=by
  have hg:=gap44 z hz
  by_cases hw44:BLarge0X42.shortBand f.WF f.k
  ·simpa only [if_pos hw44] using hg
  by_contra! h
  have fit: ∀ i,f.k i=3→i∈Az z:=fun i hi=>
   hforcedS z hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
  have room:=BLarge0X42.profile_room f.WF lower f.k kcap (Az z) (hmanyS z hz) fit h
  change 312504+2*count f.k 3≤ f.WF-5242874 +
   4*count f.k 0+2*count f.k 1 at room
  apply hw44
  exact ⟨by clear * - room short; omega,short⟩
 have window:ResidualWindow f:=⟨lower,upper,hw.trans (by decide),seed,height,charge⟩
 by_cases save:2097163+11*count f.k 3≤7*(f.WF-5242874)+8*(count f.k 0+count f.k 1) →
   954*(f.WF-5242874)+1272*(count f.k 0+count f.k 1)+93*(exceptionalCount f+count f.k 3)≤301900000+1100*count f.k 3
 ·have geom:=gate41_geometry f kcap lower v3 vn refined peak fourth short pl forced53 save charge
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
set_option maxHeartbeats 2300000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
def Tame47 (D:KerD45Data):Prop:=
 1000000*((D.W_F:ℤ)-5242874)+2417031*(D.n0:ℤ)+1208394*(D.n1:ℤ)-
  1109437*(D.n3:ℤ)-74473*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+
   29000*(B6407H16Total.nativeExceptional D:ℤ)<285195000000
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
  (∀z∈U,∃d:NativeAt f z (P z) (Az z),∃s:KerD45Syzygy d.D,
   (∀i,d.D.k i≤3)∧(GTame47 s∨AbInput47 s)) →
  (U.image P).card<16000000000000000
open B6407NativePlace in
def Close47:Prop:=Separate49∧ScalarLaw51 ∧
 ∀ {u₀ u₁:I→ K} {q:ℕ},q=1∨q=2 → ∀ f:Model u₀ u₁ q,ResidualWindow f →
  ∀ (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I),
   (∀ z∈S,Nonempty (NativeAt f z (P z) (Az z))) →
   (∀ z∈S,G_val f.WF f.k (Az z)<72501) →
  (∃nn:ℕ,∀ z∈S,∀ d:NativeAt f z (P z) (Az z),(denominator (d.D.gj 2)).natDegree=nn) →
  (∀z∈S,BadOn6407 u₀ u₁ (Az z)) →
  ∀ W:Finset K,W ⊆ S→10000000000000000≤ W.card →
  ∀ cap:ℕ,(((∀ z∈W,Labels47 f P Az (@GTame47) z)∧cap=5080000000000000000) ∨
   ((∀ z∈W,Labels47 f P Az (@AbInput47) z)∧cap=5080000000000000000)) →
  FamilyPayment u₀ u₁ q W P Az (cap*q)
end
section
def JetLabel47:Prop:=
 ∀ {u₀ u₁:I→ K} {q:ℕ},q=1∨q=2 → ∀ f:Model u₀ u₁ q,
  ResidualWindow f→B6407SmallGateOrdinary.Geometry f→B6407SmallGateOrdinary.DerivativeGate f →
  (f.WF-5242874+2*(B6407GateOrdinary.count f.k 0+B6407GateOrdinary.count f.k 1)≤496600) →
  ∀ (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I),
   (∀ z∈S,Nonempty (NativeAt f z (P z) (Az z))) →
   (∀ z∈S,G_val f.WF f.k (Az z)<72501) →
  (429000≤ f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1 →
    ∀ z∈S,G_val f.WF f.k (Az z)<((if 458000≤ f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1 then (49000-((min 4200 (3*((f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1)-458000)/10):ℕ):ℤ)-(B6407GateOrdinary.count f.k 3:ℤ)/204) else 57000)-(B6407GateOrdinary.count f.k 3:ℤ)/3)) →
   (∀ z∈S,2*(f.WF:ℤ)-6*wY+2< B6407Density.density f.k (Az z)) →
   ∀ z∈S,∀ d:NativeAt f z (P z) (Az z),LowRepresentative d →
    ∀ s:KerD45Syzygy d.D,
     (d.D.gj 1≠0 → ∃ p qWr r:K[X],qWr≠0 ∧
      p^2=(d.D.gj 2*d.D.gj 0).derivative∧qWr^2=(d.D.gj 2*d.D.gj 1).derivative ∧
      r^2=(d.D.gj 1*d.D.gj 0).derivative) →
     ∀ den:K[X][X],IsReduced ((f.F.coeff 1).coeff 4) den →
     (∀ z∈S,∀ d:NativeAt f z (P z) (Az z),
      (denominator (d.D.gj 2)).natDegree=den.natDegree) →
     CubicJetsStable f z→MiddleStable f z →
     FamilyPayment u₀ u₁ q S P Az (5647000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) ∨
      GTame47 s∨B6407NativePlace.AbInput47 s
def JetStabilizedPricing:Prop:=JetLabel47∧Close47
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
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<72501)
  (stable49:(∃nn:ℕ,∀ z∈S,∀ d:NativeAt f z (P z) (Az z),(denominator (d.D.gj 2)).natDegree=nn))
  (bad:∀z∈S,BadOn6407 u₀ u₁ (Az z))
  (W:Finset K) (sub:W ⊆ S)
  (few:(S \ W).card≤ q*546000000000000000)
  (each: ∀ z∈W,
   FamilyPayment u₀ u₁ q S P Az (5647000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) ∨
   Labels47 f P Az (@GTame47) z∨Labels47 f P Az (@AbInput47) z):
  FamilyPayment u₀ u₁ q S P Az (5647000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=by
 classical
 by_contra notpaid
 let V:=W.filter (Labels47 f P Az (@GTame47))
 have sw:V ⊆ W:=Finset.filter_subset _ _
 have val (J:Finset K) (inc:J ⊆ W) (cap:ℕ)
   (cases:((∀z∈J,Labels47 f P Az (@GTame47) z)∧cap=5080000000000000000) ∨
    ((∀z∈J,Labels47 f P Az (@AbInput47) z)∧cap=5080000000000000000)):
   FamilyPayment u₀ u₁ q J P Az (cap*q):=by
  by_cases large:10000000000000000≤ J.card
  ·exact core.2.2.2 hq f window S P Az native gap stable49 bad J (inc.trans sub) large cap cases
  apply small_payment47
  rcases cases with ⟨_,rfl⟩|⟨_,rfl⟩<;>omega
 have b:=val V sw 5080000000000000000 (.inl ⟨fun _ hz=> (Finset.mem_filter.mp hz).2,rfl⟩)
 have size:=Finset.card_sdiff_add_card_eq_card sw
 have av: ∀ z∈W \ V,Labels47 f P Az (@AbInput47) z:=by
  intro z hz
  obtain ⟨inc,exc⟩:=Finset.mem_sdiff.mp hz
  exact ((each z inc).resolve_left notpaid).resolve_left
   (fun p=> exc (Finset.mem_filter.mpr ⟨inc,p⟩))
 have c:=val (W \ V) Finset.sdiff_subset 5080000000000000000 (.inr ⟨av,rfl⟩)
 apply notpaid
 apply widen (E:=S \ W) (cap:=5080000000000000000*q+1000*q)
 ·rw[Finset.sdiff_sdiff_eq_self sub]
  by_cases large:1000≤ V.card
  ·have gs: ∀z∈V,Labels47 f P Az (@GTame47) z:=fun _ hz=> (Finset.mem_filter.mp hz).2
   have empty:W \ V = ∅ :=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    exact fun z hz=> core.2.1 hq f window P Az V large gs z (av z hz)
   exact combine47 sw b (small_payment47 (by rw[empty,Finset.card_empty];omega))
  ·rw[Nat.add_comm]
   exact combine47 sw (small_payment47 (by omega)) c
 ·unfold escapeReserve denominatorReserve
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
 change 1478101≤ d.D.Az.card at many
 change d.D.n0+d.D.n1+d.D.n2+d.D.n3=2097152 at ns
 push_cast at gap
 norm_num[wY]
 omega
theorem native_small_payment_6430 (core:JetStabilizedPricing)
  {u₀ u₁:I→ K} {q:ℕ} (hq:q=1∨q=2) (f:Model u₀ u₁ q)
  (lower:5242874≤ f.WF) (upper:f.WF<5872020)
  (seed:wYZ q f.F≤1902) (height:B6402MixedDegree.mixed q f.F≤42*q)
  (charge:B6407LabelAlphabet.charge f<226950)
  (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
  (gap44: ∀ z∈S,G_val f.WF f.k (Az z)<(if BLarge0X42.shortBand f.WF f.k then 72501 else 79501))
  (gap49:429000≤ f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1 →
   ∀ z∈S,G_val f.WF f.k (Az z)<((if 458000≤ f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1 then (49000-((min 4200 (3*((f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1)-458000)/10):ℕ):ℤ)-(B6407GateOrdinary.count f.k 3:ℤ)/204) else 57000)-(B6407GateOrdinary.count f.k 3:ℤ)/3)):
  FamilyPayment u₀ u₁ q S P Az (5647000000000000000*q-500000000*q):=by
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
 obtain ⟨EE,escapeLoss,avoids⟩:=remove_escapes_of_low_gap hq f window.seed window.upper S P Az D geometry.determinant gap pd agree bad
 have WFhi:f.WF≤5637500:=window.weightCap
 have hht106:B6402MixedDegree.mixed q f.F<106*q:=window.height.trans_lt (by omega)
 obtain ⟨den,ED,red,denLoss,stays⟩:=stable_denominator_small f WFhi hht106
 obtain ⟨EJ,jetLoss,cleanJet⟩:=stable_cubic_jets f hht106.le
 obtain ⟨EM,midLoss,cleanMid⟩:=stable_middle f hht106.le
 let E:=EE∪(ED∪(EJ∪EM))
 have loss:E.card≤ escapeReserve q+denominatorReserve q:=by
  have card:=(Finset.card_union_le EE (ED∪(EJ∪EM))).trans
   (Nat.add_le_add_left ((Finset.card_union_le ED (EJ∪EM)).trans
    (Nat.add_le_add_left (Finset.card_union_le EJ EM) ED.card)) EE.card)
  change E.card≤_ at card
  unfold escapeReserve denominatorReserve at *
  omega
 let U:=S\E
 have back (z:K) (h:z∈U):z∈S:=(Finset.mem_sdiff.mp h).1
 have room:escapeReserve q+denominatorReserve q≤5647000000000000000*q-500000000*q:=by
  unfold escapeReserve denominatorReserve
  omega
 apply widen (E:=E) (cap:=5647000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q)
 ·let W:=U.filter fun z=> (Az z).card<1483005
  have sw:W ⊆ U:=Finset.filter_subset _ _
  apply mergeJet47 core hq f window U P Az (fun z hz=> native z (back z hz))
   (fun z hz=> gap z (back z hz))
   ⟨den.natDegree,fun z hz d=> stays z
     (fun he=> (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_right _ (Finset.mem_union_left _ he))) (P z) (Az z) d⟩
   (fun z hz=>bad z (back z hz)) W sw
  ·have all (z:K) (hz:z∈ U \ W):B6407NativeHighFitLabels.threshold≤(Az z).card:=by
    obtain ⟨inc,exc⟩:=Finset.mem_sdiff.mp hz
    exact Nat.le_of_not_gt (fun lt=> exc (Finset.mem_filter.mpr ⟨inc,lt⟩))
   have c:=B6407NativeHighFitLabels.card_le hq (U \ W) P Az
    (fun z hz=> pd z (back z (Finset.mem_sdiff.mp hz).1)) all
    (fun z hz=> agree z (back z (Finset.mem_sdiff.mp hz).1))
    (fun z hz=> bad z (back z (Finset.mem_sdiff.mp hz).1))
   exact c
  ·intro z hzW
   obtain ⟨h,sz⟩:=Finset.mem_filter.mp hzW
   have zS:=back z h
   let r:=D z zS
   have rLow:=make_low_representative window r sz (gap z zS) (dense z zS)
   have dt:3*r.D.W_F-8*wY+1<2*(∑ i:I,KerD45Data.detOrd (r.D.k i)):=by
    rw[r.weight,r.orders]
    exact geometry.determinant
   have ft:2*r.D.W_F-6*wY+2<∑ i∈r.D.Az,2*r.D.k i:=
    fit_load_of_low_gap r.D (r.weight.symm ▸ window.upper)
     (by rw[r.weight,r.orders,r.fitSet];exact gap z zS)
   obtain ⟨s⟩:=(native_plane_or_escape r.D dt ft).resolve_left
    (avoids z zS (fun he=> (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ he)))
   have cap (i:I):f.k i≤3:=r.orders ▸ rLow.orderCap i
   have cs:=B6407GateOrdinary.same_counts r cap
   have affineLoad:r.D.W_F+1-5*wY+2*(r.D.n0+r.D.n1)<496601:=by
    rw[r.weight,cs.1,cs.2.1]
    have pl:=geometry.plane
    norm_num[wY]
    omega
   apply labelOr47 r s
   exact core.1 hq f window geometry derivativeGate plane U P Az (fun z hz=> native z (back z hz))
    (fun z hz=> gap z (back z hz))
    (fun wide z hz=> gap49 wide z (back z hz))
    (fun z hz=> dense z (back z hz)) z h r rLow s
    (fun bn=> B6407NativePlace.native_wronskian_square_roots bn affineLoad)
    den red (fun z hz d=> stays z
     (fun he=> (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_right _ (Finset.mem_union_left _ he))) (P z) (Az z) d)
    (cleanJet z (fun he=> (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ he)))))
    (cleanMid z (fun he=> (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ he)))))
 ·unfold escapeReserve denominatorReserve at *
  omega
