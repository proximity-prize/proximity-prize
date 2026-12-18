import ProximityPrize.SubmissionBinaryLower.GateForced53
import ProximityPrize.SubmissionBinaryLower.EarlyTail48
import ProximityPrize.SubmissionBinaryLower.FourthJoin47
import ProximityPrize.SubmissionBinaryLower.GroupOfLarge0X42Profiles6430
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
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
  simp only [B6407LabelAlphabet.exceptions,regular,Finset.mem_filter,Finset.mem_univ,true_and]
  tauto
 rw [eq]
 rfl
def coarse43Witness (q:ℕ):B6407IntFarkas.CapWitness:=
 ⟨true,301,(if q=1 then 2522306392 else 1893121795),(if q=1 then 340 else 453),(if q=1 then 407 else 422),(if q=1 then 429679 else 429664),3072903108,(if q=1 then 2528891083 else 3793469054),0,0⟩
def regular43Witness (q:ℕ):B6407IntFarkas.CapWitness:=
 ⟨true,760,(if q=1 then 6372225702 else 4779169277),(if q=1 then 393 else 524),(if q=1 then 194 else 211),(if q=1 then 429892 else 429875),7766621994,(if q=1 then 6379452594 else 9569557318),0,0⟩
def fourth43Witness (q:ℕ):B6407IntFarkas.CapWitness:=
 ⟨true,946,(if q=1 then 7890069138 else 5942146832),(if q=1 then 302 else 401),(if q=1 then 154 else 167),(if q=1 then 429932 else 429919),9668651869,(if q=1 then 7940409334 else 11910974156),0,0⟩
def short43Witness (q:ℕ):B6407IntFarkas.CapWitness:=
 ⟨true,1104,(if q=1 then 9256033726 else 6916314090),(if q=1 then 269 else 360),(if q=1 then 134 else 145),(if q=1 then 429952 else 429941),11284354667,(if q=1 then 9264261285 else 13896747464),0,0⟩
def peak43Witness (q:ℕ):B6407IntFarkas.CapWitness:=
 ⟨true,477,(if q=1 then 4001545452 else 2996152150),(if q=1 then 748 else 999),(if q=1 then 324 else 356),(if q=1 then 429762 else 429730),4872673313,(if q=1 then 4002250197 else 6003822339),0,0⟩
def plane43Witness (q:ℕ):B6407IntFarkas.CapWitness:=
 ⟨true,1012,8791161911,338,151,429935,10343565696,(if q=1 then 8791339021 else 17582678042),0,0⟩
def forced43Witness (q:ℕ):B6407IntFarkas.CapWitness:=
 ⟨true,249,(if q=1 then 2092158354 else 1565765948),(if q=1 then 467 else 624),(if q=1 then 499 else 519),(if q=1 then 429587 else 429567),2541152820,(if q=1 then 2093172798 else 3139905379),0,0⟩
private theorem pay_coarse_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Gate1Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5647000000000000000*q - 500000000*q):=by
 obtain ⟨Q,qn,qd,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q S P Az (5645200000000000000*q):=
  SliceTicket.lineOrder Q 3000 12110 (750038220*q) 13400000000 64337000
   (coarse43Witness q) (by rcases hq with rfl|rfl <;> decide +kernel) qn qd ht wt van deficit
 refine ⟨∅,1,fun _=> S,fun _=> 5645200000000000000*q,fun _=> Finset.Subset.refl _,?_,fun _=> ticket,?_⟩
 ·exact fun z hz=> Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 ·rw [Fin.sum_univ_one,Finset.card_empty];omega
private theorem pay_regular_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Regular41.Gate2Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5647000000000000000*q - 500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5645200000000000000*q):=
  SliceTicket.lineOrder Q 9513 36665 (726769785*q) 39129527911 163034200
   (regular43Witness q) (by rcases hq with rfl|rfl <;> decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5645200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw [Fin.sum_univ_one];omega
private theorem pay_fourth_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Fourth41.Gate2Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5647000000000000000*q - 500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5645200000000000000*q):=
  SliceTicket.lineOrder Q 8042 35169 (583791549*q) 37231349497 203050400
   (fourth43Witness q) (by rcases hq with rfl|rfl <;> decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5645200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw [Fin.sum_univ_one];omega
private theorem pay_short_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Short41.Gate2Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5647000000000000000*q - 500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5645200000000000000*q):=
  SliceTicket.lineOrder Q 7880 36587 (500193038*q) 38904246001 236986400
   (short43Witness q) (by rcases hq with rfl|rfl <;> decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5645200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw [Fin.sum_univ_one];omega
private theorem pay_peak_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Peak42.Gate2Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5647000000000000000*q - 500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5645200000000000000*q):=
  SliceTicket.lineOrder Q 13331 44507 (1158408620*q) 46768086537 102090800
   (peak43Witness q) (by rcases hq with rfl|rfl <;> decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5645200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw [Fin.sum_univ_one];omega
private theorem pay_plane_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Gate2Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5647000000000000000*q - 500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5645200000000000000*q):=
  SliceTicket.lineOrder Q 10811 42955 (545678166*q) 46428426053 217331800
   (plane43Witness q) (by rcases hq with rfl|rfl <;> decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5645200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw [Fin.sum_univ_one];omega
private theorem pay_forced_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
  (paid:Forced53.Gate2Certificate u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (5647000000000000000*q - 500000000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5645200000000000000*q):=
  SliceTicket.lineOrder Q 3936 14421 (2000057792*q) 15266293207 53166400
   (forced43Witness q) (by rcases hq with rfl|rfl <;> decide +kernel) qn qd ht wt
   (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E,1,fun _=> S \ E,fun _=> 5645200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw [Fin.sum_univ_one];omega
private theorem gate41_caps (wf x y v:ℕ)
  (lo:5242874≤ wf) (hv:v≤67267) (ht:v≤ wf - 5242874)
  (refined:1000*(wf - 5242874)+1360*(x+y)≤312040000+1051*v)
  (peak:1000*(wf - 5242874)+1334*(x+y)≤354800000+333*v):
  wf≤5621000∧x+y≤229600+2*v:=by omega
private theorem gate41_numeric (wf x y z v:ℕ)
  (lo:5242874≤ wf) (hv:v≤67267) (ht:v≤ wf - 5242874)
  (part:2097152=x+y+z+v)
  (refined:1000*(wf - 5242874)+1360*(x+y)≤312040000+1051*v)
  (peak:1000*(wf-5242874)+1334*(x+y)≤354800000+333*v)
  (fourth:1000*(wf-5242874)+1317*(x+y)≤305140000+1142*v)
  (low46:1000*(wf-5242874)+1310*(2*x+y)≤303665000+1195*v)
  (pl:wf - 5242874+2*(x+y)≤480220):
  (3*wf - 8*1048575+1 < 2*(z*2+v*5)) ∧
  (wf - 5242874+2*(x+y) < 480221) ∧
  (wf - 5242874+2*(x+y) < 480221) ∧
  (wf - 5242874+(x+y) < 524288) ∧
  (5*(wf-5242874)+6*(x+y)<2*1048576) ∧
  (3*(wf-5242874)+4*(x+y)<1048576+2*v):=by
 refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> omega
private theorem gate41_geometry {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i≤3) (lo:5242874≤ f.WF)
  (hv:count f.k 3≤67267) (ht:count f.k 3≤ f.WF - 5242874)
  (refined:1000*(f.WF - 5242874)+1360*(count f.k 0+count f.k 1) ≤
   312040000+1051*count f.k 3)
  (peak:1000*(f.WF-5242874)+1334*(count f.k 0+count f.k 1)≤354800000+333*count f.k 3)
  (fourth:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤305140000+1142*count f.k 3)
  (short:1000*(f.WF-5242874)+1310*(2*count f.k 0+count f.k 1)≤303665000+1195*count f.k 3)
  (pl:f.WF - 5242874+2*(count f.k 0+count f.k 1)≤480220)
  (plane52:f.WF-5242874+4*count f.k 0+2*count f.k 1+2*count f.k 3≤548000)
  (save:2097163+11*count f.k 3≤7*(f.WF-5242874)+8*(count f.k 0+count f.k 1) →
   exceptionalCount f+count f.k 3≤131620):
  B6407LabelAlphabet.charge f < 201801→Geometry f∧DerivativeGate f:=by
 intro charge
 have part:=B6407GateOrdinary.sum_by_k (Finset.univ:Finset I) f.k kcap (fun _=> 1)
 simp only [Finset.sum_const,smul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at part
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at part
 obtain ⟨det,p₀,p₁,h,r,derivative⟩:=gate41_numeric _ _ _ _ _ lo hv ht part refined peak fourth short pl
 refine ⟨⟨?_,B6407NativePlace.Fourth47.native47 charge short pl save,p₀,p₁,refined,short,by omega,h,r,plane52⟩,derivative⟩
 unfold DeterminantGate
 rw [B6407GateOrdinary.determinant_sum f.k kcap]
 exact det
private theorem gate41_n3 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i≤3) {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az):
  count f.k 3≤ f.WF - 5242874:=by
 rw [← (B6407GateOrdinary.same_counts d kcap).2.2.2, ← d.weight]
 have bound:=d.D.n3_2nt_le
 change d.D.n3+2*d.D.nt≤ d.D.W_F+1 - 5242875 at bound
 omega
theorem gates_or_payment_6430 {u₀ u₁:I→ K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (lower:5242874≤ f.WF) (upper:f.WF < 5872020)
  (seed:wYZ q f.F≤1902) (height:mixed q f.F≤42*q)
  (height53:HeightWindow53 f)
  (charge:B6407LabelAlphabet.charge f < 201801)
  (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap44: ∀ z∈S,G_val f.WF f.k (Az z) < (if BLarge0X42.shortBand f.WF f.k then 65601 else 70701)):
  FamilyPayment u₀ u₁ q S P Az (5647000000000000000*q - 500000000*q) ∨
   ((∀ z∈S,G_val f.WF f.k (Az z) < 65601)∧ResidualWindow f∧Geometry f∧DerivativeGate f ∧
    f.WF - 5242874+2*(count f.k 0+count f.k 1)≤480220):=by
 have kcap (i:I):f.k i≤3:=
  BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have height':mixed q f.F≤42*q:=by omega
 have ev:(Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f).card +
   3*(three f).card≤201800:=by rw [charge_regular_6430];omega
 have vCap:(three f).card≤67267:=by omega
 have hdegS (z:K) (hz:z∈S):(P z).natDegree≤ wY:=by
  obtain ⟨d⟩:=native z hz;exact d.message ▸ d.D.hPdeg
 have hvanS (z:K) (hz:z∈S):evalContact (evalZContact f.F z) (P z)=0:=by
  obtain ⟨d⟩:=native z hz;rw [← d.message, ← d.contact];unfold B6407Table4Common.KerD45Data.F;exact d.D.hFvan
 have hmanyS (z:K) (hz:z∈S):1478661≤(Az z).card:=by
  obtain ⟨d⟩:=native z hz;rw [← d.fitSet];exact d.D.hAz_card
 have hagreeS (z:K) (hz:z∈S) (i:I):
   i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=by
  obtain ⟨d⟩:=native z hz;rw [← d.fitSet,d.fullFits,d.message,d.received]
 have hforcedS (z:K) (hz:z∈S):three f ⊆ Az z:=by
  intro i hi;obtain ⟨d⟩:=native z hz;rw [← d.fitSet]
  exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
 have hgapS (z:K) (hz:z∈S):G_val f.WF f.k (Az z)≤70700:=by
  have h:=gap44 z hz;split at h <;> omega
 have hgap0 (z:K) (hz:z∈S):0≤ G_val f.WF f.k (Az z):=by
  obtain ⟨d⟩:=native z hz
  rw [← d.fitSet, ← d.weight, ← d.orders,gap_native]
  have h1:=d.D.a1_3a2_5a3_le
  have h2:=d.D.hWF_lo
  norm_num [wY] at h1 h2
  omega
 by_cases hasSeed:S.Nonempty
 case neg=>
  left
  have emp:=Finset.not_nonempty_iff_eq_empty.mp hasSeed
  refine ⟨∅,0,Fin.elim0,Fin.elim0,fun i=> i.elim0,?_,fun i=> i.elim0,?_⟩ <;> simp [emp]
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
 have v3:count f.k 3≤67267:=vCap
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
 have pl:f.WF-5242874+2*(count f.k 0+count f.k 1)≤480220:=by omega
 rcases Forced53.gate2_either_cert_or_plane hq f lower hw height' kcap vn hpp ev vCap S P Az
   hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid | forced53
 ·exact Or.inl (pay_forced_6441 hq paid)
 have closed (z:K) (hz:z∈S):G_val f.WF f.k (Az z) < 65601:=by
  have hg:=gap44 z hz
  by_cases hw44:BLarge0X42.shortBand f.WF f.k
  ·simpa only [if_pos hw44] using hg
  by_contra! h
  have fit: ∀ i,f.k i=3→i∈Az z:=fun i hi=>
   hforcedS z hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
  have room:=BLarge0X42.profile_room f.WF lower f.k kcap (Az z) (hmanyS z hz) fit h
  change 307284+2*count f.k 3≤ f.WF - 5242874 +
   4*count f.k 0+2*count f.k 1 at room
  apply hw44
  exact ⟨by clear * - room short; omega,short⟩
 have window:ResidualWindow f:=⟨lower,upper,hw.trans (by decide),seed,height,charge,height53⟩
 by_cases save:2097163+11*count f.k 3≤7*(f.WF-5242874)+8*(count f.k 0+count f.k 1) →
   exceptionalCount f+count f.k 3≤131620
 ·have geom:=gate41_geometry f kcap lower v3 vn refined peak fourth short pl forced53 save charge
  exact Or.inr ⟨closed,window,geom.1,geom.2,pl⟩
 obtain ⟨up,more⟩:=not_imp.mp save
 exact Or.inl (early_tail48 hq window pl fourth native closed kcap up (by omega))
end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
