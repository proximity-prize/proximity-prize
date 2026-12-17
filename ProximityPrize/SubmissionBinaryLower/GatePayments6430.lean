import ProximityPrize.SubmissionBinaryLower.EarlyTail48
import ProximityPrize.SubmissionBinaryLower.FourthJoin47
import ProximityPrize.SubmissionBinaryLower.GroupOfLarge0X42Profiles6430
import ProximityPrize.SubmissionBinaryLower.GroupOfStrongFourthGates6430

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
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option Elab.async false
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
  ⟨true,295,7146534776,120,387,429779,3010987234,(if q=1 then 7146585892 else 14293171784),0,0⟩

def regular43Witness (q:ℕ):B6407IntFarkas.CapWitness:=
  ⟨true,744,20863306957,120,163,430003,7601592554,(if q=1 then 20863456183 else 41726912366),0,0⟩

def fourth43Witness (q:ℕ):B6407IntFarkas.CapWitness:=
  ⟨true,926,19849124250,120,134,430032,9462372439,(if q=1 then 19849266222 else 39698532444),0,0⟩

def short43Witness (q:ℕ):B6407IntFarkas.CapWitness:=
  ⟨true,1080,20740833280,120,117,430049,11036878495,(if q=1 then 20740981630 else 41481963260),0,0⟩

def peak43Witness (q:ℕ):B6407IntFarkas.CapWitness:=
  ⟨true,466,24935556711,120,251,429915,4759302401,(if q=1 then 24935735064 else 49871470128),0,0⟩

def plane43Witness (q:ℕ):B6407IntFarkas.CapWitness:=
  ⟨true,991,24753943348,120,126,430040,10126936684,(if q=1 then 24754120402 else 49508240804),0,0⟩

private theorem pay_coarse_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
    {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
    (paid:Gate1Certificate u₀ u₁ q S P Az):
    FamilyPayment u₀ u₁ q S P Az (5647000000000000000*q - 500000000*q):=by
  obtain ⟨Q,qn,qd,ht,wt,van,deficit⟩:=paid
  have ticket:SliceTicket u₀ u₁ q S P Az (5645200000000000000*q):=
    SliceTicket.lineOrder Q 3000 12110 (750038220*q) 13400000000 62972000
      (coarse43Witness q) (by rcases hq with rfl|rfl <;> decide +kernel) qn qd ht wt van deficit
  refine ⟨∅,1,fun _=> S,fun _=> 5645200000000000000*q,fun _=> Finset.Subset.refl _,?_,fun _=> ticket,?_⟩
  · exact fun z hz=> Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
  · rw [Fin.sum_univ_one,Finset.card_empty];omega

private theorem pay_regular_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
    {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
    (paid:Regular41.Gate2Certificate u₀ u₁ q S P Az):
    FamilyPayment u₀ u₁ q S P Az (5647000000000000000*q - 500000000*q):=by
  obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
  have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5645200000000000000*q):=
    SliceTicket.lineOrder Q 9513 36661 (742465263*q) 39118742115 159575200
      (regular43Witness q) (by rcases hq with rfl|rfl <;> decide +kernel) qn qd ht wt
      (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
  refine ⟨E,1,fun _=> S \ E,fun _=> 5645200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
  · intro z hz
    by_cases he:z∈E
    · exact Finset.mem_union_left _ he
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
  · rw [Fin.sum_univ_one];omega

private theorem pay_fourth_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
    {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
    (paid:Fourth41.Gate2Certificate u₀ u₁ q S P Az):
    FamilyPayment u₀ u₁ q S P Az (5647000000000000000*q - 500000000*q):=by
  obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
  have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5645200000000000000*q):=
    SliceTicket.lineOrder Q 8042 35163 (596463909*q) 37217127555 198742400
      (fourth43Witness q) (by rcases hq with rfl|rfl <;> decide +kernel) qn qd ht wt
      (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
  refine ⟨E,1,fun _=> S \ E,fun _=> 5645200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
  · intro z hz
    by_cases he:z∈E
    · exact Finset.mem_union_left _ he
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
  · rw [Fin.sum_univ_one];omega

private theorem pay_short_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
    {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
    (paid:Short41.Gate2Certificate u₀ u₁ q S P Az):
    FamilyPayment u₀ u₁ q S P Az (5647000000000000000*q - 500000000*q):=by
  obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
  have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5645200000000000000*q):=
    SliceTicket.lineOrder Q 7880 36581 (511362244*q) 38889064751 231958400
      (short43Witness q) (by rcases hq with rfl|rfl <;> decide +kernel) qn qd ht wt
      (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
  refine ⟨E,1,fun _=> S \ E,fun _=> 5645200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
  · intro z hz
    by_cases he:z∈E
    · exact Finset.mem_union_left _ he
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
  · rw [Fin.sum_univ_one];omega

private theorem pay_peak_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
    {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
    (paid:Peak42.Gate2Certificate u₀ u₁ q S P Az):
    FamilyPayment u₀ u₁ q S P Az (5647000000000000000*q - 500000000*q):=by
  obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
  have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5645200000000000000*q):=
    SliceTicket.lineOrder Q 13331 44511 (1185785959*q) 46754258721 99924800
      (peak43Witness q) (by rcases hq with rfl|rfl <;> decide +kernel) qn qd ht wt
      (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
  refine ⟨E,1,fun _=> S \ E,fun _=> 5645200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
  · intro z hz
    by_cases he:z∈E
    · exact Finset.mem_union_left _ he
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
  · rw [Fin.sum_univ_one];omega

private theorem pay_plane_6441 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
    {S:Finset K} {P:K→K[X]} {Az:K→Finset I}
    (paid:Gate2Certificate u₀ u₁ q S P Az):
    FamilyPayment u₀ u₁ q S P Az (5647000000000000000*q - 500000000*q):=by
  obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
  have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5645200000000000000*q):=
    SliceTicket.lineOrder Q 10811 42963 (557274026*q) 46413705445 212720800
      (plane43Witness q) (by rcases hq with rfl|rfl <;> decide +kernel) qn qd ht wt
      (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
  refine ⟨E,1,fun _=> S \ E,fun _=> 5645200000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
  · intro z hz
    by_cases he:z∈E
    · exact Finset.mem_union_left _ he
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
  · rw [Fin.sum_univ_one];omega

private theorem gate41_caps (wf x y v:ℕ)
    (lo:5242874≤ wf) (hv:v≤66055) (ht:v≤ wf - 5242874)
    (refined:1000*(wf - 5242874)+1360*(x+y)≤311160000+1051*v)
    (peak:1000*(wf - 5242874)+1334*(x+y)≤353060000+333*v):
    wf≤5618000∧x+y≤228800+2*v:=by omega

private theorem gate41_numeric (wf x y z v:ℕ)
    (lo:5242874≤ wf) (hv:v≤66055) (ht:v≤ wf - 5242874)
    (part:2097152=x+y+z+v)
    (refined:1000*(wf - 5242874)+1360*(x+y)≤311160000+1051*v)
    (peak:1000*(wf-5242874)+1334*(x+y)≤353060000+333*v)
    (fourth:1000*(wf-5242874)+1317*(x+y)≤304470000+1142*v)
    (low46:1000*(wf-5242874)+1310*(2*x+y)≤303070000+1195*v)
    (pl:wf - 5242874+2*(x+y)≤477960):
    (3*wf - 8*1048575+1 < 2*(z*2+v*5)) ∧
    (wf - 5242874+2*(x+y) < 477961) ∧
    (wf - 5242874+2*(x+y) < 477961) ∧
    (wf - 5242874+(x+y) < 524288) ∧
    (5*(wf-5242874)+6*(x+y)<2*1048576) ∧
    (3*(wf-5242874)+4*(x+y)<1048576+2*v):=by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> omega

private theorem gate41_geometry {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
    (kcap: ∀ i,f.k i≤3) (lo:5242874≤ f.WF)
    (hv:count f.k 3≤66055) (ht:count f.k 3≤ f.WF - 5242874)
    (refined:1000*(f.WF - 5242874)+1360*(count f.k 0+count f.k 1) ≤
      311160000+1051*count f.k 3)
    (peak:1000*(f.WF-5242874)+1334*(count f.k 0+count f.k 1)≤353060000+333*count f.k 3)
    (fourth:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤304470000+1142*count f.k 3)
    (short:1000*(f.WF-5242874)+1310*(2*count f.k 0+count f.k 1)≤303070000+1195*count f.k 3)
    (pl:f.WF - 5242874+2*(count f.k 0+count f.k 1)≤477960)
    (plane52:100*(f.WF-5242874)+540*count f.k 0+200*count f.k 1+11*count f.k 3≤47796000)
    (save:2097163+11*count f.k 3≤7*(f.WF-5242874)+8*(count f.k 0+count f.k 1) →
      exceptionalCount f+count f.k 3≤120000):
    B6407LabelAlphabet.charge f < 198165→Geometry f∧DerivativeGate f:=by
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
    (charge:B6407LabelAlphabet.charge f < 198165)
    (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I)
    (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap44: ∀ z∈S,G_val f.WF f.k (Az z) < (if BLarge0X42.shortBand f.WF f.k then 64601 else 69201)):
    FamilyPayment u₀ u₁ q S P Az (5647000000000000000*q - 500000000*q) ∨
      ((∀ z∈S,G_val f.WF f.k (Az z) < 64601)∧ResidualWindow f∧Geometry f∧DerivativeGate f ∧
        f.WF - 5242874+2*(count f.k 0+count f.k 1)≤477960):=by
  have kcap (i:I):f.k i≤3:=
    BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
  have height':mixed q f.F≤42*q:=by omega
  have ev:(Finset.univ.filter fun i:I=> f.k i=2∧i ∉ regular f).card +
      3*(three f).card≤198164:=by rw [charge_regular_6430];omega
  have vCap:(three f).card≤66055:=by omega
  have hdegS (z:K) (hz:z∈S):(P z).natDegree≤ wY:=by
    obtain ⟨d⟩:=native z hz;exact d.message ▸ d.D.hPdeg
  have hvanS (z:K) (hz:z∈S):evalContact (evalZContact f.F z) (P z)=0:=by
    obtain ⟨d⟩:=native z hz;rw [← d.message, ← d.contact];unfold B6407Table4Common.KerD45Data.F;exact d.D.hFvan
  have hmanyS (z:K) (hz:z∈S):1478741≤(Az z).card:=by
    obtain ⟨d⟩:=native z hz;rw [← d.fitSet];exact d.D.hAz_card
  have hagreeS (z:K) (hz:z∈S) (i:I):
      i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=by
    obtain ⟨d⟩:=native z hz;rw [← d.fitSet,d.fullFits,d.message,d.received]
  have hforcedS (z:K) (hz:z∈S):three f ⊆ Az z:=by
    intro i hi;obtain ⟨d⟩:=native z hz;rw [← d.fitSet]
    exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
  have hgapS (z:K) (hz:z∈S):G_val f.WF f.k (Az z)≤69200:=by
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
  · exact Or.inl (pay_coarse_6441 hq paid)
  rcases Regular41.gate2_either_cert_or_plane hq f lower coarseW height' kcap vn coarseP ev vCap S P Az
      hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid | refined
  · exact Or.inl (pay_regular_6441 hq paid)
  rcases Peak42.gate2_either_cert_or_plane hq f lower coarseW height' kcap vn coarseP ev vCap S P Az
      hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid | peak
  · exact Or.inl (pay_peak_6441 hq paid)
  have v3:count f.k 3≤66055:=vCap
  obtain ⟨hw,hpp⟩:=gate41_caps _ _ _ _ lower v3 vn refined peak
  rcases Fourth41.gate2_either_cert_or_plane hq f lower hw height' kcap vn hpp ev vCap S P Az
      hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid | fourth
  · exact Or.inl (pay_fourth_6441 hq paid)
  rcases Short41.gate2_either_cert_or_plane hq f lower hw height' kcap vn hpp ev vCap S P Az
      hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid | short
  · exact Or.inl (pay_short_6441 hq paid)
  rcases gate2_either_cert_or_plane hq f lower hw height' kcap vn hpp ev vCap S P Az
      hdegS hvanS hmanyS hagreeS hforcedS hgap0 hgapS with paid | plane52
  · exact Or.inl (pay_plane_6441 hq paid)
  have pl:f.WF-5242874+2*(count f.k 0+count f.k 1)≤477960:=by omega
  have closed (z:K) (hz:z∈S):G_val f.WF f.k (Az z) < 64601:=by
    have hg:=gap44 z hz
    by_cases hw44:BLarge0X42.shortBand f.WF f.k
    · simpa only [if_pos hw44] using hg
    by_contra! h
    have fit: ∀ i,f.k i=3→i∈Az z:=fun i hi=>
      hforcedS z hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
    have room:=BLarge0X42.profile_room f.WF lower f.k kcap (Az z) (hmanyS z hz) fit h
    change 306524+2*count f.k 3≤ f.WF - 5242874 +
      4*count f.k 0+2*count f.k 1 at room
    apply hw44
    exact ⟨by clear * - room short; omega,short⟩
  have window:ResidualWindow f:=⟨lower,upper,hw.trans (by decide),seed,height,charge⟩
  by_cases save:2097163+11*count f.k 3≤7*(f.WF-5242874)+8*(count f.k 0+count f.k 1) →
      exceptionalCount f+count f.k 3≤120000
  · have geom:=gate41_geometry f kcap lower v3 vn refined peak fourth short pl plane52 save charge
    exact Or.inr ⟨closed,window,geom.1,geom.2,pl⟩
  obtain ⟨up,more⟩:=not_imp.mp save
  exact Or.inl (early_tail48 hq window pl fourth native closed kcap up (by omega))

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
