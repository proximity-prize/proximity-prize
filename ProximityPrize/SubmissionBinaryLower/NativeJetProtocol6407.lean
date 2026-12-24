import ProximityPrize.SubmissionBinaryLower.GateFront63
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
set_option maxHeartbeats 1950000
set_option maxRecDepth 16000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem gates_or_payment_6430 {u₀ u₁:I→ K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (lower:5242874≤ f.WF) (upper:f.WF<5872020)
  (seed:wYZ q f.F≤1902) (height:mixed q f.F≤42*q)
  (charge:B6407LabelAlphabet.charge f<237600)
  (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap44: ∀ z∈S,G_val f.WF f.k (Az z)<(if BLarge0X42.shortBand f.WF f.k then 72501 else 79501)):
  FamilyPayment u₀ u₁ q S P Az (5659000000000000000*q-500000000*q) ∨
   ((∀ z∈S,G_val f.WF f.k (Az z)<72501)∧ResidualWindow f∧Geometry f∧DerivativeGate f ∧
    f.WF-5242874+2*(count f.k 0+count f.k 1)≤501248):=by
 rcases gate_front63 hq f lower upper seed height charge S P Az native gap44 with
   paid | ⟨closed,window,kcap,fourth,short41b,pl,geometry⟩
 ·exact Or.inl paid
 by_cases save:2097163+11*count f.k 3≤7*(f.WF-5242874)+8*(count f.k 0+count f.k 1) →
   952*(f.WF-5242874)+1268*(count f.k 0+count f.k 1)+86*(exceptionalCount f+count f.k 3)≤302400000+1111*count f.k 3
 ·have geom:=geometry (B6407NativePlace.Fourth47.native47 charge short41b pl save)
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
   33295*(B6407H16Total.nativeExceptional D:ℤ)<286898000000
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
  (U.image P).card<8000000000000001
open B6407NativePlace in
def Close47:Prop:=Separate49∧ScalarLaw51 ∧
 ∀ {u₀ u₁:I→ K} {q:ℕ},q=1∨q=2 → ∀ f:Model u₀ u₁ q,ResidualWindow f →
  ∀ (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I),
   (∀ z∈S,Nonempty (NativeAt f z (P z) (Az z))) →
   (∀ z∈S,G_val f.WF f.k (Az z)<72501) →
  (∃nn:ℕ,∀ z∈S,∀ d:NativeAt f z (P z) (Az z),(denominator (d.D.gj 2)).natDegree=nn) →
  (∀z∈S,BadOn6407 u₀ u₁ (Az z)) →
  ∀ W:Finset K,W ⊆ S→10000000000000000≤ W.card →
  ∀ cap:ℕ,(((∀ z∈W,Labels47 f P Az (@GTame47) z)∧cap=5648000000000000000) ∨
   ((∀ z∈W,Labels47 f P Az (@AbInput47) z)∧cap=5648000000000000000)) →
  FamilyPayment u₀ u₁ q W P Az (cap*q)
end
section
def JetLabel47:Prop:=
 ∀ {u₀ u₁:I→ K} {q:ℕ},q=1∨q=2 → ∀ f:Model u₀ u₁ q,
  ResidualWindow f→B6407SmallGateOrdinary.Geometry f→B6407SmallGateOrdinary.DerivativeGate f →
  (f.WF-5242874+2*(B6407GateOrdinary.count f.k 0+B6407GateOrdinary.count f.k 1)≤501248) →
  ∀ (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I),
   (∀ z∈S,Nonempty (NativeAt f z (P z) (Az z))) →
   (∀ z∈S,G_val f.WF f.k (Az z)<72501) →
  (429000≤ f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1 →
    ∀ z∈S,G_val f.WF f.k (Az z)<((if 449300≤ f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1 then (53500-((min 8300 (3*((f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1)-449300)/10):ℕ):ℤ)-(B6407GateOrdinary.count f.k 3:ℤ)/204) else (57000-((min 3500 (((f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1)-429000)/5):ℕ):ℤ)))-(B6407GateOrdinary.count f.k 3:ℤ)/3)-(((Az z).card-1477860:ℕ):ℤ)) →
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
     FamilyPayment u₀ u₁ q S P Az (5659000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) ∨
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
  (highPay:FamilyPayment u₀ u₁ q (S \ W) P Az (10000000000000000*q))
  (each: ∀ z∈W,
   FamilyPayment u₀ u₁ q S P Az (5659000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) ∨
   Labels47 f P Az (@GTame47) z∨Labels47 f P Az (@AbInput47) z):
  FamilyPayment u₀ u₁ q S P Az (5659000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=by
 classical
 by_contra notpaid
 let V:=W.filter (Labels47 f P Az (@GTame47))
 have sw:V ⊆ W:=Finset.filter_subset _ _
 have val (J:Finset K) (inc:J ⊆ W) (cap:ℕ)
   (cases:((∀z∈J,Labels47 f P Az (@GTame47) z)∧cap=5648000000000000000) ∨
    ((∀z∈J,Labels47 f P Az (@AbInput47) z)∧cap=5648000000000000000)):
   FamilyPayment u₀ u₁ q J P Az (cap*q):=by
  by_cases large:10000000000000000≤ J.card
  ·exact core.2.2.2 hq f window S P Az native gap stable49 bad J (inc.trans sub) large cap cases
  apply small_payment47
  rcases cases with ⟨_,rfl⟩|⟨_,rfl⟩<;>omega
 have b:=val V sw 5648000000000000000 (.inl ⟨fun _ hz=> (Finset.mem_filter.mp hz).2,rfl⟩)
 have size:=Finset.card_sdiff_add_card_eq_card sw
 have av: ∀ z∈W \ V,Labels47 f P Az (@AbInput47) z:=by
  intro z hz
  obtain ⟨inc,exc⟩:=Finset.mem_sdiff.mp hz
  exact ((each z inc).resolve_left notpaid).resolve_left
   (fun p=> exc (Finset.mem_filter.mpr ⟨inc,p⟩))
 have c:=val (W \ V) Finset.sdiff_subset 5648000000000000000 (.inr ⟨av,rfl⟩)
 apply notpaid
 have payW:FamilyPayment u₀ u₁ q W P Az (5648000000000000000*q+1000*q):=by
  by_cases large:1000≤ V.card
  ·have gs: ∀z∈V,Labels47 f P Az (@GTame47) z:=fun _ hz=> (Finset.mem_filter.mp hz).2
   have empty:W \ V = ∅ :=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    exact fun z hz=> core.2.1 hq f window P Az V large gs z (av z hz)
   exact combine47 sw b (small_payment47 (by rw[empty,Finset.card_empty];omega))
  ·rw[Nat.add_comm]
   exact combine47 sw (small_payment47 (by omega)) c
 apply widen (E:=∅) (cap:=5648000000000000000*q+1000*q+10000000000000000*q)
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
theorem native_small_payment_6430 (core:JetStabilizedPricing)
  {u₀ u₁:I→ K} {q:ℕ} (hq:q=1∨q=2) (f:Model u₀ u₁ q)
  (lower:5242874≤ f.WF) (upper:f.WF<5872020)
  (seed:wYZ q f.F≤1902) (height:B6402MixedDegree.mixed q f.F≤42*q)
  (charge:B6407LabelAlphabet.charge f<237600)
  (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
  (gap44: ∀ z∈S,G_val f.WF f.k (Az z)<(if BLarge0X42.shortBand f.WF f.k then 72501 else 79501))
  (gap49:429000≤ f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1 →
   ∀ z∈S,G_val f.WF f.k (Az z)<((if 449300≤ f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1 then (53500-((min 8300 (3*((f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1)-449300)/10):ℕ):ℤ)-(B6407GateOrdinary.count f.k 3:ℤ)/204) else (57000-((min 3500 (((f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1)-429000)/5):ℕ):ℤ)))-(B6407GateOrdinary.count f.k 3:ℤ)/3)-(((Az z).card-1477860:ℕ):ℤ)):
  FamilyPayment u₀ u₁ q S P Az (5659000000000000000*q-500000000*q):=by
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
 have WFhi:f.WF≤5641478:=window.weightCap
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
 have room:escapeReserve q+denominatorReserve q≤5659000000000000000*q-500000000*q:=by
  unfold escapeReserve denominatorReserve
  omega
 apply widen (E:=E) (cap:=5659000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q)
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
    fit_load_of_low_gap r.D (r.weight.symm ▸ window.upper)
     (by rw[r.weight,r.orders,r.fitSet];exact gap z zS)
   obtain ⟨s⟩:=(native_plane_or_escape r.D dt ft).resolve_left
    (avoids z zS (fun he=> (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ he)))
   have cap (i:I):f.k i≤3:=r.orders ▸ rLow.orderCap i
   have cs:=B6407GateOrdinary.same_counts r cap
   have affineLoad:r.D.W_F+1-5*wY+2*(r.D.n0+r.D.n1)<501249:=by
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
