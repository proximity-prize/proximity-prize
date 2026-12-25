import ProximityPrize.SubmissionBinaryLower.GroupOfZ45BigExteriorMoments6430
import ProximityPrize.SubmissionBinaryLower.ZJointHigh64
import ProximityPrize.SubmissionBinaryLower.ZCleanLow64
import ProximityPrize.SubmissionBinaryLower.ZCleanHigh64
import ProximityPrize.SubmissionBinaryLower.ZSmallPrice63
import ProximityPrize.SubmissionBinaryLower.ZGlobal60
import ProximityPrize.SubmissionBinaryLower.WindowCharge48
import ProximityPrize.SubmissionBinaryLower.Z45OuterExteriorJetCap1_6430


set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6401FactorBound (G_val)
open B6407Table4Common B6407NativePlace B6407ScaledShearPullback B6407SmallGateOrdinary
open B6407GradedShear B6407HomogeneousShear
open B6407MixedTotal (three regular)
open B6407GateOrdinary (count same_counts)
open B6407H16Total (exceptionalCount)
open B6407TerminalResultant (planeMap planeValue)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K}
private theorem vcap49 {e v:ℕ} (h:e+3*v≤244799):e+3*v≤244800∧v≤81600:=by omega
theorem payment_of_zero_middle6430 (_price:B6445Zero.JointPrice62 (AlgebraicClosure K)) (hq:q=1∨q=2) (window:ResidualWindow f)
  (geom:Geometry f) (derivativeGate:B6407SmallGateOrdinary.DerivativeGate f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤504800)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<72501)
  (hz:z∈S) (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (s:KerD45Syzygy d.D) (mid:d.D.gj 1=0) (clean:MiddleStable f z)
  (R T:E) (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
    (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree):
  FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q):=by
 by_cases large:1000000<S.card
 ·have ev:=window_charge6430 window
  have agreement (t:K) (ht:t∈S):B6430StrongFourthGates.A6430≤(Az t).card:=by
   obtain ⟨u⟩:=native t ht
   rw[←u.fitSet]
   exact u.D.hAz_card
  have wl:=window.lower
  have basic:=B6430ZeroMiddleDirect.zero_middle_direct_row s mid low.orderCap R T normal
  let h:=8*(d.D.W_F-5242874)+12*d.D.n0+7*d.D.n1-2097176
  have co:(h:ℤ)=8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176:=by
   have hw:5242874≤d.D.W_F:=by rw[d.weight];exact wl
   unfold h
   clear * - hw basic
   omega
  have band:(20971520+780*(d.D.n3:ℤ)≤23*((d.D.W_F:ℤ)-5242874)+80*(d.D.n0:ℤ)+167*(d.D.n1:ℤ)+80*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)∨8388608+128*(d.D.n3:ℤ)≤12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))∨4*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+9*(d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)≥1677635∨12*((d.D.W_F:ℤ)-5242874)≤12*(d.D.n0:ℤ)+20*(d.D.n1:ℤ)+9*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)):=by
   by_cases outer:(20971520+780*(d.D.n3:ℤ)≤23*((d.D.W_F:ℤ)-5242874)+80*(d.D.n0:ℤ)+167*(d.D.n1:ℤ)+80*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)∨8388608+128*(d.D.n3:ℤ)≤12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)))
   ·rcases outer with room|space
    ·exact .inl room
    exact .inr (.inl space)
   right;right
   push Not at outer
   obtain ⟨small1,small2⟩:=outer
   have wld:5242874≤d.D.W_F:=by rw[d.weight];exact wl
   have vcut:16*d.D.n3≤h:=by unfold h;clear * - basic wld;omega
   have space:12*(d.D.W_F-5242874)+20*d.D.n0+21*(d.D.n1+h)<4*2097152+128*d.D.n3:=by
    clear * - small2 co wld;omega
   have upper:8*(d.D.W_F-5242874)+12*d.D.n0+7*d.D.n1≤h+2097176:=by
    clear * - co wld;omega
   have lowerN:d.D.n1+h≤370000:=by
    clear * - small1 small2 wld vcut co;omega
   by_cases heavy:1677635≤4*(d.D.W_F-5242874)+12*d.D.n0+9*d.D.n1+h
   ·left;clear * - heavy co wld;omega
   have bound:=B6443Zero.low_band65 s mid low.orderCap R T normal h upper lowerN space (by omega)
   right;clear * - bound co wld;omega
  obtain ⟨Q,F,qn,qd,exc,seed,wt,van,deficit⟩:=
   B6445Outer.native_jetcap1_certificate_6430 hq f window.lower
    (le_trans window.weightCap (by decide)) window.height
    plane derivativeGate (vcap49 ev).1 (vcap49 ev).2 geom S P Az native agreement gap hz d low s mid clean
    R T normal band den red stable large
  have ticket:SliceTicket u₀ u₁ q (S \ F) P Az (5929000000000000000*q):=
   SliceTicket.lineOrder Q 3088 16796 (459241435*q) 18145435267 341310999
    (B6445Outer.jetcap1Witness q)
    (B6445Outer.jetcap1_allowance_receipt q hq) qn qd seed wt
    (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
    (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
  refine ⟨F,1,fun _=> S \ F,fun _=> 5929000000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
  ·intro v hv
   by_cases he:v∈F
   ·exact Finset.mem_union_left _ he
   ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hv,he⟩⟩)
  ·rw[Fin.sum_univ_one]
   unfold coreBudget6430 escapeReserve denominatorReserve
   omega
 ·refine ⟨S,0,Fin.elim0,Fin.elim0,fun i=> Fin.elim0 i,Finset.subset_union_left,fun i=> Fin.elim0 i,?_⟩
  simp only[Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
end
