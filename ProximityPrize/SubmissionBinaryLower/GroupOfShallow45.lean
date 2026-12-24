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
private theorem pairPayment64 (hq:q=1∨q=2) (U V F G:Finset K) (c d:ℕ)
  (su:U⊆S) (sv:V⊆S) (cover:∀ x∈S,x∈U∨x∈V)
  (ef:F.card≤2097152*(42*q)+1000000000*q) (eg:G.card≤2097152*(42*q)+1000000000*q)
  (budget:c+d≤5926000000000000000*q)
  (left:SliceTicket u₀ u₁ q (U \ F) P Az c)
  (right:SliceTicket u₀ u₁ q (V \ G) P Az d):
  FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q):=by
 refine ⟨F ∪ G,2,![U \ F,V \ G],![c,d],?_,?_,?_,?_⟩
 ·intro i
  fin_cases i
  ·exact Finset.sdiff_subset.trans su
  ·exact Finset.sdiff_subset.trans sv
 ·intro t ht
  by_cases lost:t∈F ∪ G
  ·exact Finset.mem_union_left _ lost
  apply Finset.mem_union_right _
  apply Finset.mem_biUnion.mpr
  rcases cover t ht with a|b
  ·exact ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨a,fun h=>lost (Finset.mem_union_left _ h)⟩⟩
  ·exact ⟨1,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨b,fun h=>lost (Finset.mem_union_right _ h)⟩⟩
 ·intro i
  fin_cases i
  ·exact left
  ·exact right
 ·rw[Fin.sum_univ_two]
  change (F ∪ G).card+(c+d)≤_
  have h:=Finset.card_union_le F G
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega

private theorem split_at_sites64 {L:Type} (P:Finset L→Prop) (u v w r t:ℤ)
 (given:∀ B,P B→
    (v+4*(B.card:ℤ)≤t ∨
    (u+2*(B.card:ℤ)≤512+t∧v+2*(B.card:ℤ)≤1024+t∧w+2*(B.card:ℤ)≤1536+t) ∨
    r+128*(B.card:ℤ)≤35*t)):
 (∀ B,P B→u+2*(B.card:ℤ)≤512+t∧v+2*(B.card:ℤ)≤1024+t∧w+2*(B.card:ℤ)≤1536+t) ∨
 (∀ B,P B→v+4*(B.card:ℤ)≤t ∨ r+128*(B.card:ℤ)≤35*t):=by
 by_cases all:∀ B,P B→u+2*(B.card:ℤ)≤512+t∧v+2*(B.card:ℤ)≤1024+t∧w+2*(B.card:ℤ)≤1536+t
 ·exact Or.inl all
 push_neg at all
 obtain ⟨B,hB,n⟩:=all
 right
 intro A hA
 have h:=given B hB
 have a:=given A hA
 omega
private theorem vcap49 {e v:ℕ} (h:e+3*v≤241199):e+3*v≤241200∧v≤80400:=by omega
theorem payment_of_zero_middle6430 (price:B6445Zero.JointPrice62 (AlgebraicClosure K)) (hq:q=1∨q=2) (window:ResidualWindow f)
  (geom:Geometry f) (derivativeGate:B6407SmallGateOrdinary.DerivativeGate f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤502500)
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
  have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
  have counts:=same_counts d cap
  have nn0:=counts.1
  have nn1:=counts.2.1
  have nn3:d.D.n3=(three f).card:=counts.2.2.2
  have nw:=d.weight
  have wl:=window.lower
  have ne:=B6407H16Total.exceptional_eq_native d
  have basic:=B6430ZeroMiddleDirect.zero_middle_direct_row s mid low.orderCap R T normal
  let h:=8*(d.D.W_F-5242874)+12*d.D.n0+7*d.D.n1-2097176
  have co:(h:ℤ)=8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176:=by
   have hw:5242874≤d.D.W_F:=by rw[d.weight];exact wl
   unfold h
   clear * - hw basic
   omega
  by_cases outer:(4194304+156*(d.D.n3:ℤ)≤5*((d.D.W_F:ℤ)-5242874)+16*(d.D.n0:ℤ)+33*(d.D.n1:ℤ)+16*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)∨8388608+128*(d.D.n3:ℤ)≤12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)))
  ·have band:=outer
   obtain ⟨Q,F,qn,qd,exc,seed,wt,van,deficit⟩:=
    B6445Outer.native_jetcap1_certificate_6430 hq f window.lower
     (le_trans window.weightCap (by decide)) window.height
     plane derivativeGate (vcap49 ev).1 (vcap49 ev).2 geom S P Az native agreement gap hz d low s mid clean
     R T normal band den red stable large
   have ticket:SliceTicket u₀ u₁ q (S \ F) P Az (5929000000000000000*q):=
    SliceTicket.lineOrder Q 3088 16796 (459241435*q) 18263108347 329683399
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
  push_neg at outer
  obtain ⟨small1,small2⟩:=outer
  have wld:5242874≤d.D.W_F:=by rw[d.weight];exact wl
  have room:5*(d.D.W_F-5242874)+16*d.D.n0+33*d.D.n1+16*h<2*2097152+156*d.D.n3:=by
   clear * - small1 co wld;omega
  have space:12*(d.D.W_F-5242874)+20*d.D.n0+21*(d.D.n1+h)<4*2097152+128*d.D.n3:=by
   clear * - small2 co wld;omega
  have upper:8*(d.D.W_F-5242874)+12*d.D.n0+7*d.D.n1≤h+2097176:=by
   clear * - co wld
   omega
  have lowerN:d.D.n1+h≤370000:=by
   have vcut:16*d.D.n3≤h:=by unfold h;omega
   clear * - room space vcut co wld
   omega
  let AtSite:=fun outside:Finset (AlgebraicClosure K)=>
   ∀ x∈outside,(∀ i:I,B6407ExteriorNative.ι (BinaryIRSProfile.domain i)≠x) ∧
    ((d.D.gj 2).map B6407ExteriorNative.ι).eval x=0∧((d.D.gj 0).map B6407ExteriorNative.ι).eval x=0
  have bounds (outside:Finset (AlgebraicClosure K)) (common:AtSite outside):=
   B6445Zero.z45_global (B6445Zero.massPrice63 price) s mid low.orderCap R T normal outside common h upper lowerN room space
  let v:ℤ:=2*(B6407H16Total.nativeExceptional d.D:ℤ)+16*(d.D.n3:ℤ)
  let n:ℤ:=d.D.n1
  have split:=(split_at_sites64 AtSite (n+v) (2*n+v) (3*n+v) (93*n+32*v) h (by
   intro B hb
   have u:=bounds B hb
   unfold n v
   clear * - u
   omega))
  dsimp only [n,v] at split
  rcases split with H|H
  ·have band (outside:Finset (AlgebraicClosure K)) (common:AtSite outside):
     5*((d.D.W_F:ℤ)-5242874)+16*(d.D.n0:ℤ)+33*(d.D.n1:ℤ)+16*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)≤4194304+156*(d.D.n3:ℤ) ∧ 12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))≤8388608+128*(d.D.n3:ℤ) ∧ 1*(d.D.n1:ℤ)+2*((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+2*(outside.card:ℤ)≤512+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176) ∧ 2*(d.D.n1:ℤ)+2*((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+2*(outside.card:ℤ)≤1024+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176) ∧ 3*(d.D.n1:ℤ)+2*((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+2*(outside.card:ℤ)≤1536+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176):=by
    have x:=H outside common
    clear * - x co small1 small2
    omega
   let U:=S.filter fun t=>G_val f.WF f.k (Az t)≤9000
   let V:=S.filter fun t=>9000<G_val f.WF f.k (Az t)
   have subU:U⊆S:=Finset.filter_subset _ _
   have subV:V⊆S:=Finset.filter_subset _ _
   have cover:∀ x∈S,x∈U∨x∈V:=by
    intro x hx
    simp only[U,V,Finset.mem_filter,hx,true_and]
    exact le_or_gt _ _
   obtain ⟨Q1,F1,qn1,qd1,exc1,seed1,wt1,van1,deficit1⟩:=
    B6445JointLow64.native_jetcap1_certificate_6430 hq f window.lower
     (le_trans window.weightCap (by decide)) window.height
     plane derivativeGate (vcap49 ev).1 (vcap49 ev).2 geom S P Az native agreement U subU
     (by intro t ht;norm_num) (by intro t ht;have:=(Finset.mem_filter.mp ht).2;omega)
     hz d low s mid clean R T normal band den red stable large
   have ticket1:SliceTicket u₀ u₁ q (U \ F1) P Az (4330000000000000000*q):=
    SliceTicket.lineOrder Q1 2940 25252 (2959784182*q) 26853708067 36865999
     (B6445JointLow64.jetcap1Witness q)
     (by rcases hq with rfl | rfl<;>decide +kernel) qn1 qd1 seed1 wt1
     (fun z hz=> van1 z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
     (fun z hz=> deficit1 z (Finset.mem_sdiff.mp hz).1)
   obtain ⟨Q2,F2,qn2,qd2,exc2,seed2,wt2,van2,deficit2⟩:=
    B6445JointHigh64.native_jetcap1_certificate_6430 hq f window.lower
     (le_trans window.weightCap (by decide)) window.height
     plane derivativeGate (vcap49 ev).1 (vcap49 ev).2 geom S P Az native agreement V subV
     (by intro t ht;have:=(Finset.mem_filter.mp ht).2;omega) (fun t ht=>gap t (subV ht))
     hz d low s mid clean R T normal band den red stable large
   have ticket2:SliceTicket u₀ u₁ q (V \ F2) P Az (1596000000000000000*q):=
    SliceTicket.lineOrder Q2 1005 8552 (289002126*q) 9142624051 140709999
     (B6445JointHigh64.jetcap1Witness q)
     (by rcases hq with rfl | rfl<;>decide +kernel) qn2 qd2 seed2 wt2
     (fun z hz=> van2 z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
     (fun z hz=> deficit2 z (Finset.mem_sdiff.mp hz).1)
   exact pairPayment64 hq U V F1 F2 _ _ subU subV cover exc1 exc2 (by omega) ticket1 ticket2
  ·have band (outside:Finset (AlgebraicClosure K)) (common:AtSite outside):
     5*((d.D.W_F:ℤ)-5242874)+16*(d.D.n0:ℤ)+33*(d.D.n1:ℤ)+16*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)≤4194304+156*(d.D.n3:ℤ) ∧ 12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))≤8388608+128*(d.D.n3:ℤ) ∧ (2*(d.D.n1:ℤ)+2*((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ)≤(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176) ∨ 93*(d.D.n1:ℤ)+32*(2*((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ))≤35*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)):=by
    have x:=H outside common
    clear * - x co small1 small2
    omega
   let U:=S.filter fun t=>G_val f.WF f.k (Az t)≤32500
   let V:=S.filter fun t=>32500<G_val f.WF f.k (Az t)
   have subU:U⊆S:=Finset.filter_subset _ _
   have subV:V⊆S:=Finset.filter_subset _ _
   have cover:∀ x∈S,x∈U∨x∈V:=by
    intro x hx
    simp only[U,V,Finset.mem_filter,hx,true_and]
    exact le_or_gt _ _
   obtain ⟨Q1,F1,qn1,qd1,exc1,seed1,wt1,van1,deficit1⟩:=
    B6445CleanLow64.native_jetcap1_certificate_6430 hq f window.lower
     (le_trans window.weightCap (by decide)) window.height
     plane derivativeGate (vcap49 ev).1 (vcap49 ev).2 geom S P Az native agreement U subU
     (by intro t ht;norm_num) (by intro t ht;have:=(Finset.mem_filter.mp ht).2;omega)
     hz d low s mid clean R T normal band den red stable large
   have ticket1:SliceTicket u₀ u₁ q (U \ F1) P Az (4770000000000000000*q):=
    SliceTicket.lineOrder Q1 2119 18186 (1136095225*q) 19338040779 106844999
     (B6445CleanLow64.jetcap1Witness q)
     (by rcases hq with rfl | rfl<;>decide +kernel) qn1 qd1 seed1 wt1
     (fun z hz=> van1 z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
     (fun z hz=> deficit1 z (Finset.mem_sdiff.mp hz).1)
   obtain ⟨Q2,F2,qn2,qd2,exc2,seed2,wt2,van2,deficit2⟩:=
    B6445CleanHigh64.native_jetcap1_certificate_6430 hq f window.lower
     (le_trans window.weightCap (by decide)) window.height
     plane derivativeGate (vcap49 ev).1 (vcap49 ev).2 geom S P Az native agreement V subV
     (by intro t ht;have:=(Finset.mem_filter.mp ht).2;omega) (fun t ht=>gap t (subV ht))
     hz d low s mid clean R T normal band den red stable large
   have ticket2:SliceTicket u₀ u₁ q (V \ F2) P Az (1156000000000000000*q):=
    SliceTicket.lineOrder Q2 1417 9148 (250378549*q) 9798408171 117544999
     (B6445CleanHigh64.jetcap1Witness q)
     (by rcases hq with rfl | rfl<;>decide +kernel) qn2 qd2 seed2 wt2
     (fun z hz=> van2 z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
     (fun z hz=> deficit2 z (Finset.mem_sdiff.mp hz).1)
   exact pairPayment64 hq U V F1 F2 _ _ subU subV cover exc1 exc2 (by omega) ticket1 ticket2
 ·refine ⟨S,0,Fin.elim0,Fin.elim0,fun i=> Fin.elim0 i,Finset.subset_union_left,fun i=> Fin.elim0 i,?_⟩
  simp only[Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  unfold coreBudget6430 escapeReserve denominatorReserve
  omega
end
section
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6407Table4Common
open B6402HardFactor B6402MixedDegree B6402PrimarySystem B6402LocalInput P64LineOrder
open B6407HybridP64 (A linePow BadOn6407)
open B6401ListAndMCA (evalZBiPoly)
open B6401PointSurplus (evalZContact_sum_kerD resY_f0_f1_ne_zero_of_irred_deg1)
open B6401FactorBound (G_val resultant_54_ne_zero card_evalZBiPoly_natDegree_lt_le
 card_evalZ_poly_eq_zero_le degZ_resultant_biPoly_le)
open B6407LabelFibre (exceptional leading leading_ne leading_seed_cap order_three_fits order_three_exceptional)
open B6407TangentInterpolation (pivot pivot_exists pivot_degree)
open scoped Classical BigOperators
set_option maxHeartbeats 260000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
open B6407Prefix B6407ExteriorNative B6407ExteriorHasse B6401KerDOrders
variable {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q} {z:K} {P:K[X]} {Az:Finset I}
private theorem odd44 (D:KerD45Data) (x:K):
  (D.f0.map (evalRingHom x)).coeff 3=(D.gj 1).derivative.eval x ∧
  (D.f0.map (evalRingHom x)).coeff 5=(D.gj 2).derivative.eval x:=by
 have b:D.f0.coeff 3=(D.Bj 1).comp (X^2):=D.f0_coeff_odd 1
 have a:D.f0.coeff 5=(D.Bj 2).comp (X^2):=D.f0_coeff_odd 2
 rw[coeff_map,coeff_map,gj_derivative,gj_derivative,b,a]
 exact ⟨rfl,rfl⟩
private theorem double_zero44 (v:K[X]) (x:K) (n:v≠0) (h:2≤ v.rootMultiplicity x):
  v.eval x=0∧v.derivative.eval x=0:=by
 refine ⟨(rootMultiplicity_pos n).mp (by omega),?_⟩
 by_cases z:v.derivative=0
 ·rw[z,eval_zero]
 have r:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero v x z
 exact (rootMultiplicity_pos z).mp (by omega)
private theorem slope44 (D:KerD45Data) (x y:K)
  (a:(D.gj 2).eval x=0) (b:(D.gj 1).eval x=0)
  (low:((shiftBi x y D.f1).coeff 0).coeff 0=0):
  D.f1.map (evalRingHom x)=0:=by
 have c:D.f1.map (evalRingHom x)=C ((D.gj 0).eval x):=by
  rw[D.f1_eq_sum,Fin.sum_univ_three]
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,Polynomial.map_add,Polynomial.map_mul,
   Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,Polynomial.coe_evalRingHom,a,b]
  simp
 have z:(residue (shiftBi x y D.f1)).coeff 0=0:=by
  rw[residue,coeff_map,Polynomial.coe_evalRingHom,←coeff_zero_eq_eval_zero,low]
 rw[shifted_fibre,c,taylor_C,coeff_C_zero] at z
 rw[c,z,Polynomial.C_0]
noncomputable def shallowOnes {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i=> f.k i=1∧exceptional f i ∧
  (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0
theorem mem_shallowOnes {i:I}:
  i∈shallowOnes f↔f.k i= 1∧exceptional f i ∧
  (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0:=by
 simp only[shallowOnes,Finset.mem_filter,Finset.mem_univ,true_and]
theorem hit_shallowOnes45 (d:NativeAt f z P Az) (i:I) (two:d.D.k i=1)
  (bn:d.D.gj 1≠0)
  (a:2≤(d.D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))
  (b:1≤(d.D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i)):i∈shallowOnes f:=by
 let x:=BinaryIRSProfile.domain i
 obtain ⟨v₂,w₂⟩:=double_zero44 _ _ d.D.g2_ne_zero a
 have v₁:=(rootMultiplicity_pos bn).mp b
 have l:=(d.D.local_biMult_f0_f1 i).2 0 0 (by rw[two];decide)
 exact mem_shallowOnes.mpr ⟨by rw[←d.orders,two],
  (d.slopeFibre i).mp (slope44 d.D x (d.D.y i) v₂ v₁ l),
  (d.oddStable i 5 (Or.inr rfl)).mp ((odd44 d.D x).2.trans w₂)⟩
noncomputable def thinTwos46 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i=> f.k i=2∧exceptional f i ∧
  ((evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 3=0 ∨
   (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0)
theorem mem_thinTwos46 {i:I}:
  i∈thinTwos46 f↔f.k i=2∧exceptional f i ∧
  ((evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 3=0 ∨
   (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0):=by
 simp only[thinTwos46,Finset.mem_filter,Finset.mem_univ,true_and]
theorem hit_thinTwos46 (d:NativeAt f z P Az) (i:I) (two:d.D.k i=2)
  (bn:d.D.gj 1≠0)
  (a:1≤(d.D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))
  (b:2≤(d.D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i)):i∈thinTwos46 f:=by
 let x:=BinaryIRSProfile.domain i
 have v₂:=(rootMultiplicity_pos d.D.g2_ne_zero).mp a
 obtain ⟨v₁,w₁⟩:=double_zero44 _ _ bn b
 have l:=(d.D.local_biMult_f0_f1 i).2 0 0 (by rw[two];decide)
 exact mem_thinTwos46.mpr ⟨by rw[←d.orders,two],
  (d.slopeFibre i).mp (slope44 d.D x (d.D.y i) v₂ v₁ l),
  Or.inl ((d.oddStable i 3 (Or.inl rfl)).mp ((odd44 d.D x).1.trans w₁))⟩
theorem hit_even54 (d:NativeAt f z P Az) (i:I) (two:f.k i=2) (ex:exceptional f i)
 (a:2≤(d.D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i)):i∈thinTwos46 f:=by
 obtain ⟨_,w₂⟩:=double_zero44 _ _ d.D.g2_ne_zero a
 exact mem_thinTwos46.mpr ⟨two,ex,
  Or.inr ((d.oddStable i 5 (Or.inr rfl)).mp ((odd44 d.D _).2.trans w₂))⟩
noncomputable def eligible46 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 thinTwos46 f ∪ shallowOnes f
noncomputable def tightOnes54 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 (shallowOnes f).filter fun i=> (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 4=0 ∧
    (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 3=0
theorem hit54 (d:NativeAt f z P Az) (i:I) (two:d.D.k i=1)
  (bn:d.D.gj 1≠0)
  (a:2≤(d.D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))
  (b:2≤(d.D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i))
  (c:(d.D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 4=0):i∈tightOnes54 f:=by
 let x:=BinaryIRSProfile.domain i
 obtain ⟨_,w₁⟩:=double_zero44 _ _ bn b
 exact Finset.mem_filter.mpr ⟨hit_shallowOnes45 d i two bn a (by omega),(d.oddStable4 i).mp c,
   (d.oddStable i 3 (Or.inl rfl)).mp ((odd44 d.D x).1.trans w₁)⟩
theorem choose46 (f:Model u₀ u₁ q):
  ∃ S ⊆ eligible46 f,S.card=min 45000 (eligible46 f).card ∧
   min 45000 (tightOnes54 f).card≤(S ∩ tightOnes54 f).card:=by
 have h:tightOnes54 f⊆eligible46 f:=by
  intro i hi
  exact Finset.mem_union_right _ (Finset.mem_filter.mp hi).1
 obtain ⟨T,sub,eq⟩:=Finset.le_card_iff_exists_subset_card.mp (min_le_right 45000 (tightOnes54 f).card)
 obtain ⟨S,ss,su,size⟩:=Finset.exists_subsuperset_card_eq (sub.trans h)
   (show T.card≤min 45000 (eligible46 f).card by rw[eq];exact min_le_min le_rfl (Finset.card_le_card h))
   (min_le_right _ _)
 exact ⟨S,su,size,eq.ge.trans (Finset.card_le_card (Finset.subset_inter ss sub))⟩
noncomputable def selected46 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 (choose46 f).choose
theorem selected46_sub:selected46 f ⊆ eligible46 f:=(choose46 f).choose_spec.1
theorem selected46_card:(selected46 f).card=min 45000 (eligible46 f).card:=
 (choose46 f).choose_spec.2.1
noncomputable def tightMarked54 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 selected46 f ∩ tightOnes54 f
theorem tightMarked54_bound:min 45000 (tightOnes54 f).card≤(tightMarked54 f).card:=
 (choose46 f).choose_spec.2.2
noncomputable def markedOnes46 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 selected46 f ∩ shallowOnes f
noncomputable def markedTwos46 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 selected46 f ∩ thinTwos46 f
noncomputable def wideMarked54 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 markedOnes46 f \ tightMarked54 f
theorem tightSub54:tightMarked54 f ⊆ markedOnes46 f:=by
 intro i hi
 obtain ⟨x,y⟩:=Finset.mem_inter.mp hi
 exact Finset.mem_inter.mpr ⟨x,(Finset.mem_filter.mp y).1⟩
theorem wideCard54:(markedOnes46 f).card=(wideMarked54 f).card+(tightMarked54 f).card:=
 (Finset.card_sdiff_add_card_eq_card tightSub54).symm
theorem credit_union46:
  selected46 f=markedTwos46 f ∪ markedOnes46 f:=by
 rw[markedTwos46,markedOnes46,←Finset.inter_union_distrib_left]
 exact (Finset.inter_eq_left.mpr selected46_sub).symm
theorem credit_card46:
  (selected46 f).card=(markedTwos46 f).card+(markedOnes46 f).card:=by
 rw[credit_union46]
 apply Finset.card_union_of_disjoint
 refine Finset.disjoint_left.mpr ?_
 intro i hi hj
 have two:=(mem_thinTwos46.mp (Finset.mem_inter.mp hi).2).1
 have one:=(mem_shallowOnes.mp (Finset.mem_inter.mp hj).2).1
 omega
end
end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
open Polynomial B6401ContactKerD B6401QuotInterp B6402HardFactor
open B6402MixedDegree B6402PrimarySystem B6402FibreSlice
open B6402ExceptionalSystem B6402ExceptionalSupport P64Found P64LineOrder
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407HybridP64 (linePow)
open scoped Classical BigOperators
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open B6407NativeLabelAssembly
theorem shallow_fibre45 {u₀ u₁:I→ K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤ H) (i:I) (hsh:i∈shallowOnes f):
  ∃ L:Fibre K,L≠0∧Bounds L 0 (3) H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
    (X:Fibre K)^(2*f.k i-1)*L:=by
 obtain ⟨one,bad,top⟩:=mem_shallowOnes.mp hsh
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=ordinateHom x y (f.F.coeff 0)
 let p:=(localized x y f.fc).coeff 0
 have h0:ordinateHom x y (f.F.coeff 1)=0:=by
  change taylor y (evalXAt (f.F.coeff 1) x)=0
  rw[show evalXAt (f.F.coeff 1) x=0 from bad,map_zero]
 have ep:p=g.map C:=by
  unfold p g
  rw[localized_slice,←f.eq,linear_slice x y f.F f.slope.le,h0,Polynomial.map_zero,zero_mul,add_zero]
 obtain ⟨L,deg,lc,form⟩:=B6407LabelFibre.tail_data f i bad
 have hn:L≠0:=leadingCoeff_ne_zero.mp (lc ▸ B6407LabelFibre.leading_ne f i bad)
 have max_deg:L.natDegree≤3:=by
  have d:=natDegree_mul (pow_ne_zero (2*f.k i-1) Polynomial.X_ne_zero) hn
  rw[←form,natDegree_X_pow] at d
  change (taylor y (evalXAt (f.F.coeff 0) x)).natDegree=_ at d
  rw[natDegree_taylor] at d
  have q5:(evalXAt (f.F.coeff 0) x).natDegree≤5:=
   natDegree_map_le.trans (f.degree 0)
  have q4:(evalXAt (f.F.coeff 0) x).natDegree≠5:=by
   intro eq
   have lead:(evalXAt (f.F.coeff 0) x).coeff _=(evalXAt (f.F.coeff 0) x).leadingCoeff:=Polynomial.coeff_natDegree
   rw[eq] at lead
   have zx:=leadingCoeff_eq_zero.mp (lead.symm.trans top)
   rw[zx,natDegree_zero] at eq
   omega
  omega
 have hs (b:ℕ):(L.coeff b).natDegree≤ H:=
  B6407LabelFibre.tail_seed_cap f i height bad L form b
 refine ⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr hn,?_,?_⟩
 ·have support (a b j:ℕ) (nz:c3 (L.map C:Fibre K) a b j≠0):
    a=0∧b≤3∧j≤ H:=by
   have az:a=0:=by
    by_contra n
    apply nz
    simp[c3,coeff_map,coeff_C,n]
   have e:(L.coeff b).coeff j≠0:=by
    simpa only [c3,coeff_map,coeff_C_zero,az] using nz
   have Cn:L.coeff b≠0:=fun z=> e (by rw[z,coeff_zero])
   exact ⟨az,(le_natDegree_of_ne_zero Cn).trans max_deg,(le_natDegree_of_ne_zero e).trans (hs b)⟩
  refine ⟨?_,?_,?_⟩
  ·intro a b j nz
   simp[(support a b j nz).1]
  ·intro a b j nz
   simpa using (support a b j nz).2.1
  ·intro a b j nz
   simpa using (support a b j nz).2.2
 ·change p=_
  rw[ep,show g=X^(2*f.k i-1)*L from form,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
theorem tight_fibre54 {u₀ u₁:I→ K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤ H) (i:I) (hsh:i∈tightOnes54 f):
  ∃ L:Fibre K,L≠0∧Bounds L 0 (1) H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
    (X:Fibre K)^(2*f.k i-1)*L:=by
 obtain ⟨sh,top4,top3⟩:=Finset.mem_filter.mp hsh
 obtain ⟨one,bad,top⟩:=mem_shallowOnes.mp sh
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=ordinateHom x y (f.F.coeff 0)
 let p:=(localized x y f.fc).coeff 0
 have h0:ordinateHom x y (f.F.coeff 1)=0:=by
  change taylor y (evalXAt (f.F.coeff 1) x)=0
  rw[show evalXAt (f.F.coeff 1) x=0 from bad,map_zero]
 have ep:p=g.map C:=by
  unfold p g
  rw[localized_slice,←f.eq,linear_slice x y f.F f.slope.le,h0,Polynomial.map_zero,zero_mul,add_zero]
 obtain ⟨L,deg,lc,form⟩:=B6407LabelFibre.tail_data f i bad
 have hn:L≠0:=leadingCoeff_ne_zero.mp (lc ▸ B6407LabelFibre.leading_ne f i bad)
 have max_deg:L.natDegree≤1:=by
  have d:=natDegree_mul (pow_ne_zero (2*f.k i-1) Polynomial.X_ne_zero) hn
  rw[←form,natDegree_X_pow] at d
  change (taylor y (evalXAt (f.F.coeff 0) x)).natDegree=_ at d
  rw[natDegree_taylor] at d
  have q5:(evalXAt (f.F.coeff 0) x).natDegree≤5:=
   natDegree_map_le.trans (f.degree 0)
  have q4:(evalXAt (f.F.coeff 0) x).natDegree≠5:=by
   intro eq
   have lead:(evalXAt (f.F.coeff 0) x).coeff _=(evalXAt (f.F.coeff 0) x).leadingCoeff:=Polynomial.coeff_natDegree
   rw[eq] at lead
   have zx:=leadingCoeff_eq_zero.mp (lead.symm.trans top)
   rw[zx,natDegree_zero] at eq
   omega
  have no (r:ℕ) (hr:0<r) (z:(evalXAt (f.F.coeff 0) x).coeff r=0):
    (evalXAt (f.F.coeff 0) x).natDegree≠r:=by
   intro eq
   rw[←eq,coeff_natDegree] at z
   rw[leadingCoeff_eq_zero.mp z,natDegree_zero] at eq
   omega
  have h4:=no 4 (by decide) top4
  have h3:=no 3 (by decide) top3
  rw[one] at d
  omega
 have hs (b:ℕ):(L.coeff b).natDegree≤ H:=
  B6407LabelFibre.tail_seed_cap f i height bad L form b
 refine ⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr hn,?_,?_⟩
 ·have support (a b j:ℕ) (nz:c3 (L.map C:Fibre K) a b j≠0):
    a=0∧b≤1∧j≤ H:=by
   have az:a=0:=by
    by_contra n
    apply nz
    simp[c3,coeff_map,coeff_C,n]
   have e:(L.coeff b).coeff j≠0:=by
    simpa only [c3,coeff_map,coeff_C_zero,az] using nz
   have Cn:L.coeff b≠0:=fun z=> e (by rw[z,coeff_zero])
   exact ⟨az,(le_natDegree_of_ne_zero Cn).trans max_deg,(le_natDegree_of_ne_zero e).trans (hs b)⟩
  refine ⟨?_,?_,?_⟩
  ·intro a b j nz
   simp[(support a b j nz).1]
  ·intro a b j nz
   simpa using (support a b j nz).2.1
  ·intro a b j nz
   simpa using (support a b j nz).2.2
 ·change p=_
  rw[ep,show g=X^(2*f.k i-1)*L from form,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
private theorem taylor_coeff_sum {R:Type*} [CommRing R] (p:R[X]) (x:R) (n k:ℕ)
  (d:p.natDegree< n):
  (taylor x p).coeff k=∑ j∈Finset.range n,p.coeff j*(x^(j-k)*(j.choose k:R)):=by
 nth_rw 1 [p.as_sum_range' n d]
 simp only[map_sum,Polynomial.finsetSum_coeff,taylor_monomial,coeff_C_mul,coeff_X_add_C_pow]
private theorem cubic46 (p:K[X][X]) (x:K[X]) (de:p.natDegree≤5):
  (taylor x p).coeff 3=p.coeff 3:=by
 rw[taylor_coeff_sum _ _ 6 _ (de.trans_lt (by decide))]
 have four:(4:K[X])=0:=by
  rw[show (4:K[X])=2*2 by ring,CharTwo.two_eq_zero,zero_mul]
 have ten:(10:K[X])=0:=by
  rw[show (10:K[X])=2*5 by ring,CharTwo.two_eq_zero,zero_mul]
 simp only[Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
  show Nat.choose 0 3=0 by decide,show Nat.choose 1 3=0 by decide,
  show Nat.choose 2 3=0 by decide,show Nat.choose 3 3=1 by decide,
  show Nat.choose 4 3=4 by decide,show Nat.choose 5 3=10 by decide,
  Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,four,ten,mul_zero,
  Nat.sub_self,pow_zero,mul_one,zero_add,add_zero]
theorem even_fibre54 {u₀ u₁:I→ K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤ H) (i:I) (one:f.k i=2) (bad:B6407LabelFibre.exceptional f i)
  (top:(evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0):
  ∃ L:Fibre K,L≠0∧Bounds L 0 (1) H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
    (X:Fibre K)^(2*f.k i-1)*L:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=ordinateHom x y (f.F.coeff 0)
 let p:=(localized x y f.fc).coeff 0
 have h0:ordinateHom x y (f.F.coeff 1)=0:=by
  change taylor y (evalXAt (f.F.coeff 1) x)=0
  rw[show evalXAt (f.F.coeff 1) x=0 from bad,map_zero]
 have ep:p=g.map C:=by
  unfold p g
  rw[localized_slice,←f.eq,linear_slice x y f.F f.slope.le,h0,Polynomial.map_zero,zero_mul,add_zero]
 obtain ⟨L,deg,lc,form⟩:=B6407LabelFibre.tail_data f i bad
 have hn:L≠0:=leadingCoeff_ne_zero.mp (lc ▸ B6407LabelFibre.leading_ne f i bad)
 have max_deg:L.natDegree≤1:=by
  have d:=natDegree_mul (pow_ne_zero (2*f.k i-1) Polynomial.X_ne_zero) hn
  rw[←form,natDegree_X_pow] at d
  change (taylor y (evalXAt (f.F.coeff 0) x)).natDegree=_ at d
  rw[natDegree_taylor] at d
  have q5:(evalXAt (f.F.coeff 0) x).natDegree≤5:=
   natDegree_map_le.trans (f.degree 0)
  have q4:(evalXAt (f.F.coeff 0) x).natDegree≠5:=by
   intro eq
   have lead:(evalXAt (f.F.coeff 0) x).coeff _=(evalXAt (f.F.coeff 0) x).leadingCoeff:=Polynomial.coeff_natDegree
   rw[eq] at lead
   have zx:=leadingCoeff_eq_zero.mp (lead.symm.trans top)
   rw[zx,natDegree_zero] at eq
   omega
  rw[one] at d
  omega
 have hs (b:ℕ):(L.coeff b).natDegree≤ H:=
  B6407LabelFibre.tail_seed_cap f i height bad L form b
 refine ⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr hn,?_,?_⟩
 ·have support (a b j:ℕ) (nz:c3 (L.map C:Fibre K) a b j≠0):
    a=0∧b≤1∧j≤ H:=by
   have az:a=0:=by
    by_contra n
    apply nz
    simp[c3,coeff_map,coeff_C,n]
   have e:(L.coeff b).coeff j≠0:=by
    simpa only [c3,coeff_map,coeff_C_zero,az] using nz
   have Cn:L.coeff b≠0:=fun z=> e (by rw[z,coeff_zero])
   exact ⟨az,(le_natDegree_of_ne_zero Cn).trans max_deg,(le_natDegree_of_ne_zero e).trans (hs b)⟩
  refine ⟨?_,?_,?_⟩
  ·intro a b j nz
   simp[(support a b j nz).1]
  ·intro a b j nz
   simpa using (support a b j nz).2.1
  ·intro a b j nz
   simpa using (support a b j nz).2.2
 ·change p=_
  rw[ep,show g=X^(2*f.k i-1)*L from form,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
theorem thin_fibre46 {u₀ u₁:I→ K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤ H) (i:I) (hi:i∈thinTwos46 f):
  ∃ r:ℕ,r≤5∧∃ L:Fibre K,L≠0∧Bounds L 0 1 H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
    (X:Fibre K)^r*L:=by
 obtain ⟨two,bad,alt⟩:=mem_thinTwos46.mp hi
 rcases alt.symm with top|hc
 ·obtain ⟨L,n,b,h⟩:=even_fibre54 f height i two bad top
  rw[two] at h
  exact ⟨3,by decide,L,n,b,h⟩
 refine ⟨4,by decide,?_⟩
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=ordinateHom x y (f.F.coeff 0)
 let p:=(localized x y f.fc).coeff 0
 have h0:ordinateHom x y (f.F.coeff 1)=0:=by
  change taylor y (evalXAt (f.F.coeff 1) x)=0
  rw[show evalXAt (f.F.coeff 1) x=0 from bad,map_zero]
 have ep:p=g.map C:=by
  unfold p g
  rw[localized_slice,←f.eq,linear_slice x y f.F f.slope.le,h0,Polynomial.map_zero,zero_mul,add_zero]
 obtain ⟨L₀,deg₀,lc,form₀⟩:=B6407LabelFibre.tail_data f i bad
 rw[two] at deg₀ form₀
 change g=X^3*L₀ at form₀
 have h0c:L₀.coeff 0=0:=by
  have h:g.coeff 3=0:=(cubic46 _ y (natDegree_map_le.trans (f.degree 0))).trans hc
  rw[form₀,show (3:ℕ)=0+3 by decide] at h
  simpa only [coeff_X_pow_mul] using h
 let L:=L₀.divX
 have hdiv:L₀=X*L:=by
  simpa only [L,h0c,Polynomial.C_0,add_zero] using (Polynomial.X_mul_divX_add L₀).symm
 have deg:L.natDegree≤1:=by
  rw[show L=L₀.divX from rfl,natDegree_divX_eq_natDegree_tsub_one]
  omega
 have form:g=X^4*L:=by
  rw[form₀,hdiv,←mul_assoc,←pow_succ]
 have hn₀:L₀≠0:=leadingCoeff_ne_zero.mp (lc ▸ B6407LabelFibre.leading_ne f i bad)
 have hn:L≠0:=fun h=> hn₀ (by rw[hdiv,h,mul_zero])
 have hs (b:ℕ):(L.coeff b).natDegree≤ H:=
  by
   rw[show L=L₀.divX from rfl,coeff_divX]
   apply B6407LabelFibre.tail_seed_cap f i height bad L₀
   rw[two]
   exact form₀
 refine ⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr hn,?_,?_⟩
 ·have support (a b j:ℕ) (nz:c3 (L.map C:Fibre K) a b j≠0):
    a=0∧b≤1∧j≤ H:=by
   have az:a=0:=by
    by_contra n
    apply nz
    simp[c3,coeff_map,coeff_C,n]
   have e:(L.coeff b).coeff j≠0:=by
    simpa only [c3,coeff_map,coeff_C_zero,az] using nz
   have Cn:L.coeff b≠0:=fun z=> e (by rw[z,coeff_zero])
   exact ⟨az,(le_natDegree_of_ne_zero Cn).trans deg,(le_natDegree_of_ne_zero e).trans (hs b)⟩
  refine ⟨?_,?_,?_⟩
  ·intro a b j nz
   simp[(support a b j nz).1]
  ·intro a b j nz
   simpa using (support a b j nz).2.1
  ·intro a b j nz
   simpa using (support a b j nz).2.2
 ·change p=_
  rw[ep,form,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
