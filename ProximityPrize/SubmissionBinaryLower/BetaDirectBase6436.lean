import ProximityPrize.SubmissionBinaryLower.Z45OuterSecond72
import ProximityPrize.SubmissionBinaryLower.ZInterior65
import ProximityPrize.SubmissionBinaryLower.ZSmallPrice63
import ProximityPrize.SubmissionBinaryLower.WindowCharge48
import ProximityPrize.SubmissionBinaryLower.Z45OuterExteriorJetCap1_6430
set_option Elab.async false

set_option linter.all false

section UnitGroupOfShallow45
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
private theorem vcap49 {e v:ℕ} (h:e+3*v≤268688):e+3*v≤268689∧v≤89563:=by omega
theorem payment_of_zero_middle6430 (price:B6445Zero.JointPrice62 (AlgebraicClosure K)) (hq:q=1∨q=2) (window:ResidualWindow f)
  (geom:Geometry f) (derivativeGate:B6407SmallGateOrdinary.DerivativeGate f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤518750)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<79501)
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
  by_cases outer:(20971520+810*(d.D.n3:ℤ)≤103*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+95*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)∨8388608+160*(d.D.n3:ℤ)≤12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)))
  ·rcases outer with band | band
   ·obtain ⟨Q,F,qn,qd,exc,seed,wt,van,deficit⟩:=
     B6445Outer.native_jetcap1_certificate_6430 hq f window.lower
      (le_trans window.weightCap (by decide)) window.height
      plane derivativeGate (vcap49 ev).1 (vcap49 ev).2 geom S P Az native agreement gap hz d low s mid clean
      R T normal band den red stable large
    have ticket:SliceTicket u₀ u₁ q (S \ F) P Az (5929000000000000000*q):=
     SliceTicket.lineOrder Q 2976 15998 (457770479*q) 17273828489 330253883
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
   ·obtain ⟨Q,F,qn,qd,exc,seed,wt,van,deficit⟩:=
     B6445OuterSecond.native_jetcap1_certificate_6430 hq f window.lower
      (le_trans window.weightCap (by decide)) window.height
      plane derivativeGate (vcap49 ev).1 (vcap49 ev).2 geom S P Az native agreement gap hz d low s mid clean
      R T normal band den red stable large
    have ticket:SliceTicket u₀ u₁ q (S \ F) P Az (5929000000000000000*q):=
     SliceTicket.lineOrder Q 2938 15998 (468424365*q) 17168372637 322730591
      (B6445OuterSecond.jetcap1Witness q)
      (B6445OuterSecond.jetcap1_allowance_receipt q hq) qn qd seed wt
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
  push Not at outer
  obtain ⟨small1,small2⟩:=outer
  have wld:5242874≤d.D.W_F:=by rw[d.weight];exact wl
  have room:103*d.D.n0+175*d.D.n1+95*h<20971520+810*d.D.n3:=by
   clear * - small1 co wld;omega
  have space:12*(d.D.W_F-5242874)+20*d.D.n0+21*(d.D.n1+h)<4*2097152+160*d.D.n3:=by
   clear * - small2 co wld;omega
  have upper:8*(d.D.W_F-5242874)+12*d.D.n0+7*d.D.n1≤h+2097176:=by
   clear * - co wld
   omega
  have lowerN:d.D.n1+h≤422222:=by
   have vcut:16*d.D.n3≤h:=by unfold h;omega
   clear * - room space vcut co wld
   omega
  let AtSite:=fun outside:Finset (AlgebraicClosure K)=>
   ∀ x∈outside,(∀ i:I,B6407ExteriorNative.ι (BinaryIRSProfile.domain i)≠x) ∧
    ((d.D.gj 2).map B6407ExteriorNative.ι).eval x=0∧((d.D.gj 0).map B6407ExteriorNative.ι).eval x=0
  have bound:d.D.W_F-5242874≤418626:=by
   have hi:f.WF≤5661500:=le_trans window.weightCap (by decide)
   rw[d.weight]
   exact Nat.sub_le_sub_right hi 5242874
  have loc:=B6443Zero.interior65 s mid low.orderCap R T normal bound h upper lowerN space
  have bounds (outside:Finset (AlgebraicClosure K)) (common:AtSite outside):=
   B6445Zero.z45_global (B6445Zero.massPrice63 price) s mid low.orderCap R T normal outside common h upper lowerN loc.1 room space
  have band (outside:Finset (AlgebraicClosure K)) (common:AtSite outside):
     103*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+95*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)≤20971520+810*(d.D.n3:ℤ) ∧ 12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))≤8388608+160*(d.D.n3:ℤ) ∧ 3*((d.D.W_F:ℤ)-5242874)≤3*(d.D.n0:ℤ)+4*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))+4 ∧ 70*(d.D.n1:ℤ)+32*(2*((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+2*(outside.card:ℤ))≤35*((8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)+1024):=by
   have pay:=bounds outside common
   clear * - pay co small1 small2 wld loc
   omega
  obtain ⟨Q,F,qn,qd,exc,seed,wt,van,deficit⟩:=
   B6445Interior65.native_jetcap1_certificate_6430 hq f window.lower
    (le_trans window.weightCap (by decide)) window.height
    plane derivativeGate (vcap49 ev).1 (vcap49 ev).2 geom S P Az native agreement S (Finset.Subset.refl _)
    (by intro t ht;norm_num) gap
    hz d low s mid clean R T normal band den red stable large
  have ticket:SliceTicket u₀ u₁ q (S \ F) P Az (5926000000000000000*q):=
   SliceTicket.lineOrder Q 2197 16176 (648636752*q) 17214309473 232797785
    (B6445Interior65.jetcap1Witness q)
    (by rcases hq with rfl | rfl<;>decide +kernel) qn qd seed wt
    (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
    (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
  refine ⟨F,1,fun _=> S \ F,fun _=> 5926000000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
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
end ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
end
end UnitGroupOfShallow45

section UnitBetaDirectBase6436
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430
open B6401Params (wY N)
open B6407IntFarkas (CapWitness)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407NativeLabelAssembly B6407HybridP64 P64LineOrder P64Caps.Weighted
abbrev A6430:ℕ:=1477140
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.UnifiedPayer42
open B6407GradedShear
open B6407HomogeneousShear (cut)
open B6407TotalDegree (diagonalTop)
open scoped BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
private theorem sourcePrefix2413:
  affineMoments 1048575 2154 4412 2155 =
   ![2323090,3335957240,0,3497999694954380,5651893007122539485,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem sourcePrefix5689:
  affineMoments 1048575 2154 4412 4413 =
   ![7187951,19309728898,0,20247692073002366,62816896948518146408,0,0,0]:=by
 apply extendPairReceipt 1048575 2154 4412 2155 1129 0 2154 0 2155 0 0 (by decide) _ _ sourcePrefix2413
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem sourcePrefix8101:
  affineMoments 1048575 2154 4412 6567 =
   ![9507809,31211761085,1666818691,32727862142169444,127473431080552845120,9594023786869550576,9149585370057,1795581305365]:=by
 apply extendPairReceipt 1048575 2154 4412 4413 1077 1 2153 2 2153 2 (-2) (by decide) _ _ sourcePrefix5689
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem source_moments:
  affineMoments 1048575 2154 4412 6567 =
   ![9507809,31211761085,1666818691,32727862142169444,127473431080552845120,9594023786869550576,9149585370057,1795581305365]:=
 sourcePrefix8101
private theorem cofactorPrefix2412:
  affineMoments 1048575 2153 4408 2154 =
   ![2320935,3331315370,0,3493132348440065,5641408742730704975,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactorPrefix5684:
  affineMoments 1048575 2153 4408 4408 =
   ![7174924,19254826848,0,20190123172377972,62570777456676730398,0,0,0]:=by
 apply extendPairReceipt 1048575 2153 4408 2154 1127 0 2153 0 2154 0 0 (by decide) _ _ cofactorPrefix2412
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix5685:
  affineMoments 1048575 2153 4408 4409 =
   ![7177077,19264317272,0,20200074591407144,62614643311757320574,0,0,0]:=by
 rw[show 4409=4408+1 by decide,momentsNext,cofactorPrefix5684]
 decide +kernel
private theorem cofactorPrefix8095:
  affineMoments 1048575 2153 4408 6561 =
   ![9494781,31145253184,1664496680,32658123638654736,127102525559179821000,9572802047155114890,9129346717872,1792245352432]:=by
 apply extendPairReceipt 1048575 2153 4408 4409 1076 1 2153 2 2151 2 (-2) (by decide) _ _ cofactorPrefix5685
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactorPrefix8096:
  affineMoments 1048575 2153 4408 6562 =
   ![9494782,31145259745,1664498833,32658130518353158,127102570696881167742,9572816859145817456,9129360843705,1792249987841]:=by
 rw[show 6562=6561+1 by decide,momentsNext,cofactorPrefix8095]
 decide +kernel
theorem cofactor_moments:
  affineMoments 1048575 2153 4408 6562 =
   ![9494782,31145259745,1664498833,32658130518353158,127102570696881167742,9572816859145817456,9129360843705,1792249987841]:=
 cofactorPrefix8096
open P64Caps.Weighted B6407IntFarkas
abbrev base:ℕ:=1392
abbrev slopeCap:ℕ:=2154
abbrev regularDepth:ℕ:=1029
abbrev threeDepth:ℕ:=1014
abbrev finiteDepth:ℕ:=44
abbrev ordinateCap:ℕ:=4412
abbrev priceDegree:ℕ:=13028
abbrev priceWeight:ℕ:=14234194127
abbrev priceGap:ℕ:=175202999
abbrev auxSeed (q:ℕ):=863144311*q
abbrev priceSeed (q:ℕ):=863234779*q
abbrev priceBudget (q:ℕ):=5939900000000000000*q
def priceWitness6430 (q:ℕ):CapWitness:=
 ⟨true,670,10845072043,84,174,428391,6880467489,(if q=1 then 17723442380 else 32007726741),0,0⟩
theorem priced_check_6430 (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance base priceDegree priceWeight priceGap q (priceSeed q)
   (priceBudget q) (priceWitness6430 q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem height_budget (q H:ℕ) (height:H≤42*q):
  auxSeed q+slopeCap*H≤ priceSeed q:=by
 simp only[auxSeed,slopeCap,priceSeed]
 omega
def sourceWeight (nReg nThree nFinite:ℕ):ℕ:=
 2*(base*A6430+(regularDepth*nReg+threeDepth*nThree)+finiteDepth*nFinite)-1
theorem cleaned_weight {W WF nReg nThree nFinite:ℕ}
  (wf:WF≤5661500) (three:nFinite≤45000) (hv:nThree≤89563)
  (raw:W+2*regularDepth*nReg≤ sourceWeight nReg nThree nFinite+slopeCap*(WF-1048574)):
  W≤ priceWeight:=by
 have raw':=raw.trans (Nat.add_le_add_left
  (Nat.mul_le_mul_left slopeCap (Nat.sub_le_sub_right wf 1048574))
  (sourceWeight nReg nThree nFinite))
 have pos:1≤2*(base*A6430+(regularDepth*nReg+threeDepth*nThree)+finiteDepth*nFinite):=
  (by decide:1≤2*(base*A6430)).trans
   (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
 unfold sourceWeight at raw'
 zify [pos] at raw' three hv ⊢
 norm_num[base,A6430,regularDepth,threeDepth,finiteDepth,slopeCap,priceWeight] at raw' ⊢
 omega
theorem cleaned_deficit (W WF nReg nThree nFinite fits fitFinite:ℕ)
  (G lineSum charge:ℤ)
  (raw:W+2*regularDepth*nReg≤ sourceWeight nReg nThree nFinite+slopeCap*(WF-1048574))
  (full:nFinite≤ fitFinite+45000) (wf:1048574≤ WF)
  (gap:G<79501) (rootGap:G=(WF:ℤ)-1048574-charge)
  (order:(2*base:ℤ)*fits+2*threeDepth*nThree+2*finiteDepth*fitFinite+slopeCap*charge≤ lineSum):
  (W:ℤ)-lineSum+2*base*(fits-(A6430:ℤ))≤ priceGap:=by
 have sp:1≤2*(base*A6430+(regularDepth*nReg+threeDepth*nThree)+finiteDepth*nFinite):=by
  simp only[base,A6430,regularDepth,threeDepth,finiteDepth]
  omega
 unfold sourceWeight at raw
 zify [sp,wf] at raw
 simp only[base,A6430,threeDepth,finiteDepth,slopeCap,priceGap] at raw order ⊢
 omega
open B6407BetaMarked (finiteOnes finiteOnes_spec)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402PrimarySystem B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree
open B6402ExceptionalSystem B6402ExceptionalSupport
open B6407NativeLabelAssembly B6407HomogeneousShear B6407ScaledShearPullback
open B6407MixedGradedShear
open B6407MixedTotal (regular three)
open B6407LabelFibre (exceptional)
open B6407HybridP64 (linePow)
open B6401FactorBound (G_val)
open B6407GateOrdinary (count)
open B6407H16Total (exceptionalCount)
open B6407TotalDegree (seeds_exact)
open B6402LocalMoments P64LineOrder
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
noncomputable def primary {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (marks:Bool:=true):=
 base+(if i∈regular f then regularDepth else 0)+(if i∈three f then threeDepth else 0) +
  (if i∈selected46 f then finiteDepth else 0)
noncomputable def missed {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I) (marks:Bool:=true):=
 (if i∈regular f then regularDepth else 0)+(if i∈selected46 f then finiteDepth else 0)
noncomputable def W {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (marks:Bool:=true):ℕ:=
 sourceWeight (regular f).card (three f).card (selected46 f).card
private theorem abstract_load {J:Type} [Fintype J] [DecidableEq J]
  (R F B A M:Finset J) (all:B ⊆ A) (full: ∀ i,i ∉ A→(i∈F↔i∈M)) (many:A6430≤ A.card):
  sourceWeight R.card B.card F.card <
   ∑ i,if i∈A then 2*(base+(if i∈R then regularDepth else 0) +
     (if i∈B then threeDepth else 0)+(if i∈F then finiteDepth else 0))
    else 2*((if i∈R then regularDepth else 0)+(if i∈M then finiteDepth else 0)):=by
 have h (i:J):
   (if i∈A then 2*(base+(if i∈R then regularDepth else 0) +
     (if i∈B then threeDepth else 0)+(if i∈F then finiteDepth else 0))
    else 2*((if i∈R then regularDepth else 0)+(if i∈M then finiteDepth else 0))) =
   ((if i∈A then 2*base else 0)+(if i∈R then 2*regularDepth else 0) +
    (if i∈B then 2*threeDepth else 0)+(if i∈F then 2*finiteDepth else 0)):=by
  by_cases hi:i∈A
  ·simp only[ite_eq_left hi];split_ifs<;>rfl
  ·have nb:i ∉ B:=fun h=> hi (all h)
   have nf:=full i hi
   simp only[ite_eq_right hi,ite_eq_right nb,nf,zero_add,add_zero]
   split_ifs<;>rfl
 simp only[h,Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
  Finset.sum_const,smul_eq_mul,sourceWeight,base,A6430,regularDepth,threeDepth,finiteDepth]
 dsimp only[A6430] at many
 omega
theorem all_three_fits {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az):
  three f ⊆ Az:=by
 intro i hi
 rw[← d.fitSet]
 exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
theorem fit_load {u₀ u₁:I→K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (many:A6430≤ Az.card):
  W f marks < ∑ i,if i∈Az then 2*primary f i marks else 2*missed f i marks:=
 abstract_load (regular f) (selected46 f) (three f) Az (selected46 f) (all_three_fits d)
  (fun _ _=> Iff.rfl) many
theorem order_at (k r t b l:ℕ) (hk:k≤3)
  (eq:resultantOrder (1392+r+t+b) k slopeCap≤ l+2*r):
  (2*1392:ℤ)+2*t+2*b+slopeCap*(2*(k:ℤ)-1)≤ l:=by
 interval_cases k<;>simp[resultantOrder,slopeCap] at eq ⊢<;>omega
theorem order_sum {u₀ u₁:I→K} {q:ℕ} {marks:Bool} {f:Model u₀ u₁ q}
  {Az:Finset I} (forced:three f ⊆ Az) (cap: ∀ i,f.k i≤3)
  (L:I→ℕ) (low: ∀ i,resultantOrder (primary f i marks) (f.k i) slopeCap ≤
   L i+(if i∈regular f then 2*regularDepth else 0)):
  (2*base:ℤ)*Az.card+2*threeDepth*(three f).card +
   2*finiteDepth*(Az ∩ selected46 f).card+slopeCap*(∑ i∈Az,(2*(f.k i:ℤ)-1)) ≤
   ∑ i∈Az,(L i:ℤ):=by
 have site (i:I):
   (2*base:ℤ)+(if i∈three f then (2*threeDepth:ℤ) else 0) +
    (if i∈selected46 f then (2*finiteDepth:ℤ) else 0)+slopeCap*(2*(f.k i:ℤ)-1)≤ L i:=by
  have h:=order_at (f.k i) (if i∈regular f then regularDepth else 0)
   (if i∈three f then threeDepth else 0) (if i∈selected46 f then finiteDepth else 0)
   (L i) (cap i) (by simpa only [primary,base,slopeCap,mul_ite,mul_zero] using low i)
  push_cast at h
  norm_num[base,slopeCap,regularDepth,threeDepth,finiteDepth,mul_ite,mul_zero] at h ⊢
  exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=> site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib] at h
 rw[← Finset.sum_filter,← Finset.sum_filter] at h
 rw[Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,
  Finset.inter_eq_right.mpr forced,Finset.sum_const,Finset.sum_const,Finset.sum_const,
  ← Finset.mul_sum] at h
 simpa only [nsmul_eq_mul,mul_comm] using h
abbrev Site46 (n₁ n₂ n₄:ℕ):=Fin n₁ ⊕ Fin n₂ ⊕ Fin n₄
def auxDegree46 {n₁ n₂ n₄:ℕ}:Site46 n₁ n₂ n₄→ℕ:=Sum.elim (fun _=> 3) (fun _=> 1)
def SurplusAt {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X])
  (s J T H:ℕ) (marks:Bool:=true):Prop:=
 (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (B6402RegularSystem.Tests 2421 s 1029 J (T+s*H)) +
  Fintype.card (ExceptionalRows49 (Site46 (wideMarked54 f).card (markedTwos46 f).card (tightMarked54 f).card) s (J+s) T H (fun _=> 44)) +
  Fintype.card (GradedSlots wY (W f marks-f.WF) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ExceptionalColumns49 (Site46 (wideMarked54 f).card (markedTwos46 f).card (tightMarked54 f).card) s (J+s) T H (fun _=> 44) auxDegree46)
def NativeSurplus {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (d:K[X][X]) (marks:Bool:=true):Prop:=
 SurplusAt f d slopeCap ordinateCap (auxSeed q) (mixed q f.F) marks
private theorem enum {J:Type} [DecidableEq J] (S:Finset J):
  ∃ reg:Fin S.card→J,(∀ r,reg r∈S)∧∀ i∈S,∃ r,reg r=i:=by
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property, ?_⟩
 intro i hi
 exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem regular_site {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (i:I) (hit:i∈regular f):f.k i=2 ∧
   evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0∧primary f i marks=2421∧missed f i marks=1029:=by
 have h:=(Finset.mem_filter.mp hit).2
 have hn:i ∉ three f:=fun m=> (by decide:(2:ℕ)≠3)
  (h.1.symm.trans (Finset.mem_filter.mp m).2)
 have hs:i ∉ selected46 f:=by
  intro hi
  rcases Finset.mem_union.mp (selected46_sub hi) with ht | h₁
  ·exact h.2 (mem_thinTwos46.mp ht).2.1
  ·exact (by decide:(2:ℕ)≠1) (h.1.symm.trans (mem_shallowOnes.mp h₁).1)
 exact ⟨h.1,h.2,by simp[primary,base,regularDepth,hit,hn,hs],
  by simp[missed,regularDepth,hit,hs]⟩
private theorem finite_site {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (i:I) (hit:i∈selected46 f):missed f i marks=44:=by
 have ex:exceptional f i:=by
  rcases Finset.mem_union.mp (selected46_sub hit) with ht | h₁
  ·exact (mem_thinTwos46.mp ht).2.1
  ·exact (mem_shallowOnes.mp h₁).2.1
 have hr:i ∉ regular f:=fun m=> (Finset.mem_filter.mp m).2.2 ex
 simp[missed,hr,hit,finiteDepth]
private theorem tests_const {R:Type} [Fintype R] (m:R→ℕ) (s J T:ℕ)
  (h: ∀ i,m i=2421):
  (∑ i,Fintype.card (B6402RegularSystem.Tests (m i) s 1029 J T)) =
   Fintype.card R*Fintype.card (B6402RegularSystem.Tests 2421 s 1029 J T):=by
 simp only[h,Finset.sum_const,smul_eq_mul,Finset.card_univ]
private theorem finite_tail {u₀ u₁:I→K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤ H) (i:I) (hi:i∈shallowOnes f):
  ∃ L:Fibre K,L≠0∧Bounds L 0 3 H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 =
    (X:Fibre K)^1*L:=by
 have k:=(mem_shallowOnes.mp hi).1
 obtain ⟨L,n,b,e⟩:=shallow_fibre45 f height i hi
 rw[k] at e
 exact ⟨L,n,b,e⟩
theorem model_capture {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (s J T H:ℕ) (hs:1≤ s) (hH:H≤ T) (room:4≤ J+s)
  (height:mixed q f.F≤ H) (wf:wY-1≤ f.WF) (surplus:SurplusAt f d s J T H marks):
  ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤ J+4*s ∧
   E.card≤(regular f).card*H∧(∀ j a,((Q.coeff j).coeff a).natDegree≤ T+s*H) ∧
   weightedSupportDegree Q wY+2*regularDepth*(regular f).card≤ W f marks+s*(f.WF-(wY-1)) ∧
   (∀ i,resultantOrder (primary f i marks) (f.k i) s≤ lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) +
    (if i∈regular f then 2*regularDepth else 0)) ∧
   ∀ z ∉ E,∀ (P:K[X]) (fits:Finset I),P.natDegree≤ wY→evalContact (evalZContact f.F z) P=0 →
    (∀ i,i∈fits↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
    W f marks<(∑ i,if i∈fits then 2*primary f i marks else 2*missed f i marks) →
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 obtain ⟨r,rmem,ronto⟩:=enum (regular f)
 obtain ⟨e₁,mem₁,onto₁⟩:=enum (wideMarked54 f)
 obtain ⟨e₄,mem₄,onto₄⟩:=enum (tightMarked54 f)
 obtain ⟨e₂,mem₂,onto₂⟩:=enum (markedTwos46 f)
 let e:Site46 (wideMarked54 f).card (markedTwos46 f).card (tightMarked54 f).card→I:=Sum.elim e₁ (Sum.elim e₂ e₄)
 have tails (i:Site46 (wideMarked54 f).card (markedTwos46 f).card (tightMarked54 f).card):
   ∃ r:ℕ,r≤5∧∃ L:Fibre K,L≠0∧Bounds L 0 (auxDegree46 i) H ∧
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0 =
     (X:Fibre K)^r*L:=by
  cases i with
  | inl a=> exact ⟨1,by decide,finite_tail f height (e₁ a) (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2⟩
  | inr t=> cases t with
   | inr c=>
    have hi:=(Finset.mem_inter.mp (mem₄ c)).2
    obtain ⟨L,n,b,h⟩:=tight_fibre54 f height (e₄ c) hi
    rw[(mem_shallowOnes.mp (Finset.mem_filter.mp hi).1).1] at h
    exact ⟨1,by decide,L,n,b,h⟩
   | inl b=> exact thin_fibre46 f height (e₂ b) (Finset.mem_inter.mp (mem₂ b)).2
 choose er erle L Ln Lb Lf using tails
 have budget:
   (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
    (∑ j,Fintype.card (B6402RegularSystem.Tests (primary f (r j) marks) s 1029 J (T+s*H))) +
    Fintype.card (ExceptionalRows49 (Site46 (wideMarked54 f).card (markedTwos46 f).card (tightMarked54 f).card) s (J+s) T H (fun _=> 44)) +
    Fintype.card (GradedSlots wY (W f marks-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots wY (W f marks) s q T J d.natDegree (seedDegree d)) +
    (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
    Fintype.card (ExceptionalColumns49 (Site46 (wideMarked54 f).card (markedTwos46 f).card (tightMarked54 f).card) s (J+s) T H (fun _=> 44) auxDegree46):=by
  rw[tests_const _ s J _ (fun i=> (regular_site (marks:=marks) f _ (rmem i)).2.2.1),Fintype.card_fin,f.fw]
  exact surplus
 have cover (i:I) (hi:i∈regular f): ∃ j,r j=i∧(1029:ℕ)=regularDepth:=by
  obtain ⟨j,hj⟩:=ronto i hi
  exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missed f i marks≠0):
   (∃ j,r j=i∧1029=missed f i marks)∨(∃ j,e j=i∧44=missed f i marks):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr
   exact Or.inl ⟨j,hj,(regular_site (marks:=marks) f i hr).2.2.2.symm⟩
  by_cases hf:i∈selected46 f
  ·have hmiss:=(finite_site (marks:=marks) f i hf).symm
   rw[credit_union46] at hf
   rcases Finset.mem_union.mp hf with h₂ | h₁
   ·obtain ⟨j,hj⟩:=onto₂ i h₂
    exact Or.inr ⟨Sum.inr (Sum.inl j),hj,hmiss⟩
   ·by_cases t:i∈tightMarked54 f
    ·obtain ⟨j,hj⟩:=onto₄ i t
     exact Or.inr ⟨Sum.inr (Sum.inr j),hj,hmiss⟩
    obtain ⟨j,hj⟩:=onto₁ i (Finset.mem_sdiff.mpr ⟨h₁,t⟩)
    exact Or.inr ⟨Sum.inl j,hj,hmiss⟩
  ·simp[missed,hr,hf] at non
 have cd:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩:=interpolate_cleared49
  (J:=J) (JB:=J+s) (by decide:1<wY) hs hH (Or.inr le_rfl)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) regularDepth f.k
  (fun i=> primary f i marks) (fun i=> missed f i marks)
  (fun _=> 1029) (fun _=> 44) er cover mark f.fc f.F f.eq height f.irreducible f.slope f.invariant
  f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
  d red.1 red.2.1 cd (fun i=> (regular_site (marks:=marks) f _ (rmem i)).1)
  (fun i=> (regular_site (marks:=marks) f _ (rmem i)).2.1)
  L auxDegree46 (fun i=> by cases i<;>simp[auxDegree46]<;>omega) Ln erle Lb Lf (by
   intro i
   cases i with
   | inl a=> exact (mem_shallowOnes.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp (mem₁ a)).1).2).2.1
   | inr t=> cases t with
    | inr c=> exact (mem_shallowOnes.mp (Finset.mem_filter.mp (Finset.mem_inter.mp (mem₄ c)).2).1).2.1
    | inl b=> exact (mem_thinTwos46.mp (Finset.mem_inter.mp (mem₂ b)).2).2.1) budget
 rw[Fintype.card_fin] at loss
 exact ⟨Q,E,qn,qd,loss,seed,wt,ord,van⟩
noncomputable def marginAtWith {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (tau h J T:ℕ) (marks:Bool:=true):ℤ:=
 let s:=slopeCap
 let H:=mixed q f.F
 let lhs:=
  (∑ i,Fintype.card (Seeds (primary f i marks) s q T)) +
  (regular f).card*Fintype.card (B6402RegularSystem.Tests 2421 s 1029 J (T+s*H)) +
  Fintype.card (ExceptionalRows49 (Site46 (wideMarked54 f).card (markedTwos46 f).card (tightMarked54 f).card) s (J+s) T H (fun _=> 44)) +
  gradedCount wY (W f marks-f.WF) (s-1) q (T-H) (J-4) tau h
 let rhs:=gradedCount wY (W f marks) s q T J tau h +
  (∑ i,Fintype.card (Seeds (primary f i marks-f.k i) (s-1) q (T-H))) +
  Fintype.card (ExceptionalColumns49 (Site46 (wideMarked54 f).card (markedTwos46 f).card (tightMarked54 f).card) s (J+s) T H (fun _=> 44) auxDegree46)
 (rhs:ℤ)-lhs
theorem surplus_iff_positive {u₀ u₁:I→K} {q:ℕ} {marks:Bool}
  (f:Model u₀ u₁ q) (d:K[X][X]):
  NativeSurplus f d marks ↔
   0 < marginAtWith f d.natDegree (seedDegree d) ordinateCap (auxSeed q) marks:=by
 unfold NativeSurplus SurplusAt marginAtWith
 simp only[sub_pos,Int.ofNat_lt,gradedCount_card _ _ _ _ _ _ _ _ (by decide:1<wY)]
def primaryCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 2154:ℤ)*(T+1)-q*localMoment m 2154 -
  ((rankKerD (m-k) 2153:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 2153)
def groupedPrimary (q T H n₀ n₁ n₃ nReg nFin nSh:ℕ):ℤ:=
 let c:=primaryCost q T H 1392 2
 let a:=primaryCost q T H 1392 1
 2097152*c+(n₀:ℤ)*(primaryCost q T H 1392 0-c)+n₁*(a-c) +
  n₃*(primaryCost q T H 2406 3-c)+nReg*(primaryCost q T H 2421 2-c) +
  nFin*(primaryCost q T H 1436 2-c)+nSh*(primaryCost q T H 1436 1-a)
theorem primary_grouped {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (f:Model u₀ u₁ q) (T H:ℕ)
  (cap: ∀ i,f.k i≤3):
  (∑ i,primaryCost q T H (primary f i marks) (f.k i)) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (markedTwos46 f).card (markedOnes46 f).card:=by
 let c:=primaryCost q T H 1392 2
 let a:=primaryCost q T H 1392 1
 have term (i:I):
   primaryCost q T H (primary f i marks) (f.k i) =
   c+(if f.k i=0 then primaryCost q T H 1392 0-c else 0) +
    (if f.k i=1 then a-c else 0)+(if f.k i=3 then primaryCost q T H 2406 3-c else 0) +
    (if i∈regular f then primaryCost q T H 2421 2-c else 0) +
    (if i∈markedTwos46 f then primaryCost q T H 1436 2-c else 0) +
    (if i∈markedOnes46 f then primaryCost q T H 1436 1-a else 0):=by
  have hi:=cap i
  by_cases deep:i∈markedTwos46 f
  ·obtain ⟨kd,ex,_⟩:=mem_thinTwos46.mp (Finset.mem_inter.mp deep).2
   have nr:i∉regular f:=fun h=> (Finset.mem_filter.mp h).2.2 ex
   have ns:i ∉ markedOnes46 f:=fun h=> (by decide:(2:ℕ)≠1)
    (kd.symm.trans (mem_shallowOnes.mp (Finset.mem_inter.mp h).2).1)
   simp[primary,credit_union46,three,kd,nr,deep,ns,c,base,finiteDepth]
  by_cases sh:i∈markedOnes46 f
  ·obtain ⟨kd,ex,_⟩:=mem_shallowOnes.mp (Finset.mem_inter.mp sh).2
   simp[primary,credit_union46,three,regular,kd,deep,sh,c,a,base,finiteDepth]<;>ring
  interval_cases k:f.k i <;>
   simp[primary,credit_union46,regular,three,deep,sh,k,c,a,base,regularDepth,threeDepth] <;>
   split_ifs<;>simp_all [Finset.mem_filter]
 simp only[term,Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,
  Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
  BinaryLargeGap.index_card,count,groupedPrimary]
 rfl
private theorem seed_delta (q T H m k:ℕ) (height:H≤ T)
  (p:q*(2154+2*m)≤ T+1) (c:q*(2153+2*(m-k))≤ T-H+1):
  (Fintype.card (Seeds m 2154 q T):ℤ)-Fintype.card (Seeds (m-k) 2153 q (T-H)) =
   primaryCost q T H m k:=by
 have a:=seeds_exact m 2154 q T p
 have b:=seeds_exact (m-k) 2153 q (T-H) c
 unfold primaryCost
 zify [height] at a b
 omega
theorem primary_rows_exact {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (H:ℕ) (height:H≤42*q) (cap: ∀ i,f.k i≤3):
  let T:=auxSeed q
  ((∑ i,Fintype.card (Seeds (primary f i marks) 2154 q T):ℕ):ℤ) -
   ((∑ i,Fintype.card (Seeds (primary f i marks-f.k i) 2153 q (T-H)):ℕ):ℤ) =
   groupedPrimary q T H (count f.k 0) (count f.k 1) (count f.k 3)
    (regular f).card (markedTwos46 f).card (markedOnes46 f).card:=by
 intro T
 have wide:30000*q≤ T:=Nat.mul_le_mul_right q (by decide)
 have room (m k:ℕ) (hm:m≤12000):
   H≤ T∧q*(2154+2*m)≤ T+1∧q*(2153+2*(m-k))≤ T-H+1:=by
  have sub:=Nat.sub_le m k
  rcases hq with rfl | rfl<;>omega
 have eq (i:I):(Fintype.card (Seeds (primary f i marks) 2154 q T):ℤ) -
   Fintype.card (Seeds (primary f i marks-f.k i) 2153 q (T-H)) =
   primaryCost q T H (primary f i marks) (f.k i):=by
  have upper:primary f i marks≤12000:=by unfold primary;split_ifs<;>decide
  obtain ⟨h,p,c⟩:=room (primary f i marks) (f.k i) upper
  exact seed_delta q T H _ _ h p c
 rw[← primary_grouped (marks:=marks) f T H cap]
 simp only[Nat.cast_sum,← Finset.sum_sub_distrib,eq]
private theorem tail_col_sum:(∑ i∈Finset.range 44,((2154:ℤ)+2*i+1))=96712:=by
 decide +kernel
private theorem tail_spec_sum:
  (∑ i∈Finset.range 44,((2154:ℤ)+2*i+1)*(3*(i:ℤ)+6566+5*i+1))=651855688:=by
 decide +kernel
private theorem tail_debt3 (n T H:ℕ) (ht:H≤ T):
  (Fintype.card (ExceptionalRows49 (Fin n) 2154 6566 T H (fun _=> 44)):ℤ) -
   Fintype.card (ExceptionalColumns49 (Fin n) 2154 6566 T H (fun _=> 44) (fun _=> 3)) ≤
   n*(290136*((T:ℤ)+1)+651855688*H):=by
 have single:
   (∑ i:Fin 44,(((testBox49 2154 6566 T H i.val).card:ℤ)-(auxBox49 2154 6566 T H 3 i.val).card)) ≤
    290136*((T:ℤ)+1)+651855688*H:=by
  have hsum:(∑ i∈Finset.range 44,((2154:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(6566+5*(i:ℤ)+1)*H)) =
    290136*((T:ℤ)+1)+651855688*H:=by
   have hsplit:(∑ i∈Finset.range 44,((2154:ℤ)+2*i+1)*(3*((T:ℤ)+i*H+1)+(6566+5*(i:ℤ)+1)*H)) =
     (3*((T:ℤ)+1))*(∑ i∈Finset.range 44,((2154:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 44,((2154:ℤ)+2*i+1)*(3*(i:ℤ)+6566+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,tail_col_sum,tail_spec_sum];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold testBox49 auxBox49;rw[card_box,card_box]
  have h1:H≤ T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:3≤6566+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((2154:ℤ)+3*(i:ℕ)+1)*(3*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ExceptionalRows49 (Fin n) 2154 6566 T H (fun _=> 44)):ℤ) =
   (n:ℤ)*(∑ i:Fin 44,((testBox49 2154 6566 T H i.val).card:ℤ)):=by
  simp only[ExceptionalRows49,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ExceptionalColumns49 (Fin n) 2154 6566 T H (fun _=> 44) (fun _=> 3)):ℤ) =
   (n:ℤ)*(∑ i:Fin 44,((auxBox49 2154 6566 T H 3 i.val).card:ℤ)):=by
  simp only[ExceptionalColumns49,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem tail_spec_sum1:
  (∑ i∈Finset.range 44,((2154:ℤ)+2*i+1)*(1*(i:ℤ)+6566+5*i+1))=647668692:=by
 decide +kernel
private theorem tail_debt1 (n T H:ℕ) (ht:H≤ T):
  (Fintype.card (ExceptionalRows49 (Fin n) 2154 6566 T H (fun _=> 44)):ℤ) -
   Fintype.card (ExceptionalColumns49 (Fin n) 2154 6566 T H (fun _=> 44) (fun _=> 1)) ≤
   n*(96712*((T:ℤ)+1)+647668692*H):=by
 have single:
   (∑ i:Fin 44,(((testBox49 2154 6566 T H i.val).card:ℤ)-(auxBox49 2154 6566 T H 1 i.val).card)) ≤
    96712*((T:ℤ)+1)+647668692*H:=by
  have hsum:(∑ i∈Finset.range 44,((2154:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(6566+5*(i:ℤ)+1)*H)) =
    96712*((T:ℤ)+1)+647668692*H:=by
   have hsplit:(∑ i∈Finset.range 44,((2154:ℤ)+2*i+1)*(1*((T:ℤ)+i*H+1)+(6566+5*(i:ℤ)+1)*H)) =
     (1*((T:ℤ)+1))*(∑ i∈Finset.range 44,((2154:ℤ)+2*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 44,((2154:ℤ)+2*i+1)*(1*(i:ℤ)+6566+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,tail_col_sum,tail_spec_sum1];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold testBox49 auxBox49;rw[card_box,card_box]
  have h1:H≤ T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:1≤6566+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((2154:ℤ)+3*(i:ℕ)+1)*(1*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ExceptionalRows49 (Fin n) 2154 6566 T H (fun _=> 44)):ℤ) =
   (n:ℤ)*(∑ i:Fin 44,((testBox49 2154 6566 T H i.val).card:ℤ)):=by
  simp only[ExceptionalRows49,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ExceptionalColumns49 (Fin n) 2154 6566 T H (fun _=> 44) (fun _=> 1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 44,((auxBox49 2154 6566 T H 1 i.val).card:ℤ)):=by
  simp only[ExceptionalColumns49,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem tail_debt (n₁ n₂ n₄ T H:ℕ) (ht:H≤ T):
  (Fintype.card (ExceptionalRows49 (Site46 n₁ n₂ n₄) 2154 6566 T H (fun _=> 44)):ℤ) -
   Fintype.card (ExceptionalColumns49 (Site46 n₁ n₂ n₄) 2154 6566 T H (fun _=> 44) auxDegree46) ≤
   n₁*(290136*((T:ℤ)+1)+651855688*H) +
   n₂*(96712*((T:ℤ)+1)+647668692*H) +
   n₄*(96712*((T:ℤ)+1)+647668692*H):=by
 have a:=tail_debt3 n₁ T H ht
 have b:=tail_debt1 n₂ T H ht
 have c:=tail_debt1 n₄ T H ht
 conv_lhs=> rhs;rw[Fintype.card_sigma]
 conv_lhs=> lhs;rw[Fintype.card_sigma]
 rw[Fintype.card_sigma,Fintype.card_sigma] at a b c
 simp only[Site46,Fintype.sum_sum_type,auxDegree46,Sum.elim_inl,Sum.elim_inr,Nat.cast_add] at a b c ⊢
 rw[add_sub_add_comm,add_sub_add_comm]
 rw[←add_assoc];exact add_le_add (add_le_add a b) c
def affineWeight (n₀ n₁ n₃ E f:ℤ):ℤ:=
 8428296575-2058*(n₀+n₁+E)-30*n₃+88*f
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=863144311*q
 (W+1)*((T+1)*9507809-q*31211761085-h*1666818691) -
  (T+1)*32727862142169444+q*127473431080552845120+h*9594023786869550576 -
  tau*((T+1)*1666818691-q*9149585370057-h*1795581305365)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=863144311*q
 (W-WF+2)*((T-H+1)*9494782-q*31145259745-h*1664498833) -
  (T-H+1)*32658130518353158+q*127102570696881167742+h*9572816859145817456 -
  tau*((T-H+1)*1664498833-q*9129360843705-h*1792249987841)
def affineDebt (q H:ℕ) (n₀ n₁ n₃ nReg f r₄:ℤ):ℤ:=
 let T:ℕ:=863144311*q
 let c:=primaryCost q T H 1392 2
 let a:=primaryCost q T H 1392 1
 2097152*c+n₀*(primaryCost q T H 1392 0-c)+n₁*(a-c) +
  n₃*(primaryCost q T H 2406 3-c)+nReg*(primaryCost q T H 2421 2-c) +
  f*(primaryCost q T H 1436 1-a) +
  nReg*2832837*((T:ℤ)+2154*H+1)+f*(290136*((T:ℤ)+1)+651855688*H)-r₄*(193424*((T:ℤ)+1))
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E f
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*affineDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) f r₄
def AffinePass (q:ℕ) (t n₀ n₁ n₃ E f r₄ tau:ℤ):Prop:=
 (1048575*(4412+2154)+2154*tau≤ affineWeight n₀ n₁ n₃ E f) ∧
 (1048575*(4412+2154-5)+2153*tau≤ affineWeight n₀ n₁ n₃ E f-(t+5242874)) ∧
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E f r₄ tau ∧
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E f r₄ tau ∧
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E f r₄ tau
theorem raw_margin_positive (q H h:ℕ) (hq:q=1∨q=2)
  (_lo:5*q≤ H) (hi:H≤42*q) (seed:h+5*q≤ H)
  (t n₀ n₁ n₃ E f r₄ tau:ℤ) (positive:AffinePass q t n₀ n₁ n₃ E f r₄ tau):
  0 < rawMargin q H h t n₀ n₁ n₃ E f r₄ tau:=by
 obtain ⟨_,_,p₀,p₁,p₂⟩:=positive
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E f r₄ tau =
   (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E f r₄ tau +
   ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E f r₄ tau +
   h*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E f r₄ tau:=by
  unfold rawMargin sourcePart cofactorPart affineDebt primaryCost
  push_cast
  ring
 have qp:0<q:=by omega
 have a:0≤42*(q:ℤ)-H:=by omega
 have b:0≤(H:ℤ)-5*q-h:=by omega
 have c:0≤(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0≤37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H∨0<(H:ℤ)-5*q-h∨0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p₀;have bp:=mul_nonneg b p₁.le;have cp:=mul_nonneg c p₂.le;omega
 ·have ap:=mul_nonneg a p₀.le;have bp:=mul_pos e p₁;have cp:=mul_nonneg c p₂.le;omega
 ·have ap:=mul_nonneg a p₀.le;have bp:=mul_nonneg b p₁.le;have cp:=mul_pos e p₂;omega
def AffinePassFor {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (tau:ℕ) (marks:Bool:=true):Prop:=
 AffinePass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
  (exceptionalCount f) (selected46 f).card (tightMarked54 f).card tau
private theorem weight_affine (r n₀ n₁ n₃ E f:ℕ) (part:n₀+n₁+n₃+r+E=2097152):
  (sourceWeight r n₃ f:ℤ)=affineWeight n₀ n₁ n₃ E f:=by
 have nz:1≤2*(base*A6430+(regularDepth*r+threeDepth*n₃)+finiteDepth*f):=
  (by decide:1≤2*(base*A6430)).trans
   (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
 unfold sourceWeight affineWeight
 push_cast [Nat.cast_sub nz]
 norm_num[base,A6430,regularDepth,threeDepth,finiteDepth]
 omega
private theorem widths_from_affine (q W WF tau:ℕ) (n₀ n₁ n₃ E f r₄:ℤ)
  (w:(W:ℤ)=affineWeight n₀ n₁ n₃ E f)
  (pass:AffinePass q ((WF:ℤ)-5242874) n₀ n₁ n₃ E f r₄ tau):
  1048575*(4412+2154)+2154*tau≤ W∧1048575*(4408+2153)+2153*tau≤ W-WF∧WF≤ W:=by
 obtain ⟨sr,cr,_,_,_⟩:=pass
 rw[← w] at sr cr
 exact ⟨by omega,by omega,by omega⟩
private theorem seed_room (q H h:ℕ) (hq:q=1∨q=2) (height:H≤42*q) (bound:h+5*q≤ H):
  q*(4412+2154)+h*2154≤ auxSeed q+1∧q*(4412+2154-5)+h*2153≤ auxSeed q-H+1∧H≤ auxSeed q:=by
 rcases hq with rfl | rfl<;>simp only[auxSeed]<;>omega
private theorem source_linear (q h W tau:ℕ):
  rectangleDimension 1048575 W 2154 q (auxSeed q) 4412 tau h 1=sourcePart q h W tau:=by
 rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[source_moments]
 norm_num[sourcePart,auxSeed]
private theorem cofactor_linear (q H h W WF tau:ℕ) (hWF:WF≤ W) (hH:H≤ auxSeed q):
  rectangleDimension 1048575 (W-WF) 2153 q (auxSeed q-H) 4408 tau h 2 =
   cofactorPart q H h W WF tau:=by
 rw[rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide)]
 rw[cofactor_moments]
 norm_num[cofactorPart,auxSeed,Nat.cast_sub hWF,Nat.cast_sub hH]
private theorem profile_partition {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q}
  (cap: ∀ i,f.k i≤3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152:=by
 have regs:(regular f).card≤ count f.k 2:=by
  unfold regular count
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hu,hok⟩:=Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hu,hok.1⟩
 have part:=B6407GateOrdinary.sum_by_k (Finset.univ:Finset I) f.k cap (fun _=> 1)
 simp only[Finset.sum_const,smul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at part
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at part
 unfold exceptionalCount
 omega
private theorem total_linear (W WF:ℤ) (q H h:ℕ)
  (t n₀ n₁ n₃ nReg E f r₄ tau:ℤ) (part:n₀+n₁+n₃+nReg+E=2097152)
  (ww:W=affineWeight n₀ n₁ n₃ E f) (tw:WF=t+5242874):
  sourcePart q h W tau-cofactorPart q H h W WF tau-2*affineDebt q H n₀ n₁ n₃ nReg f r₄ =
   rawMargin q H h t n₀ n₁ n₃ E f r₄ tau:=by
 unfold rawMargin
 have rr:nReg=2097152-n₀-n₁-n₃-E:=by omega
 rw[ww,tw,rr]
private theorem localBaseM2:
  rankKerD 1390 2153=2529971665∧localMoment 1390 2153=4636345640095:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseM1:
  rankKerD 1391 2153=2533934624∧localMoment 1391 2153=4645079577476:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseC:
  rankKerD 1392 2153=2537901128∧localMoment 1392 2153=4653824727692:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localBaseS:
  rankKerD 1392 2154=2538870656∧localMoment 1392 2154=4656812166636:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localRegM2:
  rankKerD 2419 2153=8660753595∧localMoment 2419 2153=21221821666025:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localRegS:
  rankKerD 2421 2154=8679933829∧localMoment 2421 2154=21283401928285:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localThirdS:
  rankKerD 2406 2154=8558718964∧localMoment 2406 2154=20906868196170:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localThirdC:
  rankKerD 2403 2153=8531672803∧localMoment 2403 2153=20821203106425:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localForcedS:
  rankKerD 1436 2154=2716983800∧localMoment 1436 2154=5053050770265:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localForcedC:
  rankKerD 1434 2153=2707708675∧localMoment 1434 2153=5031358969630:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem localShallowC:
  rankKerD 1435 2153=2711828560∧localMoment 1435 2153=5040594335455:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
attribute [local irreducible] rankKerD localMoment in
private theorem worst_extra45 (q H:ℕ) (hq:q=1∨q=2) (height:H≤42*q):
  let T:=auxSeed q
  primaryCost q T H 1436 2-primaryCost q T H 1392 2 +
   (96712*((T:ℤ)+1)+647668692*H) ≤
  primaryCost q T H 1436 1-primaryCost q T H 1392 1 +
   (290136*((T:ℤ)+1)+651855688*H):=by
 rcases hq with rfl | rfl <;>
  norm_num[auxSeed,primaryCost,localForcedS.1,localForcedS.2,localForcedC.1,localForcedC.2,
   localBaseM2.1,localBaseM2.2,localBaseM1.1,localBaseM1.2,localBaseS.1,localBaseS.2,
   localShallowC.1,localShallowC.2]<;>omega
theorem surplus_of_affine {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2) (f:Model u₀ u₁ q)
  (wfLo:5242874≤ f.WF) (height:mixed q f.F≤42*q)
  (cap: ∀ i,f.k i≤3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (pass:AffinePassFor f d.natDegree marks):NativeSurplus f d marks:=by
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=auxSeed q
 let tau:=d.natDegree
 let t:ℤ:=(f.WF:ℤ)-5242874
 let n₀:=count f.k 0
 let n₁:=count f.k 1
 let n₃:=count f.k 3
 let nR:=(regular f).card
 let n₄:=(tightMarked54 f).card
 let nF:=(selected46 f).card
 let nE:=exceptionalCount f
 let wt:=W f marks
 have part:n₀+n₁+n₃+nR+nE=2097152:=profile_partition cap
 have intPart:(n₀:ℤ)+n₁+n₃+nR+nE=2097152:=by exact_mod_cast part
 have weight:(wt:ℤ)=affineWeight n₀ n₁ n₃ nE nF:=
  weight_affine nR n₀ n₁ n₃ nE nF part
 obtain ⟨sr,cr,hW⟩:=widths_from_affine q wt f.WF tau n₀ n₁ n₃ nE nF n₄ weight pass
 have seed:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have Hhi:H≤42*q:=height
 obtain ⟨sT,cT,hT⟩:=seed_room q H h hq Hhi seed
 have src:=(rectangle_bounds 1048575 wt 2154 q T 4412 tau h (by decide) (by simpa only [Nat.mul_comm tau] using sr) sT).1
 have cof:=(rectangle_bounds 1048575 (wt-f.WF) 2153 q (T-H) 4408 tau h (by decide) (by simpa only [Nat.mul_comm tau] using cr) cT).2
 rw[source_linear] at src
 rw[cofactor_linear _ _ _ _ _ _ hW hT] at cof
 have p:=primary_rows_exact (marks:=marks) hq f H Hhi cap
 have ex:=tail_debt (wideMarked54 f).card (markedTwos46 f).card (tightMarked54 f).card T H hT
 have rr:(Fintype.card (B6402RegularSystem.Tests 2421 2154 1029 4412 (T+2154*H)):ℤ)
   = 2832837*((T:ℤ)+2154*H+1):=by
  rw[B6402RegularSystem.card_tests 2421 2154 1029 4412 _ (by decide) (by decide)]
  norm_num[B6402InterpolationPrice.regularCost,Nat.cast_mul,Nat.cast_add]
 have zt:0≤ t:=by dsimp[t];omega
 have positive:=raw_margin_positive q H h hq (by omega) Hhi seed t n₀ n₁ n₃ nE nF n₄ tau pass
 rw[← total_linear (wt:ℤ) f.WF q H h t n₀ n₁ n₃ nR nE nF n₄ tau intPart weight (by dsimp[t];ring)] at positive
 apply (surplus_iff_positive f d).mpr
 unfold marginAtWith
 simp only[slopeCap,ordinateCap,show wY=1048575 from rfl,
  show 2154-1=2153 by decide,show 4412-4=4408 by decide,
  show 4412+2154=6566 by decide,Nat.cast_add,Nat.cast_mul]
 unfold affineDebt at positive
 unfold groupedPrimary at p
 dsimp only[T,H,h,tau,n₀,n₁,n₃,nR,nF,n₄,nE,wt,auxSeed] at src cof p ex rr positive ⊢
 have deepBound:=mul_le_mul_of_nonneg_left (worst_extra45 q H hq Hhi)
  (Int.natCast_nonneg (markedTwos46 f).card)
 dsimp only[H,auxSeed] at deepBound
 rw[credit_card46,Nat.cast_add] at positive
 rw[rr]
 rw[wideCard54,Nat.cast_add] at p positive
 have hn:=mul_nonneg (Int.natCast_nonneg (tightMarked54 f).card) (Int.natCast_nonneg (mixed q f.F))
 linarith only[src,cof,p,ex,positive,deepBound,hn]
def encodedCorner42 (q:ℕ) (corner:Fin 3) (t n₀ n₁ n₃ E f r₄ tau:ℤ):ℤ:=
 rawMargin q (![5*q,42*q,42*q] corner) (![0,0,37*q] corner) t n₀ n₁ n₃ E f r₄ tau
attribute [local irreducible] rankKerD localMoment in
theorem conservative_of_encodedCorner42 (q:ℕ) (hq:q=1∨q=2) (corner:Fin 3)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (hn0:0≤ n₀) (hn1:0≤ n₁) (hn3:0≤ n₃) (hE:0≤ E) (htau:0≤ tau)
  (hf:0≤ f) (hr:0≤ r₄) (hfail:encodedCorner42 q corner t n₀ n₁ n₃ E f r₄ tau≤0):
  -1047704671871+4000000*t+6436220*n₀+3094166*n₁-4405326*n₃-977348*tau+53770*f+162972*r₄-244900*E≤0:=by
 rcases hq with rfl | rfl<;>fin_cases corner <;>
  norm_num[rawMargin,sourcePart,cofactorPart,affineWeight,affineDebt,primaryCost,encodedCorner42,
   localForcedS.1,localForcedS.2,localShallowC.1,localShallowC.2,
   localBaseM2.1,localBaseM2.2,localBaseM1.1,localBaseM1.2,localBaseC.1,localBaseC.2,
   localBaseS.1,localBaseS.2,localRegM2.1,localRegM2.2,localRegS.1,localRegS.2,
   localThirdS.1,localThirdS.2,localThirdC.1,localThirdC.2] at hfail <;>
  linarith only[hfail,hn0,hn1,hn3,hE,htau,hf,hr]
private theorem paid42 (q:ℕ) (hq:q=1∨q=2) (corner:Fin 3)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ} (hn0:0≤ n₀) (hn1:0≤ n₁) (hn3:0≤ n₃) (hE:0≤ E)
  (htau:0≤ tau) (hf:0≤ f) (hr:0≤ r₄)
  (tc:tau≤418626) (hh:3996640*262144+10000000+977347*tau≤4000000*t+6436220*n₀+3094166*n₁-4405326*n₃+53770*f+162972*r₄-244900*E):0<encodedCorner42 q corner t n₀ n₁ n₃ E f r₄ tau:=by
 by_contra! bad
 have hc:=conservative_of_encodedCorner42 q hq corner hn0 hn1 hn3 hE htau hf hr bad
 linarith only[hc,hh,htau,hf,hn3,tc]
theorem affinePass_of_common (q:ℕ) (hq:q=1∨q=2)
  {t n₀ n₁ n₃ E f r₄ tau:ℤ}
  (ht0:0≤ t) (hthi:t≤418626)
  (hn0:0≤ n₀) (hn1:0≤ n₁) (hn3:0≤ n₃) (hE:0≤ E) (htau0:0≤ tau)
  (h01:t+2*(n₀+n₁)≤518750) (hEn3:E+n₃≤268689) (htau_le:tau≤ t)
  (hf:0≤ f) (hr:0≤ r₄) (mid47:1000*t+1317*(n₀+n₁)≤318450000+1145*n₃) (ev47:E+3*n₃ ≤268689)
  (hineq:3996640*262144+10000000+977347*tau≤4000000*t+6436220*n₀+3094166*n₁-4405326*n₃+53770*f+162972*r₄-244900*E):
  AffinePass q t n₀ n₁ n₃ E f r₄ tau:=by
 unfold AffinePass
 refine ⟨?_,?_,?_⟩
 ·unfold affineWeight; omega
 ·unfold affineWeight; omega
 ·exact ⟨paid42 q hq 0 hn0 hn1 hn3 hE htau0 hf hr (htau_le.trans hthi) hineq,
   paid42 q hq 1 hn0 hn1 hn3 hE htau0 hf hr (htau_le.trans hthi) hineq,
   paid42 q hq 2 hn0 hn1 hn3 hE htau0 hf hr (htau_le.trans hthi) hineq⟩
private theorem reserved_room {u₀ u₁:I→K} {q:ℕ} (_f:Model u₀ u₁ q):
  2097152*(42*q)+priceBudget q ≤
   5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q:=by
 unfold escapeReserve denominatorReserve
 simp only[priceBudget]
 omega
private theorem card_regular {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (regular f).card≤2097152:=
 (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
theorem payment_6430_of_surplus {u₀ u₁:I→K} {q:ℕ} {marks:Bool} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5661500)
  (height:mixed q f.F≤42*q)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (cap: ∀ i,f.k i≤3) (ev:exceptionalCount f+3*(three f).card≤268689)
  (smallOnes:count f.k 1≤259375)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<79501)
  (surplus:NativeSurplus f den marks):
  FamilyPayment u₀ u₁ q S P Az
   (5940000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q):=by
 have many: ∀ z∈S,A6430≤(Az z).card:=by
  intro z hz
  obtain ⟨d⟩:=native z hz
  exact (by decide:A6430≤ B6407HybridP64.A).trans (d.fitSet ▸ d.D.hAz_card)
 let H:=mixed q f.F
 have hT:H≤ auxSeed q:=height.trans (Nat.mul_le_mul_right q (by decide))
 have wf:wY-1≤ f.WF:=(by decide:wY-1≤5242874).trans wfLo
 obtain ⟨Q',E',qn',qd',loss',zcap',weight',order',root'⟩:=model_capture f den red
  slopeCap ordinateCap (auxSeed q) H (by decide) hT (by decide) le_rfl wf surplus
 have comb:(selected46 f).card≤45000:=by
  rw[selected46_card]
  exact min_le_left _ _
 have qw':weightedSupportDegree Q' wY≤ priceWeight:=cleaned_weight wfHi comb (by omega) weight'
 have zc' (j a:ℕ):((Q'.coeff j).coeff a).natDegree≤ priceSeed q:=
  (zcap' j a).trans (height_budget q H height)
 have van' (z:K) (hz:z∈S) (he:z ∉ E'):BCHKSSubstitutionVanish.triEval Q' z (P z)=0:=by
  obtain ⟨d⟩:=native z hz
  have pd:(P z).natDegree≤ wY:=d.message ▸ d.D.hPdeg
  have onF:evalContact (evalZContact f.F z) (P z)=0:=by
   rw[← d.message,← d.contact]
   unfold B6407Table4Common.KerD45Data.F
   exact d.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[B6407HybridP64.eval_linePow,← d.fitSet,d.fullFits,d.message,d.received]
  exact root' z he (P z) (Az z) pd onF fit (fit_load (marks:=marks) d (many z hz))
 have deficit' (z:K) (hz:z∈S):
   (weightedSupportDegree Q' wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(base:ℤ)*((Az z).card-(B6407HybridP64.A:ℤ))≤ priceGap:=by
  obtain ⟨d⟩:=native z hz
  have ch:G_val f.WF f.k (Az z)=(f.WF:ℤ)-1048574 - ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
   B6407BetaMarked.charge_identity d cap
  have forced:three f ⊆ Az z:=all_three_fits d
  have eq:(selected46 f).card≤(Az z ∩ selected46 f).card+45000:=by omega
  have hdef:=cleaned_deficit _ f.WF _ _ _ _ _ _ _ _ weight' eq wf (gap z hz) ch
   (order_sum (marks:=marks) forced cap
    (fun i=> lineOrd Q' (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) order')
  have hA:(A6430:ℤ)≤(B6407HybridP64.A:ℤ):=by decide
  have hbase:(0:ℤ)≤2*(base:ℤ):=by decide
  nlinarith only[hdef,hA,hbase]
 have ticket:SliceTicket u₀ u₁ q (S \ E') P Az (priceBudget q):=
  SliceTicket.lineOrder Q' base priceDegree (priceSeed q) priceWeight priceGap (priceWitness6430 q)
   (priced_check_6430 q hq) qn' qd' zc' qw'
   (fun z hz=> van' z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=> deficit' z (Finset.mem_sdiff.mp hz).1)
 refine ⟨E',1,fun _=> S \ E',fun _=> priceBudget q,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E'
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one]
  exact (Nat.add_le_add_right (loss'.trans (Nat.mul_le_mul (card_regular f) height)) _).trans (reserved_room f)
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.UnifiedPayer42
end UnitBetaDirectBase6436
