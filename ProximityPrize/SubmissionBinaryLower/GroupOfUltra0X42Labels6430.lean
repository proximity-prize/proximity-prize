import ProximityPrize.SubmissionBinaryLower.HighFactor6410
import ProximityPrize.SubmissionBinaryLower.FourthCostLemmas52
set_option Elab.async false

set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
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
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
theorem sparse_width73 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
  (lo:5242874≤ f.WF) (hi:f.WF≤5872020) (seed:wYZ q f.F≤1902)
  (height:mixed q f.F≤124*q)
  (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I)
  (pd: ∀ z∈S,(P z).natDegree≤ wY)
  (van: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (pa: ∀ z∈S,A≤(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i):
  S.card≤19020+2097152*(124*q)∨
   236880+2*(Finset.univ.filter fun i=>f.k i=3).card≤f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1:=by
 classical
 let f₀:=f.F.coeff 0
 let f₁:=f.F.coeff 1
 have ne:f₁≠0:=by
  change f.F.coeff 1≠0
  rw[←f.slope,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr f.irreducible.ne_zero
 obtain ⟨_,_,rel⟩:=resY_f0_f1_ne_zero_of_irred_deg1 f.F f.lifted f.slope (by rw[f.quartic];decide)
 rw[f.quartic] at rel
 let R:=resultant f₀ f₁ 5 4
 have Rn:R≠0:=resultant_54_ne_zero (f.degree 0) f.quartic ne rel
 have h0: ∀ j a,((f₀.coeff j).coeff a).natDegree≤1902:=fun j a=> natDegree_Z_le_of_wYZ seed 0 j a
 have h1: ∀ j a,((f₁.coeff j).coeff a).natDegree≤1902:=fun j a=> natDegree_Z_le_of_wYZ seed 1 j a
 let B₂:=S.filter fun z=> (evalZBiPoly f₁ z).natDegree≠4
 let B₃:=S.filter fun z=> R.map (evalRingHom z)=0
 have c₂:B₂.card≤1902:=by
  simpa only [B₂,show f₁.natDegree=4 from f.quartic] using card_evalZBiPoly_natDegree_lt_le f₁ ne h1 S
 have c₃:B₃.card≤9*1902:=card_evalZ_poly_eq_zero_le R Rn
  (degZ_resultant_biPoly_le f₀ f₁ 5 4 1902 h0 h1) S
 let sites:=Finset.univ.filter fun i=>f.k i=3
 let B₄:=sites.biUnion fun i=>S.filter fun z=>(leading f i).eval z=0
 have c₄:B₄.card≤2097152*(124*q):=by
  have h:sites.card≤2097152:=by
   have h0:=Finset.card_le_univ sites
   rw[BinaryIRSProfile.card_index] at h0
   exact h0
  exact (B6407LabelFibre.seed_union_bound f height sites
   (fun i hi=>order_three_exceptional f i (Finset.mem_filter.mp hi).2) S).trans
    (Nat.mul_le_mul_right _ h)
 by_cases inside:S ⊆ B₂ ∪ B₃ ∪ B₄
 ·have card:=(Finset.card_le_card inside).trans (Finset.card_union_le _ _)
  have sum:=Finset.card_union_le B₂ B₃
  left
  omega
 right
 obtain ⟨z,mem,absent⟩:=Finset.not_subset.mp inside
 simp only [Finset.mem_union, not_or] at absent
 have out₂:z∉B₂:=absent.1.1
 have out₃:z∉B₃:=absent.1.2
 have out₄:z∉B₄:=absent.2
 simp only [B₄,Finset.mem_biUnion,Finset.mem_filter] at out₄
 have forced (i:I) (hi:i∈sites):i∈Az z:=by
  have good:(leading f i).eval z≠0:=fun h=>out₄ ⟨i,hi,mem,h⟩
  exact (agree z mem i).mpr (order_three_fits f i (Finset.mem_filter.mp hi).2 z good (P z) (van z mem))
 have quart:(evalZBiPoly f₁ z).natDegree=4:=by
  by_contra h
  exact out₂ (Finset.mem_filter.mpr ⟨mem,h⟩)
 have hzR:R.map (evalRingHom z)≠0:=fun e=> out₃ (Finset.mem_filter.mpr ⟨mem,e⟩)
 have r:resultant (evalZBiPoly f₀ z) (evalZBiPoly f₁ z) 5 4≠0:=by
  have e:=resultant_map_map f₀ f₁ 5 4 (Polynomial.mapRingHom (evalRingHom z))
  change (resultant f₀ f₁ 5 4).map (evalRingHom z)≠0 at hzR
  rw[←Polynomial.coe_mapRingHom,←e] at hzR
  simpa only [evalZBiPoly] using hzR
 let fit: ∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=
  fun i hi=> (agree z mem i).mp hi
 let d:=B6407ZeroMiddle.retained_data f lo hi z (P z) (Az z)
  (pd z mem) (pa z mem) fit (van z mem) quart r
 let D:=d.val
 have wt:D.W_F=f.WF:=d.property.1
 have counts:D.n0=B6407GateOrdinary.count f.k 0∧D.n1=B6407GateOrdinary.count f.k 1:=by
  unfold KerD45Data.n0 KerD45Data.n1 B6407GateOrdinary.count
  rw[show D.k=f.k from d.property.2.1]
  exact ⟨rfl,rfl⟩
 have a3:sites.card≤D.a3:=by
  unfold KerD45Data.a3
  rw[show D.k=f.k from d.property.2.1,show D.Az=Az z from d.property.2.2.2.2]
  exact Finset.card_le_card (fun i hi=>Finset.mem_filter.mpr
   ⟨forced i hi,le_of_eq (Finset.mem_filter.mp hi).2.symm⟩)
 change 236880+2*sites.card≤_
 have z0:=D.a_sum_eq_card
 have z1:=D.a_le_n
 have z2:=D.a1_3a2_5a3_le
 have z3:1477060≤D.Az.card:=by rw[show D.Az=Az z from d.property.2.2.2.2];exact pa z mem
 change D.a1+3*D.a2+5*D.a3≤D.W_F-1048575+1 at z2
 omega
end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
section
/-!
The large-gap interpolation certificate from the Astra 4 round-three analysis.
The moment calculations adapt the proof in `StrongFourthGates6430`.
-/
namespace ProximityPrize.SubmissionBinaryLower.BUltra0X42
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6402PrimarySystem B6402LocalMoments B6402DimensionBudget
open B6407TotalDegree B6407GradedShear
open B6407HomogeneousShear (cut)
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "I" => BinaryIRSProfile.Index
def depth (k:ℕ):ℕ:=
 if k=0 then 1662 else if k=1 then 1458 else if k=2 then 1254 else 1563
def sourceWeight (t v profile:ℕ):ℕ:=3761153999+957*v-204*t-204*min 8300 (3*(profile-540000)/10)
noncomputable def orderCount (k:I→ℕ) (j:ℕ):ℕ:=
 (Finset.univ.filter fun i=> k i=j).card
theorem sourceWeight_cast (t v profile:ℕ) (ht:t≤629145):
  (sourceWeight t v profile:ℤ)=3761153999-204*((min 8300 (3*(profile-540000)/10):ℕ):ℤ)-204*(t:ℤ)+957*(v:ℤ):=by
 unfold sourceWeight
 omega
private theorem moments_eq_affineMoments (w s n:ℕ):
  moments w s n =
   (affineMoments w s n n 0,affineMoments w s n n 1,
    affineMoments w s n n 3,affineMoments w s n n 4):=by
 have hterm: ∀ d∈Finset.range n,
   momentsAt w s d =
    (affineMomentAt w s n d 0,affineMomentAt w s n d 1,
     affineMomentAt w s n d 3,affineMomentAt w s n d 4):=by
  intro d hd
  have hlt:d<n:=Finset.mem_range.mp hd
  have hcut:cut n d=0:=Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
  have hdw:diagonalWidth s n d=gradeCount s d:=by
   simp[diagonalWidth,gradeCount,hcut]
  have hch:diagonalChargeSum w s n d=gradeCharge w s d:=by
   simp[diagonalChargeSum,diagonalIndexSum,gradeCharge,hcut,hdw,gradeCount,
    Nat.mul_comm]
  simp[momentsAt,affineMomentAt,hdw,hch]
 have h1:(moments w s n).1=affineMoments w s n n 0:=by
  unfold moments affineMoments
  change (AddMonoidHom.fst ℕ (ℕ × ℕ × ℕ)) (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw[hterm d hd];rfl)
 have h2:(moments w s n).2.1=affineMoments w s n n 1:=by
  unfold moments affineMoments
  change ((AddMonoidHom.fst ℕ (ℕ × ℕ)).comp (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))
   (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw[hterm d hd];rfl)
 have h3:(moments w s n).2.2.1=affineMoments w s n n 3:=by
  unfold moments affineMoments
  change ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw[hterm d hd];rfl)
 have h4:(moments w s n).2.2.2=affineMoments w s n n 4:=by
  unfold moments affineMoments
  change ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw[hterm d hd];rfl)
 ext<;>assumption
private theorem source_rank0:
  rankKerD 1662 450=1091675628∧localMoment 1662 450=1380654285472:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem source_rank1:
  rankKerD 1458 450=825550386∧localMoment 1458 450=932690799168:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem source_rank2:
  rankKerD 1254 450=596921160∧localMoment 1254 450=594065695520:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem source_rank3:
  rankKerD 1563 450=957843666∧localMoment 1563 450=1148640078553:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem cofactor_rank0:
  rankKerD 1662 449=1089558597∧localMoment 1662 449=1377577885928:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem cofactor_rank1:
  rankKerD 1457 449=822768522∧localMoment 1457 449=928698962913:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem cofactor_rank2:
  rankKerD 1252 449=593758922∧localMoment 1252 449=589912344048:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem cofactor_rank3:
  rankKerD 1560 449=952091820∧localMoment 1560 449=1139502364720:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private def localCost (q T H k:ℕ):ℤ:=
 (rankKerD (depth k) 450:ℤ)*((T:ℤ)+1)-q*localMoment (depth k) 450 -
  ((rankKerD (depth k-k) 449:ℤ)*((T:ℤ)-H+1) -
   q*localMoment (depth k-k) 449)
private def groupedCost (q T H:ℕ) (n₀ n₁ v:ℤ):ℤ:=
 let c:=localCost q T H 2
 2097152*c+n₀*(localCost q T H 0-c)+n₁*(localCost q T H 1-c) +
  v*(localCost q T H 3-c)
private theorem grouped_cost (q T H:ℕ) (k:I→ℕ) (cap: ∀ i,k i≤3):
  (∑ i,localCost q T H (k i)) =
   groupedCost q T H (orderCount k 0) (orderCount k 1) (orderCount k 3):=by
 let c:=localCost q T H 2
 have term (i:I):
   localCost q T H (k i) =
   c+(if k i=0 then localCost q T H 0-c else 0) +
    (if k i=1 then localCost q T H 1-c else 0) +
    (if k i=3 then localCost q T H 3-c else 0):=by
  have hk:=cap i
  interval_cases k i<;>simp[c]
 simp only[term,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryIRSProfile.card_index,
  orderCount,groupedCost,c]
 rfl
namespace Low35
private theorem source_early:
  affineMoments 1048575 450 3463 451 =
   ![101926,30577800,0,32063101346100,10829312479645275,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem source_full:
  affineMoments 1048575 450 3463 3463 =
   ![1458832,2685365142,0,2815806433518750,6532891829893012725,0,0,0]:=by
 apply extendPairReceipt 1048575 450 3463 451 1506 0 450 0 451 0 0 (by decide) _ _ source_early
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem source_moments:
  moments 1048575 450 3463 =
   (1458832,2685365142,2815806433518750,6532891829893012725):=by
 rw[moments_eq_affineMoments,source_full]
 rfl
private theorem cofactor_early:
  affineMoments 1048575 449 3458 450 =
   ![101475,30374850,0,31850293151325,10733548791996525,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactor_full:
  affineMoments 1048575 449 3458 3458 =
   ![1453571,2671695138,0,2801472410933021,6490200983235063213,0,0,0]:=by
 apply extendPairReceipt 1048575 449 3458 450 1504 0 449 0 450 0 0 (by decide) _ _ cofactor_early
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactor_moments:
  moments 1048575 449 3458 =
   (1453571,2671695138,2801472410933021,6490200983235063213):=by
 rw[moments_eq_affineMoments,cofactor_full]
 rfl
private def sourceDimension (q T:ℕ) (W:ℤ):ℤ:=
 (W+1)*(((T:ℤ)+1)*1458832-q*2685365142) -
  (((T:ℤ)+1)*2815806433518750-q*6532891829893012725)
private def cofactorDimension (q T H:ℕ) (W WF:ℤ):ℤ:=
 (W-WF+2)*(((T:ℤ)-H+1)*1453571-q*2671695138) -
  (((T:ℤ)-H+1)*2801472410933021-q*6490200983235063213)
private def margin (q H:ℕ) (W WF n₀ n₁ v:ℤ):ℤ:=
 let T:=2940000*q
 sourceDimension q T W-cofactorDimension q T H W WF-2*groupedCost q T H n₀ n₁ v
private theorem endpoint_positive (q:ℕ) (hq:q=1∨q=2) (upper:Bool)
  (t n₀ n₁ v:ℕ) (hvCap:v≤90698) (lower:0≤t) (gap:540000+0*v≤t+4*n₀+2*n₁):
  0 < margin q ((if upper then 42 else 0)*q)
   ((3761153999-204*((min 8300 (3*((t+4*n₀+2*n₁)-540000)/10):ℕ):ℤ))-204*(t:ℤ)+957*(v:ℤ)) ((t:ℤ)+5242874) n₀ n₁ v:=by
 have hl:(0:ℤ)≤(t:ℤ):=by exact_mod_cast lower
 have hg:540000+0*(v:ℤ)≤(t:ℤ)+4*(n₀:ℤ)+2*(n₁:ℤ):=by
  exact_mod_cast gap
 have hn₀:0≤(n₀:ℤ):=by positivity
 have hn₁:0≤(n₁:ℤ):=by positivity
 have hv:0≤(v:ℤ):=by positivity
 have vhigh:(v:ℤ)≤90698:=by exact_mod_cast hvCap
 have band: 5*(3761153999-204*((min 8300 (3*((t+4*n₀+2*n₁)-540000)/10):ℕ):ℤ))≥
   5*3761153999-306*((t:ℤ)+4*n₀+2*n₁-540000):=by omega
 have minBand: (3759460799:ℤ)≤3761153999-204*((min 8300 (3*((t+4*n₀+2*n₁)-540000)/10):ℕ):ℤ):=by omega
 generalize (3761153999-204*((min 8300 (3*((t+4*n₀+2*n₁)-540000)/10):ℕ):ℤ))=W at band minBand ⊢
 rcases hq with rfl | rfl<;>cases upper <;>
  norm_num[margin,sourceDimension,cofactorDimension,groupedCost,localCost,depth,
   source_rank0.1,source_rank0.2,source_rank1.1,source_rank1.2,source_rank2.1,
   source_rank2.2,source_rank3.1,source_rank3.2,cofactor_rank0.1,cofactor_rank0.2,
   cofactor_rank1.1,cofactor_rank1.2,cofactor_rank2.1,cofactor_rank2.2,
   cofactor_rank3.1,cofactor_rank3.2] <;>
  linarith only[hl,hg,hn₀,hn₁,hv,vhigh,band,minBand]
private theorem margin_positive (q H:ℕ) (hq:q=1∨q=2) (height:H≤42*q)
  (t n₀ n₁ v:ℕ) (ht:t≤629145) (hvCap:v≤90698) (lower:0≤t) (gap:540000+0*v≤t+4*n₀+2*n₁):
  0 < margin q H (sourceWeight t v (t+4*n₀+2*n₁)) (t+5242874:ℕ) n₀ n₁ v:=by
 let M:=fun H=> margin q H (sourceWeight t v (t+4*n₀+2*n₁)) (t+5242874:ℕ) n₀ n₁ v
 have p0:0<M 0:=by
  simpa only [M,sourceWeight_cast t v (t+4*n₀+2*n₁) ht,Nat.cast_add,Nat.cast_ofNat,Bool.false_eq_true,
   ite_false,zero_mul] using endpoint_positive q hq false t n₀ n₁ v hvCap lower gap
 have p1:0<M (42*q):=by
  simpa only [M,sourceWeight_cast t v (t+4*n₀+2*n₁) ht,Nat.cast_add,Nat.cast_ofNat,ite_true] using
   endpoint_positive q hq true t n₀ n₁ v hvCap lower gap
 have eq:(42*(q:ℤ))*M H =
   (42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  unfold M margin sourceDimension cofactorDimension groupedCost localCost
  push_cast
  ring
 have h₀:0≤42*(q:ℤ)-H:=by omega
 have h₁:0≤(H:ℤ):=by positivity
 have hp:0<42*(q:ℤ):=by omega
 have hR:0<(42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  rcases (show 0<(H:ℤ)∨0<42*(q:ℤ)-H by omega) with h | h
  ·exact add_pos_of_nonneg_of_pos (mul_nonneg h₀ p0.le) (mul_pos h p1)
  ·exact add_pos_of_pos_of_nonneg (mul_pos h p0) (mul_nonneg h₁ p1.le)
 have hpM:0<(42*(q:ℤ))*M H:=by rw[eq];exact hR
 exact pos_of_mul_pos_right hpM hp.le
private theorem source_linear (W q T:ℕ) (hW:1048575*3462≤W) (r:q*3462≤T+1):
  (linearDimension 1048575 W 450 q T 3462 1:ℤ)=sourceDimension q T W:=by
 have h:=dimension_eq_moments 1048575 W 450 q T 3462 1 (by decide) (by decide) hW r
 dsimp only at h
 rw[source_moments] at h
 dsimp only at h
 zify at h
 unfold sourceDimension
 linear_combination h
private theorem cofactor_linear (W WF q T H:ℕ) (hWF:WF≤W) (hT:H≤T)
  (hW:1048575*3457≤W-WF) (r:q*3457≤T-H+1):
  (linearDimension 1048575 (W-WF) 449 q (T-H) 3457 2:ℤ) =
   cofactorDimension q T H W WF:=by
 have h:=dimension_eq_moments 1048575 (W-WF) 449 q (T-H) 3457 2
  (by decide) (by decide) hW r
 dsimp only at h
 rw[cofactor_moments] at h
 dsimp only at h
 zify [hWF,hT] at h
 unfold cofactorDimension
 linear_combination h
theorem slot_surplus (q H WF:ℕ) (hq:q=1∨q=2) (height:H≤42*q)
  (lo:5242874≤WF) (hl:5242874≤WF) (hi:WF<5872020) (k:I→ℕ) (cap: ∀ i,k i≤3)
  (hvCap:orderCount k 3≤90698)
  (gap:540000+0*orderCount k 3≤WF-5242874+4*orderCount k 0+2*orderCount k 1):
  let W:=sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)
  let T:=2940000*q
  (∑ i,Fintype.card (Seeds (depth (k i)) 450 q T)) +
    Fintype.card (TotalSlots wY (W-WF) 449 q (T-H) 3457) <
   Fintype.card (TotalSlots wY W 450 q T 3462) +
    ∑ i,Fintype.card (Seeds (depth (k i)-k i) 449 q (T-H)):=by
 dsimp only
 let W:=sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)
 let T:=2940000*q
 change (∑ i,Fintype.card (Seeds (depth (k i)) 450 q T)) +
   Fintype.card (TotalSlots wY (W-WF) 449 q (T-H) 3457) <
  Fintype.card (TotalSlots wY W 450 q T 3462) +
   ∑ i,Fintype.card (Seeds (depth (k i)-k i) 449 q (T-H))
 have hT:H≤T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have hsW:1048575*3462≤W:=by dsimp[W,sourceWeight];omega
 have hcW:1048575*3457≤W-WF:=by dsimp[W,sourceWeight];omega
 have hWF:WF≤W:=by omega
 have hsT:q*3462≤T+1:=by unfold T;rcases hq with rfl | rfl<;>decide
 have hcT:q*3457≤T-H+1:=by unfold T;rcases hq with rfl | rfl<;>omega
 have hloc (i:I):
   localCost q T H (k i) =
    (Fintype.card (Seeds (depth (k i)) 450 q T):ℤ) -
     Fintype.card (Seeds (depth (k i)-k i) 449 q (T-H)):=by
  have hd:depth (k i)≤1662:=by unfold depth;split_ifs<;>decide
  have hc:=Nat.sub_le (depth (k i)) (k i)
  have hrs:q*(450+2*depth (k i))≤T+1:=by
   unfold T;rcases hq with rfl | rfl<;>omega
  have hrc:q*(449+2*(depth (k i)-k i))≤T-H+1:=by
   unfold T;rcases hq with rfl | rfl<;>omega
  have a:=seeds_exact _ _ _ _ hrs
  have b:=seeds_exact _ _ _ _ hrc
  unfold localCost
  zify [hT] at a b
  linarith only[a,b]
 have low:=(linearDimension_bounds 1048575 W 450 q T 3462 (by decide) hsW).1
 have high:=(linearDimension_bounds 1048575 (W-WF) 449 q (T-H) 3457 (by decide) hcW).2
 have hp:=margin_positive q H hq height (WF-5242874) (orderCount k 0) (orderCount k 1)
  (orderCount k 3) (by omega) hvCap (by omega) gap
 rw[Nat.sub_add_cancel lo] at hp
 change 0 < margin q H W WF (orderCount k 0) (orderCount k 1) (orderCount k 3) at hp
 have hlin:(linearDimension 1048575 (W-WF) 449 q (T-H) 3457 2:ℤ) +
   2*(∑ i,localCost q T H (k i))<(linearDimension 1048575 W 450 q T 3462 1:ℤ):=by
  rw[source_linear W q T hsW hsT,cofactor_linear W WF q T H hWF hT hcW hcT,
   grouped_cost q T H k cap]
  unfold margin at hp
  dsimp only[T]
  linarith only[hp]
 simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
 change (∑ i,Fintype.card (Seeds (depth (k i)) 450 q T)) +
   Fintype.card (TotalSlots 1048575 (W-WF) 449 q (T-H) 3457) <
  Fintype.card (TotalSlots 1048575 W 450 q T 3462) +
   ∑ i,Fintype.card (Seeds (depth (k i)-k i) 449 q (T-H))
 omega
end Low35
end ProximityPrize.SubmissionBinaryLower.BUltra0X42
end
namespace ProximityPrize.SubmissionBinaryLower.BUltra0X42
section
open B6401Params (wY)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401FactorBound (G_val)
open B6402ResidualGap (charge)
open B6407MixedGradedShear (resultantOrder)
open scoped BigOperators Classical
set_option maxRecDepth 6500
local notation "I" => BinaryIRSProfile.Index
private theorem sum_indicator (k:I→ℕ) (Az:Finset I) (j:ℕ) (c:ℤ):
  (∑ i∈Az,if k i=j then c else 0)=((Az.filter fun i=> k i=j).card:ℤ)*c:=by
 rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
private theorem third_filter (k:I→ℕ) (Az:Finset I) (forced: ∀ i,k i=3→i∈Az):
  Az.filter (fun i=> k i=3)=Finset.univ.filter (fun i=> k i=3):=by
 ext i
 simp only[Finset.mem_filter,Finset.mem_univ,true_and]
 exact ⟨And.right,fun h=> ⟨forced i h,h⟩⟩
theorem gap_eq_charge (WF:ℕ) (k:I→ℕ) (Az:Finset I):
  G_val WF k Az=(WF:ℤ)-1048574 - ∑ i∈Az,charge (k i):=by
 have hsum:(∑ i∈Az,charge (k i)) =
   (((Az.filter fun i=> k i=1).card+3*(Az.filter fun i=> k i=2).card +
    5*(Az.filter fun i=> 3≤k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> k i=0).card:ℤ):=by
  have term (i:I):charge (k i)=(if k i=1 then (1:ℤ) else 0) +
    (if k i=2 then 3 else 0)+(if 3≤k i then 5 else 0)-(if k i=0 then 1 else 0):=by
   unfold charge
   split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast
  ring
 unfold G_val
 rw[hsum,show ((wY-1:ℕ):ℤ)=1048574 by decide]
 ring
theorem fit_load (WF:ℕ) (lo:5242874≤WF) (hi:WF<5872020)
  (k:I→ℕ) (cap: ∀ i,k i≤3)
  (Az:Finset I) (many:1477060≤Az.card) (forced: ∀ i,k i=3→i∈Az)
  (gap:((41000-((min 8300 (3*(((WF-5242874+4*orderCount k 0+2*orderCount k 1))-540000)/10):ℕ):ℤ)-(orderCount k 3:ℤ)/204)-(orderCount k 3:ℤ)/3)≤G_val WF k Az+((Az.card-1477060:ℕ):ℤ)):
  sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) < ∑ i∈Az,2*depth (k i):=by
 have term (i:I):((2*depth (k i):ℕ):ℤ) =
   3120-204*charge (k i)+(if k i=3 then 1026 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth]
 have hsum:((∑ i∈Az,2*depth (k i):ℕ):ℤ) =
   3120*(Az.card:ℤ)-204*(∑ i∈Az,charge (k i))+1026*(orderCount k 3:ℤ):=by
  rw[Nat.cast_sum]
  simp only[term,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,sum_indicator,third_filter k Az forced,orderCount]
  ring
 have hW:=sourceWeight_cast (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) (by omega)
 rw[gap_eq_charge] at gap
 omega
private theorem gap_le (WF:ℕ) (hi:WF<5872020) (k:I→ℕ) (Az:Finset I):
  G_val WF k Az≤5872020-1048574+2097152:=by
 have h:=Finset.sum_le_sum (s:=Az) (fun i (_:i∈Az)=> show -1≤charge (k i) by
  unfold charge;omega)
 simp only[Finset.sum_const,nsmul_eq_mul] at h
 have hc:=Finset.card_le_card (Finset.subset_univ Az)
 rw[Finset.card_univ,BinaryIRSProfile.card_index] at hc
 rw[gap_eq_charge]
 omega
theorem fit_order (k:I→ℕ) (cap: ∀ i,k i≤3)
  (Az:Finset I) (forced: ∀ i,k i=3→i∈Az) (ord:I→ℕ)
  (hord: ∀ i,resultantOrder (depth (k i)) (k i) 450≤ord i):
  3120*(Az.card:ℤ)+246*(∑ i∈Az,charge (k i))+1026*(orderCount k 3:ℤ) ≤
   ∑ i∈Az,(ord i:ℤ):=by
 have term (i:I):3120+246*charge (k i)+(if k i=3 then 1026 else 0) ≤
   (ord i:ℤ):=by
  have h:(resultantOrder (depth (k i)) (k i) 450:ℤ)≤(ord i:ℤ):=by
   exact_mod_cast hord i
  have hk:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth,resultantOrder] at h ⊢<;>exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=> term i)
 simp only[Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,
  sum_indicator,third_filter k Az forced] at h
 rw[orderCount,mul_comm 3120 (Az.card:ℤ),mul_comm 1026]
 exact h
theorem weight_cap (WF v W:ℕ) {profile:ℕ} (hi:WF<5872020) (hv:v≤90698)
  (hW:W≤sourceWeight (WF-5242874) v profile+450*(WF-(wY-1))):
  W≤5890156655:=by
 change W≤sourceWeight (WF-5242874) v profile+450*(WF-1048574) at hW
 unfold sourceWeight at hW
 omega
theorem deficit (WF W:ℕ) (lo:5242874≤WF) (hi:WF<5872020)
  (k:I→ℕ) (Az:Finset I) (ord:I→ℕ)
  (hW:W≤sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)+450*(WF-(wY-1)))
  (hord:3120*(Az.card:ℤ)+246*(∑ i∈Az,charge (k i))+1026*(orderCount k 3:ℤ) ≤
   ∑ i∈Az,(ord i:ℤ)):
  (W:ℤ)-(∑ i∈Az,(ord i:ℤ))+2*(1560:ℤ)*((Az.card:ℤ)-1477060) ≤
   1710831107:=by
 have hg:=gap_le WF hi k Az
 rw[gap_eq_charge] at hg
 have hWs:=sourceWeight_cast (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) (by omega)
 change W≤_+450*(WF-1048574) at hW
 omega
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402MixedDegree B6402PrimarySystem B6402SeedCoordinates B6402ExceptionalSystem
open B6401FactorBound (G_val)
open B6407HybridP64 (linePow)
open B6407TotalDegree B6407MixedGradedShear
open P64LineOrder BCHKSSubstitutionVanish
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem model_order_cap {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
  f.k i≤3:=
 BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
structure Capture {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (Q:BiPoly (Polynomial K)):Prop where
 nonzero:Q≠0
 degree:Q.natDegree≤5264
 seed: ∀ j a,((Q.coeff j).coeff a).natDegree≤2958900*q
 spatial:weightedSupportDegree Q wY ≤
  sourceWeight (f.WF-5242874) (orderCount f.k 3) (f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)+450*(f.WF-(wY-1))
 order: ∀ i,resultantOrder (depth (f.k i)) (f.k i) 450 ≤
  lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
 roots: ∀ (z:K) (P:K[X]) (Az:Finset I),P.natDegree≤wY →
  evalContact (evalZContact f.F z) P=0 →
  (∀ i,i∈Az↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
  1477060≤Az.card→(∀ i,f.k i=3→i∈Az) →
  ((41000-((min 8300 (3*(((f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1))-540000)/10):ℕ):ℤ)-(orderCount f.k 3:ℤ)/204)-(orderCount f.k 3:ℤ)/3)≤G_val f.WF f.k Az+((Az.card-1477060:ℕ):ℤ)→triEval Q z P=0
theorem capture {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (lo:5242874≤f.WF) (hi:f.WF<5872020) (hl:5242874≤f.WF) (band:f.WF<5872020)
  (height:mixed q f.F≤42*q) (hvCap:orderCount f.k 3≤90698)
  (profile:540000+0*orderCount f.k 3 ≤
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1):
  ∃ Q,Capture f Q:=by
 let H:=mixed q f.F
 let T:=2940000*q
 let W:=sourceWeight (f.WF-5242874) (orderCount f.k 3) (f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)
 let m:=fun i=> depth (f.k i)
 let JB:=W/(wY-1)
 have hT:H≤T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have excess:=Low35.slot_surplus q H f.WF hq height lo hl band f.k (model_order_cap f) hvCap profile
 change (∑ i,Fintype.card (Seeds (m i) 450 q T)) +
   Fintype.card (TotalSlots wY (W-f.WF) 449 q (T-H) 3457) <
  Fintype.card (TotalSlots wY W 450 q T 3462) +
   ∑ i,Fintype.card (Seeds (m i-f.k i) 449 q (T-H)) at excess
 have exRows:Fintype.card (ExceptionalRows Empty 450 JB T H Empty.elim)=0:=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
 have exCols:
   Fintype.card (ExceptionalColumns Empty 450 JB T H Empty.elim Empty.elim)=0:=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
 have surplus:
   (∑ i,Fintype.card (Seeds (m i) 450 q T)) +
    (∑ r:Empty,Fintype.card (B6402RegularSystem.Tests (m (r.elim:I))
     450 (r.elim:ℕ) 3462 (T+450*H))) +
    Fintype.card (ExceptionalRows Empty 450 JB T H Empty.elim) +
    Fintype.card (TotalSlots wY (W-wdeg wY f.F) 449 q (T-mixed q f.F) 3457) <
   Fintype.card (TotalSlots wY W 450 q T 3462) +
    (∑ i,Fintype.card (Seeds (m i-f.k i) 449 q (T-H))) +
    Fintype.card (ExceptionalColumns Empty 450 JB T H Empty.elim Empty.elim):=by
  rw[exRows,exCols,f.fw]
  simpa only [Finset.sum_empty,Finset.univ_eq_empty,add_zero] using excess
 obtain ⟨u,v,proper,total,primary,regular,_⟩:=
  B6407MixedTotal.interpolate (w:=wY) (W:=W) (WF:=f.WF)
   (s:=450) (q:=q) (T:=T) (H:=H) (J:=3462) (JB:=JB)
   (by decide) (by decide) hT (le_refl JB)
   BinaryIRSProfile.domain (linePow u₀ u₁ q) (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
   f.k m (Empty.elim:Empty→I) (Empty.elim:Empty→I) Empty.elim Empty.elim
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.lifted
   (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.degree f.ord f.exactOrd
   Empty.elim Empty.elim Empty.elim (fun r=> r.elim) (fun r=> r.elim)
   (fun r=> r.elim) (fun r=> r.elim) surplus
 have resultDegree:=B6407MixedTotal.resultant_ordinate_cap f.F (source q T u) 450 3462
  (f.degree 0) f.quartic.le total
 obtain ⟨Q,E,nonzero,degree,ecard,seed,spatial,order,root⟩:=
  cleared_from_solution
   (w:=wY) (W:=W) (WF:=f.WF) (s:=450) (q:=q) (T:=T) (H:=H)
   (J:=3462) (by decide) (by decide)
   BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (Empty.elim:Empty→I) (Empty.elim:Empty→I)
   ∅ 0 f.k m (fun _=> 0) Empty.elim Empty.elim Empty.elim
   (fun _ h=> (Finset.notMem_empty _ h).elim) (fun _ h=> (h rfl).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.quartic f.ord
   (fun r=> r.elim) (fun r=> r.elim) u v proper resultDegree primary regular
   Empty.elim (fun r=> r.elim) (fun r=> r.elim)
 have he:E = ∅ :=by
  apply Finset.card_eq_zero.mp
  simpa only [Fintype.card_empty,zero_mul,nonpos_iff_eq_zero] using ecard
 have hseed:T+450*H≤2958900*q:=by
  calc
   T+450*H≤T+450*(42*q):=Nat.add_le_add_left (Nat.mul_le_mul_left 450 height) _
   _=_:=by unfold T;ring
 refine ⟨Q, ?_⟩
 constructor
 ·exact nonzero
 ·exact degree.trans (by decide)
 ·exact fun j a=> (seed j a).trans hseed
 ·simpa only [Nat.mul_zero,zero_mul,Nat.add_zero] using spatial
 ·intro i
  simpa only [Finset.notMem_empty,ite_false,Nat.add_zero] using order i
 ·intro z P Az pd van agree many forced gap
  have load:=fit_load f.WF lo hi f.k (model_order_cap f) Az many forced gap
  apply root z (by simp[he]) P Az pd van agree
  simp only[Nat.mul_zero]
  rw[← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  exact load
end
section
open B6407IntFarkas (CapWitness)
def priceWitness (q:ℕ):CapWitness:=⟨true,6529,2037660899,185,40,428445,67012288504,(if q=1 then 69047852251 else 104590620061),0,0⟩
theorem allowance_receipt (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 1560 5264 5890156655 1710831107 q
   (2958900*q) (200000000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6401FactorBound (G_val)
open B6407HybridP64 (A BadOn6407 linePow eval_linePow)
open B6407NativeLabelAssembly
open P64LineOrder BCHKSSubstitutionVanish
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem labels {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (lo:5242874≤f.WF) (hi:f.WF<5872020)
  (height:mixed q f.F≤42*q) (charge:B6407LabelAlphabet.charge f<272094)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
  (hl:5242874≤f.WF) (hu:f.WF<5872020)
  (profile:540000+0*orderCount f.k 3 ≤
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)
  (gap: ∀ z∈S,((41000-((min 8300 (3*(((f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1))-540000)/10):ℕ):ℤ)-(orderCount f.k 3:ℤ)/204)-(orderCount f.k 3:ℤ)/3)≤G_val f.WF f.k (Az z)+(((Az z).card-1477060:ℕ):ℤ)):
  S.card≤200000000000000000*q:=by
 by_cases nonempty:S.Nonempty
 ·obtain ⟨z₀,hz₀⟩:=nonempty
  let d (z:K) (hz:z∈S):NativeAt f z (P z) (Az z):=Classical.choice (native z hz)
  have deg (z:K) (hz:z∈S):(P z).natDegree≤wY:=
   (d z hz).message ▸ (d z hz).D.hPdeg
  have onF (z:K) (hz:z∈S):evalContact (evalZContact f.F z) (P z)=0:=by
   rw[← (d z hz).message,← (d z hz).contact]
   unfold B6407Table4Common.KerD45Data.F
   exact (d z hz).D.hFvan
  have many (z:K) (hz:z∈S):A≤(Az z).card:=
   (d z hz).fitSet ▸ (d z hz).D.hAz_card
  have agree (z:K) (hz:z∈S) (i:I):
    i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=by
   rw[← (d z hz).fitSet,(d z hz).fullFits,(d z hz).message,(d z hz).received]
  have forced (z:K) (hz:z∈S) (i:I) (h:f.k i=3):i∈Az z:=by
   rw[← (d z hz).fitSet]
   exact (d z hz).forcedFits i ((d z hz).orders ▸ h)
  have hv:orderCount f.k 3≤90698:=by
   change (B6407LabelAlphabet.exceptions f).card+3*orderCount f.k 3<272094 at charge
   omega
  have cap:=model_order_cap f
  obtain ⟨Q,cert⟩:=capture hq f lo hi hl hu height hv profile
  have van (z:K) (hz:z∈S):triEval Q z (P z)=0:=
   cert.roots z (P z) (Az z) (deg z hz) (onF z hz)
    (fun i=> by rw[eval_linePow];exact agree z hz i) (many z hz) (forced z hz) (gap z hz)
  have defBound (z:K) (hz:z∈S):
    (weightedSupportDegree Q wY:ℤ) -
     (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
     2*(1560:ℤ)*((Az z).card-(A:ℤ))≤1710831107:=
   deficit f.WF _ lo hi f.k (Az z) _ cert.spatial (fit_order f.k cap (Az z) (forced z hz) _ cert.order)
  have ticket:SliceTicket u₀ u₁ q S P Az (200000000000000000*q):=
   .lineOrder Q 1560 5264 (2958900*q) 5890156655 1710831107 (priceWitness q)
    (allowance_receipt q hq) cert.nonzero cert.degree cert.seed
    (weight_cap f.WF _ _ hi hv cert.spatial) van defBound
  exact ticket.card_le hq deg many agree bad
 ·rw[Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.card_empty]
  exact Nat.zero_le _
