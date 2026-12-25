import ProximityPrize.SubmissionBinaryLower.HighFactor6410
import ProximityPrize.SubmissionBinaryLower.GroupOfCubicCaseS36410
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleHybridProfile6407
import ProximityPrize.SubmissionBinaryLower.FarkasCheck
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fz0:FQC.R:=.lt (.k 408960000) (.add (.sub (.v 0) (.v 1)) (.mul 10900 (.sub (.v 2) (.k 1477460))))
private noncomputable def fz1:FQC.R:=.le (.mulr (.v 2) 10900) (.v 1)
private noncomputable def fz2:FQC.R:=.le (.v 0) (.k 16513273999)
@[reducible] private noncomputable def fzc0:List FQC.C:=[⟨[fz0,fz1,fz2],[1,1,1]⟩]
private theorem fzk0:FQC.allOk 3 fzc0=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower

section Batch68GroupOfUltra0X42Labels6430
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
theorem sparse_width60 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
  (lo:5242874≤ f.WF) (hi:f.WF≤5872020) (seed:wYZ q f.F≤1902)
  (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I)
  (pd: ∀ z∈S,(P z).natDegree≤ wY)
  (van: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (pa: ∀ z∈S,A≤(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i):
  S.card≤19020∨238080≤f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1:=by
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
 by_cases inside:S ⊆ B₂ ∪ B₃
 ·have card:=(Finset.card_le_card inside).trans (Finset.card_union_le _ _)
  left
  omega
 right
 obtain ⟨z,mem,absent⟩:=Finset.not_subset.mp inside
 have out₂:z ∉ B₂:=fun h=> absent (Finset.mem_union.mpr (Or.inl h))
 have out₃:z ∉ B₃:=fun h=> absent (Finset.mem_union.mpr (Or.inr h))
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
 have z0:=D.a_sum_eq_card
 have z1:=D.a_le_n
 have z2:=D.a1_3a2_5a3_le
 have z3:1477460≤D.Az.card:=D.hAz_card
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
 if k=0 then 1734 else if k=1 then 1530 else if k=2 then 1326 else 1635
def sourceWeight (t v profile:ℕ):ℕ:=3974136239+957*v-204*t-204*min 8300 (3*(profile-540000)/10)
noncomputable def orderCount (k:I→ℕ) (j:ℕ):ℕ:=
 (Finset.univ.filter fun i=> k i=j).card
theorem sourceWeight_cast (t v profile:ℕ) (ht:t≤629145):
  (sourceWeight t v profile:ℤ)=3974136239-204*((min 8300 (3*(profile-540000)/10):ℕ):ℤ)-204*(t:ℤ)+957*(v:ℤ):=by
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
  rankKerD 1734 408=1095609625∧localMoment 1734 408=1421161492280:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem source_rank1:
  rankKerD 1530 408=840545059∧localMoment 1530 408=976658971036:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem source_rank2:
  rankKerD 1326 408=619480765∧localMoment 1326 408=636197282112:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem source_rank3:
  rankKerD 1635 408=967581934∧localMoment 1635 408=1191578429846:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem cofactor_rank0:
  rankKerD 1734 407=1093225579∧localMoment 1734 407=1417673739572:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem cofactor_rank1:
  rankKerD 1529 407=837579919∧localMoment 1529 407=972352723782:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem cofactor_rank2:
  rankKerD 1324 407=616184634∧localMoment 1324 407=631769354742:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem cofactor_rank3:
  rankKerD 1632 407=961745080∧localMoment 1632 407=1182128414146:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private def localCost (q T H k:ℕ):ℤ:=
 (rankKerD (depth k) 408:ℤ)*((T:ℤ)+1)-q*localMoment (depth k) 408 -
  ((rankKerD (depth k-k) 407:ℤ)*((T:ℤ)-H+1) -
   q*localMoment (depth k-k) 407)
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
  affineMoments 1048575 408 3665 409 =
   ![83845,22805840,0,23913622275080,7323546821743250,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem source_full:
  affineMoments 1048575 408 3665 3665 =
   ![1413921,2731506428,0,2864189070333788,7023695895247115930,0,0,0]:=by
 apply extendPairReceipt 1048575 408 3665 409 1628 0 408 0 409 0 0 (by decide) _ _ source_early
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem source_moments:
  moments 1048575 408 3665 =
   (1413921,2731506428,2864189070333788,7023695895247115930):=by
 rw[moments_eq_affineMoments,source_full]
 rfl
private theorem cofactor_early:
  affineMoments 1048575 407 3660 408 =
   ![83436,22638968,0,23738644551116,7252155910365938,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactor_full:
  affineMoments 1048575 407 3660 3660 =
   ![1408626,2717413646,0,2849411733189692,6977869084087926068,0,0,0]:=by
 apply extendPairReceipt 1048575 407 3660 408 1626 0 407 0 408 0 0 (by decide) _ _ cofactor_early
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactor_moments:
  moments 1048575 407 3660 =
   (1408626,2717413646,2849411733189692,6977869084087926068):=by
 rw[moments_eq_affineMoments,cofactor_full]
 rfl
private def sourceDimension (q T:ℕ) (W:ℤ):ℤ:=
 (W+1)*(((T:ℤ)+1)*1413921-q*2731506428) -
  (((T:ℤ)+1)*2864189070333788-q*7023695895247115930)
private def cofactorDimension (q T H:ℕ) (W WF:ℤ):ℤ:=
 (W-WF+2)*(((T:ℤ)-H+1)*1408626-q*2717413646) -
  (((T:ℤ)-H+1)*2849411733189692-q*6977869084087926068)
private def margin (q H:ℕ) (W WF n₀ n₁ v:ℤ):ℤ:=
 let T:=3300000*q
 sourceDimension q T W-cofactorDimension q T H W WF-2*groupedCost q T H n₀ n₁ v
private theorem endpoint_positive (q:ℕ) (hq:q=1∨q=2) (upper:Bool)
  (t n₀ n₁ v:ℕ) (hvCap:v≤85200) (lower:0≤t) (gap:540000+0*v≤t+4*n₀+2*n₁):
  0 < margin q ((if upper then 42 else 0)*q)
   ((3974136239-204*((min 8300 (3*((t+4*n₀+2*n₁)-540000)/10):ℕ):ℤ))-204*(t:ℤ)+957*(v:ℤ)) ((t:ℤ)+5242874) n₀ n₁ v:=by
 have hl:(0:ℤ)≤(t:ℤ):=by exact_mod_cast lower
 have hg:540000+0*(v:ℤ)≤(t:ℤ)+4*(n₀:ℤ)+2*(n₁:ℤ):=by
  exact_mod_cast gap
 have hn₀:0≤(n₀:ℤ):=by positivity
 have hn₁:0≤(n₁:ℤ):=by positivity
 have hv:0≤(v:ℤ):=by positivity
 have vhigh:(v:ℤ)≤85200:=by exact_mod_cast hvCap
 have band: 5*(3974136239-204*((min 8300 (3*((t+4*n₀+2*n₁)-540000)/10):ℕ):ℤ))≥
   5*3974136239-306*((t:ℤ)+4*n₀+2*n₁-540000):=by omega
 have minBand: (3972443039:ℤ)≤3974136239-204*((min 8300 (3*((t+4*n₀+2*n₁)-540000)/10):ℕ):ℤ):=by omega
 generalize (3974136239-204*((min 8300 (3*((t+4*n₀+2*n₁)-540000)/10):ℕ):ℤ))=W at band minBand ⊢
 rcases hq with rfl | rfl<;>cases upper <;>
  norm_num[margin,sourceDimension,cofactorDimension,groupedCost,localCost,depth,
   source_rank0.1,source_rank0.2,source_rank1.1,source_rank1.2,source_rank2.1,
   source_rank2.2,source_rank3.1,source_rank3.2,cofactor_rank0.1,cofactor_rank0.2,
   cofactor_rank1.1,cofactor_rank1.2,cofactor_rank2.1,cofactor_rank2.2,
   cofactor_rank3.1,cofactor_rank3.2] <;>
  linarith only[hl,hg,hn₀,hn₁,hv,vhigh,band,minBand]
private theorem margin_positive (q H:ℕ) (hq:q=1∨q=2) (height:H≤42*q)
  (t n₀ n₁ v:ℕ) (ht:t≤629145) (hvCap:v≤85200) (lower:0≤t) (gap:540000+0*v≤t+4*n₀+2*n₁):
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
private theorem source_linear (W q T:ℕ) (hW:1048575*3664≤W) (r:q*3664≤T+1):
  (linearDimension 1048575 W 408 q T 3664 1:ℤ)=sourceDimension q T W:=by
 have h:=dimension_eq_moments 1048575 W 408 q T 3664 1 (by decide) (by decide) hW r
 dsimp only at h
 rw[source_moments] at h
 dsimp only at h
 zify at h
 unfold sourceDimension
 linear_combination h
private theorem cofactor_linear (W WF q T H:ℕ) (hWF:WF≤W) (hT:H≤T)
  (hW:1048575*3659≤W-WF) (r:q*3659≤T-H+1):
  (linearDimension 1048575 (W-WF) 407 q (T-H) 3659 2:ℤ) =
   cofactorDimension q T H W WF:=by
 have h:=dimension_eq_moments 1048575 (W-WF) 407 q (T-H) 3659 2
  (by decide) (by decide) hW r
 dsimp only at h
 rw[cofactor_moments] at h
 dsimp only at h
 zify [hWF,hT] at h
 unfold cofactorDimension
 linear_combination h
theorem slot_surplus (q H WF:ℕ) (hq:q=1∨q=2) (height:H≤42*q)
  (lo:5242874≤WF) (hl:5242874≤WF) (hi:WF<5872020) (k:I→ℕ) (cap: ∀ i,k i≤3)
  (hvCap:orderCount k 3≤85200)
  (gap:540000+0*orderCount k 3≤WF-5242874+4*orderCount k 0+2*orderCount k 1):
  let W:=sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)
  let T:=3300000*q
  (∑ i,Fintype.card (Seeds (depth (k i)) 408 q T)) +
    Fintype.card (TotalSlots wY (W-WF) 407 q (T-H) 3659) <
   Fintype.card (TotalSlots wY W 408 q T 3664) +
    ∑ i,Fintype.card (Seeds (depth (k i)-k i) 407 q (T-H)):=by
 dsimp only
 let W:=sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)
 let T:=3300000*q
 change (∑ i,Fintype.card (Seeds (depth (k i)) 408 q T)) +
   Fintype.card (TotalSlots wY (W-WF) 407 q (T-H) 3659) <
  Fintype.card (TotalSlots wY W 408 q T 3664) +
   ∑ i,Fintype.card (Seeds (depth (k i)-k i) 407 q (T-H))
 have hT:H≤T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have hsW:1048575*3664≤W:=by dsimp[W,sourceWeight];omega
 have hcW:1048575*3659≤W-WF:=by dsimp[W,sourceWeight];omega
 have hWF:WF≤W:=by omega
 have hsT:q*3664≤T+1:=by unfold T;rcases hq with rfl | rfl<;>decide
 have hcT:q*3659≤T-H+1:=by unfold T;rcases hq with rfl | rfl<;>omega
 have hloc (i:I):
   localCost q T H (k i) =
    (Fintype.card (Seeds (depth (k i)) 408 q T):ℤ) -
     Fintype.card (Seeds (depth (k i)-k i) 407 q (T-H)):=by
  have hd:depth (k i)≤1734:=by unfold depth;split_ifs<;>decide
  have hc:=Nat.sub_le (depth (k i)) (k i)
  have hrs:q*(408+2*depth (k i))≤T+1:=by
   unfold T;rcases hq with rfl | rfl<;>omega
  have hrc:q*(407+2*(depth (k i)-k i))≤T-H+1:=by
   unfold T;rcases hq with rfl | rfl<;>omega
  have a:=seeds_exact _ _ _ _ hrs
  have b:=seeds_exact _ _ _ _ hrc
  unfold localCost
  zify [hT] at a b
  linarith only[a,b]
 have low:=(linearDimension_bounds 1048575 W 408 q T 3664 (by decide) hsW).1
 have high:=(linearDimension_bounds 1048575 (W-WF) 407 q (T-H) 3659 (by decide) hcW).2
 have hp:=margin_positive q H hq height (WF-5242874) (orderCount k 0) (orderCount k 1)
  (orderCount k 3) (by omega) hvCap (by omega) gap
 rw[Nat.sub_add_cancel lo] at hp
 change 0 < margin q H W WF (orderCount k 0) (orderCount k 1) (orderCount k 3) at hp
 have hlin:(linearDimension 1048575 (W-WF) 407 q (T-H) 3659 2:ℤ) +
   2*(∑ i,localCost q T H (k i))<(linearDimension 1048575 W 408 q T 3664 1:ℤ):=by
  rw[source_linear W q T hsW hsT,cofactor_linear W WF q T H hWF hT hcW hcT,
   grouped_cost q T H k cap]
  unfold margin at hp
  dsimp only[T]
  linarith only[hp]
 simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
 change (∑ i,Fintype.card (Seeds (depth (k i)) 408 q T)) +
   Fintype.card (TotalSlots 1048575 (W-WF) 407 q (T-H) 3659) <
  Fintype.card (TotalSlots 1048575 W 408 q T 3664) +
   ∑ i,Fintype.card (Seeds (depth (k i)-k i) 407 q (T-H))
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
  (Az:Finset I) (many:1477460≤Az.card) (forced: ∀ i,k i=3→i∈Az)
  (gap:((36000-((min 8300 (3*(((WF-5242874+4*orderCount k 0+2*orderCount k 1))-540000)/10):ℕ):ℤ)-(orderCount k 3:ℤ)/204)-(orderCount k 3:ℤ)/3)≤G_val WF k Az+((Az.card-1477460:ℕ):ℤ)):
  sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) < ∑ i∈Az,2*depth (k i):=by
 have term (i:I):((2*depth (k i):ℕ):ℤ) =
   3264-204*charge (k i)+(if k i=3 then 1026 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth]
 have hsum:((∑ i∈Az,2*depth (k i):ℕ):ℤ) =
   3264*(Az.card:ℤ)-204*(∑ i∈Az,charge (k i))+1026*(orderCount k 3:ℤ):=by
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
  (hord: ∀ i,resultantOrder (depth (k i)) (k i) 408≤ord i):
  3264*(Az.card:ℤ)+204*(∑ i∈Az,charge (k i))+1026*(orderCount k 3:ℤ) ≤
   ∑ i∈Az,(ord i:ℤ):=by
 have term (i:I):3264+204*charge (k i)+(if k i=3 then 1026 else 0) ≤
   (ord i:ℤ):=by
  have h:(resultantOrder (depth (k i)) (k i) 408:ℤ)≤(ord i:ℤ):=by
   exact_mod_cast hord i
  have hk:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth,resultantOrder] at h ⊢<;>exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=> term i)
 simp only[Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,
  sum_indicator,third_filter k Az forced] at h
 rw[orderCount,mul_comm 3264 (Az.card:ℤ),mul_comm 1026]
 exact h
theorem weight_cap (WF v W:ℕ) {profile:ℕ} (hi:WF<5872020) (hv:v≤85200)
  (hW:W≤sourceWeight (WF-5242874) v profile+408*(WF-(wY-1))):
  W≤5898920939:=by
 change W≤sourceWeight (WF-5242874) v profile+408*(WF-1048574) at hW
 unfold sourceWeight at hW
 omega
theorem deficit (WF W:ℕ) (lo:5242874≤WF) (hi:WF<5872020)
  (k:I→ℕ) (Az:Finset I) (ord:I→ℕ)
  (hW:W≤sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)+408*(WF-(wY-1)))
  (hord:3264*(Az.card:ℤ)+204*(∑ i∈Az,charge (k i))+1026*(orderCount k 3:ℤ) ≤
   ∑ i∈Az,(ord i:ℤ)):
  (W:ℤ)-(∑ i∈Az,(ord i:ℤ))+2*(1632:ℤ)*((Az.card:ℤ)-1477460) ≤
   1422715991:=by
 have hg:=gap_le WF hi k Az
 rw[gap_eq_charge] at hg
 have hWs:=sourceWeight_cast (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) (by omega)
 change W≤_+408*(WF-1048574) at hW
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
 degree:Q.natDegree≤5298
 seed: ∀ j a,((Q.coeff j).coeff a).natDegree≤3317136*q
 spatial:weightedSupportDegree Q wY ≤
  sourceWeight (f.WF-5242874) (orderCount f.k 3) (f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)+408*(f.WF-(wY-1))
 order: ∀ i,resultantOrder (depth (f.k i)) (f.k i) 408 ≤
  lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
 roots: ∀ (z:K) (P:K[X]) (Az:Finset I),P.natDegree≤wY →
  evalContact (evalZContact f.F z) P=0 →
  (∀ i,i∈Az↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
  1477460≤Az.card→(∀ i,f.k i=3→i∈Az) →
  ((36000-((min 8300 (3*(((f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1))-540000)/10):ℕ):ℤ)-(orderCount f.k 3:ℤ)/204)-(orderCount f.k 3:ℤ)/3)≤G_val f.WF f.k Az+((Az.card-1477460:ℕ):ℤ)→triEval Q z P=0
theorem capture {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (lo:5242874≤f.WF) (hi:f.WF<5872020) (hl:5242874≤f.WF) (band:f.WF<5872020)
  (height:mixed q f.F≤42*q) (hvCap:orderCount f.k 3≤85200)
  (profile:540000+0*orderCount f.k 3 ≤
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1):
  ∃ Q,Capture f Q:=by
 let H:=mixed q f.F
 let T:=3300000*q
 let W:=sourceWeight (f.WF-5242874) (orderCount f.k 3) (f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)
 let m:=fun i=> depth (f.k i)
 let JB:=W/(wY-1)
 have hT:H≤T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have excess:=Low35.slot_surplus q H f.WF hq height lo hl band f.k (model_order_cap f) hvCap profile
 change (∑ i,Fintype.card (Seeds (m i) 408 q T)) +
   Fintype.card (TotalSlots wY (W-f.WF) 407 q (T-H) 3659) <
  Fintype.card (TotalSlots wY W 408 q T 3664) +
   ∑ i,Fintype.card (Seeds (m i-f.k i) 407 q (T-H)) at excess
 have exRows:Fintype.card (ExceptionalRows Empty 408 JB T H Empty.elim)=0:=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
 have exCols:
   Fintype.card (ExceptionalColumns Empty 408 JB T H Empty.elim Empty.elim)=0:=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
 have surplus:
   (∑ i,Fintype.card (Seeds (m i) 408 q T)) +
    (∑ r:Empty,Fintype.card (B6402RegularSystem.Tests (m (r.elim:I))
     408 (r.elim:ℕ) 3664 (T+408*H))) +
    Fintype.card (ExceptionalRows Empty 408 JB T H Empty.elim) +
    Fintype.card (TotalSlots wY (W-wdeg wY f.F) 407 q (T-mixed q f.F) 3659) <
   Fintype.card (TotalSlots wY W 408 q T 3664) +
    (∑ i,Fintype.card (Seeds (m i-f.k i) 407 q (T-H))) +
    Fintype.card (ExceptionalColumns Empty 408 JB T H Empty.elim Empty.elim):=by
  rw[exRows,exCols,f.fw]
  simpa only [Finset.sum_empty,Finset.univ_eq_empty,add_zero] using excess
 obtain ⟨u,v,proper,total,primary,regular,_⟩:=
  B6407MixedTotal.interpolate (w:=wY) (W:=W) (WF:=f.WF)
   (s:=408) (q:=q) (T:=T) (H:=H) (J:=3664) (JB:=JB)
   (by decide) (by decide) hT (le_refl JB)
   BinaryIRSProfile.domain (linePow u₀ u₁ q) (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
   f.k m (Empty.elim:Empty→I) (Empty.elim:Empty→I) Empty.elim Empty.elim
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.lifted
   (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.degree f.ord f.exactOrd
   Empty.elim Empty.elim Empty.elim (fun r=> r.elim) (fun r=> r.elim)
   (fun r=> r.elim) (fun r=> r.elim) surplus
 have resultDegree:=B6407MixedTotal.resultant_ordinate_cap f.F (source q T u) 408 3664
  (f.degree 0) f.quartic.le total
 obtain ⟨Q,E,nonzero,degree,ecard,seed,spatial,order,root⟩:=
  cleared_from_solution
   (w:=wY) (W:=W) (WF:=f.WF) (s:=408) (q:=q) (T:=T) (H:=H)
   (J:=3664) (by decide) (by decide)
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
 have hseed:T+408*H≤3317136*q:=by
  calc
   T+408*H≤T+408*(42*q):=Nat.add_le_add_left (Nat.mul_le_mul_left 408 height) _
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
def priceWitness:CapWitness:=⟨false,0,0,0,0,0,0,0,0,0⟩
theorem allowance_receipt (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 1632 5298 5898920939 1422715991 q
   (3317136*q) (200000000000000000*q) priceWitness=true:=by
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
  (height:mixed q f.F≤42*q) (charge:B6407LabelAlphabet.charge f<255600)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
  (hl:5242874≤f.WF) (hu:f.WF<5872020)
  (profile:540000+0*orderCount f.k 3 ≤
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)
  (gap: ∀ z∈S,((36000-((min 8300 (3*(((f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1))-540000)/10):ℕ):ℤ)-(orderCount f.k 3:ℤ)/204)-(orderCount f.k 3:ℤ)/3)≤G_val f.WF f.k (Az z)+(((Az z).card-1477460:ℕ):ℤ)):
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
  have hv:orderCount f.k 3≤85200:=by
   change (B6407LabelAlphabet.exceptions f).card+3*orderCount f.k 3<255600 at charge
   omega
  have cap:=model_order_cap f
  obtain ⟨Q,cert⟩:=capture hq f lo hi hl hu height hv profile
  have van (z:K) (hz:z∈S):triEval Q z (P z)=0:=
   cert.roots z (P z) (Az z) (deg z hz) (onF z hz)
    (fun i=> by rw[eval_linePow];exact agree z hz i) (many z hz) (forced z hz) (gap z hz)
  have defBound (z:K) (hz:z∈S):
    (weightedSupportDegree Q wY:ℤ) -
     (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
     2*(1632:ℤ)*((Az z).card-(A:ℤ))≤1422715991:=
   deficit f.WF _ lo hi f.k (Az z) _ cert.spatial (fit_order f.k cap (Az z) (forced z hz) _ cert.order)
  have ticket:SliceTicket u₀ u₁ q S P Az (200000000000000000*q):=
   .lineOrder Q 1632 5298 (3317136*q) 5898920939 1422715991 priceWitness
    (allowance_receipt q hq) cert.nonzero cert.degree cert.seed
    (weight_cap f.WF _ _ hi hv cert.spatial) van defBound
  exact ticket.card_le hq deg many agree bad
 ·rw[Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.card_empty]
  exact Nat.zero_le _
end
end ProximityPrize.SubmissionBinaryLower.BUltra0X42
end
end Batch68GroupOfUltra0X42Labels6430

section Batch68FactorAssemblyS36410
set_option linter.all false

section UnitGroupOfBetaKernelGroupedTail
section
namespace ProximityPrize.SubmissionBinaryLower.B6410FactorCases
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6401Main
open B6401Params
open B6410CubicCase
open B6401FactorBound B6401ListAndMCA B6401ResultantOrd B6401SmallAlg B6401Table4Common
open P64Cofactor BCHKSSubstitutionVanish
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option maxHeartbeats 2000000
local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Poly" => ContactPoly (Polynomial Fld)
lemma card_le_of_contactDeriv_ne_zero
  (u₀ u₁:Idx→Fld) {q₀:ℕ} (hq₀:q₀=1∨q₀=2)
  {F:ContactPoly (Polynomial Fld)} (hirr:Irreducible F) (hFdeg:F.natDegree=1)
  (hWF:wdeg wY F≤10346146) (hDZ: ∀ k j i,(((F.coeff k).coeff j).coeff i).natDegree≤468)
  (hDne:contactDeriv F≠0)
  (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree≤wY)
  (hFvan: ∀ z∈S,evalContact (evalZContact F z) (P z)=0)
  (hcard: ∀ z∈S,A≤(Az z).card)
  (hmatch: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q₀*u₁ i)
  (hbad: ∀ z∈S,BadOn6410 u₀ u₁ (Az z)):
  (S.card:ℚ)≤(10000000000000:ℚ):=by
 classical
 have hwY1:1≤wY:=by norm_num[wY]
 have hndvd: ¬ F∣contactDeriv F:=by rw[dvd_contactDeriv_iff wY hwY1 hirr.ne_zero];exact hDne
 let dD:=(contactDeriv F).natDegree
 have hdD_le:dD≤2:=by
  rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro k hk
  rw[coeff_contactDeriv]
  have hk1:F.coeff k=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hk2:F.coeff (k-1)=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  simp only[hk1,hk2,dXBi_zero,Polynomial.derivative_zero,ite_self,add_zero]
 let R_el:BiPoly (Polynomial Fld):=Polynomial.resultant F (contactDeriv F) 1 dD
 have hRel_ne:R_el≠0:=by
  have hprim:F.IsPrimitive:=hirr.isPrimitive (by omega)
  let ι:BiPoly (Polynomial Fld) →+* FractionRing (BiPoly (Polynomial Fld)):=
   algebraMap (BiPoly (Polynomial Fld)) (FractionRing (BiPoly (Polynomial Fld)))
  have hι:Function.Injective ι:=
   IsFractionRing.injective (BiPoly (Polynomial Fld)) (FractionRing (BiPoly (Polynomial Fld)))
  have hirrK:Irreducible (F.map ι):=hprim.irreducible_iff_irreducible_map_fraction_map.mp hirr
  have hndvdK: ¬ F.map ι∣(contactDeriv F).map ι:=fun h=>
   hndvd (hprim.dvd_of_fraction_map_dvd_fraction_map h)
  have hcop:IsCoprime (F.map ι) ((contactDeriv F).map ι):=by
   refine EuclideanDomain.isCoprime_of_dvd (x:=F.map ι) (y:=(contactDeriv F).map ι) (fun h=> hirrK.ne_zero h.1) ?_
   intro p hp _ hpF hpD
   rcases hpF with ⟨q,hq⟩
   rcases hirrK.isUnit_or_isUnit hq with hu | hqu
   ·exact hp hu
   ·rcases hqu with ⟨u,hu⟩
    have hdvd_p:F.map ι∣p:=⟨(u⁻¹:_),by rw[hq,← hu,mul_assoc,Units.mul_inv,mul_one]⟩
    exact hndvdK (hdvd_p.trans hpD)
  intro h0
  have hresK:Polynomial.resultant (F.map ι) ((contactDeriv F).map ι)
    (F.map ι).natDegree ((contactDeriv F).map ι).natDegree=0:=by
   rw[Polynomial.natDegree_map_eq_of_injective hι,Polynomial.natDegree_map_eq_of_injective hι,
    Polynomial.resultant_map_map,hFdeg,show Polynomial.resultant F (contactDeriv F) 1 dD=0 from h0,map_zero]
  exact Polynomial.resultant_ne_zero _ _ hcop hresK
 have hRel_B:R_el.natDegree≤36:=by
  have hW_D:wdeg wY (contactDeriv F)≤10346146:=by
   have h1:=wdeg_contactDeriv_add_one_le wY hwY1 F hDne;omega
  have hdeg_coeff: ∀ (Q:ContactPoly (Polynomial Fld)),wdeg wY Q≤10346146 → ∀ k,(Q.coeff k).natDegree≤12:=by
   intro Q hWQ k
   by_cases hk:Q.coeff k=0
   ·simp[hk]
   ·have h1:=wdegBiDom_le_of_wdeg_coeff hWQ k
    have h2:=wdegBiDom_ge_natDegree_mul wY (Q.coeff k) hk
    have hle:=h2.trans h1
    have hw:wY=1048575:=rfl
    rw[hw] at hle;omega
  unfold R_el Polynomial.resultant
  rw[Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun σ _=> ?_)
  dsimp only[Function.comp_apply]
  have hsmul: ∀ (u:ℤˣ) (p:BiPoly (Polynomial Fld)),(u • p).natDegree≤p.natDegree:=fun u p=> by
   rw[Units.smul_def];rcases Int.units_eq_one_or u with rfl | rfl<;>simp
  refine (hsmul _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc
   ∑ i:Fin (1+dD),(Polynomial.sylvester F (contactDeriv F) 1 dD (σ i) i).natDegree
    ≤ ∑ _i:Fin (1+dD),12:=by
     apply Finset.sum_le_sum;intro i _
     simp only[Polynomial.sylvester,Matrix.of_apply]
     refine Fin.addCases (fun r=> ?_) (fun r=> ?_) i
     ·simp only[Fin.addCases_left];split_ifs
      ·exact hdeg_coeff _ hW_D _
      ·simp
     ·simp only[Fin.addCases_right];split_ifs
      ·exact hdeg_coeff F hWF _
      ·simp
   _=(1+dD)*12:=by simp
   _≤36:=by omega
 have hRel_H: ∀ j a,((R_el.coeff j).coeff a).natDegree≤1404:=fun j a=>
  (degZ_resultant_contact_le F (contactDeriv F) 1 dD 468 hDZ (degZ_contactDeriv_le hDZ) j a).trans
   (by omega)
 have hcurve: ∀ z∈S,triEval R_el z (P z)=0:=by
  intro z hz
  have hFP:=hFvan z hz
  have hDP:evalContact (evalZContact (contactDeriv F) z) (P z)=0:=by
   rw[evalZContact_contactDeriv,evalContact_contactDeriv,hFP,Polynomial.derivative_zero]
  exact triEval_resultant_eq_zero F (contactDeriv F) 1 dD (le_of_eq hFdeg) le_rfl (by omega) z (P z) hFP hDP
 have hark:=card_le_of_biPoly_pow u₀ u₁ q₀ (by rcases hq₀ with rfl | rfl<;>omega)
  R_el 36 1404 hRel_ne hRel_B hRel_H S P Az hP hcurve hcard hmatch hbad
 refine hark.trans (max_le (by norm_num) ?_)
 rcases hq₀ with rfl | rfl<;>(unfold arklibBoundPowQ;norm_num[N,wY,A])
def LinearFactorBound (linearCap1 linearCap2:ℕ):Prop:=
 ∀ (u₀ u₁:Idx→Fld) (q:ℕ),(q=1∨q=2) → ∀ (F:ContactPoly (Polynomial Fld)),
  Irreducible F→contactDeriv F=0→F.natDegree=1 →
  wdeg wY F≤20692293→(q=2→wdeg wY F≤10346146)→wYZ q F≤468 →
  ∀ (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx),
   (∀ z∈S,(P z).natDegree≤ wY)→(∀ z∈S,evalContact (evalZContact F z) (P z)=0) →
   (∀ z∈S,A≤(Az z).card) →
   (∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i) →
   (∀ z∈S,BadOn6410 u₀ u₁ (Az z))→(S.card:ℚ)≤(if q=1 then linearCap1 else linearCap2)
theorem descended_bound {linearCap1 linearCap2:ℕ}
  (linear:LinearFactorBound linearCap1 linearCap2) (hlinear2:10000000000000≤linearCap2)
  (u₀ u₁:Idx→Fld) {F:ContactPoly (Polynomial Fld)}
  (hD:contactDeriv F=0) (hFdeg:F.natDegree=2) (hf1:F.coeff 1=0)
  (hWF:wdeg wY F≤20692293) (hWYZ:wYZ 1 F≤468)
  (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree≤wY)
  (hFvan: ∀ z∈S,evalContact (evalZContact F z) (P z)=0)
  (hcard: ∀ z∈S,A≤(Az z).card)
  (hmatch: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (hbad: ∀ z∈S,BadOn6410 u₀ u₁ (Az z)):
  (S.card:ℚ)≤((linearCap2+1000000000000:ℕ):ℚ):=by
 classical
 have hev_of_deriv: ∀ g:BiPoly (Polynomial Fld),g.derivative=0 → ∀ j,j % 2=1→g.coeff j=0:=by
  intro g hg j hj
  have h0:=congrArg (fun p:BiPoly (Polynomial Fld)=> p.coeff (j-1)) hg
  rw[Polynomial.coeff_derivative,Polynomial.coeff_zero] at h0
  have hj1:j-1+1=j:=by omega
  have h2X:(2:Polynomial (Polynomial Fld))=0:=CharTwo.two_eq_zero
  have hcast:((j-1:ℕ):Polynomial (Polynomial Fld))+1=1:=by
   have:((j-1:ℕ):Polynomial (Polynomial Fld))=0:=by
    rw[show j-1=2*((j-1)/2) by omega];push_cast;rw[h2X,zero_mul]
   rw[this,zero_add]
  rw[hj1,hcast,mul_one] at h0;exact h0
 have hf0_evY: ∀ j,j % 2=1→(F.coeff 0).coeff j=0:=by
  apply hev_of_deriv
  have h1:=congrArg (fun Q:ContactPoly (Polynomial Fld)=> Q.coeff 1) hD
  rw[coeff_contactDeriv,Polynomial.coeff_zero] at h1
  simp only[one_ne_zero, ↓reduceIte,show (1:ℕ)-1=0 by rfl,hf1,dXBi_zero,zero_add] at h1
  exact h1
 have hd2_ev: ∀ j,j % 2=1→(F.coeff 2).coeff j=0:=by
  apply hev_of_deriv
  have h3:=congrArg (fun Q:ContactPoly (Polynomial Fld)=> Q.coeff 3) hD
  rw[coeff_contactDeriv,Polynomial.coeff_zero] at h3
  have hf3:F.coeff 3=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  simp only[show (3:ℕ)≠0 by omega, ↓reduceIte,show (3:ℕ)-1=2 by rfl,hf3,dXBi_zero,zero_add] at h3
  exact h3
 have hX_ev: ∀ k j i,i % 2=1→(((F.coeff k).coeff j).coeff i)=0:=by
  intro k j i hi
  rcases (show k=0∨k=1∨k=2∨3≤k by omega) with rfl | rfl | rfl | hk3
  ·have h0:=congrArg (fun Q:ContactPoly (Polynomial Fld)=> ((Q.coeff 0).coeff j).coeff (i-1)) hD
   rw[coeff_contactDeriv,Polynomial.coeff_zero,Polynomial.coeff_zero,Polynomial.coeff_zero] at h0
   simp only[↓reduceIte,add_zero,coeff_dXBi,Polynomial.coeff_derivative] at h0
   have hi1:i-1+1=i:=by omega
   have h2P:(2:Polynomial Fld)=0:=CharTwo.two_eq_zero
   have hcast:((i-1:ℕ):Polynomial Fld)+1=1:=by
    have:((i-1:ℕ):Polynomial Fld)=0:=by
     rw[show i-1=2*((i-1)/2) by omega];push_cast;rw[h2P,zero_mul]
    rw[this,zero_add]
   rw[hi1,hcast,mul_one] at h0;exact h0
  ·rw[hf1];simp
  ·have h2d:=congrArg (fun Q:ContactPoly (Polynomial Fld)=> ((Q.coeff 2).coeff j).coeff (i-1)) hD
   rw[coeff_contactDeriv] at h2d
   simp only[show (2:ℕ)≠0 by omega, ↓reduceIte,show (2:ℕ)-1=1 by rfl,hf1,
    Polynomial.derivative_zero,add_zero,Polynomial.coeff_zero,coeff_dXBi,
    Polynomial.coeff_derivative] at h2d
   have hi1:i-1+1=i:=by omega
   have h2P:(2:Polynomial Fld)=0:=CharTwo.two_eq_zero
   have hcast:((i-1:ℕ):Polynomial Fld)+1=1:=by
    have:((i-1:ℕ):Polynomial Fld)=0:=by
     rw[show i-1=2*((i-1)/2) by omega];push_cast;rw[h2P,zero_mul]
    rw[this,zero_add]
   rw[hi1,hcast,mul_one] at h2d;exact h2d
  ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (p:=F) (by omega)];simp
 have hY_ev: ∀ k j,j % 2=1→(F.coeff k).coeff j=0:=by
  intro k j hj
  rcases (show k=0∨k=1∨k=2∨3≤k by omega) with rfl | rfl | rfl | hk3
  ·exact hf0_evY j hj
  ·rw[hf1];simp
  ·exact hd2_ev j hj
  ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (p:=F) (by omega)];simp
 have hfrob_surj:Function.Surjective (frobenius Fld 2):=
  Finite.surjective_of_injective (frobenius_inj Fld 2)
 let sqrtF (a:Fld):Fld:=Classical.choose (hfrob_surj a)
 have hsqrtF: ∀ a:Fld,(sqrtF a)^2=a:=fun a=> Classical.choose_spec (hfrob_surj a)
 have hsqrt_inj:Function.Injective sqrtF:=fun a b hab=> by
  rw[← hsqrtF a,← hsqrtF b,hab]
 let sqrtP (p:Polynomial Fld):Polynomial Fld:=
  ∑ t∈Finset.range (p.natDegree+1),Polynomial.monomial t (sqrtF (p.coeff t))
 have hsqrtP_sq: ∀ p:Polynomial Fld,(sqrtP p)^2=p.comp (X^2):=by
  intro p
  dsimp only[sqrtP];rw[sum_pow_char 2]
  apply Polynomial.ext;intro m;rw[finset_sum_coeff]
  by_cases hm:m % 2=0
  ·rw[show m=2*(m/2) by omega,comp_X_sq_coeff_even]
   by_cases hlt:m/2<p.natDegree+1
   ·rw[Finset.sum_eq_single (m/2)]
    ·rw[sq,Polynomial.monomial_mul_monomial,← sq,hsqrtF,show m/2+m/2=2*(m/2) by omega,
      Polynomial.coeff_monomial_same]
    ·intro t _ hne;rw[sq,Polynomial.monomial_mul_monomial]
     simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show t+t≠2*(m/2) by omega)]
    ·intro h;exact absurd (Finset.mem_range.mpr hlt) h
   ·rw[Finset.sum_eq_zero,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    intro t ht;rw[sq,Polynomial.monomial_mul_monomial]
    simp only[Polynomial.coeff_monomial,Finsupp.single_apply,
     if_neg (show t+t≠2*(m/2) by have:=Finset.mem_range.mp ht;omega)]
  ·rw[show m=2*(m/2)+1 by omega,comp_X_sq_coeff_odd]
   apply Finset.sum_eq_zero;intro t _
   rw[sq,Polynomial.monomial_mul_monomial]
   simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show t+t≠2*(m/2)+1 by omega)]
 let mkBiZ (g:BiPoly (Polynomial Fld)):BiPoly (Polynomial Fld):=
  ∑ j∈Finset.range (g.natDegree/2+1),Polynomial.monomial j
   (∑ i∈Finset.range ((g.coeff (2*j)).natDegree/2+1),
    Polynomial.monomial i (sqrtP ((g.coeff (2*j)).coeff (2*i))))
 have hmkBiZ_sq: ∀ g:BiPoly (Polynomial Fld),
   (∀ j,j % 2=1→g.coeff j=0)→(∀ j i,i % 2=1→(g.coeff j).coeff i=0) →
   (mkBiZ g)^2=g.map (Polynomial.mapRingHom (Polynomial.compRingHom (X^2))):=by
  intro g hgY hgX
  dsimp only[mkBiZ];rw[sum_pow_char 2]
  apply Polynomial.ext;intro j;apply Polynomial.ext;intro i
  rw[finset_sum_coeff,finset_sum_coeff,Polynomial.coeff_map,Polynomial.coe_mapRingHom,
   Polynomial.coeff_map,Polynomial.coe_compRingHom]
  by_cases hj:j % 2=0
  ·by_cases hj_le:j/2<g.natDegree/2+1
   ·rw[Finset.sum_eq_single (j/2)]
    ·rw[sq,Polynomial.monomial_mul_monomial,← sq,sum_pow_char 2,show j/2+j/2=j by omega,
      Polynomial.coeff_monomial_same,finset_sum_coeff,show 2*(j/2)=j by omega]
     by_cases hi:i % 2=0
     ·by_cases hi_le:i/2<(g.coeff j).natDegree/2+1
      ·rw[Finset.sum_eq_single (i/2)]
       ·rw[sq,Polynomial.monomial_mul_monomial,← sq,hsqrtP_sq,show i/2+i/2=i by omega,
         show 2*(i/2)=i by omega,Polynomial.coeff_monomial_same]
       ·intro i' _ hne;rw[sq,Polynomial.monomial_mul_monomial]
        simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show i'+i'≠i by omega)]
       ·intro h;exact absurd (Finset.mem_range.mpr hi_le) h
      ·rw[Finset.sum_eq_zero,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)];simp only[Polynomial.zero_comp]
       intro i' hi';rw[sq,Polynomial.monomial_mul_monomial]
       simp only[Polynomial.coeff_monomial,Finsupp.single_apply,
        if_neg (show i'+i'≠i by have:=Finset.mem_range.mp hi';omega)]
     ·rw[Finset.sum_eq_zero,hgX j i (by omega)];simp only[Polynomial.zero_comp]
      intro i' _;rw[sq,Polynomial.monomial_mul_monomial]
      simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show i'+i'≠i by omega)]
    ·intro j' _ hne
     rw[sq,Polynomial.monomial_mul_monomial]
     simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show j'+j'≠j by omega),Polynomial.coeff_zero]
    ·intro h;exact absurd (Finset.mem_range.mpr hj_le) h
   ·rw[Finset.sum_eq_zero,Polynomial.coeff_eq_zero_of_natDegree_lt (p:=g) (by omega),Polynomial.coeff_zero];simp only[Polynomial.zero_comp]
    intro j' hj';rw[sq,Polynomial.monomial_mul_monomial]
    simp only[Polynomial.coeff_monomial,Finsupp.single_apply,
     if_neg (show j'+j'≠j by have:=Finset.mem_range.mp hj';omega),Polynomial.coeff_zero]
  ·rw[Finset.sum_eq_zero,hgY j (by omega),Polynomial.coeff_zero];simp only[Polynomial.zero_comp]
   intro j' _;rw[sq,Polynomial.monomial_mul_monomial]
   simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show j'+j'≠j by omega),Polynomial.coeff_zero]
 let H:ContactPoly (Polynomial Fld):=Polynomial.C (mkBiZ (F.coeff 0))+Polynomial.C (mkBiZ (F.coeff 2))*Polynomial.X
 let F2:ContactPoly (Polynomial Fld):=
  F.map (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.compRingHom (X^2))))
 have hH_sq:F2=H^2:=by
  have h2C:(2:ContactPoly (Polynomial Fld))=0:=CharTwo.two_eq_zero
  have hsq:H^2=Polynomial.C ((mkBiZ (F.coeff 0))^2)+Polynomial.C ((mkBiZ (F.coeff 2))^2)*Polynomial.X^2:=by
   dsimp only[H];rw[map_pow,map_pow]
   linear_combination (Polynomial.C (mkBiZ (F.coeff 0))*Polynomial.C (mkBiZ (F.coeff 2))*Polynomial.X)*h2C
  rw[hsq,hmkBiZ_sq (F.coeff 0) (hY_ev 0) (hX_ev 0),hmkBiZ_sq (F.coeff 2) (hY_ev 2) (hX_ev 2)]
  apply Polynomial.ext;intro k
  rw[Polynomial.coeff_map,Polynomial.coe_mapRingHom]
  rcases (show k=0∨k=1∨k=2∨3≤k by omega) with rfl | rfl | rfl | hk3
  ·simp[Polynomial.coeff_C_mul_X_pow]
  ·simp[hf1,Polynomial.coeff_C_mul_X_pow]
  ·simp[Polynomial.coeff_C_mul_X_pow]
  ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),Polynomial.map_zero,
    Polynomial.coeff_add,Polynomial.coeff_C,if_neg (by omega),zero_add,
    Polynomial.coeff_C_mul_X_pow,if_neg (by omega)]
 have hFne:F≠0:=fun h0=> by rw[h0,Polynomial.natDegree_zero] at hFdeg;omega
 have hF2_ne:F2≠0:=by
  have hinj:Function.Injective (Polynomial.compRingHom (X^2:Polynomial Fld)):=
   fun p q h=> by
    have hsub:(p-q).comp (X^2)=0:=by rw[sub_comp,sub_eq_zero];exact h
    exact sub_eq_zero.mp ((comp_X_sq_eq_zero_iff (p-q)).mp hsub)
  exact (Polynomial.map_ne_zero_iff (Polynomial.map_injective _ (Polynomial.map_injective _ hinj))).mpr hFne
 have hH_ne:H≠0:=fun h0=> hF2_ne (by rw[hH_sq,h0,zero_pow (by norm_num)])
 have hH_deg:H.natDegree=1:=by
  have hF2_deg:F2.natDegree=2:=by
   have hinj:Function.Injective (Polynomial.compRingHom (X^2:Polynomial Fld)):=
    fun p q h=> sub_eq_zero.mp ((comp_X_sq_eq_zero_iff (p-q)).mp (by rw[sub_comp,sub_eq_zero];exact h))
   rw[← hFdeg]
   exact Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ (Polynomial.map_injective _ hinj)) F
  have h1:=Polynomial.natDegree_mul hH_ne hH_ne
  rw[← sq,← hH_sq,hF2_deg] at h1;omega
 have hH_wdeg:wdeg wY H≤10346146:=by
  have hF2_wdeg:wdeg wY F2≤20692293:=by
   rw[wdeg_le_iff];intro k j i hnz
   have hnz':((F.coeff k).coeff j).coeff i≠0:=fun h=> hnz (by simp[F2,h])
   exact (wdeg_le_iff wY _ F).mp hWF k j i hnz'
  have hmul:=wdeg_mul wY hH_ne hH_ne
  rw[← sq,← hH_sq] at hmul
  omega
 have hH_wYZ:wYZ 2 H≤468:=wYZ_frobenius_descent hH_sq hWYZ
 let SW:Finset Fld:=S.image sqrtF
 let PW:Fld→Polynomial Fld:=fun w=> P (w^2)
 let AzW:Fld→Finset Idx:=fun w=> Az (w^2)
 have hSW_card:SW.card=S.card:=Finset.card_image_of_injective S hsqrt_inj
 have hSW_mem: ∀ w∈SW,w^2∈S:=by
  intro w hw;rcases Finset.mem_image.mp hw with ⟨z,hz,rfl⟩;rwa [hsqrtF]
 have hH_van: ∀ w∈SW,evalContact (evalZContact H w) (PW w)=0:=by
  intro w hw
  have hw2S:w^2∈S:=hSW_mem w hw
  have hev2:evalZContact F2 w=evalZContact F (w^2):=by
   apply Polynomial.ext;intro k;apply Polynomial.ext;intro j;apply Polynomial.ext;intro i
   simp only[F2,evalZContact,Polynomial.coeff_map,Polynomial.coe_mapRingHom,
    Polynomial.coe_evalRingHom,Polynomial.coe_compRingHom,Polynomial.eval_comp,
    Polynomial.eval_pow,Polynomial.eval_X]
  have hsq0:(evalContact (evalZContact H w) (PW w))^2=0:=by
   have h1:(evalContact (evalZContact H w) (PW w))^2=evalContact (evalZContact (H^2) w) (PW w):=by
    rw[sq,← evalContact_mul,show evalZContact H w*evalZContact H w=evalZContact (H^2) w from by
     unfold evalZContact;rw[sq,Polynomial.map_mul]]
   rw[h1,← hH_sq,hev2]
   exact hFvan (w^2) hw2S
  exact sq_eq_zero_iff.mp hsq0
 let facs:=UniqueFactorizationMonoid.normalizedFactors H
 let facs0:=facs.filter fun G=> G.natDegree=0
 let facs1:=facs.filter fun G=> 1≤G.natDegree
 have hfacs_split:facs=facs0+facs1:=by
  ext G;simp only[facs0,facs1,Multiset.count_add,Multiset.count_filter]
  by_cases h0:G.natDegree=0
  ·simp[h0]
  ·simp[h0,show 1≤G.natDegree by omega]
 obtain ⟨uH,huH⟩:=UniqueFactorizationMonoid.prod_normalizedFactors (a:=H) hH_ne
 have hH_fac:facs0.prod*facs1.prod*(uH:ContactPoly (Polynomial Fld))=H:=by
  rw[← Multiset.prod_add,← hfacs_split];exact huH
 have hfacs0_deg0:facs0.prod.natDegree=0:=by
  have hgen: ∀ m:Multiset (ContactPoly (Polynomial Fld)),(∀ G∈m,G.natDegree=0)→m.prod.natDegree=0:=by
   intro m;induction m using Multiset.induction_on with
   | empty=> intro _;simp
   | cons a s ih=>
     intro h;rw[Multiset.prod_cons]
     exact Nat.eq_zero_of_le_zero (Polynomial.natDegree_mul_le.trans
      (by rw[h a (Multiset.mem_cons_self a s),ih (fun x hx=> h x (Multiset.mem_cons_of_mem hx))]))
  exact hgen facs0 fun G hG=> (Multiset.mem_filter.mp hG).2
 let G0:BiPoly (Polynomial Fld):=facs0.prod.coeff 0
 have hfacs0_eq:facs0.prod=Polynomial.C G0:=Polynomial.eq_C_of_natDegree_eq_zero hfacs0_deg0
 have hG0_ne:G0≠0:=fun h0=> hH_ne (by rw[← hH_fac,hfacs0_eq,h0,map_zero,zero_mul,zero_mul])
 have hf1p_ne:facs1.prod≠0:=fun h0=> hH_ne (by rw[← hH_fac,h0,mul_zero,zero_mul])
 have hfacs1_deg:facs1.prod.natDegree=1:=by
  have hu0:(uH:ContactPoly (Polynomial Fld)).natDegree=0:=Polynomial.natDegree_eq_zero_of_isUnit uH.isUnit
  have h1:(facs0.prod*facs1.prod*(uH:ContactPoly (Polynomial Fld))).natDegree=facs1.prod.natDegree:=by
   rw[Polynomial.natDegree_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hG0_ne |> fun h=> hfacs0_eq ▸ h) hf1p_ne) uH.ne_zero,
    Polynomial.natDegree_mul (hfacs0_eq ▸ Polynomial.C_ne_zero.mpr hG0_ne) hf1p_ne,hfacs0_deg0,hu0,zero_add,add_zero]
  rw[hH_fac,hH_deg] at h1;exact h1.symm
 have hfacs1_card1:facs1.card=1:=by
  have hge1:1≤facs1.card:=by
   by_contra h0;have he:facs1=0:=Multiset.card_eq_zero.mp (by omega)
   rw[he,Multiset.prod_zero,Polynomial.natDegree_one] at hfacs1_deg;omega
  have hle1:facs1.card≤facs1.prod.natDegree:=by
   have hsum: ∀ m:Multiset (ContactPoly (Polynomial Fld)),(∀ G∈m,Irreducible G∧1≤G.natDegree) →
     m.card≤m.prod.natDegree:=by
    intro m;induction m using Multiset.induction_on with
    | empty=> intro _;simp
    | cons a s ih=>
      intro h
      have ha:=h a (Multiset.mem_cons_self a s)
      have hs: ∀ x∈s,Irreducible x∧1≤x.natDegree:=fun x hx=> h x (Multiset.mem_cons_of_mem hx)
      have hs_ne:s.prod≠0:=Multiset.prod_ne_zero (s:=s) fun h0=> (hs 0 h0).1.ne_zero rfl
      rw[Multiset.card_cons,Multiset.prod_cons,Polynomial.natDegree_mul ha.1.ne_zero hs_ne]
      have:=ih hs;omega
   exact hsum facs1 fun G hG=> ⟨UniqueFactorizationMonoid.irreducible_of_normalized_factor G
    (Multiset.mem_filter.mp hG).1,(Multiset.mem_filter.mp hG).2⟩
  omega
 obtain ⟨H1,hfacs1_eq⟩:=Multiset.card_eq_one.mp hfacs1_card1
 have hH1_mem:H1∈facs1:=by rw[hfacs1_eq];exact Multiset.mem_singleton_self H1
 have hH1_irr:Irreducible H1:=UniqueFactorizationMonoid.irreducible_of_normalized_factor H1 (Multiset.mem_filter.mp hH1_mem).1
 have hH1_deg:H1.natDegree=1:=by simpa [hfacs1_eq] using hfacs1_deg
 have hH_eq_prod:Polynomial.C G0*H1*(uH:ContactPoly (Polynomial Fld))=H:=by
  simpa [hfacs0_eq,hfacs1_eq] using hH_fac
 let SW0:=SW.filter fun w=> triEval G0 w (PW w)=0
 let SW1:=SW.filter fun w=> evalContact (evalZContact H1 w) (PW w)=0
 have hSW_cover:SW ⊆ SW0 ∪ SW1:=by
  intro w hw
  have h0:=hH_van w hw
  rw[← hH_eq_prod] at h0
  have hmulZ: ∀ A B:ContactPoly (Polynomial Fld),evalZContact (A*B) w=evalZContact A w*evalZContact B w:=
   fun A B=> by unfold evalZContact;exact Polynomial.map_mul _
  rw[hmulZ,hmulZ,evalContact_mul,evalContact_mul] at h0
  have hu_ne:evalContact (evalZContact (uH:ContactPoly (Polynomial Fld)) w) (PW w)≠0:=by
   rcases uH.isUnit with ⟨v,hv⟩;intro h0'
   have h1:=congrArg (fun q=> evalContact (evalZContact q w) (PW w)) v.mul_inv
   rw[hmulZ,evalContact_mul,hv,h0',zero_mul] at h1
   have:evalContact (evalZContact (1:ContactPoly (Polynomial Fld)) w) (PW w)=1:=by
    unfold evalZContact evalContact;simp
   rw[this] at h1;exact one_ne_zero h1.symm
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hu_ne) with hG | hH1v
  ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw,by simpa [evalZContact,evalContact,triEval] using hG⟩)
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw,hH1v⟩)
 have hG0_wdeg:wdeg wY (Polynomial.C G0)≤10346146:=by
  have h1:=wdeg_mul wY (Polynomial.C_ne_zero.mpr hG0_ne) (mul_ne_zero hH1_irr.ne_zero uH.ne_zero)
  rw[← mul_assoc,hH_eq_prod] at h1;omega
 have hG0_deg:G0.natDegree≤9:=by
  have h1:wdegBiDom wY G0≤10346146:=by simpa using wdegBiDom_le_of_wdeg_coeff hG0_wdeg 0
  have h2:=wdegBiDom_ge_natDegree_mul wY G0 hG0_ne
  have hle:=h2.trans h1
  have hw:wY=1048575:=rfl
  rw[hw] at hle;omega
 have hG0_wYZ:wYZ 2 (Polynomial.C G0)≤468:=by
  have h1:=wYZ_mul 2 (Polynomial.C_ne_zero.mpr hG0_ne) (mul_ne_zero hH1_irr.ne_zero uH.ne_zero)
  rw[← mul_assoc,hH_eq_prod] at h1;omega
 have hSW0_card:(SW0.card:ℚ)≤(1000000000000:ℚ):=by
  have hark:=card_le_of_biPoly_pow u₀ u₁ 2 (by omega) G0 9 468 hG0_ne hG0_deg
   (fun j a=> by simpa only [Polynomial.coeff_C_zero] using natDegree_Z_le_of_wYZ hG0_wYZ 0 j a) SW0 PW AzW
   (fun w hw=> hP (w^2) (hSW_mem w (Finset.mem_filter.mp hw).1))
   (fun w hw=> (Finset.mem_filter.mp hw).2)
   (fun w hw=> hcard (w^2) (hSW_mem w (Finset.mem_filter.mp hw).1))
   (fun w hw i hi=> (hmatch (w^2) (hSW_mem w (Finset.mem_filter.mp hw).1) i).mp hi)
   (fun w hw=> hbad (w^2) (hSW_mem w (Finset.mem_filter.mp hw).1))
  refine hark.trans (max_le (by norm_num) ?_)
  unfold arklibBoundPowQ;norm_num[N,wY,A]
 have hH1_wdeg:wdeg wY H1≤10346146:=by
  have h1:=wdeg_mul wY hH1_irr.ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr hG0_ne) uH.ne_zero)
  have hEq:H1*(Polynomial.C G0*(uH:ContactPoly (Polynomial Fld)))=H:=by rw[← hH_eq_prod];ring
  rw[hEq] at h1;omega
 have hH1_wYZ:wYZ 2 H1≤468:=by
  have h1:=wYZ_mul 2 hH1_irr.ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr hG0_ne) uH.ne_zero)
  have hEq:H1*(Polynomial.C G0*(uH:ContactPoly (Polynomial Fld)))=H:=by rw[← hH_eq_prod];ring
  rw[hEq] at h1;omega
 have hSW1_card:(SW1.card:ℚ)≤((linearCap2:ℕ):ℚ):=by
  by_cases hDH1:contactDeriv H1=0
  ·simpa using linear u₀ u₁ 2 (Or.inr rfl) H1 hH1_irr hDH1 hH1_deg (by omega) (fun _=> hH1_wdeg) hH1_wYZ
    SW1 PW AzW (fun w hw=> hP (w^2) (hSW_mem w (Finset.mem_filter.mp hw).1))
    (fun w hw=> (Finset.mem_filter.mp hw).2)
    (fun w hw=> hcard (w^2) (hSW_mem w (Finset.mem_filter.mp hw).1))
    (fun w hw i=> hmatch (w^2) (hSW_mem w (Finset.mem_filter.mp hw).1) i)
    (fun w hw=> hbad (w^2) (hSW_mem w (Finset.mem_filter.mp hw).1))
  ·have hcd:=card_le_of_contactDeriv_ne_zero u₀ u₁ (Or.inr rfl) hH1_irr hH1_deg hH1_wdeg
    (fun k j i=> natDegree_Z_le_of_wYZ hH1_wYZ k j i) hDH1 SW1 PW AzW
    (fun w hw=> hP (w^2) (hSW_mem w (Finset.mem_filter.mp hw).1))
    (fun w hw=> (Finset.mem_filter.mp hw).2)
    (fun w hw=> hcard (w^2) (hSW_mem w (Finset.mem_filter.mp hw).1))
    (fun w hw i hi=> (hmatch (w^2) (hSW_mem w (Finset.mem_filter.mp hw).1) i).mp hi)
    (fun w hw=> hbad (w^2) (hSW_mem w (Finset.mem_filter.mp hw).1))
   exact hcd.trans (by exact_mod_cast hlinear2)
 have hS_le:S.card≤SW0.card+SW1.card:=by
  rw[← hSW_card];exact (Finset.card_le_card hSW_cover).trans (Finset.card_union_le _ _)
 have hSQ:(S.card:ℚ)≤(SW0.card:ℚ)+(SW1.card:ℚ):=by exact_mod_cast hS_le
 push_cast at hSW1_card ⊢;linarith
theorem sq_dvd_of_contactDeriv_ne_zero {R:Type*} [CommRing R] [IsDomain R] [CharP R 2]
  [UniqueFactorizationMonoid (ContactPoly R)]
  {Q F:ContactPoly R} (hD:contactDeriv Q=0) (hF:Irreducible F)
  (hdiv:F∣Q) (hDF:contactDeriv F≠0):F^2∣Q:=by
 obtain ⟨G,rfl⟩:=hdiv
 have hp:Prime F:=UniqueFactorizationMonoid.irreducible_iff_prime.mp hF
 have hn: ¬ F∣contactDeriv F:=by
  rw[dvd_contactDeriv_iff 1 (by decide) hF.ne_zero]
  exact hDF
 rw[contactDeriv_mul] at hD
 have hd:F∣contactDeriv F*G:=by
  refine ⟨contactDeriv G, ?_⟩
  calc
   contactDeriv F*G =
     contactDeriv F*G+(F*contactDeriv G+F*contactDeriv G):=by
    rw[CharTwo.add_self_eq_zero,add_zero]
   _=(contactDeriv F*G+F*contactDeriv G)+F*contactDeriv G:=(add_assoc _ _ _).symm
   _=F*contactDeriv G:=by rw[hD,zero_add]
 obtain ⟨H,rfl⟩:=(hp.dvd_or_dvd hd).resolve_left hn
 exact ⟨H,by rw[sq,mul_assoc]⟩
theorem natDegree_eq_one_of_contactDeriv_ne_zero
  {R:Type*} [CommRing R] [IsDomain R] [CharP R 2]
  [UniqueFactorizationMonoid (ContactPoly R)]
  {Q F:ContactPoly R} (hQ:Q≠0) (hdeg:Q.natDegree≤3) (hD:contactDeriv Q=0)
  (hF:Irreducible F) (hdiv:F∣Q) (hpos:1≤F.natDegree)
  (hDF:contactDeriv F≠0):F.natDegree=1:=by
 obtain ⟨G,hG⟩:=sq_dvd_of_contactDeriv_ne_zero hD hF hdiv hDF
 have hg:G≠0:=fun h=> hQ (by rw[hG,h,mul_zero])
 have hmul:=natDegree_mul (pow_ne_zero 2 hF.ne_zero) hg
 rw[natDegree_pow,← hG] at hmul
 omega
def QuadraticCount (quadCap:ℕ):Prop:=
 ∀ (u₀ u₁:Idx→Fld) (F:Poly),Irreducible F→contactDeriv F=0 →
  F.natDegree=2→F.coeff 1≠0→wdeg wY F≤20692293→wYZ 1 F≤195 →
  ∀ (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx),
   (∀ z∈S,(P z).natDegree≤wY∧A≤(Az z).card∧BadOn6410 u₀ u₁ (Az z)) →
   (∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
   (∀ z∈S,evalContact (evalZContact F z) (P z)=0)→S.card≤quadCap
def CubicCount (cubicCap:ℕ):Prop:=
 ∀ (u₀ u₁:Idx→Fld) (F:Poly),Irreducible F→contactDeriv F=0 →
  F.natDegree=3→wdeg wY F≤20692293→wYZ 1 F≤195 →
  ∀ (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx),
   (∀ z∈S,(P z).natDegree≤wY∧A≤(Az z).card∧BadOn6410 u₀ u₁ (Az z)) →
   (∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
   (∀ z∈S,evalContact (evalZContact F z) (P z)=0)→S.card≤cubicCap
noncomputable def factorPrice (linearCap1 linearCap2 quadCap cubicCap:ℕ) (F:Poly):ℕ:=by
 classical
 exact if F.natDegree=1 then linearCap1
  else if F.natDegree=2 then
   if F.coeff 1=0 then linearCap2+1000000000000 else quadCap
  else cubicCap
def PositiveFactorCount (linearCap1 linearCap2 quadCap cubicCap:ℕ):Prop:=
 ∀ (u₀ u₁:Idx→Fld) (Q F:Poly),Q≠0→contactDeriv Q=0 →
  Q.natDegree≤3→wdeg wY Q≤20692293→wYZ 1 Q≤195 →
  F∣Q→Irreducible F→1≤F.natDegree →
  ∀ (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx),
   (∀ z∈S,(P z).natDegree≤wY∧A≤(Az z).card∧BadOn6410 u₀ u₁ (Az z)) →
   (∀ z∈S,∀ i:Idx,i∈Az z ↔
    (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
   (∀ z∈S,evalContact (evalZContact F z) (P z)=0) →
   S.card≤factorPrice linearCap1 linearCap2 quadCap cubicCap F
theorem positive_s3 {linearCap1 linearCap2 quadCap cubicCap:ℕ}
  (linearBound:LinearFactorBound linearCap1 linearCap2)
  (quadraticBound:QuadraticCount quadCap) (cubicBound:CubicCount cubicCap)
  (hlinear1:10000000000000≤linearCap1) (hlinear2:10000000000000≤linearCap2):
  PositiveFactorCount linearCap1 linearCap2 quadCap cubicCap:=by
 intro u₀ u₁ Q F hQ hDQ hQdeg hQW hQZ hdiv hirr hpos S P Az hP hmatch onF
 obtain ⟨G,eq⟩:=hdiv
 have hr:G≠0:=fun hz=> hQ (by rw[eq,hz,mul_zero])
 have hs:=natDegree_mul hirr.ne_zero hr
 have hw:=wdeg_mul wY hirr.ne_zero hr
 have hz:=wYZ_mul 1 hirr.ne_zero hr
 rw[← eq] at hs hw hz
 have fw:wdeg wY F≤20692293:=by omega
 have fz:wYZ 1 F≤468:=by omega
 have hmatch1: ∀ z∈S,∀ i,i∈Az z ↔
   (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^1*u₁ i:=by
  simpa only [pow_one] using hmatch
 have hdeg:=fun z h=> (hP z h).1
 have hagree:=fun z h=> (hP z h).2.1
 have hbad:=fun z h=> (hP z h).2.2
 by_cases hD:contactDeriv F=0
 ·rcases (show F.natDegree=1∨F.natDegree=2∨F.natDegree=3 by omega) with d | d | d
  ·have hl:=linearBound u₀ u₁ 1 (Or.inl rfl) F hirr hD d fw (by intro h;omega) fz
    S P Az hdeg onF hagree hmatch1 hbad
   simp only[factorPrice,d,if_pos rfl] at ⊢ hl
   exact_mod_cast hl
  ·by_cases h1:F.coeff 1=0
   ·have hl:=descended_bound linearBound hlinear2 u₀ u₁ hD d h1 fw fz
     S P Az hdeg onF hagree hmatch hbad
    simp[factorPrice,d,h1]
    exact_mod_cast hl
   ·simpa [factorPrice,d,h1] using
     quadraticBound u₀ u₁ F hirr hD d h1 fw (by omega) S P Az hP hmatch onF
  ·simpa [factorPrice,d] using cubicBound u₀ u₁ F hirr hD d fw (by omega) S P Az hP hmatch onF
 ·have d:=natDegree_eq_one_of_contactDeriv_ne_zero hQ hQdeg hDQ hirr ⟨G,eq⟩ hpos hD
  obtain ⟨H,hH⟩:=sq_dvd_of_contactDeriv_ne_zero hDQ hirr ⟨G,eq⟩ hD
  have hn:H≠0:=fun h=> hQ (by rw[hH,h,mul_zero])
  have hw':=wdeg_mul wY (pow_ne_zero 2 hirr.ne_zero) hn
  rw[← hH,sq,wdeg_mul wY hirr.ne_zero hirr.ne_zero] at hw'
  have hl:=card_le_of_contactDeriv_ne_zero u₀ u₁ (Or.inl rfl) hirr d (by omega)
   (natDegree_Z_le_of_wYZ fz) hD S P Az hdeg onF hagree
   (fun z h i hi=> (hmatch1 z h i).mp hi) hbad
  simp[factorPrice,d]
  exact (show S.card≤10000000000000 by exact_mod_cast hl).trans hlinear1
end ProximityPrize.SubmissionBinaryLower.B6410FactorCases
section
open Lean Elab Command
namespace ProximityPrize.SubmissionBinaryLower.B6407GroupedTail
open Polynomial B6401ContactKerD B6407GradedTailSource B6407GradedTailInterpolation
open B6407GradedTailBox B6407GradedTailRoot BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxRecDepth 6200
set_option maxHeartbeats 2000000
local notation (priority := high) "X" => Polynomial.X
local notation "triEval" => BCHKSSubstitutionVanish.triEval
def tailCost (T d H e s:ℕ):ℕ:=
 (∑ l:Fin s,(s-l.val))*(e*(T+1)+H*(d+1))
theorem interpolate {K I:Type*} [Field K] [CharP K 2] [Fintype I] {w q W T d H:ℕ}
  (x:I→ K) (y:I→ K[X]) (hy: ∀ i,(y i).natDegree≤ q) (r:I→ℕ)
  (E:Finset I) (tail:I→ Polynomial K[X]) (e s:I→ℕ)
  (nonzero: ∀ i∈E,tail i≠0) (bounded: ∀ i∈E,InBox (tail i) (e i) H)
  (span:w*d≤ W) (seed:q*d≤ T)
  (width: ∀ i∈E,e i*s i≤ d) (height: ∀ i∈E,H*s i≤ T)
  (fee:Fintype.card (OrdRows r q T)+(∑ i∈E,tailCost T d H (e i) (s i)) <
   Fintype.card (Columns w q W T d)):
  ∃ G:BiPoly (Polynomial K),G≠0∧G.natDegree≤ d ∧
   (∀ j i,((G.coeff j).coeff i).natDegree≤ T) ∧
   (∀ z (P:K[X]),P.natDegree≤ w→(triEval G z P).natDegree≤ W) ∧
   P64Caps.Weighted.weightedSupportDegree G w≤ W ∧
   (∀ i,P64LineOrder.OrdGE G (x i) (y i) (r i)) ∧
   ∀ i∈E,∀ l< s i,(tail i)^(s i-l)∣
    (Polynomial.Bivariate.swap (P64LineOrder.lineShift G (x i) (y i))).coeff l:=by
 classical
 let C₀:=Columns w q W T d
 let R₀:=OrdRows r q T
 let L:=Σ i:E,Fin (s i.val)
 let b (j:L):=s j.1.val-j.2.val
 let dh (j:L):=e j.1.val*b j
 let sh (j:L):=H*b j
 let D (j:L):=d-dh j
 let ZH (j:L):=T-sh j
 have bd (j:L):dh j≤ d:=(Nat.mul_le_mul_left _ (Nat.sub_le ..)).trans (width j.1 j.1.property)
 have bs (j:L):sh j≤ T:=(Nat.mul_le_mul_left _ (Nat.sub_le ..)).trans (height j.1 j.1.property)
 have completeD (j:L):D j+dh j=d:=Nat.sub_add_cancel (bd j)
 have completeH (j:L):ZH j+sh j=T:=Nat.sub_add_cancel (bs j)
 let shifted (i:I):(C₀→ K)→ₗ[K]BiPoly (Polynomial K):=
  (P64C6Flat.lineShiftLM (x i) (y i)).comp (polyLinear w q W T d)
 let O:(C₀→ K)→ₗ[K](R₀→ K):=
  {toFun:=fun v ⟨i,j,k,a⟩=> (((shifted i v).coeff j.val).coeff k.val).coeff a.val
   map_add':=fun u v=> by funext ⟨i,j,k,a⟩;simp[coeff_add]
   map_smul':=fun a v=> by funext ⟨i,j,k,l⟩;simp[Polynomial.coeff_smul] }
 let J (j:L):(C₀→ K)→ₗ[K]Polynomial K[X]:=
  ((Polynomial.lcoeff (Polynomial K[X]) j.2.val).restrictScalars K).comp
   ((swappedShift (x j.1) (y j.1)).comp (polyLinear w q W T d))
 let Q (j:L):=(tail j.1)^(b j)
 have qcap (j:L):InBox (Q j) (dh j) (sh j):=by
  simpa only [Q,dh,sh,Nat.mul_comm (e j.1.val),Nat.mul_comm H]
   using box_pow (bounded j.1 j.1.property) (b j)
 have jq (j:L) (v:C₀→ K):InBox (J j v) (D j+dh j) (ZH j+sh j):=by
  rw[completeD,completeH]
  exact jet_box v (x j.1) (y j.1) (hy j.1) seed j.2.val
 have growth (j:L):
   (D j+dh j+1)*(ZH j+sh j+1)≤(D j+1)*(ZH j+1)+b j*(e j.1.val*(T+1)+H*(d+1)):=by
  rw[completeD,completeH]
  calc
   _≤(D j+1)*(ZH j+1)+dh j*(T+1)+sh j*(d+1):=
    rectangle_deficit d T (dh j) (sh j) (bd j) (bs j)
   _=_:=by dsimp only[dh,sh];ring
 have all:=Finset.sum_le_sum (fun j (_:j∈Finset.univ)=> growth j)
 rw[Finset.sum_add_distrib] at all
 have fees:(∑ j:L,b j*(e j.1.val*(T+1)+H*(d+1))) =
   ∑ i∈E,tailCost T d H (e i) (s i):=by
  rw[Fintype.sum_sigma,←Finset.sum_coe_sort E]
  apply Finset.sum_congr rfl
  intro i hi
  simp only[tailCost,b,Finset.sum_mul]
 rw[fees] at all
 have sc:Fintype.card R₀+(∑ j:L,(D j+dh j+1)*(ZH j+sh j+1)) <
   Fintype.card C₀+(∑ j:L,(D j+1)*(ZH j+1)):=by
  have fee':Fintype.card R₀+(∑ i∈E,tailCost T d H (e i) (s i))< Fintype.card C₀:=fee
  omega
 obtain ⟨v,vne,vord,vjets⟩:=exists_interpolant_with_tail_boxes O J Q D ZH dh sh
  (fun j=> pow_ne_zero _ (nonzero _ j.1.property)) qcap jq sc
 have pzero:poly (0:C₀→ K)=0:=(polyLinear w q W T d).map_zero
 refine ⟨poly v,fun h=> vne (poly_injective w q W T d (h.trans pzero.symm)),poly_degree v,
  (poly_solve_degrees v span).1, ?_, ?_, ?_, ?_⟩
 ·intro z P hp
  exact triEval_natDegree_le_of_weighted_X_cap (poly v) z P w W hp (poly_solve_degrees v span).2
 ·unfold P64Caps.Weighted.weightedSupportDegree
  apply Finset.sup_le
  intro j hj
  have hne:(poly v).coeff j≠0:=Polynomial.mem_support_iff.mp hj
  have hd:=(poly_solve_degrees v span).2 j ((poly v).coeff j).natDegree
   (by rw[Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr hne)
  omega
 ·intro i
  apply order_from_rows v _ _ (hy i) seed
  intro j k l
  exact congrFun vord ⟨i,j,k,l⟩
 ·intro i hi l ls
  exact vjets (⟨⟨i,hi⟩,⟨l,ls⟩⟩:L)
theorem capture {K I:Type*} [Field K] [Fintype I] [DecidableEq I]
  (x:I↪K) (y:I→ K[X]) (G:BiPoly (Polynomial K)) (z:K) (P:K[X])
  (m boost W:ℕ) (fit tailSites forcedSites:Finset I) (forced:forcedSites⊆fit)
  (tails:I→ Polynomial K[X]) (depth:I→ℕ)
  (agreement: ∀ i∈fit,P.eval (x i)=(y i).eval z)
  (ord: ∀ i,P64LineOrder.OrdGE G (x i) (y i)
   (m+(if i∈tailSites then depth i else 0)+(if i∈forcedSites then boost else 0)))
  (jets: ∀ i∈tailSites,∀ l< depth i,(tails i)^(depth i-l)∣
   (Polynomial.Bivariate.swap (P64LineOrder.lineShift G (x i) (y i))).coeff l)
  (miss: ∀ i∈tailSites,i∉fit →
   ((tails i).map (evalRingHom z)).eval (P.eval (x i)-(y i).eval z)=0)
  (degree:(triEval G z P).natDegree≤ W)
  (load:W< m*fit.card+(∑ i∈tailSites,depth i)+boost*forcedSites.card):
  triEval G z P=0:=by
 classical
 by_contra ne
 let power (i:I):=(if i∈fit then m else 0)+(if i∈tailSites then depth i else 0)+
  (if i∈forcedSites then boost else 0)
 have div (i:I) (_:i∈(Finset.univ:Finset I)):(X-C (x i))^(power i)∣triEval G z P:=by
  by_cases h:i∈fit
  ·have r:=P64LineOrder.le_rootMultiplicity_triEval G (x i) z (y i) P _
    (ord i) (agreement i h) ne
   apply (le_rootMultiplicity_iff (p:=triEval G z P) ne).mp
   simpa only [power,ite_eq_left h] using r
  have hf:i∉forcedSites:=fun f=> h (forced f)
  by_cases t:i∈tailSites
  ·rw[show power i=depth i by simp[power,h,hf,t]]
   exact root_of_shifted_tail G (x i) z (y i) P (tails i) (depth i) (miss i t h) (jets i t)
  ·simp only[power,ite_eq_right h,ite_eq_right hf,ite_eq_right t,zero_add,pow_zero,one_dvd]
 have cap:=(B6407Table4Common.sum_ord_le_natDegree_of_dvd Finset.univ x x.injective
  (triEval G z P) ne power div).trans degree
 have tall:(∑ i:I,power i)=m*fit.card+(∑ i∈tailSites,depth i)+boost*forcedSites.card:=by
  simp only[power,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
   Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]
 exact (not_le_of_gt load) (tall ▸ cap)
end ProximityPrize.SubmissionBinaryLower.B6407GroupedTail
end
end
end UnitGroupOfBetaKernelGroupedTail

section UnitFactorAssemblyS36410
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace ProximityPrize.SubmissionBinaryLower.BinaryHeadroom
open Polynomial B6401ContactKerD B6401QuotInterp B6402DimensionBudget
open B6410CubicCase (A)
/-
The cubic limits the number of factors. A quintic of multiplicity nine
bounds the seed degree of each common factor by 154. For factors that
separate, the resultant has degree at most 159 and height at most 3387.
-/
theorem first_6410_surplus:
  (2097152:ℤ)*localSize 7 3 1 585<sourceSize 1048575 20684439 3 1 585:=by
 unfold sourceSize localSize
 rw[fmE_eq,fmG_eq,fmR_eq,fmL_eq]
 decide +kernel
theorem first_6410 {K I:Type*} [Field K] [CharP K 2] [Fintype I]
  (n:Fintype.card I=2097152) (x:I ↪ K) (y:I→K[X])
  (hy: ∀ i,(y i).natDegree≤1):
  ∃ Q:ContactPoly (Polynomial K),Q≠0∧contactDeriv Q=0∧Q.natDegree≤3 ∧
   wdeg 1048575 Q≤20684439∧wYZ 1 Q≤585 ∧
   ∀ (z:K) (P:K[X]) (S:Finset I),P.natDegree≤1048575→A≤S.card →
    (∀ i∈S,P.eval (x i)=(y i).eval z)→evalContact (evalZContact Q z) P=0:=by
 exact mixed_first x y hy 1048575 20684439 7 3 A 585
  (by decide) (by decide) (by decide) (by decide) (by rw[n];exact first_6410_surplus)
theorem second_6410_surplus:
  (2097152:ℤ)*localSize 9 5 1 154<sourceSize 1048575 26594279 5 1 154:=by
 unfold sourceSize localSize
 rw[fmE_eq,fmG_eq,fmR_eq,fmL_eq]
 decide +kernel
theorem second_6410 {K I:Type*} [Field K] [CharP K 2] [Fintype I]
  (n:Fintype.card I=2097152) (x:I ↪ K) (y:I→K[X])
  (hy: ∀ i,(y i).natDegree≤1):
  ∃ Q:ContactPoly (Polynomial K),Q≠0∧contactDeriv Q=0∧Q.natDegree≤5 ∧
   wdeg 1048575 Q≤26594279∧wYZ 1 Q≤154 ∧
   ∀ (z:K) (P:K[X]) (S:Finset I),P.natDegree≤1048575→A≤S.card →
    (∀ i∈S,P.eval (x i)=(y i).eval z)→evalContact (evalZContact Q z) P=0:=by
 exact mixed_first x y hy 1048575 26594279 9 5 A 154
  (by decide) (by decide) (by decide) (by decide) (by rw[n];exact second_6410_surplus)
end ProximityPrize.SubmissionBinaryLower.BinaryHeadroom
namespace ProximityPrize.SubmissionBinaryLower.B6410FactorAssembly
open Polynomial ReedSolomon ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params
open B6410CubicCase (A BadOn6410)
open B6407HybridP64 (linePow linePow_natDegree_le eval_linePow)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6401Main P64Cofactor
open B6401SmallAlg (wdegBiDom)
open B6401FactorBound (wdegBiDom_le_of_wdeg_coeff wdegBiDom_ge_natDegree_mul)
open B6410FactorCases
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Poly" => ContactPoly (Polynomial Fld)
/- A common irreducible factor belongs to a small invariant divisor of both
interpolants. In characteristic two a non-invariant factor occurs squared. -/
private theorem common_divisor {Q G F:Poly}
  (hQ:Q≠0) (dQ:contactDeriv Q=0) (sQ:Q.natDegree≤3) (wQ:wdeg wY Q≤20684439)
  (hG:G≠0) (dG:contactDeriv G=0) (zG:wYZ 1 G≤154)
  (irr:Irreducible F) (q:F∣Q) (g:F∣G):
  ∃ H:Poly,H≠0∧contactDeriv H=0∧H.natDegree≤3∧wdeg wY H≤20684439∧wYZ 1 H≤154∧F∣H:=by
 have common:∃ H:Poly,H≠0∧contactDeriv H=0∧F∣H∧H∣Q∧H∣G:=by
  by_cases h:contactDeriv F=0
  ·exact ⟨F,irr.ne_zero,h,dvd_refl F,q,g⟩
  ·exact ⟨F^2,pow_ne_zero _ irr.ne_zero,contactDeriv_sq F,⟨F,sq F⟩,
    sq_dvd_of_contactDeriv_ne_zero dQ irr q h,sq_dvd_of_contactDeriv_ne_zero dG irr g h⟩
 obtain ⟨H,nH,dH,dvd,⟨J,j⟩,⟨L,l⟩⟩:=common
 have nJ:J≠0:=fun h=>hQ (by rw[j,h,mul_zero])
 have nL:L≠0:=fun h=>hG (by rw[l,h,mul_zero])
 rw[j,natDegree_mul nH nJ] at sQ
 rw[j,wdeg_mul wY nH nJ] at wQ
 rw[l,wYZ_mul 1 nH nL] at zG
 exact ⟨H,nH,dH,by omega,by omega,by omega,dvd⟩
/- Factors absent from the second interpolant give a nonzero resultant. -/
private theorem separate_bound (u₀ u₁:Idx→Fld) {Q G F:Poly}
  (hQ:Q≠0) (sQ:Q.natDegree≤3) (wQ:wdeg wY Q≤20684439) (zQ:wYZ 1 Q≤585)
  (hG:G≠0) (sG:G.natDegree≤5) (wG:wdeg wY G≤26594279) (zG:wYZ 1 G≤154)
  (irr:Irreducible F) (hp:1≤F.natDegree) (q:F∣Q) (g:¬F∣G)
  (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx)
  (spec:∀ z∈S,(P z).natDegree≤wY∧A≤(Az z).card∧BadOn6410 u₀ u₁ (Az z))
  (fit:∀ z∈S,∀ i:Idx,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (onF:∀ z∈S,evalContact (evalZContact F z) (P z)=0)
  (onG:∀ z∈S,evalContact (evalZContact G z) (P z)=0):
  S.card≤5600000000000:=by
 obtain ⟨J,j⟩:=q
 have nJ:J≠0:=fun h=>hQ (by rw[j,h,mul_zero])
 rw[j,natDegree_mul irr.ne_zero nJ] at sQ
 rw[j,wdeg_mul wY irr.ne_zero nJ] at wQ
 rw[j,wYZ_mul 1 irr.ne_zero nJ] at zQ
 have wF:wdeg wY F≤20684439:=by omega
 have zF:wYZ 1 F≤585:=by omega
 let R:=Polynomial.resultant F G F.natDegree 5
 have nR:R≠0:=by
  apply resultant_ne_zero_of_not_dvd F G F.natDegree 5
   (irreducible_liftCRat_of_irred irr hp) rfl hp sG hG
  exact fun h=>g (B6402Cofactor.true_polynomial_multiple irr hp h)
 have bR:R.natDegree≤159:=by
  have hw:wY=1048575:=rfl
  have h:=weightedSupportDegree_resultant_le F G wY 20684439 26594279 F.natDegree 5
   wF wG (by rw[hw];omega)
  refine (natDegree_le_weightedSupportDegree_div R wY (by decide)).trans
   ((Nat.div_le_div_right h).trans ?_)
  rw[hw]
  omega
 have zR:∀ j a,((R.coeff j).coeff a).natDegree≤3387:=by
  intro k a
  exact (degZ_resultant_le F G F.natDegree 5 585 154
   (natDegree_Z_le_of_wYZ zF) (natDegree_Z_le_of_wYZ zG) k a).trans (by omega)
 have curve:∀ z∈S,triEval R z (P z)=0:=fun z hz=>
  triEval_resultant_eq_zero F G F.natDegree 5 le_rfl sG (by omega) z (P z) (onF z hz) (onG z hz)
 have hark:=B6410CubicCase.card_le_of_biPoly_pow u₀ u₁ 1 le_rfl R 159 3387 nR bR zR S P Az
  (fun z hz=>(spec z hz).1) curve (fun z hz=>(spec z hz).2.1)
  (fun z hz i hi=>by simpa only [pow_one] using (fit z hz i).mp hi)
  (fun z hz=>(spec z hz).2.2)
 have pay:(S.card:ℚ)≤(5600000000000:ℚ):=by
  refine hark.trans (max_le (by norm_num) ?_)
  unfold B6410CubicCase.arklibBoundPowQ
  norm_num[N,wY,A]
 exact_mod_cast pay
private def degreeBudget (linearCap1 linearCap2 quadCap cubicCap d:ℕ):ℕ:=
 if d=0 then 0
 else if d=1 then linearCap1
 else if d=2 then max (2*linearCap1) (max (linearCap2+1000000000000) quadCap)
 else max (3*linearCap1) (max (linearCap1+max (linearCap2+1000000000000) quadCap) cubicCap)
def lineCap (linearCap1 linearCap2 quadCap cubicCap:ℕ):ℕ:=
 93000388513+degreeBudget linearCap1 linearCap2 quadCap cubicCap 3

/- The outer degree of the positive factors is charged against the same
   weight as the Y-degree of the remaining curve. -/
private lemma joint_degree65 {R:BiPoly (Polynomial Fld)} {U:Poly}
  (hr:R≠0) (hu:U≠0) (e:Polyˣ)
  (bound:wdeg wY (Polynomial.C R*U*(e:Poly))≤20684439) :
  R.natDegree≤19 ∧ (U.natDegree=3 → R.natDegree≤16):=by
 rw[wdeg_mul wY (mul_ne_zero (Polynomial.C_ne_zero.mpr hr) hu) e.ne_zero,
    wdeg_mul wY (Polynomial.C_ne_zero.mpr hr) hu] at bound
 have r:R.natDegree*wY≤wdeg wY (Polynomial.C R):=by
  refine (wdegBiDom_ge_natDegree_mul wY R hr).trans ?_
  simpa only [Polynomial.coeff_C_zero,zero_mul,Nat.sub_zero] using
   wdegBiDom_le_of_wdeg_coeff (wY:=wY) (Fpoly:=Polynomial.C R) le_rfl 0
 have u:=B6401FactorBound.wdegBiDom_coeff_le_of_wdeg (wY:=wY) (Fpoly:=U)
   le_rfl U.natDegree (by rw[Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hu)
 -- Keep the weight expressions opaque to arithmetic.
 have total:R.natDegree*1048575 + U.natDegree*1048574≤20684439:=by
  change R.natDegree*wY + U.natDegree*(wY-1)≤20684439
  omega
 omega

private lemma joint_budget65 (l₁ l₂ q c d:ℕ) (h:d≤3) (hl:12000000000000≤l₁) :
  (if d=3 then 93000388513 else 111000361957)+degreeBudget l₁ l₂ q c d≤lineCap l₁ l₂ q c:=by
 interval_cases d <;> simp [lineCap,degreeBudget] <;> omega

private lemma degreeBudget_add (l₁ l₂ q c:ℕ) {a b:ℕ} (h:a+b≤3):
  degreeBudget l₁ l₂ q c a+degreeBudget l₁ l₂ q c b≤degreeBudget l₁ l₂ q c (a+b):=by
 have ha:a≤3:=by omega
 have hb:b≤3:=by omega
 interval_cases a<;>interval_cases b<;>simp_all [degreeBudget]<;>omega
private lemma factorPrice_le (l₁ l₂ q c:ℕ) {F:Poly}
  (hp:1≤F.natDegree) (hd:F.natDegree≤3):
  max l₁ (factorPrice l₁ l₂ q c F)≤degreeBudget l₁ l₂ q c F.natDegree:=by
 classical
 rcases (show F.natDegree=1∨F.natDegree=2∨F.natDegree=3 by omega) with h|h|h <;>
  simp[factorPrice,h,degreeBudget]<;>(try split_ifs)<;>omega
private theorem union_degree (l₁ l₂ q c:ℕ) (m:Multiset Poly) (f:Poly→Finset Fld)
  (hn: ∀ x∈m,x≠0) (hp: ∀ x∈m,1≤x.natDegree) (hd:m.prod.natDegree≤3)
  (hc: ∀ x∈m,(f x).card≤max l₁ (factorPrice l₁ l₂ q c x)):
  (m.toFinset.biUnion f).card≤degreeBudget l₁ l₂ q c m.prod.natDegree:=by
 classical
 induction m using Multiset.induction_on with
 | empty=> simp[degreeBudget]
 | cons x l ih=>
  have hx:=hn x (Multiset.mem_cons_self _ _)
  have hl:=fun a ha=> hn a (Multiset.mem_cons_of_mem ha)
  have h0:l.prod≠0:=Multiset.prod_ne_zero (s:=l) fun h=> hl 0 h rfl
  rw[Multiset.prod_cons,natDegree_mul hx h0] at hd ⊢
  rw[Multiset.toFinset_cons,Finset.biUnion_insert]
  refine (Finset.card_union_le _ _).trans ((Nat.add_le_add ?_ ?_).trans (degreeBudget_add l₁ l₂ q c hd))
  ·exact (hc x (Multiset.mem_cons_self _ _)).trans
    (factorPrice_le l₁ l₂ q c (hp x (Multiset.mem_cons_self _ _)) (by omega))
  ·exact ih hl (fun a ha=> hp a (Multiset.mem_cons_of_mem ha)) (by omega)
    (fun a ha=> hc a (Multiset.mem_cons_of_mem ha))
theorem line_bound_of_factors {linearCap1 linearCap2 quadCap cubicCap:ℕ}
  (hlinear1:12000000000000≤linearCap1)
  (count:PositiveFactorCount linearCap1 linearCap2 quadCap cubicCap):
  LineExactAgreementBound BinaryIRSProfile.domain (wY+1) A
   (lineCap linearCap1 linearCap2 quadCap cubicCap:ℝ):=by
 intro u₀ u₁
 let agr (z:Fld) (Q:Polynomial Fld):Finset Idx:=
  polynomialAgreementSet BinaryIRSProfile.domain (fun i=> u₀ i+z*u₁ i) Q
 let pred (z:Fld):Prop:=
  ∃ P:Polynomial Fld,P.natDegree≤wY ∧
   A≤(agr z P).card∧BadOn6410 u₀ u₁ (agr z P)
 classical
 let S:Finset Fld:=Set.toFinset {z:Fld | pred z}
 have hS_mem: ∀ z:Fld,z∈S↔pred z:=fun z=> by
  simp only[S,Set.mem_toFinset,Set.mem_ofPred_eq]
 have hS_card:(S.card:ℚ)≤((lineCap linearCap1 linearCap2 quadCap cubicCap:ℕ):ℚ):=by
  let P (z:Fld):Polynomial Fld:=
   if hz:z∈S then Classical.choose ((hS_mem z).mp hz) else 0
  let Az (z:Fld):Finset Idx:=agr z (P z)
  have hPspec: ∀ z∈S,(P z).natDegree≤wY∧A≤(Az z).card∧BadOn6410 u₀ u₁ (Az z):=by
   intro z hz;simp only[P,Az,dite_eq_left hz]
   exact Classical.choose_spec ((hS_mem z).mp hz)
  have hmatch: ∀ z∈S,∀ i:Idx,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i:=
   fun z _ i=> by simp only[Az,agr,mem_polynomialAgreementSet]
  let W0:ℕ:=20684439
  obtain ⟨Q,hQ_ne,hQ_D,hQ_deg,hQ_wdeg,hQ_wYZ,van⟩:=
   BinaryHeadroom.first_6410 BinaryIRSProfile.card_index
    BinaryIRSProfile.domain (linePow u₀ u₁ 1) (fun i=> linePow_natDegree_le u₀ u₁ 1 i)
  change wdeg wY Q≤W0 at hQ_wdeg
  obtain ⟨G,hG_ne,hG_D,hG_deg,hG_wdeg,hG_wYZ,vanG⟩:=
   BinaryHeadroom.second_6410 BinaryIRSProfile.card_index
    BinaryIRSProfile.domain (linePow u₀ u₁ 1) (fun i=> linePow_natDegree_le u₀ u₁ 1 i)
  have hG_eval: ∀ z∈S,evalContact (evalZContact G z) (P z)=0:=by
   intro z hz
   refine vanG z (P z) (Az z) (hPspec z hz).1 (hPspec z hz).2.1 ?_
   intro i hi;rw[eval_linePow,pow_one];exact (hmatch z hz i).mp hi
  have hQ_eval: ∀ z∈S,evalContact (evalZContact Q z) (P z)=0:=by
   intro z hz
   refine van z (P z) (Az z) (hPspec z hz).1 (hPspec z hz).2.1 ?_
   intro i hi;rw[eval_linePow,pow_one];exact (hmatch z hz i).mp hi
  let facs:=UniqueFactorizationMonoid.normalizedFactors Q
  let facs0:=facs.filter fun F=> F.natDegree=0
  let facs1:=facs.filter fun F=> 1≤F.natDegree
  have hfacs_split:facs=facs0+facs1:=by
   ext F;simp only[facs0,facs1,Multiset.count_add,Multiset.count_filter]
   by_cases h0:F.natDegree=0
   ·simp[h0]
   ·simp[h0,show 1≤F.natDegree by omega]
  obtain ⟨uQ,huQ⟩:=UniqueFactorizationMonoid.prod_normalizedFactors (a:=Q) hQ_ne
  have hQ_fac:facs0.prod*facs1.prod*(uQ:ContactPoly (Polynomial Fld))=Q:=by
   rw[← Multiset.prod_add,← hfacs_split];exact huQ
  have hfacs0_deg0:facs0.prod.natDegree=0:=by
   have hgen: ∀ m:Multiset (ContactPoly (Polynomial Fld)),(∀ F∈m,F.natDegree=0)→m.prod.natDegree=0:=by
    intro m;induction m using Multiset.induction_on with
    | empty=> intro _;simp
    | cons a s ih=>
      intro h;rw[Multiset.prod_cons]
      exact Nat.eq_zero_of_le_zero (Polynomial.natDegree_mul_le.trans
       (by rw[h a (Multiset.mem_cons_self a s),ih (fun x hx=> h x (Multiset.mem_cons_of_mem hx))]))
   exact hgen facs0 fun F hF=> (Multiset.mem_filter.mp hF).2
  let G0:BiPoly (Polynomial Fld):=facs0.prod.coeff 0
  have hfacs0_eq:facs0.prod=Polynomial.C G0:=Polynomial.eq_C_of_natDegree_eq_zero hfacs0_deg0
  have hG0_ne:G0≠0:=fun h0=> hQ_ne (by rw[← hQ_fac,hfacs0_eq,h0,map_zero,zero_mul,zero_mul])
  have hf1p_ne:facs1.prod≠0:=fun h0=> hQ_ne (by rw[← hQ_fac,h0,mul_zero,zero_mul])
  obtain ⟨deg19,deg16⟩:=joint_degree65 hG0_ne hf1p_ne uQ (by
   rw[← hfacs0_eq,hQ_fac];exact hQ_wdeg)
  have hG0_wYZ:wYZ 1 (Polynomial.C G0)≤585:=by
   have h1:=wYZ_mul 1 (Polynomial.C_ne_zero.mpr hG0_ne) (mul_ne_zero hf1p_ne uQ.ne_zero)
   rw[← mul_assoc,show Polynomial.C G0*facs1.prod*(uQ:ContactPoly (Polynomial Fld))=Q by
    rw[← hfacs0_eq,hQ_fac]] at h1;omega
  let S0:=S.filter fun z=> triEval G0 z (P z)=0
  have residual (b:ℕ) (h:G0.natDegree≤b) :
    (S0.card:ℚ)≤max (585:ℚ) (B6410CubicCase.arklibBoundPowQ 1 b 585):=by
   exact B6410CubicCase.card_le_of_biPoly_pow u₀ u₁ 1 le_rfl G0 b 585 hG0_ne h
    (fun j a=> by simpa only [Polynomial.coeff_C_zero] using natDegree_Z_le_of_wYZ hG0_wYZ 0 j a) S0 P Az
    (fun z hz=> (hPspec z (Finset.mem_filter.mp hz).1).1)
    (fun z hz=> (Finset.mem_filter.mp hz).2)
    (fun z hz=> (hPspec z (Finset.mem_filter.mp hz).1).2.1)
    (fun z hz i hi=> by simpa only [pow_one] using (hmatch z (Finset.mem_filter.mp hz).1 i).mp hi)
    (fun z hz=> (hPspec z (Finset.mem_filter.mp hz).1).2.2)
  have hs0:S0.card≤(if facs1.prod.natDegree=3 then 93000388513 else 111000361957):=by
   split
   ·rename_i full
    have strict:(S0.card:ℚ)<93000388514:=by
     refine (residual 16 (deg16 full)).trans_lt (max_lt (by norm_num) ?_)
     unfold B6410CubicCase.arklibBoundPowQ;norm_num[N,wY,A]
    exact Nat.le_of_lt_succ (by exact_mod_cast strict)
   ·have strict:(S0.card:ℚ)<111000361958:=by
     refine (residual 19 deg19).trans_lt (max_lt (by norm_num) ?_)
     unfold B6410CubicCase.arklibBoundPowQ;norm_num[N,wY,A]
    exact Nat.le_of_lt_succ (by exact_mod_cast strict)
  let SF (F:ContactPoly (Polynomial Fld)):Finset Fld:=S.filter fun z=> evalContact (evalZContact F z) (P z)=0
  have hS_cover: ∀ z∈S,z∈S0∨∃ F∈facs1,z∈SF F:=by
   intro z hz
   have h0:=hQ_eval z hz
   rw[← hQ_fac] at h0
   have hmulZ: ∀ A B:ContactPoly (Polynomial Fld),evalZContact (A*B) z=evalZContact A z*evalZContact B z:=
    fun A B=> by unfold evalZContact;exact Polynomial.map_mul _
   rw[hmulZ,hmulZ,evalContact_mul,evalContact_mul,hfacs0_eq] at h0
   have hu_ne:evalContact (evalZContact (uQ:ContactPoly (Polynomial Fld)) z) (P z)≠0:=by
    rcases uQ.isUnit with ⟨v,hv⟩;intro h0'
    have h1:=congrArg (fun q=> evalContact (evalZContact q z) (P z)) v.mul_inv
    rw[hmulZ,evalContact_mul,hv,h0',zero_mul] at h1
    have:evalContact (evalZContact (1:ContactPoly (Polynomial Fld)) z) (P z)=1:=by
     unfold evalZContact evalContact;simp
    rw[this] at h1;exact one_ne_zero h1.symm
   rcases mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hu_ne) with hG | hFprod
   ·left;exact Finset.mem_filter.mpr ⟨hz,by simpa [evalZContact,evalContact,triEval] using hG⟩
   ·right
    have hgen: ∀ m:Multiset (ContactPoly (Polynomial Fld)),
      evalContact (evalZContact m.prod z) (P z)=0 → ∃ F∈m,evalContact (evalZContact F z) (P z)=0:=by
     intro m;induction m using Multiset.induction_on with
     | empty=> intro h;unfold evalZContact evalContact at h;simp at h
     | cons a s ih=>
       intro h;rw[Multiset.prod_cons,hmulZ,evalContact_mul] at h
       rcases mul_eq_zero.mp h with ha | hs
       ·exact ⟨a,Multiset.mem_cons_self a s,ha⟩
       ·obtain ⟨F,hF,hv⟩:=ih hs;exact ⟨F,Multiset.mem_cons_of_mem hF,hv⟩
    obtain ⟨F,hF,hv⟩:=hgen facs1 hFprod
    exact ⟨F,hF,Finset.mem_filter.mpr ⟨hz,hv⟩⟩
  have hc: ∀ F∈facs1,(SF F).card≤max linearCap1 (factorPrice linearCap1 linearCap2 quadCap cubicCap F):=by
   intro F hF
   have mem:=(Multiset.mem_filter.mp hF).1
   have irr:=UniqueFactorizationMonoid.irreducible_of_normalized_factor F mem
   have dvd:F∣Q:=UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors mem
   have pos:1≤F.natDegree:=(Multiset.mem_filter.mp hF).2
   have back:∀ z∈SF F,z∈S:=fun z hz=>(Finset.mem_filter.mp hz).1
   have onF:∀ z∈SF F,evalContact (evalZContact F z) (P z)=0:=fun z hz=>(Finset.mem_filter.mp hz).2
   by_cases common:F∣G
   ·obtain ⟨H,nH,dH,sH,wH,zH,fH⟩:=common_divisor hQ_ne hQ_D hQ_deg hQ_wdeg
     hG_ne hG_D hG_wYZ irr dvd common
    exact (count u₀ u₁ H F nH dH sH (wH.trans (by decide)) (zH.trans (by decide)) fH irr pos (SF F) P Az
     (fun z hz=> hPspec z (back z hz)) (fun z hz=> hmatch z (back z hz)) onF).trans (le_max_right _ _)
   ·exact (separate_bound u₀ u₁ hQ_ne hQ_deg hQ_wdeg hQ_wYZ hG_ne hG_deg hG_wdeg hG_wYZ
     irr pos dvd common (SF F) P Az (fun z hz=>hPspec z (back z hz))
     (fun z hz=>hmatch z (back z hz)) onF (fun z hz=>hG_eval z (back z hz))).trans
      ((by decide : 5600000000000≤12000000000000).trans (hlinear1.trans (le_max_left _ _)))
  have hn: ∀ F∈facs1,F≠0:=fun F hf=>
   (UniqueFactorizationMonoid.irreducible_of_normalized_factor F (Multiset.mem_filter.mp hf).1).ne_zero
  have hdeg:facs1.prod.natDegree≤3:=by
   have hmul:=congrArg Polynomial.natDegree hQ_fac
   rw[Polynomial.natDegree_mul (mul_ne_zero (hfacs0_eq ▸ Polynomial.C_ne_zero.mpr hG0_ne) hf1p_ne) uQ.ne_zero,
     Polynomial.natDegree_mul (hfacs0_eq ▸ Polynomial.C_ne_zero.mpr hG0_ne) hf1p_ne] at hmul
   omega
  have hsub:S ⊆ S0 ∪ facs1.toFinset.biUnion SF:=by
   intro z hz
   rcases hS_cover z hz with h|⟨F,hF,hzF⟩
   ·exact Finset.mem_union_left _ h
   ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F,Multiset.mem_toFinset.mpr hF,hzF⟩)
  have hcard:=(Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hpos:=union_degree linearCap1 linearCap2 quadCap cubicCap facs1 SF hn
   (fun F hF=> (Multiset.mem_filter.mp hF).2) hdeg hc
  have hcap:=joint_budget65 linearCap1 linearCap2 quadCap cubicCap _ hdeg hlinear1
  exact_mod_cast hcard.trans ((Nat.add_le_add hs0 hpos).trans hcap)
 have hS_nat:S.card≤lineCap linearCap1 linearCap2 quadCap cubicCap:=by exact_mod_cast hS_card
 refine ⟨S,by exact_mod_cast hS_nat, ?_⟩
 intro z hz P hPdeg hA
 have hPnat:P.natDegree≤wY:=by
  by_cases hP0:P=0
  ·simp[hP0]
  ·have:=(Polynomial.natDegree_lt_iff_degree_lt hP0).mpr hPdeg;omega
 have hnot_bad: ¬ BadOn6410 u₀ u₁ (agr z P):=by
  intro hbad
  exact hz ((hS_mem z).mpr ⟨P,hPnat,hA,hbad⟩)
 unfold BadOn6410 B6407HybridP64.BadOn6407 at hnot_bad;push Not at hnot_bad
 obtain ⟨P₀,P₁,hP₀_deg,hP₁_deg,hagree⟩:=hnot_bad
 have hP₀_lt:P₀.degree<(wY+1:ℕ):=by
  by_cases h0:P₀=0
  ·simp[h0]
  ·exact (Polynomial.natDegree_lt_iff_degree_lt h0).mp (by omega)
 have hP₁_lt:P₁.degree<(wY+1:ℕ):=by
  by_cases h0:P₁=0
  ·simp[h0]
  ·exact (Polynomial.natDegree_lt_iff_degree_lt h0).mp (by omega)
 have hP_eq:P=P₀+Polynomial.C z*P₁:=by
  let D:=P-(P₀+Polynomial.C z*P₁)
  have hD_deg:D.natDegree≤wY:=by
   refine (Polynomial.natDegree_sub_le _ _).trans (max_le hPnat ?_)
   exact (Polynomial.natDegree_add_le _ _).trans (max_le hP₀_deg ((Polynomial.natDegree_C_mul_le _ _).trans hP₁_deg))
  have hD_zero:D=0:=by
   by_contra hDne
   let roots_im:=(agr z P).image BinaryIRSProfile.domain
   have hsub:roots_im ⊆ D.roots.toFinset:=by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i,hi,rfl⟩
    rw[Multiset.mem_toFinset,Polynomial.mem_roots hDne,Polynomial.IsRoot.def]
    have hPi:P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i:=
     (mem_polynomialAgreementSet _ _ _ _).mp hi
    have ⟨h0i,h1i⟩:=hagree i hi
    simp[D,Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,hPi,h0i,h1i]
   have hcard_r:A≤D.natDegree:=by
    calc
     A≤(agr z P).card:=hA
     _=roots_im.card:=(Finset.card_image_of_injective _ BinaryIRSProfile.domain.injective).symm
     _≤D.roots.toFinset.card:=Finset.card_le_card hsub
     _≤D.roots.card:=Multiset.toFinset_card_le _
     _≤D.natDegree:=Polynomial.card_roots' D
   norm_num[A,wY] at hcard_r hD_deg;omega
  exact sub_eq_zero.mp hD_zero
 refine ⟨P₀,P₁,hP₀_lt,hP₁_lt,hP_eq, ?_⟩
 ext i
 rw[mem_polynomialAgreementSet,mem_commonPolynomialAgreementSet]
 constructor
 ·intro hi;exact hagree i ((mem_polynomialAgreementSet _ _ _ _).mpr hi)
 ·rintro ⟨h0i,h1i⟩;rw[hP_eq];simp[h0i,h1i]
theorem assemble_s3 {linearCap1 linearCap2 quadCap cubicCap listCap:ℕ}
  (linearBound:LinearFactorBound linearCap1 linearCap2)
  (quadraticBound:QuadraticCount quadCap) (cubicBound:CubicCount cubicCap)
  (hlinear1:12000000000000≤linearCap1) (hlinear2:10000000000000≤linearCap2)
  (hbudget:lineCap linearCap1 linearCap2 quadCap cubicCap+listCap≤2^64):
  ∃ mcaCap:ℕ,mcaCap+listCap≤2^64 ∧
   LineExactAgreementBound BinaryIRSProfile.domain (wY+1) A (mcaCap:ℝ):=
 ⟨_,hbudget,line_bound_of_factors hlinear1 (positive_s3 linearBound quadraticBound cubicBound ((by decide : 10000000000000≤12000000000000).trans hlinear1) hlinear2)⟩
end ProximityPrize.SubmissionBinaryLower.B6410FactorAssembly
end UnitFactorAssemblyS36410
end Batch68FactorAssemblyS36410

section Batch68GradedTail6410
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedTailPrice
open scoped BigOperators
set_option maxHeartbeats 1200000
private theorem affine_sum (n:ℕ) (A B C D:ℤ):
  6*(∑ j∈Finset.range n,(A-B*j)*(C-D*j))=
   6*n*A*C-3*n*(n-1)*(A*D+B*C)+n*(n-1)*(2*n-1)*B*D:=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw[Finset.sum_range_succ,mul_add,ih]
  push_cast
  ring
theorem sum6 (n A B C D:ℕ) (hB: ∀ j< n,B*j≤ A) (hD: ∀ j< n,D*j≤ C):
  6*((∑ j∈Finset.range n,(A-B*j)*(C-D*j):ℕ):ℤ)=
   6*n*A*C-3*n*(n-1)*(A*D+B*C)+n*(n-1)*(2*n-1)*B*D:=by
 have eq:((∑ j∈Finset.range n,(A-B*j)*(C-D*j):ℕ):ℤ)=
   ∑ j∈Finset.range n,((A:ℤ)-B*j)*((C:ℤ)-D*j):=by
  rw[Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have jn:=Finset.mem_range.mp hj
  rw[Nat.cast_mul,Nat.cast_sub (hB j jn),Nat.cast_sub (hD j jn),Nat.cast_mul,Nat.cast_mul]
 rw[eq,affine_sum]
end ProximityPrize.SubmissionBinaryLower.B6407GradedTailPrice
namespace ProximityPrize.SubmissionBinaryLower.B6410GroupedAlphabet
section
open B6407GradedTailInterpolation B6407GroupedTail
open B6407GradedTailPrice (sum6)
open scoped BigOperators
set_option maxRecDepth 6200
set_option maxHeartbeats 2000000
abbrev mG:ℕ:=10900
abbrev sG:ℕ:=1600
abbrev dG:ℕ:=15748
abbrev WG:ℕ:=16513273999
abbrev seedG (q:ℕ):ℕ:=382000000*q
def ordinaryG (q k:ℕ):ℕ:=
 ∑ j∈Finset.range k,(k-j)*(seedG q+1-q*j)
def colsG (q:ℕ):ℕ:=
 ∑ j∈Finset.range (dG+1),(WG+1-1048575*j)*(seedG q+1-q*j)
def tailFeeG (q:ℕ):ℕ:=
 1280800*(2*(seedG q+1)+120*q*(dG+1))
theorem select {I:Type*} [DecidableEq I] (E₀ F₀ B₀:Finset I)
  (big:511200≤2*E₀.card+F₀.card+6*B₀.card):
  ∃ (E F B:Finset I) (half:ℕ),E⊆E₀∧F⊆F₀∧B⊆B₀ ∧
   F.card=2*half ∧
   ((E.card+half+3*B.card=255600)∨(E.card=0∧half=0∧B.card=85200)):=by
 by_cases hB:85200≤B₀.card
 ·obtain ⟨B,bs,bc⟩:=Finset.exists_subset_card_eq hB
  exact ⟨∅, ∅,B,0,Finset.empty_subset _,Finset.empty_subset _,bs,rfl,Or.inr ⟨rfl,rfl,bc⟩⟩
 ·let b:=B₀.card
  let e:=min E₀.card (255600-3*b)
  let h:=255600-3*b-e
  have f:2*h≤ F₀.card:=by
   unfold h e b
   omega
  obtain ⟨E,es,ec⟩:=Finset.exists_subset_card_eq (min_le_left E₀.card (255600-3*b))
  obtain ⟨F,fs,fc⟩:=Finset.exists_subset_card_eq f
  refine ⟨E,F,B₀,h,es,fs,subset_rfl,fc,Or.inl ?_⟩
  rw[ec]
  unfold h e b
  omega
def tailDepth {I:Type*} [DecidableEq I] (E:Finset I) (i:I):ℕ:=
 if i∈E then 1600 else 800
def degreeCap {I:Type*} [DecidableEq I] (E:Finset I) (i:I):ℕ:=
 if i∈E then 2 else 4
def primary {I:Type*} [DecidableEq I] (E F B:Finset I) (i:I):ℕ:=
 mG+(if i∈E∪F then tailDepth E i else 0)+(if i∈B then 4800 else 0)
private theorem full_sum:(∑ l:Fin 1600,(1600-l.val))=1280800:=by decide +kernel
private theorem half_sum:(∑ l:Fin 800,(800-l.val))=320400:=by decide +kernel
private theorem ord_exact (q k:ℕ) (hq:q=1∨q=2) (hk:k≤40000) (val:ℤ)
  (hval:6*val=6*(k:ℤ)*(k:ℤ)*((seedG q+1:ℕ):ℤ) -
    3*(k:ℤ)*((k:ℤ)-1)*((k:ℤ)*(q:ℤ)+((seedG q+1:ℕ):ℤ)) +
    (k:ℤ)*((k:ℤ)-1)*(2*(k:ℤ)-1)*(q:ℤ)):
  (ordinaryG q k:ℤ)=val:=by
 have fit (j:ℕ) (h:j< k):q*j≤ seedG q+1:=by
  unfold seedG;rcases hq with rfl|rfl<;>omega
 have a:=sum6 k k 1 (seedG q+1) q (by intro j hj;simpa using hj.le) fit
 simp only[one_mul] at a
 change 6*(ordinaryG q k:ℤ)=_ at a
 have h6:6*(ordinaryG q k:ℤ)=6*val:=by
  rw[a,hval]
  ring
 omega
private theorem cols_exact (q:ℕ) (hq:q=1∨q=2):
  (colsG q:ℤ)=49673167269656377811100*(q:ℤ)-130036255793050*(q-1):=by
 have w (j:ℕ) (h:j< dG+1):1048575*j≤ WG+1:=by unfold dG WG at *;omega
 have fit (j:ℕ) (h:j< dG+1):q*j≤ seedG q+1:=by unfold dG seedG at *;rcases hq with rfl|rfl<;>omega
 have a:=sum6 (dG+1) (WG+1) 1048575 (seedG q+1) q w fit
 change 6*(colsG q:ℤ)=_ at a
 generalize (colsG q:ℤ)=v at a ⊢
 rcases hq with rfl|rfl<;>norm_num[dG,WG,seedG] at a ⊢<;>omega
private theorem base_order (q:ℕ) (hq:q=1∨q=2):
  (ordinaryG q mG:ℤ)=22694576121245600*(q:ℤ)-59410450*(q-1):=
 ord_exact q mG hq (by decide) _ (by rcases hq with rfl|rfl<;>norm_num[mG,seedG])
private theorem middle_order (q:ℕ) (hq:q=1∨q=2):
  (ordinaryG q 11700:ℤ)=26147957832952800*(q:ℤ)-68450850*(q-1):=
 ord_exact q 11700 hq (by decide) _ (by rcases hq with rfl|rfl<;>norm_num[seedG])
private theorem exc_order (q:ℕ) (hq:q=1∨q=2):
  (ordinaryG q (mG+sG):ℤ)=29845812057300000*(q:ℤ)-78131250*(q-1):=
 ord_exact q (mG+sG) hq (by decide) _ (by rcases hq with rfl|rfl<;>norm_num[mG,sG,seedG])
private theorem forced_order (q:ℕ) (hq:q=1∨q=2):
  (ordinaryG q (mG+3*sG):ℤ)=47081943841088800*(q:ℤ)-123252850*(q-1):=
 ord_exact q (mG+3*sG) hq (by decide) _ (by rcases hq with rfl|rfl<;>norm_num[mG,sG,seedG])
private theorem original_fee (q:ℕ):
  tailCost (seedG q) dG (120*q) 2 1600=tailFeeG q:=by
 unfold tailCost tailFeeG
 rw[full_sum]
theorem paired_cost (q:ℕ) (hq:q=1∨q=2):
  2*(ordinaryG q 11700+tailCost (seedG q) dG (120*q) 4 800) ≤
   ordinaryG q (mG+sG)+tailFeeG q+ordinaryG q mG:=by
 have base:=base_order q hq
 have exception:=exc_order q hq
 have mid:=middle_order q hq
 apply (Int.ofNat_le).mp
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
 rw[base,exception,mid]
 unfold tailCost
 rw[half_sum]
 rcases hq with rfl|rfl<;>norm_num[seedG,dG,tailFeeG]
theorem surplusG (q e b:ℕ) (hq:q=1∨q=2) (both:e+b≤2097152)
  (charge:e+3*b=255600∨(e=0∧b=85200)):
  (2097152-e-b)*ordinaryG q mG+e*(ordinaryG q (mG+sG)+tailFeeG q)+b*ordinaryG q (mG+3*sG)<colsG q:=by
 apply Int.ofNat_lt.mp
 have hsub:((2097152-e-b:ℕ):ℤ)=(2097152:ℤ)-(e:ℤ)-(b:ℤ):=by omega
 have hb0:(0:ℤ)≤(b:ℤ):=by positivity
 have he0:(0:ℤ)≤(e:ℤ):=by positivity
 simp only[Nat.cast_add,Nat.cast_mul]
 rw[hsub,base_order q hq,exc_order q hq,forced_order q hq,cols_exact q hq]
 unfold tailFeeG
 rcases charge with hch | ⟨rfl,rfl⟩
 ·have hchZ:(e:ℤ)+3*(b:ℤ)=255600:=by exact_mod_cast hch
  rcases hq with rfl|rfl<;>norm_num[seedG,dG]<;>linarith only[hchZ,hb0,he0]
 ·rcases hq with rfl|rfl<;>norm_num[seedG,dG]
theorem source_size (q:ℕ):
  Fintype.card (B6407GradedTailSource.Columns 1048575 q WG (seedG q) dG)=colsG q:=by
 rw[B6407GradedTailSource.column_count,colsG]
 apply Finset.sum_congr rfl
 intro j hj
 have jcap:j≤15748:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
 have a:1048575*j≤ WG:=by change 1048575*j≤16513273999;omega
 have b:q*j≤ seedG q:=by
  unfold seedG
  rw[Nat.mul_comm 382000000 q]
  exact Nat.mul_le_mul_left q (by omega)
 rw[show WG-1048575*j+1=WG+1-1048575*j by omega,
  show seedG q-q*j+1=seedG q+1-q*j by omega]
private theorem primary_fee {I:Type*} [DecidableEq I] [Fintype I] (domain:Fintype.card I=2097152)
  (q:ℕ) (E F B:Finset I) (ef:Disjoint E F) (eb:Disjoint E B) (fb:Disjoint F B):
  Fintype.card (OrdRows (primary E F B) q (seedG q))=
   (2097152-E.card-F.card-B.card)*ordinaryG q mG+E.card*ordinaryG q (mG+sG)+
    F.card*ordinaryG q 11700+B.card*ordinaryG q (mG+3*sG):=by
 have te:Disjoint (E∪F) B:=Finset.disjoint_union_left.mpr ⟨eb,fb⟩
 rw[ord_row_count]
 have row (i:I):
   (∑ j∈Finset.range (primary E F B i),(primary E F B i-j)*(seedG q-q*j+1)) =
    ordinaryG q (primary E F B i):=by
  unfold ordinaryG
  apply Finset.sum_congr rfl
  intro j hj
  have jr:=Finset.mem_range.mp hj
  have b:q*j≤ seedG q:=by
   unfold seedG
   rw[Nat.mul_comm 382000000 q]
   apply Nat.mul_le_mul_left
   unfold primary tailDepth mG at jr
   split_ifs at jr<;>omega
  rw[show seedG q-q*j+1=seedG q+1-q*j by omega]
 simp only[row]
 let R:=(Finset.univ:Finset I) \ ((E∪F)∪B)
 have part:(Finset.univ:Finset I)=R∪((E∪F)∪B):=by simp[R,Finset.sdiff_union_of_subset]
 have split:Disjoint R ((E∪F)∪B):=Finset.sdiff_disjoint
 have rc:R.card=2097152-E.card-F.card-B.card:=by
  unfold R
  rw[Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,domain,
   Finset.card_union_of_disjoint te,Finset.card_union_of_disjoint ef,Nat.sub_sub,Nat.sub_sub]
  omega
 rw[part,Finset.sum_union split,Finset.sum_union te,Finset.sum_union ef]
 have ar:(∑ i∈R,ordinaryG q (primary E F B i))=R.card*ordinaryG q mG:=by
  rw[show R.card*ordinaryG q mG=∑ _i∈R,ordinaryG q mG by simp[nsmul_eq_mul]]
  apply Finset.sum_congr rfl
  intro i hi
  have n:=(Finset.mem_sdiff.mp hi).2
  have ab:i∉B:=fun h=> n (Finset.mem_union_right _ h)
  have atail:i∉E∪F:=fun h=> n (Finset.mem_union_left _ h)
  simp[primary,atail,ab]
 have ae:(∑ i∈E,ordinaryG q (primary E F B i))=E.card*ordinaryG q (mG+sG):=by
  rw[show E.card*ordinaryG q (mG+sG)=∑ _i∈E,ordinaryG q (mG+sG) by simp[nsmul_eq_mul]]
  apply Finset.sum_congr rfl
  intro i hi
  have nb:i∉B:=fun hb=> Finset.disjoint_left.mp eb hi hb
  simp[primary,tailDepth,hi,nb,sG]
 have af:(∑ i∈F,ordinaryG q (primary E F B i))=F.card*ordinaryG q 11700:=by
  rw[show F.card*ordinaryG q 11700=∑ _i∈F,ordinaryG q 11700 by simp[nsmul_eq_mul]]
  apply Finset.sum_congr rfl
  intro i hi
  have ne:i∉E:=fun he=> Finset.disjoint_left.mp ef he hi
  have nb:i∉B:=fun hb=> Finset.disjoint_left.mp fb hi hb
  simp[primary,tailDepth,ne,hi,nb,mG]
 have ab:(∑ i∈B,ordinaryG q (primary E F B i))=B.card*ordinaryG q (mG+3*sG):=by
  rw[show B.card*ordinaryG q (mG+3*sG)=∑ _i∈B,ordinaryG q (mG+3*sG) by simp[nsmul_eq_mul]]
  apply Finset.sum_congr rfl
  intro i hi
  have n:i∉E∪F:=fun he=> Finset.disjoint_left.mp te he hi
  simp[primary,hi,n,sG]
 rw[ar,ae,af,ab,rc]
 ring
theorem dimension {I:Type*} [DecidableEq I] [Fintype I] (domain:Fintype.card I=2097152)
  (q:ℕ) (hq:q=1∨q=2) (E F B:Finset I)
  (ef:Disjoint E F) (eb:Disjoint E B) (fb:Disjoint F B)
  (half:ℕ) (halves:F.card=2*half)
  (charge:(E.card+half+3*B.card=255600)∨(E.card=0∧half=0∧B.card=85200)):
  Fintype.card (OrdRows (primary E F B) q (seedG q))+
   (∑ i∈E∪F,tailCost (seedG q) dG (120*q) (degreeCap E i) (tailDepth E i)) <
    Fintype.card (B6407GradedTailSource.Columns 1048575 q WG (seedG q) dG):=by
 rw[source_size,primary_fee domain q E F B ef eb fb,Finset.sum_union ef]
 have ae:(∑ i∈E,tailCost (seedG q) dG (120*q) (degreeCap E i) (tailDepth E i))=
   E.card*tailFeeG q:=by
  rw[show E.card*tailFeeG q=∑ _i∈E,tailFeeG q by simp[nsmul_eq_mul]]
  apply Finset.sum_congr rfl
  intro i hi
  simpa [degreeCap,tailDepth,hi] using original_fee q
 have af:(∑ i∈F,tailCost (seedG q) dG (120*q) (degreeCap E i) (tailDepth E i))=
   F.card*tailCost (seedG q) dG (120*q) 4 800:=by
  rw[show F.card*tailCost (seedG q) dG (120*q) 4 800=
   ∑ _i∈F,tailCost (seedG q) dG (120*q) 4 800 by simp[nsmul_eq_mul]]
  apply Finset.sum_congr rfl
  intro i hi
  have ne:i∉E:=fun he=> Finset.disjoint_left.mp ef he hi
  simp[degreeCap,tailDepth,ne]
 rw[ae,af]
 have full:E.card+F.card+B.card≤2097152:=by
  have t:=(Finset.card_le_univ ((E∪F)∪B))
  rw[Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨eb,fb⟩),
   Finset.card_union_of_disjoint ef,domain] at t
  exact t
 have orig:=surplusG q (E.card+half) B.card hq (by omega)
  (charge.imp (fun h=> by omega) (fun ⟨he,hh,hb⟩=> ⟨by omega,hb⟩))
 have paired:=Nat.mul_le_mul_left half (paired_cost q hq)
 have rest:2097152-(E.card+half)-B.card=(2097152-E.card-F.card-B.card)+half:=by omega
 rw[rest] at orig
 simp only[halves]
 rw[halves] at orig
 apply lt_of_le_of_lt ?_ orig
 nlinarith only[paired]
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params
open B6401ContactKerD B6401QuotInterp B6402MixedDegree B6402HardFactor B6407NativeLabelAssembly
open B6407HybridP64 (A)
open B6407HybridP64 (BadOn6407 linePow eval_linePow)
open B6407GroupedTail B6407LabelFibre
open B6407GradedTailBox (InBox)
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
noncomputable def twiceCharge {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(B6407LabelAlphabet.exceptions f).card+(B6407BetaMarked.finiteOnes f).card +
  6*(B6407LabelAlphabet.forced f).card
abbrev ticketPrice (q:ℕ):ℕ:=6130900000000000000*q
private def witnessGT (q:ℕ):B6407IntFarkas.CapWitness:=
 if q=1 then ⟨true,1560,10568471675,100,83,428802,16019822730,26586197253,0,0⟩ else ⟨true,1560,10568471675,100,83,428802,16019822730,45163563214,0,0⟩
private theorem priced (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 5450 dG WG 408960000 q (seedG q) (ticketPrice q) (witnessGT q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
theorem labels_of_large_charge {u₀ u₁:I→ K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (height:mixed q f.F≤120*q) (big:511200≤ twiceCharge f)
  (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤ wY)
  (van: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (many: ∀ z∈S,A≤(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  S.card≤6140000000000000000*q:=by
 classical
 obtain ⟨E,F,B,half,sE,sF,sB,cF,charge⟩:=
  select (B6407LabelAlphabet.exceptions f) (B6407BetaMarked.finiteOnes f)
   (B6407LabelAlphabet.forced f) big
 have two (i:I) (hi:i∈E):f.k i=2:=(Finset.mem_filter.mp (sE hi)).2.1
 have eex (i:I) (hi:i∈E):exceptional f i:=(Finset.mem_filter.mp (sE hi)).2.2
 have one (i:I) (hi:i∈F):f.k i=1∧exceptional f i:=by
  have p:=sF hi
  change i∈Finset.univ.filter (fun j=> f.k j=1∧exceptional f j) at p
  exact (Finset.mem_filter.mp p).2
 have three (i:I) (hi:i∈B):f.k i=3:=(Finset.mem_filter.mp (sB hi)).2
 have bex (i:I) (hi:i∈B):exceptional f i:=order_three_exceptional f i (three i hi)
 have ef:Disjoint E F:=Finset.disjoint_left.mpr fun i e h=>
  (by decide:(2:ℕ)≠1) ((two i e).symm.trans (one i h).1)
 have eb:Disjoint E B:=Finset.disjoint_left.mpr fun i e h=>
  (by decide:(2:ℕ)≠3) ((two i e).symm.trans (three i h))
 have fb:Disjoint F B:=Finset.disjoint_left.mpr fun i e h=>
  (by decide:(1:ℕ)≠3) ((one i e).1.symm.trans (three i h))
 let tails:=E∪F
 have tex (i:I) (hi:i∈tails):exceptional f i:=
  (Finset.mem_union.mp hi).elim (eex i) (fun h=> (one i h).2)
 choose tail tdegree tlead tform twitness using fun i:tails=> ordinate_alternative f i.1 (tex i.1 i.2)
 let Tfun (i:I):Polynomial K[X]:=if h:i∈tails then tail ⟨i,h⟩ else 1
 have lookup (i:I) (h:i∈tails):Tfun i=tail ⟨i,h⟩:=dite_eq_left h
 have tn (i:I) (hi:i∈tails):Tfun i≠0:=by
  rw[lookup i hi]
  apply leadingCoeff_ne_zero.mp
  rw[tlead ⟨i,hi⟩]
  exact leading_ne f i (tex i hi)
 have tb (i:I) (hi:i∈tails):InBox (Tfun i) (degreeCap E i) (120*q):=by
  rw[lookup i hi]
  refine ⟨?_,tail_seed_cap f i height (tex i hi) _ (tform ⟨i,hi⟩)⟩
  by_cases e:i∈E
  ·simpa [degreeCap,e,two i e] using tdegree ⟨i,hi⟩
  ·have ff:i∈F:=(Finset.mem_union.mp hi).resolve_left e
   simpa [degreeCap,e,(one i ff).1] using tdegree ⟨i,hi⟩
 have seedRoom:q*dG≤ seedG q:=Nat.mul_le_mul_left q (by decide:dG≤382000000) |>.trans_eq (Nat.mul_comm q 382000000)
 have width (i:I) (_:i∈tails):degreeCap E i*tailDepth E i≤ dG:=by
  unfold degreeCap tailDepth
  split_ifs<;>decide
 have heightRoom (i:I) (_:i∈tails):120*q*tailDepth E i≤ seedG q:=by
  unfold tailDepth
  rcases hq with rfl|rfl<;>split_ifs<;>decide +kernel
 have fee:=dimension BinaryLargeGap.index_card q hq E F B ef eb fb half cF charge
 obtain ⟨G,Gn,Gd,Gz,Gspace,Gwt,Gord,Gjet⟩:=
  interpolate BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (B6407HybridP64.linePow_natDegree_le _ _ _) (primary E F B) tails Tfun
   (degreeCap E) (tailDepth E) tn tb (by decide:1048575*dG≤ WG) seedRoom width heightRoom fee
 let sites:=tails∪B
 let Sbad:=sites.biUnion fun i=> S.filter fun z=> (leading f i).eval z=0
 let good:=S\Sbad
 have Sbad_count:Sbad.card≤511200*(120*q):=by
  have site (i:I) (hi:i∈sites):exceptional f i:=
   (Finset.mem_union.mp hi).elim (tex i) (bex i)
  have bound:=seed_union_bound f height sites site S
  have c:=(Finset.card_union_le tails B).trans (Nat.add_le_add_right (Finset.card_union_le E F) _)
  have d:sites.card≤511200:=c.trans (by rcases charge with h | ⟨he,hh,hb⟩<;>omega)
  exact bound.trans (Nat.mul_le_mul_right _ d)
 have back {z:K} (h:z∈good):z∈S:=(Finset.mem_sdiff.mp h).1
 have safe (z:K) (h:z∈good) (i:I) (hi:i∈sites):(leading f i).eval z≠0:=by
  intro hz
  exact (Finset.mem_sdiff.mp h).2 (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨back h,hz⟩⟩)
 have fit (z:K) (hz:z∈S) (i:I):
   i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
  rw[eval_linePow]
  exact agree z hz i
 have tailLoad:1600*255600≤(∑ i∈tails,tailDepth E i)+4800*B.card:=by
  change 1600*255600≤(∑ i∈E∪F,tailDepth E i)+4800*B.card
  rw[Finset.sum_union ef]
  have ee:(∑ i∈E,tailDepth E i)=1600*E.card:=by
   rw[show 1600*E.card=∑ _i∈E,1600 by simp[nsmul_eq_mul,Nat.mul_comm]]
   exact Finset.sum_congr rfl fun i h=> by simp[tailDepth,h]
  have ff:(∑ i∈F,tailDepth E i)=800*F.card:=by
   rw[show 800*F.card=∑ _i∈F,800 by simp[nsmul_eq_mul,Nat.mul_comm]]
   apply Finset.sum_congr rfl
   intro i hi
   have n:i∉E:=fun h=> Finset.disjoint_left.mp ef h hi
   simp[tailDepth,n]
  rw[ee,ff]
  clear * - charge cF
  rcases charge with h | ⟨he,hh,hb⟩<;>omega
 have roots (z:K) (hz:z∈good):BCHKSSubstitutionVanish.triEval G z (P z)=0:=by
  have bfit:B⊆Az z:=by
   intro i hi
   apply (fit z (back hz) i).mpr
   rw[eval_linePow]
   exact order_three_fits f i (three i hi) z (safe z hz i (Finset.mem_union_right _ hi))
    (P z) (van z (back hz))
  have miss (i:I) (hi:i∈tails) (no:i∉Az z):
    ((Tfun i).map (evalRingHom z)).eval ((P z).eval (BinaryIRSProfile.domain i)-(linePow u₀ u₁ q i).eval z)=0:=by
   rw[lookup i hi,eval_linePow]
   rcases (twitness ⟨i,hi⟩ z (safe z hz i (Finset.mem_union_left _ hi))).2 (P z) (van z (back hz)) with matchFit|bad
   ·exact False.elim (no ((fit z (back hz) i).mpr (by rw[eval_linePow];exact matchFit)))
   ·exact bad
  have load:WG< mG*(Az z).card+(∑ i∈tails,tailDepth E i)+4800*B.card:=by
   have n:A≤(Az z).card:=many z (back hz)
   rw[add_assoc]
   exact (by decide:WG< mG*A+1600*255600).trans_le
    (Nat.add_le_add (Nat.mul_le_mul_left mG n) tailLoad)
  exact capture BinaryIRSProfile.domain (linePow u₀ u₁ q) G z (P z)
   mG 4800 WG (Az z) tails B bfit Tfun (tailDepth E)
   (fun i hi=> (fit z (back hz) i).mp hi) Gord Gjet miss (Gspace z (P z) (deg z (back hz))) load
 have deficit (z:K) (hz:z∈good):
   (P64Caps.Weighted.weightedSupportDegree G wY:ℤ)-
    (∑ i∈Az z,(P64LineOrder.lineOrd G (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
    2*(5450:ℤ)*((Az z).card-1477460)≤408960000:=by
  have lo_each (i:I) (_:i∈Az z):(10900:ℤ)≤(P64LineOrder.lineOrd G (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ):=by
   have h1:mG≤ primary E F B i:=by unfold primary;omega
   have h2:=(P64LineOrder.ordGE_iff Gn (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) (primary E F B i)).mp (Gord i)
   exact_mod_cast h1.trans h2
  have hsum:(Az z).card*(10900:ℤ)≤∑ i∈Az z,(P64LineOrder.lineOrd G (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ):=by
   calc
    (Az z).card*(10900:ℤ)=∑ _i∈Az z,(10900:ℤ):=by simp
    _≤_:=Finset.sum_le_sum lo_each
  have hwt:(P64Caps.Weighted.weightedSupportDegree G wY:ℤ)≤(16513273999:ℤ):=by exact_mod_cast Gwt
  exact Int.not_lt.mp fun ζ=>ProximityPrize.SubmissionBinaryLower.FQC.f3 ProximityPrize.SubmissionBinaryLower.fzk0 0 ⟨ζ,hsum,hwt,trivial⟩
 have covered:S⊆good∪Sbad:=by
  intro z hz
  by_cases hb:z∈Sbad
  ·exact Finset.mem_union_right _ hb
  ·exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz,hb⟩)
 have pay:=B6407CapSound.priced_labels u₀ u₁ 5450 dG (seedG q) WG 408960000 q
  (ticketPrice q) (witnessGT q) hq (priced q hq) G Gn Gwt Gd Gz good P Az
  (fun z hz=> deg z (back hz)) roots (fun z hz=> many z (back hz))
  (fun z hz=> agree z (back hz)) (fun z hz=> bad z (back hz)) deficit
 have goodBound:good.card≤ ticketPrice q:=by exact_mod_cast pay
 have bound:=(Finset.card_le_card covered).trans
  ((Finset.card_union_le _ _).trans (Nat.add_le_add goodBound Sbad_count))
 unfold ticketPrice at bound
 omega
theorem labels_or_small {u₀ u₁:I→ K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (height:mixed q f.F≤120*q)
  (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤ wY)
  (van: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (many: ∀ z∈S,A≤(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  S.card≤6140000000000000000*q∨twiceCharge f≤511199:=by
 by_cases large:511200≤ twiceCharge f
 ·exact Or.inl (labels_of_large_charge hq f height large S P Az deg van many agree bad)
 ·exact Or.inr (by omega)
end
end ProximityPrize.SubmissionBinaryLower.B6410GroupedAlphabet
end Batch68GradedTail6410
