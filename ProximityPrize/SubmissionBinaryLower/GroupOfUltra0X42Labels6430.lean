import ProximityPrize.SubmissionBinaryLower.HighFactor6410
import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432

set_option Elab.async false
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
  S.card≤19020∨239280≤f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1:=by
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
 have z3:1477860≤D.Az.card:=D.hAz_card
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
def sourceWeight (t v profile:ℕ):ℕ:=3979011839+957*v-204*t-204*min 8300 (3*(profile-449300)/10)
noncomputable def orderCount (k:I→ℕ) (j:ℕ):ℕ:=
 (Finset.univ.filter fun i=> k i=j).card
theorem sourceWeight_cast (t v profile:ℕ) (ht:t≤629145):
  (sourceWeight t v profile:ℤ)=3979011839-204*((min 8300 (3*(profile-449300)/10):ℕ):ℤ)-204*(t:ℤ)+957*(v:ℤ):=by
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
namespace Near63
private theorem source_early:
  affineMoments 1048575 408 3677 409 =
   ![83845,22805840,0,23913622275080,7323546821743250,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem source_full:
  affineMoments 1048575 408 3677 3677 =
   ![1418823,2749499222,0,2883055863303554,7092946531642057334,0,0,0]:=by
 apply extendPairReceipt 1048575 408 3677 409 1634 0 408 0 409 0 0 (by decide) _ _ source_early
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem source_moments:
  moments 1048575 408 3677 =
   (1418823,2749499222,2883055863303554,7092946531642057334):=by
 rw[moments_eq_affineMoments,source_full]
 rfl
private theorem cofactor_early:
  affineMoments 1048575 407 3672 408 =
   ![83436,22638968,0,23738644551116,7252155910365938,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactor_full:
  affineMoments 1048575 407 3672 3672 =
   ![1413516,2735337944,0,2868206702971148,7046762118455593490,0,0,0]:=by
 apply extendPairReceipt 1048575 407 3672 408 1632 0 407 0 408 0 0 (by decide) _ _ cofactor_early
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactor_moments:
  moments 1048575 407 3672 =
   (1413516,2735337944,2868206702971148,7046762118455593490):=by
 rw[moments_eq_affineMoments,cofactor_full]
 rfl
private def sourceDimension (q T:ℕ) (W:ℤ):ℤ:=
 (W+1)*(((T:ℤ)+1)*1418823-q*2749499222) -
  (((T:ℤ)+1)*2883055863303554-q*7092946531642057334)
private def cofactorDimension (q T H:ℕ) (W WF:ℤ):ℤ:=
 (W-WF+2)*(((T:ℤ)-H+1)*1413516-q*2735337944) -
  (((T:ℤ)-H+1)*2868206702971148-q*7046762118455593490)
private def margin (q H:ℕ) (W WF n₀ n₁ v:ℤ):ℤ:=
 let T:=8700000*q
 sourceDimension q T W-cofactorDimension q T H W WF-2*groupedCost q T H n₀ n₁ v
private theorem endpoint_positive (q:ℕ) (hq:q=1∨q=2) (upper:Bool)
  (t n₀ n₁ v:ℕ) (hvCap:v≤79200) (lower:0≤t) (gap:449300+0*v≤t+4*n₀+2*n₁):
  0 < margin q ((if upper then 42 else 0)*q)
   ((3979011839-204*((min 8300 (3*((t+4*n₀+2*n₁)-449300)/10):ℕ):ℤ))-204*(t:ℤ)+957*(v:ℤ)) ((t:ℤ)+5242874) n₀ n₁ v:=by
 have hl:(0:ℤ)≤(t:ℤ):=by exact_mod_cast lower
 have hg:449300+0*(v:ℤ)≤(t:ℤ)+4*(n₀:ℤ)+2*(n₁:ℤ):=by
  exact_mod_cast gap
 have hn₀:0≤(n₀:ℤ):=by positivity
 have hn₁:0≤(n₁:ℤ):=by positivity
 have hv:0≤(v:ℤ):=by positivity
 have vhigh:(v:ℤ)≤79200:=by exact_mod_cast hvCap
 have band: 5*(3979011839-204*((min 8300 (3*((t+4*n₀+2*n₁)-449300)/10):ℕ):ℤ))≥
   5*3979011839-306*((t:ℤ)+4*n₀+2*n₁-449300):=by omega
 have minBand: (3977318639:ℤ)≤3979011839-204*((min 8300 (3*((t+4*n₀+2*n₁)-449300)/10):ℕ):ℤ):=by omega
 generalize (3979011839-204*((min 8300 (3*((t+4*n₀+2*n₁)-449300)/10):ℕ):ℤ))=W at band minBand ⊢
 rcases hq with rfl | rfl<;>cases upper <;>
  norm_num[margin,sourceDimension,cofactorDimension,groupedCost,localCost,depth,
   source_rank0.1,source_rank0.2,source_rank1.1,source_rank1.2,source_rank2.1,
   source_rank2.2,source_rank3.1,source_rank3.2,cofactor_rank0.1,cofactor_rank0.2,
   cofactor_rank1.1,cofactor_rank1.2,cofactor_rank2.1,cofactor_rank2.2,
   cofactor_rank3.1,cofactor_rank3.2] <;>
  linarith only[hl,hg,hn₀,hn₁,hv,vhigh,band,minBand]
private theorem margin_positive (q H:ℕ) (hq:q=1∨q=2) (height:H≤42*q)
  (t n₀ n₁ v:ℕ) (ht:t≤629145) (hvCap:v≤79200) (lower:0≤t) (gap:449300+0*v≤t+4*n₀+2*n₁):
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
private theorem source_linear (W q T:ℕ) (hW:1048575*3676≤W) (r:q*3676≤T+1):
  (linearDimension 1048575 W 408 q T 3676 1:ℤ)=sourceDimension q T W:=by
 have h:=dimension_eq_moments 1048575 W 408 q T 3676 1 (by decide) (by decide) hW r
 dsimp only at h
 rw[source_moments] at h
 dsimp only at h
 zify at h
 unfold sourceDimension
 linear_combination h
private theorem cofactor_linear (W WF q T H:ℕ) (hWF:WF≤W) (hT:H≤T)
  (hW:1048575*3671≤W-WF) (r:q*3671≤T-H+1):
  (linearDimension 1048575 (W-WF) 407 q (T-H) 3671 2:ℤ) =
   cofactorDimension q T H W WF:=by
 have h:=dimension_eq_moments 1048575 (W-WF) 407 q (T-H) 3671 2
  (by decide) (by decide) hW r
 dsimp only at h
 rw[cofactor_moments] at h
 dsimp only at h
 zify [hWF,hT] at h
 unfold cofactorDimension
 linear_combination h
theorem slot_surplus (q H WF:ℕ) (hq:q=1∨q=2) (height:H≤42*q)
  (lo:5242874≤WF) (hl:5242874≤WF) (hi:WF<5742874) (k:I→ℕ) (cap: ∀ i,k i≤3)
  (hvCap:orderCount k 3≤79200)
  (gap:449300+0*orderCount k 3≤WF-5242874+4*orderCount k 0+2*orderCount k 1):
  let W:=sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)
  let T:=8700000*q
  (∑ i,Fintype.card (Seeds (depth (k i)) 408 q T)) +
    Fintype.card (TotalSlots wY (W-WF) 407 q (T-H) 3671) <
   Fintype.card (TotalSlots wY W 408 q T 3676) +
    ∑ i,Fintype.card (Seeds (depth (k i)-k i) 407 q (T-H)):=by
 dsimp only
 let W:=sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)
 let T:=8700000*q
 change (∑ i,Fintype.card (Seeds (depth (k i)) 408 q T)) +
   Fintype.card (TotalSlots wY (W-WF) 407 q (T-H) 3671) <
  Fintype.card (TotalSlots wY W 408 q T 3676) +
   ∑ i,Fintype.card (Seeds (depth (k i)-k i) 407 q (T-H))
 have hT:H≤T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have hsW:1048575*3676≤W:=by dsimp[W,sourceWeight];omega
 have hcW:1048575*3671≤W-WF:=by dsimp[W,sourceWeight];omega
 have hWF:WF≤W:=by omega
 have hsT:q*3676≤T+1:=by unfold T;rcases hq with rfl | rfl<;>decide
 have hcT:q*3671≤T-H+1:=by unfold T;rcases hq with rfl | rfl<;>omega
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
 have low:=(linearDimension_bounds 1048575 W 408 q T 3676 (by decide) hsW).1
 have high:=(linearDimension_bounds 1048575 (W-WF) 407 q (T-H) 3671 (by decide) hcW).2
 have hp:=margin_positive q H hq height (WF-5242874) (orderCount k 0) (orderCount k 1)
  (orderCount k 3) (by omega) hvCap (by omega) gap
 rw[Nat.sub_add_cancel lo] at hp
 change 0 < margin q H W WF (orderCount k 0) (orderCount k 1) (orderCount k 3) at hp
 have hlin:(linearDimension 1048575 (W-WF) 407 q (T-H) 3671 2:ℤ) +
   2*(∑ i,localCost q T H (k i))<(linearDimension 1048575 W 408 q T 3676 1:ℤ):=by
  rw[source_linear W q T hsW hsT,cofactor_linear W WF q T H hWF hT hcW hcT,
   grouped_cost q T H k cap]
  unfold margin at hp
  dsimp only[T]
  linarith only[hp]
 simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
 change (∑ i,Fintype.card (Seeds (depth (k i)) 408 q T)) +
   Fintype.card (TotalSlots 1048575 (W-WF) 407 q (T-H) 3671) <
  Fintype.card (TotalSlots 1048575 W 408 q T 3676) +
   ∑ i,Fintype.card (Seeds (depth (k i)-k i) 407 q (T-H))
 omega
end Near63
namespace Low35
private theorem source_early:
  affineMoments 1048575 408 3671 409 =
   ![83845,22805840,0,23913622275080,7323546821743250,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem source_full:
  affineMoments 1048575 408 3671 3671 =
   ![1416372,2740495472,0,2873614756646696,7058264613064179158,0,0,0]:=by
 apply extendPairReceipt 1048575 408 3671 409 1631 0 408 0 409 0 0 (by decide) _ _ source_early
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem source_moments:
  moments 1048575 408 3671 =
   (1416372,2740495472,2873614756646696,7058264613064179158):=by
 rw[moments_eq_affineMoments,source_full]
 rfl
private theorem cofactor_early:
  affineMoments 1048575 407 3666 408 =
   ![83436,22638968,0,23738644551116,7252155910365938,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactor_full:
  affineMoments 1048575 407 3666 3666 =
   ![1411071,2726368460,0,2858801526782795,7012259216360924570,0,0,0]:=by
 apply extendPairReceipt 1048575 407 3666 408 1629 0 407 0 408 0 0 (by decide) _ _ cofactor_early
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactor_moments:
  moments 1048575 407 3666 =
   (1411071,2726368460,2858801526782795,7012259216360924570):=by
 rw[moments_eq_affineMoments,cofactor_full]
 rfl
private def sourceDimension (q T:ℕ) (W:ℤ):ℤ:=
 (W+1)*(((T:ℤ)+1)*1416372-q*2740495472) -
  (((T:ℤ)+1)*2873614756646696-q*7058264613064179158)
private def cofactorDimension (q T H:ℕ) (W WF:ℤ):ℤ:=
 (W-WF+2)*(((T:ℤ)-H+1)*1411071-q*2726368460) -
  (((T:ℤ)-H+1)*2858801526782795-q*7012259216360924570)
private def margin (q H:ℕ) (W WF n₀ n₁ v:ℤ):ℤ:=
 let T:=8700000*q
 sourceDimension q T W-cofactorDimension q T H W WF-2*groupedCost q T H n₀ n₁ v
private theorem endpoint_positive (q:ℕ) (hq:q=1∨q=2) (upper:Bool)
  (t n₀ n₁ v:ℕ) (hvCap:v≤79200) (lower:500000≤t) (gap:449300+0*v≤t+4*n₀+2*n₁):
  0 < margin q ((if upper then 42 else 0)*q)
   ((3979011839-204*((min 8300 (3*((t+4*n₀+2*n₁)-449300)/10):ℕ):ℤ))-204*(t:ℤ)+957*(v:ℤ)) ((t:ℤ)+5242874) n₀ n₁ v:=by
 have hl:(500000:ℤ)≤(t:ℤ):=by exact_mod_cast lower
 have hg:449300+0*(v:ℤ)≤(t:ℤ)+4*(n₀:ℤ)+2*(n₁:ℤ):=by
  exact_mod_cast gap
 have hn₀:0≤(n₀:ℤ):=by positivity
 have hn₁:0≤(n₁:ℤ):=by positivity
 have hv:0≤(v:ℤ):=by positivity
 have vhigh:(v:ℤ)≤79200:=by exact_mod_cast hvCap
 have band: 5*(3979011839-204*((min 8300 (3*((t+4*n₀+2*n₁)-449300)/10):ℕ):ℤ))≥
   5*3979011839-306*((t:ℤ)+4*n₀+2*n₁-449300):=by omega
 have minBand: (3977318639:ℤ)≤3979011839-204*((min 8300 (3*((t+4*n₀+2*n₁)-449300)/10):ℕ):ℤ):=by omega
 generalize (3979011839-204*((min 8300 (3*((t+4*n₀+2*n₁)-449300)/10):ℕ):ℤ))=W at band minBand ⊢
 rcases hq with rfl | rfl<;>cases upper <;>
  norm_num[margin,sourceDimension,cofactorDimension,groupedCost,localCost,depth,
   source_rank0.1,source_rank0.2,source_rank1.1,source_rank1.2,source_rank2.1,
   source_rank2.2,source_rank3.1,source_rank3.2,cofactor_rank0.1,cofactor_rank0.2,
   cofactor_rank1.1,cofactor_rank1.2,cofactor_rank2.1,cofactor_rank2.2,
   cofactor_rank3.1,cofactor_rank3.2] <;>
  linarith only[hl,hg,hn₀,hn₁,hv,vhigh,band,minBand]
private theorem margin_positive (q H:ℕ) (hq:q=1∨q=2) (height:H≤42*q)
  (t n₀ n₁ v:ℕ) (ht:t≤629145) (hvCap:v≤79200) (lower:500000≤t) (gap:449300+0*v≤t+4*n₀+2*n₁):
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
private theorem source_linear (W q T:ℕ) (hW:1048575*3670≤W) (r:q*3670≤T+1):
  (linearDimension 1048575 W 408 q T 3670 1:ℤ)=sourceDimension q T W:=by
 have h:=dimension_eq_moments 1048575 W 408 q T 3670 1 (by decide) (by decide) hW r
 dsimp only at h
 rw[source_moments] at h
 dsimp only at h
 zify at h
 unfold sourceDimension
 linear_combination h
private theorem cofactor_linear (W WF q T H:ℕ) (hWF:WF≤W) (hT:H≤T)
  (hW:1048575*3665≤W-WF) (r:q*3665≤T-H+1):
  (linearDimension 1048575 (W-WF) 407 q (T-H) 3665 2:ℤ) =
   cofactorDimension q T H W WF:=by
 have h:=dimension_eq_moments 1048575 (W-WF) 407 q (T-H) 3665 2
  (by decide) (by decide) hW r
 dsimp only at h
 rw[cofactor_moments] at h
 dsimp only at h
 zify [hWF,hT] at h
 unfold cofactorDimension
 linear_combination h
theorem slot_surplus (q H WF:ℕ) (hq:q=1∨q=2) (height:H≤42*q)
  (lo:5242874≤WF) (hl:5742874≤WF) (hi:WF<5872020) (k:I→ℕ) (cap: ∀ i,k i≤3)
  (hvCap:orderCount k 3≤79200)
  (gap:449300+0*orderCount k 3≤WF-5242874+4*orderCount k 0+2*orderCount k 1):
  let W:=sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)
  let T:=8700000*q
  (∑ i,Fintype.card (Seeds (depth (k i)) 408 q T)) +
    Fintype.card (TotalSlots wY (W-WF) 407 q (T-H) 3665) <
   Fintype.card (TotalSlots wY W 408 q T 3670) +
    ∑ i,Fintype.card (Seeds (depth (k i)-k i) 407 q (T-H)):=by
 dsimp only
 let W:=sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)
 let T:=8700000*q
 change (∑ i,Fintype.card (Seeds (depth (k i)) 408 q T)) +
   Fintype.card (TotalSlots wY (W-WF) 407 q (T-H) 3665) <
  Fintype.card (TotalSlots wY W 408 q T 3670) +
   ∑ i,Fintype.card (Seeds (depth (k i)-k i) 407 q (T-H))
 have hT:H≤T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have hsW:1048575*3670≤W:=by dsimp[W,sourceWeight];omega
 have hcW:1048575*3665≤W-WF:=by dsimp[W,sourceWeight];omega
 have hWF:WF≤W:=by omega
 have hsT:q*3670≤T+1:=by unfold T;rcases hq with rfl | rfl<;>decide
 have hcT:q*3665≤T-H+1:=by unfold T;rcases hq with rfl | rfl<;>omega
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
 have low:=(linearDimension_bounds 1048575 W 408 q T 3670 (by decide) hsW).1
 have high:=(linearDimension_bounds 1048575 (W-WF) 407 q (T-H) 3665 (by decide) hcW).2
 have hp:=margin_positive q H hq height (WF-5242874) (orderCount k 0) (orderCount k 1)
  (orderCount k 3) (by omega) hvCap (by omega) gap
 rw[Nat.sub_add_cancel lo] at hp
 change 0 < margin q H W WF (orderCount k 0) (orderCount k 1) (orderCount k 3) at hp
 have hlin:(linearDimension 1048575 (W-WF) 407 q (T-H) 3665 2:ℤ) +
   2*(∑ i,localCost q T H (k i))<(linearDimension 1048575 W 408 q T 3670 1:ℤ):=by
  rw[source_linear W q T hsW hsT,cofactor_linear W WF q T H hWF hT hcW hcT,
   grouped_cost q T H k cap]
  unfold margin at hp
  dsimp only[T]
  linarith only[hp]
 simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
 change (∑ i,Fintype.card (Seeds (depth (k i)) 408 q T)) +
   Fintype.card (TotalSlots 1048575 (W-WF) 407 q (T-H) 3665) <
  Fintype.card (TotalSlots 1048575 W 408 q T 3670) +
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
  (Az:Finset I) (many:1477860≤Az.card) (forced: ∀ i,k i=3→i∈Az)
  (gap:((53500-((min 8300 (3*(((WF-5242874+4*orderCount k 0+2*orderCount k 1))-449300)/10):ℕ):ℤ)-(orderCount k 3:ℤ)/204)-(orderCount k 3:ℤ)/3)-((Az.card-1477860:ℕ):ℤ)≤G_val WF k Az):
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
theorem weight_cap (WF v W:ℕ) {profile:ℕ} (hi:WF<5872020) (hv:v≤79200)
  (hW:W≤sourceWeight (WF-5242874) v profile+408*(WF-(wY-1))):
  W≤5899808219:=by
 change W≤sourceWeight (WF-5242874) v profile+408*(WF-1048574) at hW
 unfold sourceWeight at hW
 omega
theorem deficit (WF W:ℕ) (lo:5242874≤WF) (hi:WF<5872020)
  (k:I→ℕ) (Az:Finset I) (ord:I→ℕ)
  (hW:W≤sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)+408*(WF-(wY-1)))
  (hord:3264*(Az.card:ℤ)+204*(∑ i∈Az,charge (k i))+1026*(orderCount k 3:ℤ) ≤
   ∑ i∈Az,(ord i:ℤ)):
  (W:ℤ)-(∑ i∈Az,(ord i:ℤ))+2*(1632:ℤ)*((Az.card:ℤ)-1477860) ≤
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
 degree:Q.natDegree≤5308
 seed: ∀ j a,((Q.coeff j).coeff a).natDegree≤8717136*q
 spatial:weightedSupportDegree Q wY ≤
  sourceWeight (f.WF-5242874) (orderCount f.k 3) (f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)+408*(f.WF-(wY-1))
 order: ∀ i,resultantOrder (depth (f.k i)) (f.k i) 408 ≤
  lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
 roots: ∀ (z:K) (P:K[X]) (Az:Finset I),P.natDegree≤wY →
  evalContact (evalZContact f.F z) P=0 →
  (∀ i,i∈Az↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
  1477860≤Az.card→(∀ i,f.k i=3→i∈Az) →
  ((53500-((min 8300 (3*(((f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1))-449300)/10):ℕ):ℤ)-(orderCount f.k 3:ℤ)/204)-(orderCount f.k 3:ℤ)/3)-((Az.card-1477860:ℕ):ℤ)≤G_val f.WF f.k Az→triEval Q z P=0
private theorem near_capture63 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (lo:5242874≤f.WF) (hi:f.WF<5872020) (hl:5242874≤f.WF) (band:f.WF<5742874)
  (height:mixed q f.F≤42*q) (hvCap:orderCount f.k 3≤79200)
  (profile:449300+0*orderCount f.k 3 ≤
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1):
  ∃ Q,Capture f Q:=by
 let H:=mixed q f.F
 let T:=8700000*q
 let W:=sourceWeight (f.WF-5242874) (orderCount f.k 3) (f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)
 let m:=fun i=> depth (f.k i)
 let JB:=W/(wY-1)
 have hT:H≤T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have excess:=Near63.slot_surplus q H f.WF hq height lo hl band f.k (model_order_cap f) hvCap profile
 change (∑ i,Fintype.card (Seeds (m i) 408 q T)) +
   Fintype.card (TotalSlots wY (W-f.WF) 407 q (T-H) 3671) <
  Fintype.card (TotalSlots wY W 408 q T 3676) +
   ∑ i,Fintype.card (Seeds (m i-f.k i) 407 q (T-H)) at excess
 have exRows:Fintype.card (ExceptionalRows Empty 408 JB T H Empty.elim)=0:=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
 have exCols:
   Fintype.card (ExceptionalColumns Empty 408 JB T H Empty.elim Empty.elim)=0:=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
 have surplus:
   (∑ i,Fintype.card (Seeds (m i) 408 q T)) +
    (∑ r:Empty,Fintype.card (B6402RegularSystem.Tests (m (r.elim:I))
     408 (r.elim:ℕ) 3676 (T+408*H))) +
    Fintype.card (ExceptionalRows Empty 408 JB T H Empty.elim) +
    Fintype.card (TotalSlots wY (W-wdeg wY f.F) 407 q (T-mixed q f.F) 3671) <
   Fintype.card (TotalSlots wY W 408 q T 3676) +
    (∑ i,Fintype.card (Seeds (m i-f.k i) 407 q (T-H))) +
    Fintype.card (ExceptionalColumns Empty 408 JB T H Empty.elim Empty.elim):=by
  rw[exRows,exCols,f.fw]
  simpa only [Finset.sum_empty,Finset.univ_eq_empty,add_zero] using excess
 obtain ⟨u,v,proper,total,primary,regular,_⟩:=
  B6407MixedTotal.interpolate (w:=wY) (W:=W) (WF:=f.WF)
   (s:=408) (q:=q) (T:=T) (H:=H) (J:=3676) (JB:=JB)
   (by decide) (by decide) hT (le_refl JB)
   BinaryIRSProfile.domain (linePow u₀ u₁ q) (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
   f.k m (Empty.elim:Empty→I) (Empty.elim:Empty→I) Empty.elim Empty.elim
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.lifted
   (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.degree f.ord f.exactOrd
   Empty.elim Empty.elim Empty.elim (fun r=> r.elim) (fun r=> r.elim)
   (fun r=> r.elim) (fun r=> r.elim) surplus
 have resultDegree:=B6407MixedTotal.resultant_ordinate_cap f.F (source q T u) 408 3676
  (f.degree 0) f.quartic.le total
 obtain ⟨Q,E,nonzero,degree,ecard,seed,spatial,order,root⟩:=
  cleared_from_solution
   (w:=wY) (W:=W) (WF:=f.WF) (s:=408) (q:=q) (T:=T) (H:=H)
   (J:=3676) (by decide) (by decide)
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
 have hseed:T+408*H≤8717136*q:=by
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
private theorem far_capture63 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (lo:5242874≤f.WF) (hi:f.WF<5872020) (hl:5742874≤f.WF) (band:f.WF<5872020)
  (height:mixed q f.F≤42*q) (hvCap:orderCount f.k 3≤79200)
  (profile:449300+0*orderCount f.k 3 ≤
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1):
  ∃ Q,Capture f Q:=by
 let H:=mixed q f.F
 let T:=8700000*q
 let W:=sourceWeight (f.WF-5242874) (orderCount f.k 3) (f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)
 let m:=fun i=> depth (f.k i)
 let JB:=W/(wY-1)
 have hT:H≤T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have excess:=Low35.slot_surplus q H f.WF hq height lo hl band f.k (model_order_cap f) hvCap profile
 change (∑ i,Fintype.card (Seeds (m i) 408 q T)) +
   Fintype.card (TotalSlots wY (W-f.WF) 407 q (T-H) 3665) <
  Fintype.card (TotalSlots wY W 408 q T 3670) +
   ∑ i,Fintype.card (Seeds (m i-f.k i) 407 q (T-H)) at excess
 have exRows:Fintype.card (ExceptionalRows Empty 408 JB T H Empty.elim)=0:=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
 have exCols:
   Fintype.card (ExceptionalColumns Empty 408 JB T H Empty.elim Empty.elim)=0:=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
 have surplus:
   (∑ i,Fintype.card (Seeds (m i) 408 q T)) +
    (∑ r:Empty,Fintype.card (B6402RegularSystem.Tests (m (r.elim:I))
     408 (r.elim:ℕ) 3670 (T+408*H))) +
    Fintype.card (ExceptionalRows Empty 408 JB T H Empty.elim) +
    Fintype.card (TotalSlots wY (W-wdeg wY f.F) 407 q (T-mixed q f.F) 3665) <
   Fintype.card (TotalSlots wY W 408 q T 3670) +
    (∑ i,Fintype.card (Seeds (m i-f.k i) 407 q (T-H))) +
    Fintype.card (ExceptionalColumns Empty 408 JB T H Empty.elim Empty.elim):=by
  rw[exRows,exCols,f.fw]
  simpa only [Finset.sum_empty,Finset.univ_eq_empty,add_zero] using excess
 obtain ⟨u,v,proper,total,primary,regular,_⟩:=
  B6407MixedTotal.interpolate (w:=wY) (W:=W) (WF:=f.WF)
   (s:=408) (q:=q) (T:=T) (H:=H) (J:=3670) (JB:=JB)
   (by decide) (by decide) hT (le_refl JB)
   BinaryIRSProfile.domain (linePow u₀ u₁ q) (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
   f.k m (Empty.elim:Empty→I) (Empty.elim:Empty→I) Empty.elim Empty.elim
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.lifted
   (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.degree f.ord f.exactOrd
   Empty.elim Empty.elim Empty.elim (fun r=> r.elim) (fun r=> r.elim)
   (fun r=> r.elim) (fun r=> r.elim) surplus
 have resultDegree:=B6407MixedTotal.resultant_ordinate_cap f.F (source q T u) 408 3670
  (f.degree 0) f.quartic.le total
 obtain ⟨Q,E,nonzero,degree,ecard,seed,spatial,order,root⟩:=
  cleared_from_solution
   (w:=wY) (W:=W) (WF:=f.WF) (s:=408) (q:=q) (T:=T) (H:=H)
   (J:=3670) (by decide) (by decide)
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
 have hseed:T+408*H≤8717136*q:=by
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
theorem capture {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (lo:5242874≤f.WF) (hi:f.WF<5872020) (hl:5242874≤f.WF) (band:f.WF<5872020)
  (height:mixed q f.F≤42*q) (hvCap:orderCount f.k 3≤79200)
  (profile:449300+0*orderCount f.k 3 ≤
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1):
  ∃ Q,Capture f Q:=by
 by_cases small:f.WF<5742874
 ·exact near_capture63 hq f lo hi hl small height hvCap profile
 exact far_capture63 hq f lo hi (by omega) band height hvCap profile
end
section
open B6407IntFarkas (CapWitness)
def priceWitness:CapWitness:=⟨false,0,0,0,0,0,0,0,0,0⟩
theorem allowance_receipt (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 1632 5308 5899808219 1422715991 q
   (8717136*q) (481000000000000000*q) priceWitness=true:=by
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
  (height:mixed q f.F≤42*q) (charge:B6407LabelAlphabet.charge f<237600)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
  (hl:5242874≤f.WF) (hu:f.WF<5872020)
  (profile:449300+0*orderCount f.k 3 ≤
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)
  (gap: ∀ z∈S,((53500-((min 8300 (3*(((f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1))-449300)/10):ℕ):ℤ)-(orderCount f.k 3:ℤ)/204)-(orderCount f.k 3:ℤ)/3)-(((Az z).card-1477860:ℕ):ℤ)≤G_val f.WF f.k (Az z)):
  S.card≤481000000000000000*q:=by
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
  have hv:orderCount f.k 3≤79200:=by
   change (B6407LabelAlphabet.exceptions f).card+3*orderCount f.k 3<237600 at charge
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
  have ticket:SliceTicket u₀ u₁ q S P Az (481000000000000000*q):=
   .lineOrder Q 1632 5308 (8717136*q) 5899808219 1422715991 priceWitness
    (allowance_receipt q hq) cert.nonzero cert.degree cert.seed
    (weight_cap f.WF _ _ hi hv cert.spatial) van defBound
  exact ticket.card_le hq deg many agree bad
 ·rw[Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.card_empty]
  exact Nat.zero_le _
