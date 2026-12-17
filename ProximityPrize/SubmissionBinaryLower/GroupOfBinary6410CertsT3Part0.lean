import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
import ProximityPrize.SubmissionBinaryLower.PackOfH16TotalMomentReceipts6407
import ProximityPrize.SubmissionBinaryLower.GroupOfPrefixFiniteChart6407
import ProximityPrize.SubmissionBinaryLower.GroupOfRegularExceptions
import ProximityPrize.SubmissionBinaryLower.GroupOfWeightedResultant
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
import ProximityPrize.SubmissionBinaryLower.GroupOfHardScalarResidual6407
import ProximityPrize.SubmissionBinaryLower.GroupOfBinary6407T4Rows
import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407
import ProximityPrize.SubmissionBinaryLower.GroupOfLarge1X42Labels6430
import ProximityPrize.SubmissionBinaryLower.GroupOfUltra0X42Labels6430
import ProximityPrize.SubmissionBinaryLower.Ultra1X42Labels6430
import ProximityPrize.SubmissionBinaryLower.Binary6410CertsT1T2
import ProximityPrize.SubmissionBinaryLower.Binary6410CertsT3Part0Pure
import ProximityPrize.SubmissionBinaryLower.GroupOfBetaKernelGroupedTail
import ProximityPrize.SubmissionBinaryLower.GradedTail6410
import ProximityPrize.SubmissionBinaryLower.HighFactor6410
import ProximityPrize.SubmissionBinaryLower.NativeJetProtocol6407
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.BLarge2X42
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6402PrimarySystem B6402LocalMoments B6402DimensionBudget
open B6407TotalDegree B6407GradedShear
open B6407HomogeneousShear (cut)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
local notation "I" => BinaryIRSProfile.Index
def depth (k:ℕ):ℕ:=
  if k=0 then 2962 else if k=1 then 2960 else if k=2 then 2958 else 3686
def sourceWeight (t v:ℕ):ℕ:=8749324963+1460*v - 2*t
noncomputable def orderCount (k:I→ℕ) (j:ℕ):ℕ:=
  (Finset.univ.filter fun i=> k i=j).card
theorem sourceWeight_cast (t v:ℕ) (ht:t≤629145):
    (sourceWeight t v:ℤ)=8749324963 - 2*(t:ℤ)+1460*(v:ℤ):=by
  unfold sourceWeight
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring
private theorem moments_eq_affineMoments (w s n:ℕ):
    moments w s n =
      (affineMoments w s n n 0,affineMoments w s n n 1,
        affineMoments w s n n 3,affineMoments w s n n 4):=by
  have hterm: ∀ d∈Finset.range n,
      momentsAt w s d =
        (affineMomentAt w s n d 0,affineMomentAt w s n d 1,
          affineMomentAt w s n d 3,affineMomentAt w s n d 4):=by
    intro d hd
    have hlt:d < n:=Finset.mem_range.mp hd
    have hcut:cut n d=0:=Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
    have hdw:diagonalWidth s n d=gradeCount s d:=by
      simp [diagonalWidth,gradeCount,hcut]
    have hch:diagonalChargeSum w s n d=gradeCharge w s d:=by
      simp [diagonalChargeSum,diagonalIndexSum,gradeCharge,hcut,hdw,gradeCount,
        Nat.mul_comm]
    simp [momentsAt,affineMomentAt,hdw,hch]
  have h1:(moments w s n).1=affineMoments w s n n 0:=by
    unfold moments affineMoments
    change (AddMonoidHom.fst ℕ (ℕ × ℕ × ℕ)) (∑ d∈Finset.range n,momentsAt w s d)=_
    rw [map_sum,Finset.sum_apply]
    exact Finset.sum_congr rfl (fun d hd=> by rw [hterm d hd];rfl)
  have h2:(moments w s n).2.1=affineMoments w s n n 1:=by
    unfold moments affineMoments
    change ((AddMonoidHom.fst ℕ (ℕ × ℕ)).comp (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))
      (∑ d∈Finset.range n,momentsAt w s d)=_
    rw [map_sum,Finset.sum_apply]
    exact Finset.sum_congr rfl (fun d hd=> by rw [hterm d hd];rfl)
  have h3:(moments w s n).2.2.1=affineMoments w s n n 3:=by
    unfold moments affineMoments
    change ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
      (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,momentsAt w s d)=_
    rw [map_sum,Finset.sum_apply]
    exact Finset.sum_congr rfl (fun d hd=> by rw [hterm d hd];rfl)
  have h4:(moments w s n).2.2.2=affineMoments w s n n 4:=by
    unfold moments affineMoments
    change ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
      (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,momentsAt w s d)=_
    rw [map_sum,Finset.sum_apply]
    exact Finset.sum_congr rfl (fun d hd=> by rw [hterm d hd];rfl)
  ext <;> assumption
private theorem source_rank0:
    rankKerD 2962 1104=8111100867∧localMoment 2962 1104=19198639674398:=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem source_rank1:
    rankKerD 2960 1104=8099236880∧localMoment 2960 1104=19159903546700:=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem source_rank2:
    rankKerD 2958 1104=8087381729∧localMoment 2958 1104=19121219728122:=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem source_rank3:
    rankKerD 3686 1104=12986415869∧localMoment 3686 1104=36939745108050:=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem cofactor_rank0:
    rankKerD 2962 1103=8104985653∧localMoment 2962 1103=19181088125802:=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem cofactor_rank1:
    rankKerD 2959 1103=8087207440∧localMoment 2959 1103=19123056143060:=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem cofactor_rank2:
    rankKerD 2956 1103=8069449090∧localMoment 2956 1103=19065141709552:=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem cofactor_rank3:
    rankKerD 3683 1103=12953714258∧localMoment 3683 1103=36816245111500:=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private def localCost (q T H k:ℕ):ℤ:=
  (rankKerD (depth k) 1104:ℤ)*((T:ℤ)+1) - q*localMoment (depth k) 1104 -
    ((rankKerD (depth k - k) 1103:ℤ)*((T:ℤ) - H+1) -
      q*localMoment (depth k - k) 1103)
private def groupedCost (q T H:ℕ) (n₀ n₁ v:ℤ):ℤ:=
  let c:=localCost q T H 2
  2097152*c+n₀*(localCost q T H 0 - c)+n₁*(localCost q T H 1 - c) +
    v*(localCost q T H 3 - c)
private theorem grouped_cost (q T H:ℕ) (k:I→ℕ) (cap: ∀ i,k i≤3):
    (∑ i,localCost q T H (k i)) =
      groupedCost q T H (orderCount k 0) (orderCount k 1) (orderCount k 3):=by
  let c:=localCost q T H 2
  have term (i:I):
      localCost q T H (k i) =
      c+(if k i=0 then localCost q T H 0 - c else 0) +
        (if k i=1 then localCost q T H 1 - c else 0) +
        (if k i=3 then localCost q T H 3 - c else 0):=by
    have hk:=cap i
    interval_cases k i <;> simp [c]
  simp only [term,Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryIRSProfile.card_index,
    orderCount,groupedCost,c]
  rfl
namespace Low35
private theorem source_early:
    affineMoments 1048575 1104 8343 1105 =
      ![611065,449743840,0,471589922156080,390594353025773260,0,0,0]:=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem source_full:
    affineMoments 1048575 1104 8343 8343 =
      ![8605436,38211157068,0,40067259386811076,224017260568433211628,0,0,0]:=by
  apply extendPairReceipt 1048575 1104 8343 1105 3619 0 1104 0 1105 0 0 (by decide) _ _ source_early
  · intro j hj
    constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · decide +kernel
private theorem source_moments:
    moments 1048575 1104 8343 =
      (8605436,38211157068,40067259386811076,224017260568433211628):=by
  rw [moments_eq_affineMoments,source_full]
  rfl
private theorem cofactor_early:
    affineMoments 1048575 1103 8338 1104 =
      ![609960,448523920,0,470310745152040,389182141613313100,0,0,0]:=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactor_full:
    affineMoments 1048575 1103 8338 8338 =
      ![8592679,38130950768,0,39983157076818887,223412375193127347188,0,0,0]:=by
  apply extendPairReceipt 1048575 1103 8338 1104 3617 0 1103 0 1104 0 0 (by decide) _ _ cofactor_early
  · intro j hj
    constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · decide +kernel
private theorem cofactor_moments:
    moments 1048575 1103 8338 =
      (8592679,38130950768,39983157076818887,223412375193127347188):=by
  rw [moments_eq_affineMoments,cofactor_full]
  rfl
private def sourceDimension (q T:ℕ) (W:ℤ):ℤ:=
  (W+1)*(((T:ℤ)+1)*8605436 - q*38211157068) -
    (((T:ℤ)+1)*40067259386811076 - q*224017260568433211628)
private def cofactorDimension (q T H:ℕ) (W WF:ℤ):ℤ:=
  (W - WF+2)*(((T:ℤ) - H+1)*8592679 - q*38130950768) -
    (((T:ℤ) - H+1)*39983157076818887 - q*223412375193127347188)
private def margin (q H:ℕ) (W WF n₀ n₁ v:ℤ):ℤ:=
  let T:=38685000*q
  sourceDimension q T W - cofactorDimension q T H W WF - 2*groupedCost q T H n₀ n₁ v
private theorem endpoint_positive (q:ℕ) (hq:q=1∨q=2) (upper:Bool)
    (t n₀ n₁ v:ℕ) (tHigh:t≤629145) (lower:309500≤ t) (gap:309964+2*v≤ t+4*n₀+2*n₁):
    0 < margin q ((if upper then 42 else 0)*q)
      (8749324963 - 2*(t:ℤ)+1460*(v:ℤ)) ((t:ℤ)+5242874) n₀ n₁ v:=by
  have hhigh:(t:ℤ)≤629145:=by exact_mod_cast tHigh
  have hl:(309500:ℤ)≤(t:ℤ):=by exact_mod_cast lower
  have hg:309964+2*(v:ℤ)≤(t:ℤ)+4*(n₀:ℤ)+2*(n₁:ℤ):=by
    exact_mod_cast gap
  have hn₀:0≤(n₀:ℤ):=by positivity
  have hn₁:0≤(n₁:ℤ):=by positivity
  have hv:0≤(v:ℤ):=by positivity
  rcases hq with rfl | rfl <;> cases upper <;>
    norm_num [margin,sourceDimension,cofactorDimension,groupedCost,localCost,depth,
      source_rank0.1,source_rank0.2,source_rank1.1,source_rank1.2,source_rank2.1,
      source_rank2.2,source_rank3.1,source_rank3.2,cofactor_rank0.1,cofactor_rank0.2,
      cofactor_rank1.1,cofactor_rank1.2,cofactor_rank2.1,cofactor_rank2.2,
      cofactor_rank3.1,cofactor_rank3.2] <;>
    linarith only [hl,hhigh,hg,hn₀,hn₁,hv]
private theorem margin_positive (q H:ℕ) (hq:q=1∨q=2) (height:H≤42*q)
    (t n₀ n₁ v:ℕ) (ht:t≤629145) (tHigh:t≤629145) (lower:309500≤ t) (gap:309964+2*v≤ t+4*n₀+2*n₁):
    0 < margin q H (sourceWeight t v) (t+5242874:ℕ) n₀ n₁ v:=by
  let M:=fun H=> margin q H (sourceWeight t v) (t+5242874:ℕ) n₀ n₁ v
  have p0:0 < M 0:=by
    simpa only [M,sourceWeight_cast t v ht,Nat.cast_add,Nat.cast_ofNat,Bool.false_eq_true,
      ite_false,zero_mul] using endpoint_positive q hq false t n₀ n₁ v tHigh lower gap
  have p1:0 < M (42*q):=by
    simpa only [M,sourceWeight_cast t v ht,Nat.cast_add,Nat.cast_ofNat,ite_true] using
      endpoint_positive q hq true t n₀ n₁ v tHigh lower gap
  have eq:(42*(q:ℤ))*M H =
      (42*(q:ℤ) - H)*M 0+(H:ℤ)*M (42*q):=by
    unfold M margin sourceDimension cofactorDimension groupedCost localCost
    push_cast
    ring
  have h₀:0≤42*(q:ℤ) - H:=by omega
  have h₁:0≤(H:ℤ):=by positivity
  have hp:0 < 42*(q:ℤ):=by omega
  have hR:0 < (42*(q:ℤ) - H)*M 0+(H:ℤ)*M (42*q):=by
    rcases (show 0 < (H:ℤ)∨0 < 42*(q:ℤ) - H by omega) with h | h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h₀ p0.le) (mul_pos h p1)
    · exact add_pos_of_pos_of_nonneg (mul_pos h p0) (mul_nonneg h₁ p1.le)
  have hpM:0 < (42*(q:ℤ))*M H:=by rw [eq];exact hR
  exact pos_of_mul_pos_right hpM hp.le
private theorem source_linear (W q T:ℕ) (hW:1048575*8342≤ W) (r:q*8342≤ T+1):
    (linearDimension 1048575 W 1104 q T 8342 1:ℤ)=sourceDimension q T W:=by
  have h:=dimension_eq_moments 1048575 W 1104 q T 8342 1 (by decide) (by decide) hW r
  dsimp only at h
  rw [source_moments] at h
  dsimp only at h
  zify at h
  unfold sourceDimension
  linear_combination h
private theorem cofactor_linear (W WF q T H:ℕ) (hWF:WF≤ W) (hT:H≤ T)
    (hW:1048575*8337≤ W - WF) (r:q*8337≤ T - H+1):
    (linearDimension 1048575 (W - WF) 1103 q (T - H) 8337 2:ℤ) =
      cofactorDimension q T H W WF:=by
  have h:=dimension_eq_moments 1048575 (W - WF) 1103 q (T - H) 8337 2
    (by decide) (by decide) hW r
  dsimp only at h
  rw [cofactor_moments] at h
  dsimp only at h
  zify [hWF,hT] at h
  unfold cofactorDimension
  linear_combination h
theorem slot_surplus (q H WF:ℕ) (hq:q=1∨q=2) (height:H≤42*q)
    (lo:5242874≤ WF) (hl:5552374≤ WF) (hi:WF < 5872020) (k:I→ℕ) (cap: ∀ i,k i≤3)
    (gap:309964+2*orderCount k 3≤ WF - 5242874+4*orderCount k 0+2*orderCount k 1):
    let W:=sourceWeight (WF - 5242874) (orderCount k 3)
    let T:=38685000*q
    (∑ i,Fintype.card (Seeds (depth (k i)) 1104 q T)) +
        Fintype.card (TotalSlots wY (W - WF) 1103 q (T - H) 8337) <
      Fintype.card (TotalSlots wY W 1104 q T 8342) +
        ∑ i,Fintype.card (Seeds (depth (k i) - k i) 1103 q (T - H)):=by
  dsimp only
  let W:=sourceWeight (WF - 5242874) (orderCount k 3)
  let T:=38685000*q
  change (∑ i,Fintype.card (Seeds (depth (k i)) 1104 q T)) +
      Fintype.card (TotalSlots wY (W - WF) 1103 q (T - H) 8337) <
    Fintype.card (TotalSlots wY W 1104 q T 8342) +
      ∑ i,Fintype.card (Seeds (depth (k i) - k i) 1103 q (T - H))
  have hT:H≤ T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have hsW:1048575*8342≤ W:=by dsimp [W,sourceWeight];omega
  have hcW:1048575*8337≤ W - WF:=by dsimp [W,sourceWeight];omega
  have hWF:WF≤ W:=by omega
  have hsT:q*8342≤ T+1:=by unfold T;rcases hq with rfl | rfl <;> decide
  have hcT:q*8337≤ T - H+1:=by unfold T;rcases hq with rfl | rfl <;> omega
  have hloc (i:I):
      localCost q T H (k i) =
        (Fintype.card (Seeds (depth (k i)) 1104 q T):ℤ) -
          Fintype.card (Seeds (depth (k i) - k i) 1103 q (T - H)):=by
    have hd:depth (k i)≤3686:=by unfold depth;split_ifs <;> decide
    have hc:=Nat.sub_le (depth (k i)) (k i)
    have hrs:q*(1104+2*depth (k i))≤ T+1:=by
      unfold T;rcases hq with rfl | rfl <;> omega
    have hrc:q*(1103+2*(depth (k i) - k i))≤ T - H+1:=by
      unfold T;rcases hq with rfl | rfl <;> omega
    have a:=seeds_exact _ _ _ _ hrs
    have b:=seeds_exact _ _ _ _ hrc
    unfold localCost
    zify [hT] at a b
    linarith only [a,b]
  have low:=(linearDimension_bounds 1048575 W 1104 q T 8342 (by decide) hsW).1
  have high:=(linearDimension_bounds 1048575 (W - WF) 1103 q (T - H) 8337 (by decide) hcW).2
  have hp:=margin_positive q H hq height (WF - 5242874) (orderCount k 0) (orderCount k 1)
    (orderCount k 3) (by omega) (by omega) (by omega) gap
  rw [Nat.sub_add_cancel lo] at hp
  change 0 < margin q H W WF (orderCount k 0) (orderCount k 1) (orderCount k 3) at hp
  have hlin:(linearDimension 1048575 (W - WF) 1103 q (T - H) 8337 2:ℤ) +
      2*(∑ i,localCost q T H (k i)) < (linearDimension 1048575 W 1104 q T 8342 1:ℤ):=by
    rw [source_linear W q T hsW hsT,cofactor_linear W WF q T H hWF hT hcW hcT,
      grouped_cost q T H k cap]
    unfold margin at hp
    dsimp only [T]
    linarith only [hp]
  simp only [hloc,Finset.sum_sub_distrib, ← Nat.cast_sum] at hlin
  change (∑ i,Fintype.card (Seeds (depth (k i)) 1104 q T)) +
      Fintype.card (TotalSlots 1048575 (W - WF) 1103 q (T - H) 8337) <
    Fintype.card (TotalSlots 1048575 W 1104 q T 8342) +
      ∑ i,Fintype.card (Seeds (depth (k i) - k i) 1103 q (T - H))
  omega
end Low35
end ProximityPrize.SubmissionBinaryLower.BLarge2X42
end
section
namespace ProximityPrize.SubmissionBinaryLower.BLarge2X42
open B6401Params (wY)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401FactorBound (G_val)
open B6402ResidualGap (charge)
open B6407MixedGradedShear (resultantOrder)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxRecDepth 6500
local notation "I" => BinaryIRSProfile.Index
private theorem sum_indicator (k:I→ℕ) (Az:Finset I) (j:ℕ) (c:ℤ):
    (∑ i∈Az,if k i=j then c else 0)=((Az.filter fun i=> k i=j).card:ℤ)*c:=by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
private theorem third_filter (k:I→ℕ) (Az:Finset I) (forced: ∀ i,k i=3→i∈Az):
    Az.filter (fun i=> k i=3)=Finset.univ.filter (fun i=> k i=3):=by
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨And.right,fun h=> ⟨forced i h,h⟩⟩
theorem gap_eq_charge (WF:ℕ) (k:I→ℕ) (Az:Finset I):
    G_val WF k Az=(WF:ℤ) - 1048574 - ∑ i∈Az,charge (k i):=by
  have hsum:(∑ i∈Az,charge (k i)) =
      (((Az.filter fun i=> k i=1).card+3*(Az.filter fun i=> k i=2).card +
        5*(Az.filter fun i=> 3≤ k i).card:ℕ):ℤ) -
      ((Az.filter fun i=> k i=0).card:ℤ):=by
    have term (i:I):charge (k i)=(if k i=1 then (1:ℤ) else 0) +
        (if k i=2 then 3 else 0)+(if 3≤ k i then 5 else 0) - (if k i=0 then 1 else 0):=by
      unfold charge
      split_ifs <;> omega
    simp only [term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
      Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul]
    push_cast
    ring
  unfold G_val
  rw [hsum,show ((wY - 1:ℕ):ℤ)=1048574 by decide]
  ring
theorem profile_room (WF:ℕ) (lo:5242874≤ WF) (k:I→ℕ) (cap: ∀ i,k i≤3)
    (Az:Finset I) (many:1478821≤ Az.card) (forced: ∀ i,k i=3→i∈Az)
    (gap:67801≤ G_val WF k Az):
    309964+2*orderCount k 3≤ WF - 5242874+4*orderCount k 0+2*orderCount k 1:=by
  have term (i:I):charge (k i)=3 - (if k i=0 then 4 else 0) -
      (if k i=1 then 2 else 0)+(if k i=3 then 2 else 0):=by
    have h:=cap i
    interval_cases hki:k i <;> norm_num [charge]
  have hsum:(∑ i∈Az,charge (k i)) =
      3*(Az.card:ℤ) - 4*((Az.filter fun i=> k i=0).card:ℤ) -
        2*((Az.filter fun i=> k i=1).card:ℤ)+2*(orderCount k 3:ℤ):=by
    simp only [term,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
      sum_indicator,third_filter k Az forced,orderCount]
    ring
  have count_le (j:ℕ):(Az.filter fun i=> k i=j).card≤ orderCount k j:=by
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  have h₀:=count_le 0
  have h₁:=count_le 1
  rw [gap_eq_charge,hsum] at gap
  omega
theorem profileUpper43 (WF:ℕ) (lo:5242874≤ WF) (k:I→ℕ) (cap: ∀ i,k i≤3)
    (Az:Finset I) (many:1478821≤ Az.card) (forced: ∀ i,k i=3→i∈Az)
    (narrow43:WF - 5242874+4*orderCount k 0+2*orderCount k 1 < 429000):
    G_val WF k Az≤197596:=by
  have term (i:I):charge (k i)=3 - (if k i=0 then 4 else 0) -
      (if k i=1 then 2 else 0)+(if k i=3 then 2 else 0):=by
    have h:=cap i
    interval_cases hki:k i <;> norm_num [charge]
  have hsum:(∑ i∈Az,charge (k i)) =
      3*(Az.card:ℤ) - 4*((Az.filter fun i=> k i=0).card:ℤ) -
        2*((Az.filter fun i=> k i=1).card:ℤ)+2*(orderCount k 3:ℤ):=by
    simp only [term,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
      sum_indicator,third_filter k Az forced,orderCount]
    ring
  have count_le (j:ℕ):(Az.filter fun i=> k i=j).card≤ orderCount k j:=by
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  have h₀:=count_le 0
  have h₁:=count_le 1
  rw [gap_eq_charge,hsum]
  omega
theorem fit_load (WF:ℕ) (lo:5242874≤ WF) (hi:WF < 5872020)
    (k:I→ℕ) (cap: ∀ i,k i≤3)
    (Az:Finset I) (many:1478821≤ Az.card) (forced: ∀ i,k i=3→i∈Az)
    (gap:67801≤ G_val WF k Az):
    sourceWeight (WF - 5242874) (orderCount k 3) < ∑ i∈Az,2*depth (k i):=by
  have term (i:I):((2*depth (k i):ℕ):ℤ) =
      5922 - 2*charge (k i)+(if k i=3 then 1460 else 0):=by
    have h:=cap i
    interval_cases hki:k i <;> norm_num [charge,depth]
  have hsum:((∑ i∈Az,2*depth (k i):ℕ):ℤ) =
      5922*(Az.card:ℤ) - 2*(∑ i∈Az,charge (k i))+1460*(orderCount k 3:ℤ):=by
    rw [Nat.cast_sum]
    simp only [term,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_const,nsmul_eq_mul, ← Finset.mul_sum,sum_indicator,third_filter k Az forced,orderCount]
    ring
  have hW:=sourceWeight_cast (WF - 5242874) (orderCount k 3) (by omega)
  rw [gap_eq_charge] at gap
  omega
private theorem gap_le (WF:ℕ) (hi:WF < 5872020) (k:I→ℕ) (Az:Finset I):
    G_val WF k Az≤5872020 - 1048574+2097152:=by
  have h:=Finset.sum_le_sum (s:=Az) (fun i (_:i∈Az)=> show -1≤ charge (k i) by
    unfold charge;omega)
  simp only [Finset.sum_const,nsmul_eq_mul] at h
  have hc:=Finset.card_le_card (Finset.subset_univ Az)
  rw [Finset.card_univ,BinaryIRSProfile.card_index] at hc
  rw [gap_eq_charge]
  omega
theorem fit_order (k:I→ℕ) (cap: ∀ i,k i≤3)
    (Az:Finset I) (forced: ∀ i,k i=3→i∈Az) (ord:I→ℕ)
    (hord: ∀ i,resultantOrder (depth (k i)) (k i) 1104≤ ord i):
    5922*(Az.card:ℤ)+1102*(∑ i∈Az,charge (k i))+1460*(orderCount k 3:ℤ) ≤
      ∑ i∈Az,(ord i:ℤ):=by
  have term (i:I):5922+1102*charge (k i)+(if k i=3 then 1460 else 0) ≤
      (ord i:ℤ):=by
    have h:(resultantOrder (depth (k i)) (k i) 1104:ℤ)≤(ord i:ℤ):=by
      exact_mod_cast hord i
    have hk:=cap i
    interval_cases hki:k i <;> norm_num [charge,depth,resultantOrder] at h ⊢ <;> exact h
  have h:=Finset.sum_le_sum (s:=Az) (fun i _=> term i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul, ← Finset.mul_sum,
    sum_indicator,third_filter k Az forced] at h
  rw [orderCount,mul_comm 5922 (Az.card:ℤ),mul_comm 1460]
  exact h
theorem weight_cap (WF v W:ℕ) (hi:WF < 5671874) (hv:v≤64840)
    (hW:W≤ sourceWeight (WF - 5242874) v+1104*(WF - (wY - 1))):
    W≤14166524973:=by
  change W≤ sourceWeight (WF - 5242874) v+1104*(WF - 1048574) at hW
  unfold sourceWeight at hW
  omega
theorem deficit (WF W:ℕ) (lo:5242874≤ WF) (hi:WF < 5872020)
    (k:I→ℕ) (Az:Finset I) (ord:I→ℕ)
    (hW:W≤ sourceWeight (WF - 5242874) (orderCount k 3)+1104*(WF - (wY - 1)))
    (bounded:G_val WF k Az≤197596)
    (hord:5922*(Az.card:ℤ)+1102*(∑ i∈Az,charge (k i))+1460*(orderCount k 3:ℤ) ≤
      ∑ i∈Az,(ord i:ℤ)):
    (W:ℤ) - (∑ i∈Az,(ord i:ℤ))+2*(2961:ℤ)*((Az.card:ℤ) - 1478821) ≤
      217886394:=by
  have hg:=bounded
  rw [gap_eq_charge] at hg
  have hWs:=sourceWeight_cast (WF - 5242874) (orderCount k 3) (by omega)
  change W≤_+1104*(WF - 1048574) at hW
  omega
end ProximityPrize.SubmissionBinaryLower.BLarge2X42
end
section
namespace ProximityPrize.SubmissionBinaryLower.BLarge2X42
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
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem model_order_cap {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
    f.k i≤3:=
  BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
structure Capture {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (Q:BiPoly (Polynomial K)):Prop where
  nonzero:Q≠0
  degree:Q.natDegree≤12758
  seed: ∀ j a,((Q.coeff j).coeff a).natDegree≤38731368*q
  spatial:weightedSupportDegree Q wY ≤
    sourceWeight (f.WF - 5242874) (orderCount f.k 3)+1104*(f.WF - (wY - 1))
  order: ∀ i,resultantOrder (depth (f.k i)) (f.k i) 1104 ≤
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
  roots: ∀ (z:K) (P:K[X]) (Az:Finset I),P.natDegree≤ wY →
    evalContact (evalZContact f.F z) P=0 →
    (∀ i,i∈Az↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
    1478821≤ Az.card→(∀ i,f.k i=3→i∈Az) →
    67801≤ G_val f.WF f.k Az→triEval Q z P=0
theorem capture {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
    (f:Model u₀ u₁ q) (lo:5242874≤ f.WF) (hi:f.WF < 5872020) (hl:5552374≤ f.WF) (band:f.WF < 5872020)
    (height:mixed q f.F≤42*q)
    (profile:309964+2*orderCount f.k 3 ≤
      f.WF - 5242874+4*orderCount f.k 0+2*orderCount f.k 1):
    ∃ Q,Capture f Q:=by
  let H:=mixed q f.F
  let T:=38685000*q
  let W:=sourceWeight (f.WF - 5242874) (orderCount f.k 3)
  let m:=fun i=> depth (f.k i)
  let JB:=W/(wY - 1)
  have hT:H≤ T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have excess:=Low35.slot_surplus q H f.WF hq height lo hl band f.k (model_order_cap f) profile
  change (∑ i,Fintype.card (Seeds (m i) 1104 q T)) +
      Fintype.card (TotalSlots wY (W - f.WF) 1103 q (T - H) 8337) <
    Fintype.card (TotalSlots wY W 1104 q T 8342) +
      ∑ i,Fintype.card (Seeds (m i - f.k i) 1103 q (T - H)) at excess
  have exRows:Fintype.card (ExceptionalRows Empty 1104 JB T H Empty.elim)=0:=by
    simp only [ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
  have exCols:
      Fintype.card (ExceptionalColumns Empty 1104 JB T H Empty.elim Empty.elim)=0:=by
    simp only [ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
  have surplus:
      (∑ i,Fintype.card (Seeds (m i) 1104 q T)) +
        (∑ r:Empty,Fintype.card (B6402RegularSystem.Tests (m (r.elim:I))
          1104 (r.elim:ℕ) 8342 (T+1104*H))) +
        Fintype.card (ExceptionalRows Empty 1104 JB T H Empty.elim) +
        Fintype.card (TotalSlots wY (W - wdeg wY f.F) 1103 q (T - mixed q f.F) 8337) <
      Fintype.card (TotalSlots wY W 1104 q T 8342) +
        (∑ i,Fintype.card (Seeds (m i - f.k i) 1103 q (T - H))) +
        Fintype.card (ExceptionalColumns Empty 1104 JB T H Empty.elim Empty.elim):=by
    rw [exRows,exCols,f.fw]
    simpa only [Finset.sum_empty,Finset.univ_eq_empty,add_zero] using excess
  obtain ⟨u,v,proper,total,primary,regular,_⟩:=
    B6407MixedTotal.interpolate (w:=wY) (W:=W) (WF:=f.WF)
      (s:=1104) (q:=q) (T:=T) (H:=H) (J:=8342) (JB:=JB)
      (by decide) (by decide) hT (le_refl JB)
      BinaryIRSProfile.domain (linePow u₀ u₁ q) (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
      f.k m (Empty.elim:Empty→I) (Empty.elim:Empty→I) Empty.elim Empty.elim
      f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.lifted
      (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.degree f.ord f.exactOrd
      Empty.elim Empty.elim Empty.elim (fun r=> r.elim) (fun r=> r.elim)
      (fun r=> r.elim) (fun r=> r.elim) surplus
  have resultDegree:=B6407MixedTotal.resultant_ordinate_cap f.F (source q T u) 1104 8342
    (f.degree 0) f.quartic.le total
  obtain ⟨Q,E,nonzero,degree,ecard,seed,spatial,order,root⟩:=
    cleared_from_solution
      (w:=wY) (W:=W) (WF:=f.WF) (s:=1104) (q:=q) (T:=T) (H:=H)
      (J:=8342) (by decide) (by decide)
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
  have hseed:T+1104*H≤38731368*q:=by
    calc
      T+1104*H≤ T+1104*(42*q):=Nat.add_le_add_left (Nat.mul_le_mul_left 1104 height) _
      _=_:=by unfold T;ring
  refine ⟨Q, ?_⟩
  constructor
  · exact nonzero
  · exact degree.trans (by decide)
  · exact fun j a=> (seed j a).trans hseed
  · simpa only [Nat.mul_zero,zero_mul,Nat.add_zero] using spatial
  · intro i
    simpa only [Finset.notMem_empty,ite_false,Nat.add_zero] using order i
  · intro z P Az pd van agree many forced gap
    have load:=fit_load f.WF lo hi f.k (model_order_cap f) Az many forced gap
    apply root z (by simp [he]) P Az pd van agree
    simp only [Nat.mul_zero]
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    exact load
end ProximityPrize.SubmissionBinaryLower.BLarge2X42
end
section
namespace ProximityPrize.SubmissionBinaryLower.BLarge2X42
open B6407IntFarkas (CapWitness)
def priceWitness (q:ℕ):CapWitness:=⟨true,1015,8242341181,110,123,430123,10370385622,(if q=1 then 8515576767 else 16484790444),0,0⟩
theorem allowance_receipt (q:ℕ) (hq:q=1∨q=2):
    Binary6407NativeCaps.allowance 2961 12758 14166524973 217886394 q
      (38731368*q) (495000000000000000*q) (priceWitness q)=true:=by
  rcases hq with rfl | rfl <;> decide +kernel
end ProximityPrize.SubmissionBinaryLower.BLarge2X42
end
section
namespace ProximityPrize.SubmissionBinaryLower.BLarge2X42
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6401FactorBound (G_val)
open B6407HybridP64 (A BadOn6407 linePow eval_linePow)
open B6407NativeLabelAssembly
open P64LineOrder BCHKSSubstitutionVanish
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3000000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem labels {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
    (f:Model u₀ u₁ q) (lo:5242874≤ f.WF) (hi:f.WF < 5872020)
    (height:mixed q f.F≤42*q) (charge:B6407LabelAlphabet.charge f < 194520)
    (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
    (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (hl:5552374≤ f.WF) (hu:f.WF < 5872020)
    (narrow43:f.WF - 5242874+4*orderCount f.k 0+2*orderCount f.k 1 < 429000)
    (gap: ∀ z∈S,67801≤ G_val f.WF f.k (Az z)):
    S.card≤495000000000000000*q:=by
  by_cases nonempty:S.Nonempty
  · obtain ⟨z₀,hz₀⟩:=nonempty
    let d (z:K) (hz:z∈S):NativeAt f z (P z) (Az z):=Classical.choice (native z hz)
    have deg (z:K) (hz:z∈S):(P z).natDegree≤ wY:=
      (d z hz).message ▸ (d z hz).D.hPdeg
    have onF (z:K) (hz:z∈S):evalContact (evalZContact f.F z) (P z)=0:=by
      rw [← (d z hz).message, ← (d z hz).contact]
      unfold B6407Table4Common.KerD45Data.F
      exact (d z hz).D.hFvan
    have many (z:K) (hz:z∈S):A≤(Az z).card:=
      (d z hz).fitSet ▸ (d z hz).D.hAz_card
    have agree (z:K) (hz:z∈S) (i:I):
        i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=by
      rw [← (d z hz).fitSet,(d z hz).fullFits,(d z hz).message,(d z hz).received]
    have forced (z:K) (hz:z∈S) (i:I) (h:f.k i=3):i∈Az z:=by
      rw [← (d z hz).fitSet]
      exact (d z hz).forcedFits i ((d z hz).orders ▸ h)
    have hv:orderCount f.k 3≤64840:=by
      change (B6407LabelAlphabet.exceptions f).card+3*orderCount f.k 3 < 194520 at charge
      omega
    have cap:=model_order_cap f
    have profile:=profile_room f.WF lo f.k cap (Az z₀) (many z₀ hz₀) (forced z₀ hz₀) (gap z₀ hz₀)
    obtain ⟨Q,cert⟩:=capture hq f lo hi hl hu height profile
    have van (z:K) (hz:z∈S):triEval Q z (P z)=0:=
      cert.roots z (P z) (Az z) (deg z hz) (onF z hz)
        (fun i=> by rw [eval_linePow];exact agree z hz i) (many z hz) (forced z hz) (gap z hz)
    have defBound (z:K) (hz:z∈S):
        (weightedSupportDegree Q wY:ℤ) -
          (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
          2*(2961:ℤ)*((Az z).card - (A:ℤ))≤217886394:=
      deficit f.WF _ lo hi f.k (Az z) _ cert.spatial
        (profileUpper43 f.WF lo f.k cap (Az z) (many z hz) (forced z hz) narrow43) (fit_order f.k cap (Az z) (forced z hz) _ cert.order)
    have ticket:SliceTicket u₀ u₁ q S P Az (495000000000000000*q):=
      .lineOrder Q 2961 12758 (38731368*q) 14166524973 217886394 (priceWitness q)
        (allowance_receipt q hq) cert.nonzero cert.degree cert.seed
        (weight_cap f.WF _ _ (by omega) hv cert.spatial) van defBound
    exact ticket.card_le hq deg many agree bad
  · rw [Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.card_empty]
    exact Nat.zero_le _
end ProximityPrize.SubmissionBinaryLower.BLarge2X42
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Large
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6401FactorBound (G_val)
open B6407HybridP64 (A BadOn6407 linePow eval_linePow)
open B6407NativeLabelAssembly
open P64LineOrder BCHKSSubstitutionVanish
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3000000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem labels {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
    (f:Model u₀ u₁ q) (lo:5242874≤ f.WF) (hi:f.WF < 5872020)
    (height:mixed q f.F≤42*q) (charge:B6407LabelAlphabet.charge f < 194520)
    (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
    (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (narrow43:f.WF - 5242874+4*BLarge0X42.orderCount f.k 0+2*BLarge0X42.orderCount f.k 1 < 429000)
    (gap: ∀ z∈S,(if f.WF < 5536991 then 64601 else 67801)≤ G_val f.WF f.k (Az z)):
    S.card≤495000000000000000*q:=by
  by_cases h0:f.WF < 5536991
  · exact BLarge0X42.labels hq f lo hi height charge S P Az native bad (by omega) (by omega) narrow43 (by simpa only [if_pos h0] using gap)
  by_cases h1:f.WF < 5552374
  · exact BLarge1X42.labels hq f lo hi height charge S P Az native bad (by omega) (by omega) narrow43 (by simpa only [if_neg h0] using gap)
  exact BLarge2X42.labels hq f lo hi height charge S P Az native bad (by omega) (by omega) narrow43 (by simpa only [if_neg h0] using gap)
end ProximityPrize.SubmissionBinaryLower.B6430Large
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6410LinearComplete
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6407HybridP64 (A BadOn6407 linePow)
open B6401FactorBound (G_val wdegBiDom_coeff_le_of_wdeg wdegBiDom_ge_natDegree_mul)
open B6407NativeLabelAssembly
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem wf_bounds {F:ContactPoly (Polynomial K)}
    (hirr:Irreducible F) (hslope:F.natDegree=1)
    (hquart:(F.coeff 1).natDegree=4)
    (hlt:(wdeg wY F:ℚ)/(wY:ℚ) < 28/5):
    5242874≤ wdeg wY F∧wdeg wY F < 5872020:=by
  have hf1_ne:F.coeff 1≠0:=by
    rw [← hslope,Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hirr.ne_zero
  have hw1:B6401SmallAlg.wdegBiDom wY (F.coeff 1)+(wY - 1)≤ wdeg wY F:=by
    simpa only [one_mul] using wdegBiDom_coeff_le_of_wdeg (le_rfl:wdeg wY F≤ wdeg wY F) 1 hf1_ne
  have h1:=wdegBiDom_ge_natDegree_mul wY (F.coeff 1) hf1_ne
  rw [hquart] at h1
  have hwQ:(0:ℚ) < (wY:ℚ):=by norm_num [wY]
  have hmul:(wdeg wY F:ℚ)*5 < 28*(wY:ℚ):=by
    have:=(div_lt_div_iff₀ hwQ (by norm_num:(0:ℚ) < 5)).mp hlt
    linarith
  have hnat:wdeg wY F*5 < 28*wY:=by exact_mod_cast hmul
  have hw:wY=1048575:=rfl
  rw [hw] at hw1 h1 hnat ⊢
  omega
private theorem retained_bound (core:JetStabilizedPricing)
    {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
    (f:Model u₀ u₁ q) (seed:wYZ q f.F≤1902) (lo:5242874≤ f.WF)
    (hi:f.WF < 5872020) (height:mixed q f.F≤42*q)
    (charge:B6407LabelAlphabet.charge f < 194520)
    (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
    (deg: ∀ z∈S,(P z).natDegree≤ wY)
    (onF: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many: ∀ z∈S,A≤(Az z).card)
    (agree: ∀ z∈S, ∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
    S.card≤6_140_000_000_000_000_000*q:=by
  classical
  obtain ⟨excluded,loss,native⟩:=
    retained_supply hq f lo hi.le seed (by omega) S P Az deg onF many agree
  let retained:=S \ excluded
  let very:Prop:=464900≤ f.WF - 5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1
  let ultra:Prop:=429000≤ f.WF - 5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1
  let threshold:ℤ:=if ultra then ((if very then 30000 else 41000) - (B6407GateOrdinary.count f.k 3:ℤ)/3) else (if f.WF < 5536991 then 64601 else 67801)
  have gt:threshold≤(if f.WF < 5536991 then 64601 else 67801):=by unfold threshold;split_ifs <;> omega
  let large:=retained.filter fun z=> threshold≤ G_val f.WF f.k (Az z)
  let small:=retained.filter fun z=> G_val f.WF f.k (Az z) < threshold
  have largeBound:large.card≤495_000_000_000_000_000*q:=by
    by_cases hu:ultra
    · by_cases hv:very
      · have profile:464900+0*BUltra0X42.orderCount f.k 3 ≤
            f.WF - 5242874+4*BUltra0X42.orderCount f.k 0+2*BUltra0X42.orderCount f.k 1:=by
          simpa only [very,B6407GateOrdinary.count,BUltra0X42.orderCount,zero_mul,Nat.add_zero] using hv
        exact (BUltra0X42.labels hq f lo hi height (by omega) large P Az
          (fun z hz=> native z (Finset.mem_filter.mp hz).1)
          (fun z hz=> bad z (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1)
          (by omega) (by omega) profile (fun z hz=> by simpa only [threshold,if_pos hu,if_pos hv,B6407GateOrdinary.count,BUltra0X42.orderCount] using (Finset.mem_filter.mp hz).2)).trans (Nat.mul_le_mul_right q (by decide))
      · have upper : f.WF < 5707774 := by
          change ¬ 464900 ≤ f.WF - 5242874 + 4 * B6407GateOrdinary.count f.k 0 + 2 * B6407GateOrdinary.count f.k 1 at hv
          omega
        have profile:429000+0*BUltra1X42.orderCount f.k 3 ≤
            f.WF - 5242874+4*BUltra1X42.orderCount f.k 0+2*BUltra1X42.orderCount f.k 1:=by
          simpa only [ultra,B6407GateOrdinary.count,BUltra1X42.orderCount,zero_mul,Nat.add_zero] using hu
        exact (BUltra1X42.labels hq f lo hi height (by omega) large P Az
          (fun z hz=> native z (Finset.mem_filter.mp hz).1)
          (fun z hz=> bad z (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1)
          (by omega) upper profile (fun z hz=> by simpa only [threshold,if_pos hu,if_neg hv,B6407GateOrdinary.count,BUltra1X42.orderCount] using (Finset.mem_filter.mp hz).2)).trans (Nat.mul_le_mul_right q (by decide))
    exact B6430Large.labels hq f lo hi height charge large P Az
        (fun z hz=> native z (Finset.mem_filter.mp hz).1)
        (fun z hz=> bad z (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1)
        (by have z:=lt_of_not_ge hu;change _ < 429000 at z;unfold BLarge0X42.orderCount;unfold B6407GateOrdinary.count at z;omega) (fun z hz=> by simpa only [threshold,if_neg hu] using (Finset.mem_filter.mp hz).2)
  have back {z:K} (hz:z∈small):z∈S:=
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1
  have smallBound:small.card≤5_640_000_000_000_000_000*q - 500_000_000*q:=
    card_le_of_family_payment hq
      (native_small_payment_6430 core hq f lo hi seed height charge small P Az
        (fun z hz=> native z (Finset.mem_filter.mp hz).1) (fun z hz=> bad z (back hz))
        (fun z hz=> lt_of_lt_of_le (Finset.mem_filter.mp hz).2 gt)
        (fun hu z hz=> by
          have hu':ultra:=hu
          simpa only [threshold,if_pos hu',very] using (Finset.mem_filter.mp hz).2))
      (fun z hz=> deg z (back hz)) (fun z hz=> many z (back hz))
      (fun z hz=> agree z (back hz)) (fun z hz=> bad z (back hz))
  have cover:S ⊆ excluded ∪ (large ∪ small):=by
    intro z hz
    by_cases he:z∈excluded
    · exact Finset.mem_union_left _ he
    · have hr:z∈retained:=Finset.mem_sdiff.mpr ⟨hz,he⟩
      apply Finset.mem_union_right
      rcases lt_or_ge (G_val f.WF f.k (Az z)) threshold with gap | gap
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr,gap⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr,gap⟩)
  have total:=(Finset.card_le_card cover).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le large small) _))
  omega
private theorem hard_quartic_model_bound (core:JetStabilizedPricing)
    {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
    (f:Model u₀ u₁ q) (seed:wYZ q f.F≤1902) (lo:5242874≤ f.WF) (hi:f.WF < 5872020)
    (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
    (deg: ∀ z∈S,(P z).natDegree≤ wY)
    (onF: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many: ∀ z∈S,A≤(Az z).card)
    (agree: ∀ z∈S, ∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
    S.card≤6_140_000_000_000_000_000*q:=by
  have fitted z hz i hi:=(agree z hz i).mp hi
  by_cases dense:114*q+1≤ mixed q f.F
  · have bound:=BinaryHighFactor6410.high_factor hq f seed lo hi.le dense
      S P Az deg many fitted onF bad
    omega
  rcases B6410GroupedAlphabet.labels_or_small hq f (by omega) S P Az deg onF many agree bad with
    bound | twiceCharge
  · omega
  have charge:B6407LabelAlphabet.charge f < 194520:=by
    unfold B6407LabelAlphabet.charge B6410GroupedAlphabet.twiceCharge at *
    omega
  by_cases sparse:42*q+1≤ mixed q f.F
  · have threes:(B6407LabelAlphabet.forced f).card≤64840:=by
      unfold B6407LabelAlphabet.charge at charge
      omega
    by_cases b0:5283388≤ f.WF
    · have bound:=BinaryHighFactor6410.high_factor_of_order_three_cap43 (q:=q) 64840 5283388 42
        (BinaryHighFactor6410.sparse44_0 hq) hq f seed b0 hi.le sparse
        threes S P Az deg many fitted onF bad
      omega
    rcases sparse_width44 f lo hi.le seed S P Az deg onF many agree with small | vn
    · omega
    have few:(B6407LabelAlphabet.forced f).card≤40514:=by
      change B6407GateOrdinary.count f.k 3≤40514
      omega
    have bound:=BinaryHighFactor6410.high_factor_of_order_three_cap43 (q:=q) 40514 5242874 42
      (BinaryHighFactor6410.sparse44_1 hq) hq f seed lo hi.le sparse
      few S P Az deg many fitted onF bad
    omega
  exact (retained_bound core hq f seed lo hi (by omega) charge S P Az deg onF many agree bad).trans (by omega)
theorem linear_bound_6410 (core:B6407NativeLabelAssembly.JetStabilizedPricing):
    B6410FactorCases.LinearFactorBound 6_140_000_000_000_000_000 12_280_000_000_000_000_000:=by
  classical
  intro u₀ u₁ q hq F irr invariant slope hw _ hz S P Az deg onF many agree bad
  let W:=wdeg wY F
  obtain ⟨fc,hF_eq,_⟩:=
    (mem_kerD_iff_exists_unique_coords (wY:=wY) (W:=W) (s:=1) (by decide) F).mp
      ⟨invariant,slope.le,le_rfl⟩
  by_cases case4:(F.coeff 1).natDegree=4∧(F.coeff 0).natDegree≤5∧(W:ℚ)/wY < 28/5
  · obtain ⟨hquart,hdeg0,hlt⟩:=case4
    have ⟨hlo,hhi⟩:=wf_bounds irr slope hquart hlt
    have hdeg_all: ∀ j,(F.coeff j).natDegree≤5:=by
      intro j
      rcases (show j=0∨j=1∨2≤ j by omega) with rfl | rfl | hj2
      · exact hdeg0
      · omega
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega:F.natDegree < j)];simp
    let Loc (i:I):LocalPoly (Polynomial K):=
      B6402PrimarySystem.localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) fc
    have hLoc_ne (i:I):Loc i≠0:=
      B6401PointSurplus.localShift_ne_zero (Polynomial.C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ q i) fc
        (hF_eq ▸ irr.ne_zero)
    let k (i:I):ℕ:=B6401PointSurplus.exactTwOrd (Loc i)
    let f:Model u₀ u₁ q:={
      WF:=W
      fc:=fc
      F:=F
      eq:=hF_eq
      fw:=rfl
      qz:=hz.trans (by decide)
      slope:=slope
      invariant:=invariant
      irreducible:=irr
      lifted:=B6401Main.irreducible_liftCRat_of_irred irr (by omega)
      degree:=hdeg_all
      quartic:=hquart
      k:=k
      ord:=fun i=> B6401PointSurplus.twOrdGE_exactTwOrd (hLoc_ne i)
      exactOrd:=fun i=> B6401PointSurplus.exists_twCoeff_exactTwOrd (hLoc_ne i)
      lower:=(by decide:wY - 1≤5242874).trans hlo
    }
    have hcard_cap:S.card≤6_140_000_000_000_000_000*q:=
      hard_quartic_model_bound core hq f (f.qz.trans (by decide)) hlo hhi S P Az deg onF many agree bad
    have hQ:(S.card:ℚ)≤((6_140_000_000_000_000_000*q:ℕ):ℚ):=by exact_mod_cast hcard_cap
    rcases hq with rfl | rfl <;> (simp only [↓reduceIte,show (2:ℕ)≠1 by decide];norm_num at hQ ⊢;linarith)
  · have hW_cMax:(W:ℚ)/(wY:ℚ)≤ B6410CertsT1T2.cMax:=by
      rw [div_le_iff₀ (by decide:(0:ℚ) < wY)]
      have hnat:W≤20751299:=by omega
      have h:(W:ℚ)≤20751299:=by exact_mod_cast hnat
      norm_num [wY,B6410CertsT1T2.cMax]
      linarith
    have seed:wYZ q F≤365:=by omega
    have ci:=B6410CertsT1T2.small_linear (D_ZF:=365) u₀ u₁ hq hW_cMax le_rfl fc
      (hF_eq ▸ B6401Main.irreducible_liftCRat_of_irred irr (by omega))
      (hF_eq ▸ slope) (by rw [← hF_eq]) (hF_eq ▸ seed) S P Az deg (hF_eq ▸ onF) many agree bad (hF_eq ▸ case4)
    rcases hq with rfl | rfl <;> (simp only [↓reduceIte,show (2:ℕ)≠1 by decide];exact ci.trans (by norm_num))
end ProximityPrize.SubmissionBinaryLower.B6410LinearComplete
end
