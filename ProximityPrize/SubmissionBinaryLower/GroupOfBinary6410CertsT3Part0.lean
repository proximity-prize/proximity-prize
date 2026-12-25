import ProximityPrize.SubmissionBinaryLower.GroupOfLarge1X42Labels6430
import ProximityPrize.SubmissionBinaryLower.GroupOfUltra0X42Labels6430
import ProximityPrize.SubmissionBinaryLower.Ultra1X42Labels6430
import ProximityPrize.SubmissionBinaryLower.Binary6410CertsT1T2
import ProximityPrize.SubmissionBinaryLower.GradedTail6410
import ProximityPrize.SubmissionBinaryLower.NativeJetProtocol6407
set_option linter.all false





set_option Elab.async false
section
section
/-!
The large-gap interpolation certificate from the Astra 4 round-three analysis.
The moment calculations adapt the proof in `StrongFourthGates6430`.
-/
namespace ProximityPrize.SubmissionBinaryLower.BLarge2X42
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
 if k=0 then 2874 else if k=1 then 2872 else if k=2 then 2870 else 3438
def sourceWeight (t v:ℕ):ℕ:=8481721241+1140*v-2*t
noncomputable def orderCount (k:I→ℕ) (j:ℕ):ℕ:=
 (Finset.univ.filter fun i=> k i=j).card
theorem sourceWeight_cast (t v:ℕ) (ht:t≤629145):
  (sourceWeight t v:ℤ)=8481721241-2*(t:ℤ)+1140*(v:ℤ):=by
 unfold sourceWeight
 rw[Nat.cast_sub (by omega)]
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
  rankKerD 2874 1260=8465400345∧localMoment 2874 1260=20055708958025:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem source_rank1:
  rankKerD 2872 1260=8452501018∧localMoment 2872 1260=20014090050747:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem source_rank2:
  rankKerD 2870 1260=8439611775∧localMoment 2870 1260=19972529065965:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem source_rank3:
  rankKerD 3438 1260=12505392411∧localMoment 3438 1260=34255890762933:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem cofactor_rank0:
  rankKerD 2874 1259=8459965665∧localMoment 2874 1259=20039546813665:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem cofactor_rank1:
  rankKerD 2871 1259=8440633914∧localMoment 2871 1259=19977189687525:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem cofactor_rank2:
  rankKerD 2868 1259=8421324834∧localMoment 2868 1259=19914962738267:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem cofactor_rank3:
  rankKerD 3435 1259=12473513940∧localMoment 3435 1259=34139215730405:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private def localCost (q T H k:ℕ):ℤ:=
 (rankKerD (depth k) 1260:ℤ)*((T:ℤ)+1)-q*localMoment (depth k) 1260 -
  ((rankKerD (depth k-k) 1259:ℤ)*((T:ℤ)-H+1) -
   q*localMoment (depth k-k) 1259)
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
  affineMoments 1048575 1260 8088 1261 =
   ![795691,668380440,0,700846685682780,662475329641647795,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem source_mid:
  affineMoments 1048575 1260 8088 8087 =
   ![9399864,40879984662,0,42865724164287630,232751636350370860005,0,0,0]:=by
 apply extendPairReceipt 1048575 1260 8088 1261 3413 0 1260 0 1261 0 0 (by decide) _ _ source_early
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem source_full:
  affineMoments 1048575 1260 8088 8088 =
   ![9401124,40890174282,0,42876408744285960,232838042548817354715,0,0,0]:=by
 rw[show (8088:ℕ)=8087+1 by decide,momentsNext,source_mid]
 decide +kernel
private theorem source_moments:
  moments 1048575 1260 8088 =
   (9401124,40890174282,42876408744285960,232838042548817354715):=by
 rw[moments_eq_affineMoments,source_full];rfl
private theorem cofactor_early:
  affineMoments 1048575 1259 8083 1260 =
   ![794430,666791580,0,699180647602710,660376121660759595,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactor_mid:
  affineMoments 1048575 1259 8083 8082 =
   ![9386739,40797172470,0,42778889382623169,232135969970834131755,0,0,0]:=by
 apply extendPairReceipt 1048575 1259 8083 1260 3411 0 1259 0 1260 0 0 (by decide) _ _ cofactor_early
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactor_full:
  affineMoments 1048575 1259 8083 8083 =
   ![9387998,40807347708,0,42789558882017108,232222200864935946753,0,0,0]:=by
 rw[show (8083:ℕ)=8082+1 by decide,momentsNext,cofactor_mid]
 decide +kernel
private theorem cofactor_moments:
  moments 1048575 1259 8083 =
   (9387998,40807347708,42789558882017108,232222200864935946753):=by
 rw[moments_eq_affineMoments,cofactor_full];rfl
private def sourceDimension (q T:ℕ) (W:ℤ):ℤ:=
 (W+1)*(((T:ℤ)+1)*9401124-q*40890174282) -
  (((T:ℤ)+1)*42876408744285960-q*232838042548817354715)
private def cofactorDimension (q T H:ℕ) (W WF:ℤ):ℤ:=
 (W-WF+2)*(((T:ℤ)-H+1)*9387998-q*40807347708) -
  (((T:ℤ)-H+1)*42789558882017108-q*232222200864935946753)
private def margin (q H:ℕ) (W WF n₀ n₁ v:ℤ):ℤ:=
 let T:=20000000*q
 sourceDimension q T W-cofactorDimension q T H W WF-2*groupedCost q T H n₀ n₁ v
private theorem endpoint_positive (q:ℕ) (hq:q=1∨q=2) (upper:Bool)
  (t n₀ n₁ v:ℕ) (tHigh:t≤629145) (lower:320800≤ t) (gap:320821+2*v≤ t+4*n₀+2*n₁):
  0 < margin q ((if upper then 42 else 0)*q)
   (8481721241-2*(t:ℤ)+1140*(v:ℤ)) ((t:ℤ)+5242874) n₀ n₁ v:=by
 have hhigh:(t:ℤ)≤629145:=by exact_mod_cast tHigh
 have hl:(320800:ℤ)≤(t:ℤ):=by exact_mod_cast lower
 have hg:320821+2*(v:ℤ)≤(t:ℤ)+4*(n₀:ℤ)+2*(n₁:ℤ):=by
  exact_mod_cast gap
 have hn₀:0≤(n₀:ℤ):=by positivity
 have hn₁:0≤(n₁:ℤ):=by positivity
 have hv:0≤(v:ℤ):=by positivity
 rcases hq with rfl | rfl<;>cases upper <;>
  norm_num[margin,sourceDimension,cofactorDimension,groupedCost,localCost,depth,
   source_rank0.1,source_rank0.2,source_rank1.1,source_rank1.2,source_rank2.1,
   source_rank2.2,source_rank3.1,source_rank3.2,cofactor_rank0.1,cofactor_rank0.2,
   cofactor_rank1.1,cofactor_rank1.2,cofactor_rank2.1,cofactor_rank2.2,
   cofactor_rank3.1,cofactor_rank3.2] <;>
  linarith only[hl,hhigh,hg,hn₀,hn₁,hv]
private theorem margin_positive (q H:ℕ) (hq:q=1∨q=2) (height:H≤42*q)
  (t n₀ n₁ v:ℕ) (ht:t≤629145) (tHigh:t≤629145) (lower:320800≤ t) (gap:320821+2*v≤ t+4*n₀+2*n₁):
  0 < margin q H (sourceWeight t v) (t+5242874:ℕ) n₀ n₁ v:=by
 let M:=fun H=> margin q H (sourceWeight t v) (t+5242874:ℕ) n₀ n₁ v
 have p0:0<M 0:=by
  simpa only [M,sourceWeight_cast t v ht,Nat.cast_add,Nat.cast_ofNat,Bool.false_eq_true,
   ite_false,zero_mul] using endpoint_positive q hq false t n₀ n₁ v tHigh lower gap
 have p1:0<M (42*q):=by
  simpa only [M,sourceWeight_cast t v ht,Nat.cast_add,Nat.cast_ofNat,ite_true] using
   endpoint_positive q hq true t n₀ n₁ v tHigh lower gap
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
private theorem source_linear (W q T:ℕ) (hW:1048575*8087≤ W) (r:q*8087≤ T+1):
  (linearDimension 1048575 W 1260 q T 8087 1:ℤ)=sourceDimension q T W:=by
 have h:=dimension_eq_moments 1048575 W 1260 q T 8087 1 (by decide) (by decide) hW r
 dsimp only at h
 rw[source_moments] at h
 dsimp only at h
 zify at h
 unfold sourceDimension
 linear_combination h
private theorem cofactor_linear (W WF q T H:ℕ) (hWF:WF≤ W) (hT:H≤ T)
  (hW:1048575*8082≤ W-WF) (r:q*8082≤ T-H+1):
  (linearDimension 1048575 (W-WF) 1259 q (T-H) 8082 2:ℤ) =
   cofactorDimension q T H W WF:=by
 have h:=dimension_eq_moments 1048575 (W-WF) 1259 q (T-H) 8082 2
  (by decide) (by decide) hW r
 dsimp only at h
 rw[cofactor_moments] at h
 dsimp only at h
 zify [hWF,hT] at h
 unfold cofactorDimension
 linear_combination h
theorem slot_surplus (q H WF:ℕ) (hq:q=1∨q=2) (height:H≤42*q)
  (lo:5242874≤ WF) (hl:5563674≤ WF) (hi:WF<5872020) (k:I→ℕ) (cap: ∀ i,k i≤3)
  (gap:320821+2*orderCount k 3≤ WF-5242874+4*orderCount k 0+2*orderCount k 1):
  let W:=sourceWeight (WF-5242874) (orderCount k 3)
  let T:=20000000*q
  (∑ i,Fintype.card (Seeds (depth (k i)) 1260 q T)) +
    Fintype.card (TotalSlots wY (W-WF) 1259 q (T-H) 8082) <
   Fintype.card (TotalSlots wY W 1260 q T 8087) +
    ∑ i,Fintype.card (Seeds (depth (k i)-k i) 1259 q (T-H)):=by
 dsimp only
 let W:=sourceWeight (WF-5242874) (orderCount k 3)
 let T:=20000000*q
 change (∑ i,Fintype.card (Seeds (depth (k i)) 1260 q T)) +
   Fintype.card (TotalSlots wY (W-WF) 1259 q (T-H) 8082) <
  Fintype.card (TotalSlots wY W 1260 q T 8087) +
   ∑ i,Fintype.card (Seeds (depth (k i)-k i) 1259 q (T-H))
 have hT:H≤ T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have hsW:1048575*8087≤ W:=by dsimp[W,sourceWeight];omega
 have hcW:1048575*8082≤ W-WF:=by dsimp[W,sourceWeight];omega
 have hWF:WF≤ W:=by omega
 have hsT:q*8087≤ T+1:=by unfold T;rcases hq with rfl | rfl<;>decide
 have hcT:q*8082≤ T-H+1:=by unfold T;rcases hq with rfl | rfl<;>omega
 have hloc (i:I):
   localCost q T H (k i) =
    (Fintype.card (Seeds (depth (k i)) 1260 q T):ℤ) -
     Fintype.card (Seeds (depth (k i)-k i) 1259 q (T-H)):=by
  have hd:depth (k i)≤3438:=by unfold depth;split_ifs<;>decide
  have hc:=Nat.sub_le (depth (k i)) (k i)
  have hrs:q*(1260+2*depth (k i))≤ T+1:=by
   unfold T;rcases hq with rfl | rfl<;>omega
  have hrc:q*(1259+2*(depth (k i)-k i))≤ T-H+1:=by
   unfold T;rcases hq with rfl | rfl<;>omega
  have a:=seeds_exact _ _ _ _ hrs
  have b:=seeds_exact _ _ _ _ hrc
  unfold localCost
  zify [hT] at a b
  linarith only[a,b]
 have low:=(linearDimension_bounds 1048575 W 1260 q T 8087 (by decide) hsW).1
 have high:=(linearDimension_bounds 1048575 (W-WF) 1259 q (T-H) 8082 (by decide) hcW).2
 have hp:=margin_positive q H hq height (WF-5242874) (orderCount k 0) (orderCount k 1)
  (orderCount k 3) (by omega) (by omega) (by omega) gap
 rw[Nat.sub_add_cancel lo] at hp
 change 0 < margin q H W WF (orderCount k 0) (orderCount k 1) (orderCount k 3) at hp
 have hlin:(linearDimension 1048575 (W-WF) 1259 q (T-H) 8082 2:ℤ) +
   2*(∑ i,localCost q T H (k i))<(linearDimension 1048575 W 1260 q T 8087 1:ℤ):=by
  rw[source_linear W q T hsW hsT,cofactor_linear W WF q T H hWF hT hcW hcT,
   grouped_cost q T H k cap]
  unfold margin at hp
  dsimp only[T]
  linarith only[hp]
 simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
 change (∑ i,Fintype.card (Seeds (depth (k i)) 1260 q T)) +
   Fintype.card (TotalSlots 1048575 (W-WF) 1259 q (T-H) 8082) <
  Fintype.card (TotalSlots 1048575 W 1260 q T 8087) +
   ∑ i,Fintype.card (Seeds (depth (k i)-k i) 1259 q (T-H))
 omega
end Low35
end ProximityPrize.SubmissionBinaryLower.BLarge2X42
end
namespace ProximityPrize.SubmissionBinaryLower.BLarge2X42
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
    5*(Az.filter fun i=> 3≤ k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> k i=0).card:ℤ):=by
  have term (i:I):charge (k i)=(if k i=1 then (1:ℤ) else 0) +
    (if k i=2 then 3 else 0)+(if 3≤ k i then 5 else 0)-(if k i=0 then 1 else 0):=by
   unfold charge
   split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast
  ring
 unfold G_val
 rw[hsum,show ((wY-1:ℕ):ℤ)=1048574 by decide]
 ring
theorem profile_room (WF:ℕ) (lo:5242874≤ WF) (k:I→ℕ) (cap: ∀ i,k i≤3)
  (Az:Finset I) (many:1477540≤ Az.card) (forced: ∀ i,k i=3→i∈Az)
  (gap:82501≤ G_val WF k Az):
  320821+2*orderCount k 3≤ WF-5242874+4*orderCount k 0+2*orderCount k 1:=by
 have term (i:I):charge (k i)=3-(if k i=0 then 4 else 0) -
   (if k i=1 then 2 else 0)+(if k i=3 then 2 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge]
 have hsum:(∑ i∈Az,charge (k i)) =
   3*(Az.card:ℤ)-4*((Az.filter fun i=> k i=0).card:ℤ) -
    2*((Az.filter fun i=> k i=1).card:ℤ)+2*(orderCount k 3:ℤ):=by
  simp only[term,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
   sum_indicator,third_filter k Az forced,orderCount]
  ring
 have count_le (j:ℕ):(Az.filter fun i=> k i=j).card≤ orderCount k j:=by
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have h₀:=count_le 0
 have h₁:=count_le 1
 rw[gap_eq_charge,hsum] at gap
 omega
theorem profileUpper43 (WF:ℕ) (lo:5242874≤ WF) (k:I→ℕ) (cap: ∀ i,k i≤3)
  (Az:Finset I) (many:1477540≤ Az.card) (forced: ∀ i,k i=3→i∈Az)
  (narrow43:WF-5242874+4*orderCount k 0+2*orderCount k 1<429000):
  G_val WF k Az≤190679:=by
 have term (i:I):charge (k i)=3-(if k i=0 then 4 else 0) -
   (if k i=1 then 2 else 0)+(if k i=3 then 2 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge]
 have hsum:(∑ i∈Az,charge (k i)) =
   3*(Az.card:ℤ)-4*((Az.filter fun i=> k i=0).card:ℤ) -
    2*((Az.filter fun i=> k i=1).card:ℤ)+2*(orderCount k 3:ℤ):=by
  simp only[term,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
   sum_indicator,third_filter k Az forced,orderCount]
  ring
 have count_le (j:ℕ):(Az.filter fun i=> k i=j).card≤ orderCount k j:=by
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have h₀:=count_le 0
 have h₁:=count_le 1
 rw[gap_eq_charge,hsum]
 omega
theorem fit_load (WF:ℕ) (lo:5242874≤ WF) (hi:WF<5872020)
  (k:I→ℕ) (cap: ∀ i,k i≤3)
  (Az:Finset I) (many:1477540≤ Az.card) (forced: ∀ i,k i=3→i∈Az)
  (gap:82501≤ G_val WF k Az):
  sourceWeight (WF-5242874) (orderCount k 3) < ∑ i∈Az,2*depth (k i):=by
 have term (i:I):((2*depth (k i):ℕ):ℤ) =
   5746-2*charge (k i)+(if k i=3 then 1140 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth]
 have hsum:((∑ i∈Az,2*depth (k i):ℕ):ℤ) =
   5746*(Az.card:ℤ)-2*(∑ i∈Az,charge (k i))+1140*(orderCount k 3:ℤ):=by
  rw[Nat.cast_sum]
  simp only[term,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,sum_indicator,third_filter k Az forced,orderCount]
  ring
 have hW:=sourceWeight_cast (WF-5242874) (orderCount k 3) (by omega)
 rw[gap_eq_charge] at gap
 omega
theorem fit_order (k:I→ℕ) (cap: ∀ i,k i≤3)
  (Az:Finset I) (forced: ∀ i,k i=3→i∈Az) (ord:I→ℕ)
  (hord: ∀ i,resultantOrder (depth (k i)) (k i) 1260≤ ord i):
  5746*(Az.card:ℤ)+1258*(∑ i∈Az,charge (k i))+1140*(orderCount k 3:ℤ) ≤
   ∑ i∈Az,(ord i:ℤ):=by
 have term (i:I):5746+1258*charge (k i)+(if k i=3 then 1140 else 0) ≤
   (ord i:ℤ):=by
  have h:(resultantOrder (depth (k i)) (k i) 1260:ℤ)≤(ord i:ℤ):=by
   exact_mod_cast hord i
  have hk:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth,resultantOrder] at h ⊢<;>exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=> term i)
 simp only[Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,
  sum_indicator,third_filter k Az forced] at h
 rw[orderCount,mul_comm 5746 (Az.card:ℤ),mul_comm 1140]
 exact h
theorem weight_cap (WF v W:ℕ) (hi:WF<5872020) (hv:v≤84000)
  (hW:W≤ sourceWeight (WF-5242874) v+1260*(WF-(wY-1))):
  W≤14653763651:=by
 change W≤ sourceWeight (WF-5242874) v+1260*(WF-1048574) at hW
 unfold sourceWeight at hW
 omega
theorem deficit (WF W:ℕ) (lo:5242874≤ WF) (hi:WF<5872020)
  (k:I→ℕ) (Az:Finset I) (ord:I→ℕ)
  (hW:W≤ sourceWeight (WF-5242874) (orderCount k 3)+1260*(WF-(wY-1)))
  (bounded:G_val WF k Az≤190679)
  (hord:5746*(Az.card:ℤ)+1258*(∑ i∈Az,charge (k i))+1140*(orderCount k 3:ℤ) ≤
   ∑ i∈Az,(ord i:ℤ)):
  (W:ℤ)-(∑ i∈Az,(ord i:ℤ))+2*(2873:ℤ)*((Az.card:ℤ)-1477540) ≤
   240039183:=by
 have hg:=bounded
 rw[gap_eq_charge] at hg
 have hWs:=sourceWeight_cast (WF-5242874) (orderCount k 3) (by omega)
 change W≤_+1260*(WF-1048574) at hW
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
 degree:Q.natDegree≤13127
 seed: ∀ j a,((Q.coeff j).coeff a).natDegree≤20052920*q
 spatial:weightedSupportDegree Q wY ≤
  sourceWeight (f.WF-5242874) (orderCount f.k 3)+1260*(f.WF-(wY-1))
 order: ∀ i,resultantOrder (depth (f.k i)) (f.k i) 1260 ≤
  lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
 roots: ∀ (z:K) (P:K[X]) (Az:Finset I),P.natDegree≤ wY →
  evalContact (evalZContact f.F z) P=0 →
  (∀ i,i∈Az↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
  1477540≤ Az.card→(∀ i,f.k i=3→i∈Az) →
  82501≤ G_val f.WF f.k Az→triEval Q z P=0
theorem capture {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (lo:5242874≤ f.WF) (hi:f.WF<5872020) (hl:5563674≤ f.WF) (band:f.WF<5872020)
  (height:mixed q f.F≤42*q)
  (profile:320821+2*orderCount f.k 3 ≤
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1):
  ∃ Q,Capture f Q:=by
 let H:=mixed q f.F
 let T:=20000000*q
 let W:=sourceWeight (f.WF-5242874) (orderCount f.k 3)
 let m:=fun i=> depth (f.k i)
 let JB:=W/(wY-1)
 have hT:H≤ T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have excess:=Low35.slot_surplus q H f.WF hq height lo hl band f.k (model_order_cap f) profile
 change (∑ i,Fintype.card (Seeds (m i) 1260 q T)) +
   Fintype.card (TotalSlots wY (W-f.WF) 1259 q (T-H) 8082) <
  Fintype.card (TotalSlots wY W 1260 q T 8087) +
   ∑ i,Fintype.card (Seeds (m i-f.k i) 1259 q (T-H)) at excess
 have exRows:Fintype.card (ExceptionalRows Empty 1260 JB T H Empty.elim)=0:=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
 have exCols:
   Fintype.card (ExceptionalColumns Empty 1260 JB T H Empty.elim Empty.elim)=0:=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
 have surplus:
   (∑ i,Fintype.card (Seeds (m i) 1260 q T)) +
    (∑ r:Empty,Fintype.card (B6402RegularSystem.Tests (m (r.elim:I))
     1260 (r.elim:ℕ) 8087 (T+1260*H))) +
    Fintype.card (ExceptionalRows Empty 1260 JB T H Empty.elim) +
    Fintype.card (TotalSlots wY (W-wdeg wY f.F) 1259 q (T-mixed q f.F) 8082) <
   Fintype.card (TotalSlots wY W 1260 q T 8087) +
    (∑ i,Fintype.card (Seeds (m i-f.k i) 1259 q (T-H))) +
    Fintype.card (ExceptionalColumns Empty 1260 JB T H Empty.elim Empty.elim):=by
  rw[exRows,exCols,f.fw]
  simpa only [Finset.sum_empty,Finset.univ_eq_empty,add_zero] using excess
 obtain ⟨u,v,proper,total,primary,regular,_⟩:=
  B6407MixedTotal.interpolate (w:=wY) (W:=W) (WF:=f.WF)
   (s:=1260) (q:=q) (T:=T) (H:=H) (J:=8087) (JB:=JB)
   (by decide) (by decide) hT (le_refl JB)
   BinaryIRSProfile.domain (linePow u₀ u₁ q) (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
   f.k m (Empty.elim:Empty→I) (Empty.elim:Empty→I) Empty.elim Empty.elim
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.lifted
   (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.degree f.ord f.exactOrd
   Empty.elim Empty.elim Empty.elim (fun r=> r.elim) (fun r=> r.elim)
   (fun r=> r.elim) (fun r=> r.elim) surplus
 have resultDegree:=B6407MixedTotal.resultant_ordinate_cap f.F (source q T u) 1260 8087
  (f.degree 0) f.quartic.le total
 obtain ⟨Q,E,nonzero,degree,ecard,seed,spatial,order,root⟩:=
  cleared_from_solution
   (w:=wY) (W:=W) (WF:=f.WF) (s:=1260) (q:=q) (T:=T) (H:=H)
   (J:=8087) (by decide) (by decide)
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
 have hseed:T+1260*H≤20052920*q:=by
  calc
   T+1260*H≤ T+1260*(42*q):=Nat.add_le_add_left (Nat.mul_le_mul_left 1260 height) _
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
def priceWitness (q:ℕ):CapWitness:=if q=1 then ⟨true,914,1875659195,500,183,428782,9411097597,11284659640,0,0⟩ else ⟨true,914,1875659195,500,183,428782,9411097597,17864847007,0,0⟩
theorem allowance_receipt (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 2873 13127 14653763651 240039183 q
   (20052920*q) (200000000000000000*q) (priceWitness q)=true:=by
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
  (f:Model u₀ u₁ q) (lo:5242874≤ f.WF) (hi:f.WF<5872020)
  (height:mixed q f.F≤42*q) (charge:B6407LabelAlphabet.charge f<252000)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
  (hl:5563674≤ f.WF) (hu:f.WF<5872020)
  (narrow43:f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1<429000)
  (gap: ∀ z∈S,82501≤ G_val f.WF f.k (Az z)):
  S.card≤200000000000000000*q:=by
 by_cases nonempty:S.Nonempty
 ·obtain ⟨z₀,hz₀⟩:=nonempty
  let d (z:K) (hz:z∈S):NativeAt f z (P z) (Az z):=Classical.choice (native z hz)
  have deg (z:K) (hz:z∈S):(P z).natDegree≤ wY:=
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
  have hv:orderCount f.k 3≤84000:=by
   change (B6407LabelAlphabet.exceptions f).card+3*orderCount f.k 3<252000 at charge
   omega
  have cap:=model_order_cap f
  have profile:=profile_room f.WF lo f.k cap (Az z₀) (many z₀ hz₀) (forced z₀ hz₀) (gap z₀ hz₀)
  obtain ⟨Q,cert⟩:=capture hq f lo hi hl hu height profile
  have van (z:K) (hz:z∈S):triEval Q z (P z)=0:=
   cert.roots z (P z) (Az z) (deg z hz) (onF z hz)
    (fun i=> by rw[eval_linePow];exact agree z hz i) (many z hz) (forced z hz) (gap z hz)
  have defBound (z:K) (hz:z∈S):
    (weightedSupportDegree Q wY:ℤ) -
     (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
     2*(2873:ℤ)*((Az z).card-(A:ℤ))≤240039183:=
   deficit f.WF _ lo hi f.k (Az z) _ cert.spatial
    (profileUpper43 f.WF lo f.k cap (Az z) (many z hz) (forced z hz) narrow43) (fit_order f.k cap (Az z) (forced z hz) _ cert.order)
  have ticket:SliceTicket u₀ u₁ q S P Az (200000000000000000*q):=
   .lineOrder Q 2873 13127 (20052920*q) 14653763651 240039183 (priceWitness q)
    (allowance_receipt q hq) cert.nonzero cert.degree cert.seed
    (weight_cap f.WF _ _ hi hv cert.spatial) van defBound
  exact ticket.card_le hq deg many agree bad
 ·rw[Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.card_empty]
  exact Nat.zero_le _
end
end ProximityPrize.SubmissionBinaryLower.BLarge2X42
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
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem labels {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (lo:5242874≤ f.WF) (hi:f.WF<5872020)
  (height:mixed q f.F≤42*q) (charge:B6407LabelAlphabet.charge f<252000)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
  (narrow43:f.WF-5242874+4*BLarge0X42.orderCount f.k 0+2*BLarge0X42.orderCount f.k 1<429000)
  (gap: ∀ z∈S,(if BLarge0X42.shortBand f.WF f.k then 74501 else 82501)≤ G_val f.WF f.k (Az z)):
  S.card≤200000000000000000*q:=by
 by_cases h0:BLarge0X42.shortBand f.WF f.k
 ·exact BLarge0X42.labels hq f lo hi height charge S P Az native bad lo h0 narrow43 (by simpa only [if_pos h0] using gap)
 by_cases h1:f.WF<5563674
 ·exact BLarge1X42.labels hq f lo hi height charge S P Az native bad (by omega) (by omega) narrow43 (by simpa only [if_neg h0] using gap)
 exact BLarge2X42.labels hq f lo hi height charge S P Az native bad (by omega) (by omega) narrow43 (by simpa only [if_neg h0] using gap)
end ProximityPrize.SubmissionBinaryLower.B6430Large
namespace ProximityPrize.SubmissionBinaryLower.B6410LinearComplete
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6407HybridP64 (A BadOn6407 linePow)
open B6401FactorBound (G_val wdegBiDom_coeff_le_of_wdeg wdegBiDom_ge_natDegree_mul)
open B6407NativeLabelAssembly
open scoped Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem wf_bounds {F:ContactPoly (Polynomial K)}
  (hirr:Irreducible F) (hslope:F.natDegree=1)
  (hquart:(F.coeff 1).natDegree=4)
  (hlt:(wdeg wY F:ℚ)/(wY:ℚ)<28/5):
  5242874≤ wdeg wY F∧wdeg wY F<5872020:=by
 have hf1_ne:F.coeff 1≠0:=by
  rw[← hslope,Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr hirr.ne_zero
 have hw1:B6401SmallAlg.wdegBiDom wY (F.coeff 1)+(wY-1)≤ wdeg wY F:=by
  simpa only [one_mul] using wdegBiDom_coeff_le_of_wdeg (le_rfl:wdeg wY F≤ wdeg wY F) 1 hf1_ne
 have h1:=wdegBiDom_ge_natDegree_mul wY (F.coeff 1) hf1_ne
 rw[hquart] at h1
 have hwQ:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
 have hmul:(wdeg wY F:ℚ)*5<28*(wY:ℚ):=by
  have:=(div_lt_div_iff₀ hwQ (by norm_num:(0:ℚ)<5)).mp hlt
  linarith
 have hnat:wdeg wY F*5<28*wY:=by exact_mod_cast hmul
 have hw:wY=1048575:=rfl
 rw[hw] at hw1 h1 hnat ⊢
 omega
private theorem retained_bound (core:JetStabilizedPricing)
  {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (seed:wYZ q f.F≤1902) (lo:5242874≤ f.WF)
  (hi:f.WF<5872020) (height:mixed q f.F≤42*q)
  (charge:B6407LabelAlphabet.charge f<252000)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤ wY)
  (onF: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (many: ∀ z∈S,A≤(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  S.card≤6_140_000_000_000_000_000*q:=by
 classical
 obtain ⟨excluded,loss,native⟩:=
  retained_supply hq f lo hi.le seed (by omega) S P Az deg onF many agree
 let retained:=S \ excluded
 let very:Prop:=540000≤ f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1
 let ultra:Prop:=429000≤ f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1
 let threshold:ℤ:=if ultra then ((if very then (36000-((min 8300 (3*((f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1)-540000)/10):ℕ):ℤ)-(B6407GateOrdinary.count f.k 3:ℤ)/204) else (54600-(B6407GateOrdinary.count f.k 3:ℤ)/40-((min 17300 (((f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1)-429000)/5):ℕ):ℤ)))-(B6407GateOrdinary.count f.k 3:ℤ)/3) else (if BLarge0X42.shortBand f.WF f.k then 74501 else 82501)
 have gt:threshold≤(if BLarge0X42.shortBand f.WF f.k then 74501 else 82501):=by
  unfold threshold
  by_cases hu:ultra
  ·rw [if_pos hu]
   have bound (a b c:ℕ) :
     (if very then (36000-(a:ℤ)-(c:ℤ)/204) else (54600-(c:ℤ)/40-(b:ℤ)))-(c:ℤ)/3≤54600:=by
    split<;>omega
   refine le_trans (bound _ _ _) ?_
   split<;>decide
  ·rw [if_neg hu]
 let large:=retained.filter fun z=> threshold≤ G_val f.WF f.k (Az z)+(if ultra then (((Az z).card-1477540:ℕ):ℤ) else 0)
 let small:=retained.filter fun z=> G_val f.WF f.k (Az z)+(if ultra then (((Az z).card-1477540:ℕ):ℤ) else 0)<threshold
 have largeBound:large.card≤200_000_000_000_000_000*q:=by
  by_cases hu:ultra
  ·by_cases hv:very
   ·have profile:540000+0*BUltra0X42.orderCount f.k 3 ≤
      f.WF-5242874+4*BUltra0X42.orderCount f.k 0+2*BUltra0X42.orderCount f.k 1:=by
     simpa only [very,B6407GateOrdinary.count,BUltra0X42.orderCount,zero_mul,Nat.add_zero] using hv
    exact (BUltra0X42.labels hq f lo hi height charge large P Az
     (fun z hz=> native z (Finset.mem_filter.mp hz).1)
     (fun z hz=> bad z (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1)
     (by omega) (by omega) profile (fun z hz=> by simpa only [threshold,if_pos hu,if_pos hv,show BUltra0X42.orderCount=B6407GateOrdinary.count from rfl] using (Finset.mem_filter.mp hz).2)).trans (Nat.mul_le_mul_right q (by decide))
   ·have profile:429000+0*BUltra1X42.orderCount f.k 3 ≤
      f.WF-5242874+4*BUltra1X42.orderCount f.k 0+2*BUltra1X42.orderCount f.k 1:=by
     simpa only [ultra,B6407GateOrdinary.count,BUltra1X42.orderCount,zero_mul,Nat.add_zero] using hu
    exact (BUltra1X42.labels hq f lo hi height charge large P Az
     (fun z hz=> native z (Finset.mem_filter.mp hz).1)
     (fun z hz=> bad z (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1)
     (by omega) (by omega) (by have z:=lt_of_not_ge hv;change _<540000 at z;unfold BUltra1X42.orderCount;unfold B6407GateOrdinary.count at z;omega) profile (fun z hz=> by simpa only [threshold,if_pos hu,if_neg hv,show BUltra1X42.orderCount=B6407GateOrdinary.count from rfl] using (Finset.mem_filter.mp hz).2)).trans (Nat.mul_le_mul_right q (by decide))
  exact B6430Large.labels hq f lo hi height charge large P Az
    (fun z hz=> native z (Finset.mem_filter.mp hz).1)
    (fun z hz=> bad z (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1)
    (by have z:=lt_of_not_ge hu;change _<429000 at z;unfold BLarge0X42.orderCount;unfold B6407GateOrdinary.count at z;omega) (fun z hz=> by simpa only [threshold,if_neg hu,add_zero] using (Finset.mem_filter.mp hz).2)
 have back {z:K} (hz:z∈small):z∈S:=
  (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1
 have smallBound:small.card≤5_940_000_000_000_000_000*q-500_000_000*q:=
  card_le_of_family_payment hq
   (native_small_payment_6430 core hq f lo hi seed height charge small P Az
    (fun z hz=> native z (Finset.mem_filter.mp hz).1) (fun z hz=> bad z (back hz))
    (fun z hz=> by
     have raw:=lt_of_lt_of_le (Finset.mem_filter.mp hz).2 gt
     have pos:0≤(if ultra then (((Az z).card-1477540:ℕ):ℤ) else 0):=by split<;>positivity
     exact lt_of_le_of_lt (le_add_of_nonneg_right pos) raw)
    (fun hu z hz=> by
     have hu':ultra:=hu
     simpa only [threshold,if_pos hu',very] using (Finset.mem_filter.mp hz).2))
   (fun z hz=> deg z (back hz)) (fun z hz=> many z (back hz))
   (fun z hz=> agree z (back hz)) (fun z hz=> bad z (back hz))
 have cover:S ⊆ excluded ∪ (large ∪ small):=by
  intro z hz
  by_cases he:z∈excluded
  ·exact Finset.mem_union_left _ he
  ·have hr:z∈retained:=Finset.mem_sdiff.mpr ⟨hz,he⟩
   apply Finset.mem_union_right
   rcases lt_or_ge (G_val f.WF f.k (Az z)+(if ultra then (((Az z).card-1477540:ℕ):ℤ) else 0)) threshold with gap | gap
   ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr,gap⟩)
   ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr,gap⟩)
 have total:=(Finset.card_le_card cover).trans
  ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le large small) _))
 omega
private theorem hard_quartic_model_bound (core:JetStabilizedPricing)
  {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (seed:wYZ q f.F≤1902) (lo:5242874≤ f.WF) (hi:f.WF<5872020)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤ wY)
  (onF: ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
  (many: ∀ z∈S,A≤(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z)):
  S.card≤6_140_000_000_000_000_000*q:=by
 have fitted z hz i hi:=(agree z hz i).mp hi
 by_cases dense:120*q+1≤ mixed q f.F
 ·have bound:=BinaryHighFactor6410.high_factor hq f seed lo hi.le dense
   S P Az deg many fitted onF bad
  omega
 rcases B6410GroupedAlphabet.labels_or_small hq f (by omega) S P Az deg onF many agree bad with
  bound | twiceCharge
 ·omega
 have charge:B6407LabelAlphabet.charge f<252000:=by
  unfold B6407LabelAlphabet.charge B6410GroupedAlphabet.twiceCharge at *
  omega
 by_cases sparse:42*q+1≤ mixed q f.F
 ·have threes:(B6407LabelAlphabet.forced f).card≤84000:=by
   unfold B6407LabelAlphabet.charge at charge
   omega
  rcases sparse_width60 f lo hi.le seed S P Az deg onF many agree with small | orders
  ·omega
  have bound:=BinaryHighFactor6410.high_factor_of_low_orders60 hq f seed lo hi.le
   sparse threes orders S P Az deg many fitted onF bad
  omega
 exact retained_bound core hq f seed lo hi (by omega) charge S P Az deg onF many agree bad
theorem linear_bound_6410 (core:B6407NativeLabelAssembly.JetStabilizedPricing):
  B6410FactorCases.LinearFactorBound 6_140_000_000_000_000_000 12_280_000_000_000_000_000:=by
 classical
 intro u₀ u₁ q hq F irr invariant slope hw _ hz S P Az deg onF many agree bad
 let W:=wdeg wY F
 obtain ⟨fc,hF_eq,_⟩:=
  (mem_kerD_iff_exists_unique_coords (wY:=wY) (W:=W) (s:=1) (by decide) F).mp
   ⟨invariant,slope.le,le_rfl⟩
 by_cases case4:(F.coeff 1).natDegree=4∧(F.coeff 0).natDegree≤5∧(W:ℚ)/wY<28/5
 ·obtain ⟨hquart,hdeg0,hlt⟩:=case4
  have ⟨hlo,hhi⟩:=wf_bounds irr slope hquart hlt
  have hdeg_all: ∀ j,(F.coeff j).natDegree≤5:=by
   intro j
   rcases (show j=0∨j=1∨2≤ j by omega) with rfl | rfl | hj2
   ·exact hdeg0
   ·omega
   ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega:F.natDegree<j)];simp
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
   lower:=(by decide:wY-1≤5242874).trans hlo
  }
  have hcard_cap:S.card≤6_140_000_000_000_000_000*q:=
   hard_quartic_model_bound core hq f (f.qz.trans (by decide)) hlo hhi S P Az deg onF many agree bad
  have hQ:(S.card:ℚ)≤((6_140_000_000_000_000_000*q:ℕ):ℚ):=by exact_mod_cast hcard_cap
  rcases hq with rfl | rfl<;>(simp only[↓reduceIte,show (2:ℕ)≠1 by decide];norm_num at hQ ⊢;linarith)
 ·have hW_cMax:(W:ℚ)/(wY:ℚ)≤ B6410CertsT1T2.cMax:=by
   rw[div_le_iff₀ (by decide:(0:ℚ)<wY)]
   have hnat:W≤20751299:=by omega
   have h:(W:ℚ)≤20751299:=by exact_mod_cast hnat
   norm_num[wY,B6410CertsT1T2.cMax]
   linarith
  have seed:wYZ q F≤468:=by omega
  have ci:=B6410CertsT1T2.small_linear (D_ZF:=468) u₀ u₁ hq hW_cMax le_rfl fc
   (hF_eq ▸ B6401Main.irreducible_liftCRat_of_irred irr (by omega))
   (hF_eq ▸ slope) (by rw[← hF_eq]) (hF_eq ▸ seed) S P Az deg (hF_eq ▸ onF) many agree bad (hF_eq ▸ case4)
  rcases hq with rfl | rfl<;>(simp only[↓reduceIte,show (2:ℕ)≠1 by decide];exact ci.trans (by norm_num))
end ProximityPrize.SubmissionBinaryLower.B6410LinearComplete
namespace ProximityPrize.SubmissionBinaryLower.B6410CertsT3
open B6407IntSmallCerts B6410PointSurplus
set_option maxHeartbeats 1950000
set_option maxRecDepth 65536
def checkT3Entry (c:T3Cert):Bool:=
 B6410TiltedT3.recoveryRow c || B6410PointSurplus.checkT3Cert c
def certsT3_2B:List T3_2BCert:=[
 ⟨11534323,1048575,284,25,30,8,0,0,0,0,8442439863,0,0,2392038947,4538946163,100000000000,544673540,1180126003,240601030913200,1765747,5360909209,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨284,25,287,25,95,14,0,0,0,0,5204660258,0,1376894249,0,2478409647,100000000000,495681930,798598664,2195929411720050,286317,2781137137,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
]
theorem certsT3_2B_ok:certsT3_2B.all B6410PointSurplus.checkT3_2BCert=true:=by decide +kernel
def certsT3_0Block0:List T3Cert:=[
 ⟨2,2,2,false,0,0,4194298,1048575,1979,100,310,56,20989833051,6996611017,6996611017,0,16694588970,16694588970,0,0,0,100000000000,0,20989249999983000,1843721,9288348945,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,2,3,true,4,0,4194298,1048575,1979,100,170,12,0,0,0,0,0,56153211,0,0,14038303,1000000000,0,58114344404200,14519565,7758545129,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,2,3,true,6,0,6291448,1048575,1979,100,100,12,0,0,0,0,0,75112501,0,0,12518751,1000000000,0,21088499970000,5600345,635826496,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,2,3,true,8,0,8388598,1048575,1979,100,100,12,0,0,0,0,0,80120000,0,0,10015000,1000000000,0,21288800000000,15471251,623313022,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,2,3,true,10,0,10485748,1048575,1979,100,10,2,0,0,0,0,0,240,0,0,24,10000,0,2118000,1958505,536628131,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,2,3,true,12,0,12582898,1048575,1979,100,8,2,0,0,0,0,0,25836561,0,0,2153047,1000000000,0,138322860608,9859875,881487413,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,2,3,true,14,0,14680048,1048575,1979,100,8,2,0,0,0,0,0,2278964748,0,0,162783196,100000000000,0,14016515047424,99072431,8011406223,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,2,3,true,16,0,16777198,1048575,1979,100,8,6,0,0,0,0,0,125000000,0,0,7812500,1000000000,0,243000000000,159023899,994526444,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,2,3,true,18,0,18874348,1048575,1979,100,8,2,0,0,0,0,0,2109375000,0,0,117187500,100000000000,0,14140000000000,113013413,8115631759,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,2,4,true,5,0,5242873,1048575,1979,100,100,12,117939153,39313051,39313051,0,0,0,71535715,0,14307143,1000000000,0,20945428560000,12698556,7595563757,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,2,4,true,6,0,6291448,1048575,1979,100,100,12,0,0,0,0,0,0,75112500,0,12518750,1000000000,0,21088500000000,8372900,950605681,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,2,4,true,8,0,8388598,1048575,1979,100,100,12,0,0,0,0,0,0,80120000,0,10015000,1000000000,0,21288800000000,9729412,391983419,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,2,4,true,10,0,10485748,1048575,1979,100,10,2,0,0,0,0,0,0,240,0,24,10000,0,2118000,3484982,954882581,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,2,4,true,12,0,12582898,1048575,1979,100,8,2,0,0,0,0,0,0,25836561,0,2153047,1000000000,0,138322860608,85502,7644009,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,2,4,true,14,0,14680048,1048575,1979,100,8,2,0,0,0,0,0,0,2278964748,0,162783196,100000000000,0,14016515047424,72872764,5892795459,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,2,4,true,16,0,16777198,1048575,1979,100,8,6,0,0,0,0,0,0,125000000,0,7812500,1000000000,0,243000000000,117403983,734237987,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,2,4,true,18,0,18874348,1048575,1979,100,8,2,0,0,0,0,0,0,2109375000,0,117187500,100000000000,0,14140000000000,112029884,8045006241,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,2,6,false,0,0,7340023,1048575,1979,100,100,12,8239291360,3962145680,105000001,0,9910000000,3857145680,9910000000,0,0,100000000000,0,2211100000000000,1360979,6636862366,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,2,8,false,0,0,9437173,1048575,1979,100,8,6,0,0,0,0,24366393261,0,24366393261,0,0,100000000000,0,21262203325184,6046213,6076100769,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,2,10,false,0,0,11534323,1048575,1979,100,10,2,0,0,0,0,28,0,28,0,0,1000,0,214200,488591,1421691544,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,2,12,false,0,0,13631473,1048575,1979,100,8,2,0,0,0,0,28194357,0,28194357,0,0,1000000000,0,140173366912,5620951,644204786,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,2,14,false,0,0,15728623,1048575,1979,100,8,6,0,0,0,0,140625000,0,140625000,0,0,1000000000,0,247000000000,35293193,244626041,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,2,16,false,0,0,17825773,1048575,1979,100,8,6,0,0,0,0,140625000,0,140625000,0,0,1000000000,0,247000000000,35293193,244626041,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,2,18,false,0,0,19922923,1048575,1979,100,8,2,0,0,0,0,8,0,8,0,0,1000,0,150880,11382950,7531216803,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
]
theorem certsT3_0Block0_ok:certsT3_0Block0.all checkT3Entry=true:=by decide +kernel
def certsT3_0Block1:List T3Cert:=[
 ⟨4,2,2,false,0,0,6291448,1048575,1979,100,100,12,78101102,39050551,0,0,100150000,100150000,0,0,0,1000000000,0,21088500000000,15263506,927238491,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,3,true,6,0,6291448,1048575,1979,100,100,12,0,0,0,0,0,75112500,0,0,12518750,1000000000,0,21088500000000,8286423,940785721,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,3,true,8,0,8388598,1048575,1979,100,100,12,0,0,0,0,0,80120000,0,0,10015000,1000000000,0,21288800000000,15471251,623313022,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,3,true,10,0,10485748,1048575,1979,100,10,2,0,0,0,0,0,240,0,0,24,10000,0,2118000,1958505,536628131,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,3,true,12,0,12582898,1048575,1979,100,8,2,0,0,0,0,0,25836561,0,0,2153047,1000000000,0,138322860608,9795011,875688358,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,3,true,14,0,14680048,1048575,1979,100,8,2,0,0,0,0,0,2278964748,0,0,162783196,100000000000,0,14016515047424,99072431,8011406223,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,3,true,16,0,16777198,1048575,1979,100,8,6,0,0,0,0,0,125000000,0,0,7812500,1000000000,0,243000000000,159023899,994526444,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,3,true,18,0,18874348,1048575,1979,100,8,2,0,0,0,0,0,2109375000,0,0,117187500,100000000000,0,14140000000000,113013413,8115631759,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,4,true,6,0,6291448,1048575,1979,100,100,12,0,0,0,0,54627273,0,0,27313637,9104546,1000000000,0,21361636340000,224779,5729545782,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,4,true,8,0,8388598,1048575,1979,100,50,7,0,0,0,0,0,0,0,22800001,11400001,1000000000,0,5373999990000,11874052,744466111,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,4,true,10,0,10485748,1048575,1979,100,10,2,0,0,0,0,0,0,0,729166667,291666667,100000000000,0,21012499999400,33993902,8457743009,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,4,true,12,0,12582898,1048575,1979,100,10,2,0,0,0,0,0,0,0,6,2,1000,0,213800,3004926,405554897,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,4,true,14,0,14680048,1048575,1979,100,100,12,0,0,0,0,0,0,0,21448438,6128125,1000000000,0,22091718740000,747088,10932799,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,4,true,16,0,16777198,1048575,1979,100,8,6,0,0,0,0,0,0,0,31250000,7812500,1000000000,0,247000000000,105702110,732647927,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,4,true,18,0,18874348,1048575,1979,100,8,6,0,0,0,0,0,0,0,31640626,7031250,1000000000,0,247449999872,28351592,198935845,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,5,true,6,0,6291448,1048575,1979,100,100,16,0,0,0,0,4256805118,0,0,3231063300,1444574681,100000000000,0,2195087240380000,2508775,8644592912,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,5,true,8,0,8388598,1048575,1979,100,50,7,0,0,0,0,0,0,0,20019513,12512196,1000000000,0,5382341455000,8646256,904927625,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,5,true,10,0,10485748,1048575,1979,100,8,6,0,0,0,0,0,0,0,37867740,18933870,1000000000,0,216835151360,4822790,126393223,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,5,true,12,0,12582898,1048575,1979,100,10,2,2,2,2,2,2,2,2,4510113,1879215,1000000000,2,215515275700,3025271,762667704,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,5,true,14,0,14680048,1048575,1979,100,100,12,0,0,0,0,0,0,0,17158750,6128125,1000000000,0,22349100000000,20644528,333514055,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,5,true,16,0,16777198,1048575,1979,100,8,6,0,0,0,0,0,0,0,21693406,6779190,1000000000,0,258605556736,129559229,958544384,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,5,true,18,0,18874348,1048575,1979,100,8,6,0,0,0,0,0,0,0,15661528,4350425,1000000000,0,276233586688,77712415,577794719,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,6,true,7,0,7340023,1048575,1979,100,170,16,0,0,0,0,0,1405615442,0,1312087135,1124646116,100000000000,0,6130756818092200,1771474,9891405947,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,6,true,8,0,8388598,1048575,1979,100,28,4,106717687,21343537,21343537,0,0,0,0,10374150,7780612,1000000000,0,1711000004544,827644,3499150395,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
]
theorem certsT3_0Block1_ok:certsT3_0Block1.all checkT3Entry=true:=by decide +kernel
def certsT3_0Block2:List T3Cert:=[
 ⟨4,2,6,true,10,0,10485748,1048575,1979,100,50,7,0,0,0,0,0,0,0,13944445,8366667,1000000000,0,5597833315000,19198711,879146685,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,6,true,12,0,12582898,1048575,1979,100,10,2,0,0,0,0,0,0,0,4,2,1000,0,215000,4079819,925251806,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,6,true,14,0,14680048,1048575,1979,100,100,12,0,0,0,0,0,0,0,14298959,6128125,1000000000,0,22520687460000,56731213,984740391,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,6,true,16,0,16777198,1048575,1979,100,100,12,0,0,0,0,0,0,0,14370371,5388889,1000000000,0,22647110980000,23790471,313052062,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,6,true,18,0,18874348,1048575,1979,100,8,6,0,0,0,0,0,0,0,13029696,4343232,1000000000,0,277304972800,120680073,924090223,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,8,true,9,0,9437173,1048575,1979,100,50,7,0,0,0,0,21265221,31833642,0,10568422,10568422,1000000000,0,5582421010000,8483569,995393383,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,8,true,10,0,10485748,1048575,1979,100,8,6,0,1,0,0,0,0,0,23626184,18900948,1000000000,0,222379762688,14776067,836563702,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,8,true,12,0,12582898,1048575,1979,100,10,2,0,0,0,0,0,0,0,3,2,1000,0,215600,12232679,8445375417,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,8,true,14,0,14680048,1048575,1979,100,8,2,0,0,0,0,0,0,0,2869085,1639477,1000000000,0,141923855232,416853,62297569,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,8,true,16,0,16777198,1048575,1979,100,100,12,0,0,0,0,0,0,0,10777778,5388889,1000000000,0,22862666560000,69294481,981419780,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,8,true,18,0,18874348,1048575,1979,100,8,6,0,0,0,0,0,0,0,9788455,4350425,1000000000,0,278488846720,101574654,808144679,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,10,false,0,0,11534323,1048575,1979,100,100,12,79676102,39838051,0,0,98050000,39838051,0,9805000,0,1000000000,0,23525700000000,8335453,878328466,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,12,false,0,0,13631473,1048575,1979,100,100,12,78626102,39313051,0,0,98050000,39313051,0,8170834,0,1000000000,0,23623749960000,10209194,368014023,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,14,false,0,0,15728623,1048575,1979,100,10,2,911009544,455504772,0,0,2500000000,455504772,0,178571429,0,100000000000,0,21992857142600,6443725,2040055044,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,16,false,0,0,17825773,1048575,1979,100,8,2,0,0,0,0,20357896,0,0,1272368,0,1000000000,0,145693981696,4716671,982553422,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,18,false,0,0,19922923,1048575,1979,100,8,6,171875001,85937501,0,0,85937500,85937500,0,4774306,0,1000000000,0,284166666496,90657645,853194133,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,4,4,true,6,0,6291448,1048575,1979,100,100,12,0,0,0,0,0,60090001,0,0,10015001,1000000000,0,21088499950000,8510107,966181343,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,4,4,true,8,0,8388598,1048575,1979,100,50,7,0,0,0,0,0,68400001,0,0,8550001,1000000000,0,5373999997500,10553188,487450665,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,4,4,true,10,0,10485748,1048575,1979,100,8,6,0,0,0,0,0,162165067,0,0,16216507,1000000000,0,210652901376,2413959,38424571,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,4,4,true,12,0,12582898,1048575,1979,100,10,2,0,0,0,0,0,197,0,0,16,10000,0,2150000,149449,31566496,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,4,4,true,14,0,14680048,1048575,1979,100,100,12,0,0,0,0,0,76261112,0,0,5447223,1000000000,0,22044055480000,61818283,889137436,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,4,4,true,16,0,16777198,1048575,1979,100,8,6,0,0,0,0,0,112500000,0,0,7031250,1000000000,0,247000000000,109790045,760982339,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,4,4,true,18,0,18874348,1048575,1979,100,8,6,0,0,0,0,0,115056819,0,0,6392046,1000000000,0,247818181312,21680823,153679648,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,4,5,true,6,0,6291448,1048575,151,16,125,22,65658463,0,65658463,0,0,92793600,0,0,15465601,1000000000,0,35388400000000,17314,217000819,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,4,5,true,6,0,151,16,103,8,100,12,0,0,0,0,0,59460000,0,0,9910000,1000000000,0,21714600000000,19594972,656192509,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,4,5,true,6,0,103,8,1979,100,100,12,0,0,0,0,0,58830001,0,0,9805000,1000000000,0,21760800000000,51600154,792100509,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
]
theorem certsT3_0Block2_ok:certsT3_0Block2.all checkT3Entry=true:=by decide +kernel
def certsT3_0Block3a:List T3Cert:=[
 ⟨4,4,5,true,8,0,8388598,1048575,1979,100,28,4,15943878,3188776,3188776,0,0,51870748,0,0,6483844,1000000000,0,1711000001408,28323,938694733,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
]
theorem certsT3_0Block3a_ok:certsT3_0Block3a.all checkT3Entry=true:=by decide +kernel
def certsT3_0Block3b:List T3Cert:=[
 ⟨4,4,5,true,10,0,10485748,1048575,1979,100,50,7,0,0,0,0,0,71714286,0,0,7171429,1000000000,0,5627714280000,2888182,153220785,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,4,5,true,12,0,12582898,1048575,1979,100,10,2,0,0,0,0,0,22500000,0,0,1875000,1000000000,0,214500000000,26715109,8054697062,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,4,5,true,14,0,14680048,1048575,1979,100,8,2,0,0,0,0,0,20409847,0,0,1457846,1000000000,0,142042994176,1756531,283199605,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,4,5,true,16,0,16777198,1048575,1979,100,100,12,0,0,0,0,0,77600000,0,0,4850000,1000000000,0,22992000000000,63643633,944645352,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,4,5,true,18,0,18874348,1048575,1979,100,100,12,0,0,0,0,0,79363637,0,0,4409091,1000000000,0,23097818140000,5965816,70436239,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,4,6,true,7,0,7340023,1048575,71,10,264,56,0,0,0,0,0,8137642311,12359585003,0,1765655000,100000000000,0,16565281818880000,62400361477,250000000000000,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,4,6,true,7,0,71,10,1979,100,264,56,0,0,0,0,0,0,12359585003,0,1765655000,100000000000,0,16565281818880000,329937,557326679,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,4,6,true,8,0,8388598,1048575,1979,100,28,4,15943878,3188776,3188776,0,0,0,51870748,0,6483844,1000000000,0,1711000001408,237551,7875998665,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,4,6,true,10,0,10485748,1048575,1979,100,50,7,0,0,0,0,0,0,71714286,0,7171429,1000000000,0,5627714280000,13315911,706422268,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,4,6,true,12,0,12582898,1048575,1979,100,10,2,0,0,0,0,0,0,22500000,0,1875000,1000000000,0,214500000000,519501,156631588,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,4,6,true,14,0,14680048,1048575,1979,100,8,2,0,0,0,0,0,0,20409847,0,1457846,1000000000,0,142042994176,4274359,689141114,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,4,6,true,16,0,16777198,1048575,1979,100,100,12,0,0,0,0,0,0,77600000,0,4850001,1000000000,0,22991999920000,37348863,554359690,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,4,6,true,18,0,18874348,1048575,1979,100,100,12,0,0,0,0,0,0,79363637,0,4409091,1000000000,0,23097818140000,78202289,923306440,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,4,8,true,9,0,9437173,1048575,1979,100,50,7,0,0,0,0,37117852,37117852,69507693,0,7723077,1000000000,0,5594615380000,4457620,395649769,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,4,8,true,10,0,10485748,1048575,1979,100,40,6,0,0,0,0,0,0,72098215,0,7209822,1000000000,0,3611142851200,16646529,880624091,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,4,8,true,12,0,12582898,1048575,1979,100,10,2,0,0,0,0,0,0,22500000,0,1875000,1000000000,0,214500000000,519501,156631588,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,4,8,true,14,0,14680048,1048575,1979,100,8,2,0,0,0,0,0,0,20409847,0,1457846,1000000000,0,142042994176,4274359,689141114,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,4,8,true,16,0,16777198,1048575,1979,100,100,12,0,0,0,0,0,0,77600001,0,4850001,1000000000,0,22991999860000,47823343,709829629,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,4,8,true,18,0,18874348,1048575,1979,100,100,12,0,0,0,0,0,0,79363637,0,4409091,1000000000,0,23097818140000,78135209,922514445,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,4,10,false,0,0,11534323,1048575,1979,100,100,12,159352203,39838051,0,0,98050001,39838051,98050000,0,0,1000000000,0,24114000000000,4057123,8054414626,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,4,12,false,0,0,13631473,1048575,1979,100,100,12,161452203,40363051,0,0,97000000,40363051,97000001,0,0,1000000000,0,24156000000000,9148939,385700126,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,4,14,false,0,0,15728623,1048575,1979,100,10,2,18113009,4528252,0,0,25000000,4528252,25000000,0,0,1000000000,0,221000000100,3449601,1824737504,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,4,16,false,0,0,17825773,1048575,1979,100,8,2,190655752,47663938,0,0,156250000,47663938,156250000,0,0,10000000000,0,1480000000000,17176348,9942737635,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,4,18,false,0,0,19922923,1048575,1979,100,8,6,343750001,85937500,0,0,85937500,85937501,85937500,0,0,1000000000,0,286000000064,97460405,834926648,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
]
theorem certsT3_0Block3b_ok:certsT3_0Block3b.all checkT3Entry=true:=by decide +kernel
def certsT3_0Block3:List T3Cert:=certsT3_0Block3a ++ certsT3_0Block3b
theorem certsT3_0Block3_ok:certsT3_0Block3.all checkT3Entry=true:=by
 rw[certsT3_0Block3,List.all_append,certsT3_0Block3a_ok,certsT3_0Block3b_ok];rfl
def certsT3_0Block4:List T3Cert:=[
 ⟨6,2,2,false,0,0,8388598,1048575,1979,100,8,6,0,0,0,0,262259118,262259118,0,0,0,1000000000,0,191077082240,25952944,731957023,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,3,false,0,0,8388598,1048575,1979,100,100,12,79151102,39575551,0,0,99100000,0,39575551,19820000,0,1000000000,0,22111000000000,7105868,563772431,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,4,true,8,0,8388598,1048575,1979,100,170,12,0,0,0,0,0,0,0,8901705,6676279,1000000000,0,60459592524800,5140049,928198204,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,4,true,10,0,10485748,1048575,1979,100,8,3,0,0,0,0,0,0,0,1300964393,780578636,100000000000,0,15735453053824,40541476,2429646721,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,4,true,12,0,12582898,1048575,1979,100,8,2,0,0,0,0,0,0,0,4289711,2144856,1000000000,0,139469256576,2913520,416929093,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,4,true,14,0,14680048,1048575,1979,100,8,2,0,0,0,0,0,0,0,3809419,1632608,1000000000,0,141108572288,970784,95690749,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,4,true,16,0,16777198,1048575,1979,100,8,2,0,0,0,0,0,0,0,3472223,1302084,1000000000,0,142222219776,10962365,886604109,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,4,true,18,0,18874348,1048575,1979,100,8,2,0,0,0,0,0,0,0,3515626,1171875,1000000000,0,142299999872,10521351,872372083,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,5,true,8,0,8388598,1048575,1979,100,50,7,147257143,29451429,29451429,0,0,0,0,11474286,10040000,1000000000,0,5584685710000,182287,4307977441,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,5,true,10,0,10485748,1048575,1979,100,50,7,0,0,0,0,0,0,0,11952381,8366667,1000000000,0,5627714277500,14318392,759604467,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,5,true,12,0,12582898,1048575,1979,100,10,2,0,0,0,0,0,0,0,367346939,214285715,100000000000,0,21422448978100,30991977,7972768675,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,5,true,14,0,14680048,1048575,1979,100,8,2,0,0,0,0,0,0,0,3277159,1638579,1000000000,0,141771522688,6442527,879943891,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,5,true,16,0,16777198,1048575,1979,100,100,12,0,0,0,0,0,0,0,12317461,5388889,1000000000,0,22770285580000,13701153,187903532,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,5,true,18,0,18874348,1048575,1979,100,100,12,0,0,0,0,0,0,0,12471429,4850000,1000000000,0,22825714260000,44634737,487807630,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,6,true,8,0,8388598,1048575,1979,100,310,75,34193736068,6838747214,6838747214,0,5194099284,0,0,2597049642,1947787232,100000000000,0,24283552940864800,1271327,8944112465,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,6,true,10,0,10485748,1048575,1979,100,40,6,0,0,0,0,0,0,0,11470171,9176137,1000000000,0,3609045440000,10720797,732156491,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,6,true,12,0,12582898,1048575,1979,100,10,2,0,0,0,0,0,0,0,321428572,214285715,100000000000,0,21514285712000,7984511,5017577516,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,6,true,14,0,14680048,1048575,1979,100,8,3,0,0,0,0,0,0,0,768067366,438895638,100000000000,0,16968586372096,213971165,7174332947,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,6,true,16,0,16777198,1048575,1979,100,100,12,0,0,0,0,0,0,0,10777778,5388889,1000000000,0,23078222120000,38157332,585078351,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,6,true,18,0,18874348,1048575,1979,100,100,12,0,0,0,0,0,0,0,10912500,4850000,1000000000,0,23137500000000,65522817,782772763,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,7,true,8,0,8388598,1048575,202,25,310,75,22309940626,4461988126,4461988126,0,7791148926,0,0,2597049642,1947787232,100000000000,0,24283552940864800,496614,2886948851,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,7,true,8,0,202,25,1979,100,240,56,0,0,0,0,4973039216,0,0,2486519608,1864889706,100000000000,0,14427947058688000,600399,6435952097,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,7,true,10,0,10485748,1048575,1979,100,50,7,0,0,0,0,0,0,0,10680852,9612766,1000000000,0,5641446780000,9576823,957686521,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,7,true,12,0,12582898,1048575,1979,100,40,6,0,0,0,0,0,0,0,9345239,7008929,1000000000,0,3732523769600,15529833,674570579,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,7,true,14,0,14680048,1048575,1979,100,10,2,0,0,0,0,0,0,0,23,15,10000,0,2195500,304681,289717139,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,7,true,16,0,16777198,1048575,1979,100,8,2,0,0,0,0,0,0,0,2204034,1239769,1000000000,0,144196457472,6008969,878886997,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,7,true,18,0,18874348,1048575,1979,100,100,12,0,0,0,0,0,0,0,9700000,4850000,1000000000,0,23380000000000,38327415,493632991,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,8,true,9,0,9437173,1048575,1979,100,50,9,0,0,0,0,1991176471,252904265,0,1592941177,1194705883,100000000000,0,583764705860000,578023,7067835685,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,8,true,10,0,10485748,1048575,1979,100,40,6,0,0,0,0,0,0,0,10093750,10093750,1000000000,0,3629600000000,5793411,977717639,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,8,true,12,0,12582898,1048575,1979,100,40,6,0,0,0,0,0,0,0,8410715,7008929,1000000000,0,3762428537600,11369920,619641803,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
]
theorem certsT3_0Block4_ok:certsT3_0Block4.all checkT3Entry=true:=by decide +kernel
def certsT3_0Block5:List T3Cert:=[
 ⟨6,2,8,true,14,0,14680048,1048575,1979,100,10,2,0,0,0,0,0,0,0,21,15,10000,0,2198000,3032050,9446184763,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,8,true,16,0,16777198,1048575,1979,100,8,2,0,0,0,0,0,0,0,1984903,1240564,1000000000,0,144472467712,5620487,980721004,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,8,true,18,0,18874348,1048575,1979,100,100,12,0,0,0,0,0,0,0,8730000,4850000,1000000000,0,23574000000000,13112693,180135397,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,10,true,11,0,11534323,1048575,1979,100,28,5,0,0,0,0,0,3239871115,0,748669033,898402840,100000000000,0,187591304340736,21388052,8522612865,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,10,true,12,0,12582898,1048575,1979,100,40,6,0,0,0,0,0,0,0,7008929,7008929,1000000000,0,3807285689600,2274677,200584456,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,10,true,14,0,14680048,1048575,1979,100,8,6,0,0,0,0,0,0,0,11438511,9804438,1000000000,0,256239472384,47912386,700265795,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,10,true,16,0,16777198,1048575,1979,100,8,3,2,2,2,2,2,2,2,2218360,1663771,1000000000,2,189956818304,7587519,5856596995,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,10,true,18,0,18874348,1048575,1979,100,100,12,0,0,0,0,0,0,0,7275000,4850000,1000000000,0,23865000000000,57481423,877330774,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,12,false,0,0,13631473,1048575,1979,100,100,13,8795740592,4397870296,0,0,10595000000,4397870296,0,756785715,0,100000000000,0,2515142857000000,1093011,9787195885,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,14,false,0,0,15728623,1048575,1979,100,100,12,79676102,39838051,0,0,97000001,39838051,0,6062500,0,1000000000,0,24883500000000,17932337,998849857,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,16,false,0,0,17825773,1048575,1979,100,50,7,78635704,39317852,0,0,93800001,39317852,0,5211112,0,1000000000,0,6332444390000,31008329,901247141,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,18,false,0,0,19922923,1048575,1979,100,9,2,3703703704,1851851852,0,0,1851851852,1851851852,0,92592593,0,100000000000,0,18549999999292,2159321,1214357335,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,4,true,8,0,8388598,1048575,1979,100,8,6,0,0,0,0,0,174839412,0,0,21854927,1000000000,0,196671943424,11938079,877672465,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,4,true,10,0,10485748,1048575,1979,100,8,6,0,0,0,0,0,162227689,0,0,16222769,1000000000,0,210628052992,58626929,935606031,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,4,true,12,0,12582898,1048575,1979,100,8,6,0,0,0,0,0,143989931,0,0,11999161,1000000000,0,224205370112,96921115,900683831,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,4,true,14,0,14680048,1048575,1979,100,8,6,0,0,0,0,0,122010782,0,0,8715056,1000000000,0,239646006656,109528192,822045523,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,4,true,16,0,16777198,1048575,1979,100,8,6,0,0,0,0,0,112500001,0,0,7031250,1000000000,0,247000000000,107975917,748408182,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,4,true,18,0,18874348,1048575,1979,100,8,6,0,0,0,0,0,115056819,0,0,6392046,1000000000,0,247818181312,24872959,176306382,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,5,true,8,0,8388598,1048575,1979,100,28,4,15943877,3188775,3188775,0,0,51870748,0,0,6483843,1000000000,0,1711000020224,277501,9197257596,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,5,true,10,0,10485748,1048575,1979,100,40,6,0,0,0,0,0,72098215,0,0,7209822,1000000000,0,3611142851200,16897059,893876716,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,5,true,12,0,12582898,1048575,1979,100,10,2,0,0,0,0,0,22500000,0,0,1875000,1000000000,0,214500000000,26715109,8054697062,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,5,true,14,0,14680048,1048575,1979,100,8,2,0,0,0,0,0,20409847,0,0,1457846,1000000000,0,142042994176,1756531,283199605,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,5,true,16,0,16777198,1048575,1979,100,100,12,0,0,0,0,0,77600000,0,0,4850001,1000000000,0,22991999920000,65373678,970324579,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,5,true,18,0,18874348,1048575,1979,100,100,12,0,0,0,0,0,79363637,0,0,4409091,1000000000,0,23097818140000,15931632,188099035,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,6,true,8,0,8388598,1048575,17,2,52,10,138529339,27705868,27705868,0,28965093,0,0,24562377,12281188,1000000000,0,6433833360288,226337,200000000,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,6,true,8,0,17,2,1979,100,52,10,0,0,0,0,0,0,0,24562377,12281189,1000000000,0,6433833325920,6310841,2935637679,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,6,true,10,0,10485748,1048575,1979,100,40,6,0,0,0,0,0,0,0,18024554,7209822,1000000000,0,3668821420800,123977,12534544,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,6,true,12,0,12582898,1048575,1979,100,40,6,0,0,0,0,0,0,0,18398438,6132813,1000000000,0,3720374982400,24365737,977755965,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,6,true,14,0,14680048,1048575,1979,100,10,2,0,0,0,0,0,0,0,46,13,10000,0,2197400,3433301,8155441064,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,6,true,16,0,16777198,1048575,1979,100,8,2,0,0,0,0,0,0,0,4462204,1115551,1000000000,0,144290244096,3963323,611617830,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
]
theorem certsT3_0Block5_ok:certsT3_0Block5.all checkT3Entry=true:=by decide +kernel
def certsT3_0Block6:List T3Cert:=[
 ⟨6,4,6,true,18,0,18874348,1048575,1979,100,100,12,0,0,0,0,0,0,0,19840910,4409091,1000000000,0,23494636260000,56647757,757549515,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,7,true,8,0,8388598,1048575,17,2,60,10,119791667,23958333,23958333,0,26397852,4800630,0,21597222,10798611,1000000000,0,8384500017600,1446923,1000000000,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,7,true,8,0,17,2,1979,100,59,14,0,0,0,0,3164799388,0,0,3164799388,1582399694,100000000000,0,867033333303720,242661,2670799417,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,7,true,10,0,10485748,1048575,1979,100,28,4,0,0,0,0,0,0,0,11115160,5557580,1000000000,0,1763285720320,27863,490978754,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,7,true,12,0,12582898,1048575,1979,100,40,6,0,0,0,0,0,0,0,14718750,6132813,1000000000,0,3755699996800,2593058,133659217,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,7,true,14,0,14680048,1048575,1979,100,10,2,0,0,0,0,0,0,0,466666667,166666667,100000000000,0,21686666666000,1022289,387966023,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,7,true,16,0,16777198,1048575,1979,100,8,2,0,0,0,0,0,0,0,35751230,11172259,10000000000,0,1446188775168,2980726,580913701,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,7,true,18,0,18874348,1048575,1979,100,100,12,0,0,0,0,0,0,0,15872728,4409091,1000000000,0,23732727160000,6077612,88304847,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,8,true,9,0,9437173,1048575,9508,1000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,8,true,9,0,9508,1000,120753889,8388600,80,16,0,0,0,0,0,0,0,1918269231,1278846154,100000000000,0,1603530769216000,105387,1022982904,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,8,true,9,0,120753889,8388600,1979,100,96,18,0,0,0,0,0,0,0,18154046,12102698,1000000000,0,22909923247616,39576419,469003253,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,8,true,10,0,10485748,1048575,1979,100,40,8,0,0,0,0,0,0,0,1711309524,1026785715,100000000000,0,395699999993600,4402775,4480610949,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,8,true,12,0,12582898,1048575,1979,100,40,6,0,0,0,0,0,0,0,12265625,6132813,1000000000,0,3779249996800,14707059,935514335,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,8,true,14,0,14680048,1048575,1979,100,8,6,0,0,0,0,0,0,0,20294705,8697731,1000000000,0,255354308992,60922324,838674363,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,8,true,16,0,16777198,1048575,1979,100,8,3,2,2,2,2,2,2,2,3993047,1497394,1000000000,2,189900031616,13203063,8701389646,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,8,true,18,0,18874348,1048575,1979,100,100,12,0,0,0,0,0,0,0,13227273,4409091,1000000000,0,23891454460000,40545839,625155871,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,10,true,11,0,11534323,1048575,1979,100,8,5,0,0,0,0,0,421525574,0,1575520834,1145833334,100000000000,0,21648333331968,9319477,9734838521,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,10,true,12,0,12582898,1048575,1979,100,40,6,0,0,0,0,0,0,0,9199219,6132813,1000000000,0,3808687484800,928108,83453819,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,10,true,14,0,14680048,1048575,1979,100,8,6,0,0,0,0,0,0,0,15255672,8717527,1000000000,0,257203144960,23263907,360417653,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,10,true,16,0,16777198,1048575,1979,100,8,3,0,0,0,0,0,0,0,586403715,293201858,100000000000,0,17773150058368,90912343,3672000920,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,10,true,18,0,18874348,1048575,1979,100,100,12,0,0,0,0,0,0,0,9920455,4409091,1000000000,0,24089863540000,52414258,875074211,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,12,true,13,0,13631473,1048575,1979,100,24,4,0,0,0,0,0,26804431,0,6438930,4953023,1000000000,0,1365452937984,8168439,647054293,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,12,true,14,0,14680048,1048575,1979,100,40,6,0,0,0,0,0,0,0,7631945,5451389,1000000000,0,3858622211200,23062935,977620156,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,12,true,16,0,16777198,1048575,1979,100,10,2,0,0,0,0,0,0,0,200000000,125000000,100000000000,0,22080000000000,4652959,1825899651,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,12,true,18,0,18874348,1048575,1979,100,50,7,0,0,0,0,0,0,0,7674546,4263637,1000000000,0,6136790800000,22895859,408649771,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,14,false,0,0,15728623,1048575,1979,100,10,6,344943279,86235820,0,0,130000001,86235820,0,10833334,0,1000000000,0,421499999200,15107839,518520316,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,16,false,0,0,17825773,1048575,1979,100,10,6,254943279,63735820,0,0,130000000,63735820,0,9285715,0,1000000000,0,422428571000,69225715,906180892,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
]
theorem certsT3_0Block6_ok:certsT3_0Block6.all checkT3Entry=true:=by decide +kernel
def certsT3_0Block7:List T3Cert:=[
 ⟨6,4,18,false,0,0,19922923,1048575,1979,100,8,3,2,2,2,2,14280803,2,2,892553,2,1000000000,2,200345488512,4162814,648128741,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,6,6,true,8,0,8388598,1048575,1979,100,28,4,31887755,6377551,0,0,6377551,49016034,0,0,5329810,1000000000,0,1716000021776,305533,4600281637,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,6,6,true,10,0,10485748,1048575,1979,100,8,6,0,0,0,0,0,141757104,0,0,14175711,1000000000,0,222379762688,11523469,652412636,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,6,6,true,12,0,12582898,1048575,1979,100,8,6,0,0,0,0,0,127902905,0,0,10658576,1000000000,0,235513712640,63648581,998273159,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,6,6,true,14,0,14680048,1048575,1979,100,8,3,0,0,0,0,0,4922640655,0,0,351617190,100000000000,0,17004642985920,196207133,6979073604,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,6,6,true,16,0,16777198,1048575,1979,100,8,2,0,0,0,0,0,16226197,0,0,1014137,1000000000,0,144134475264,1321845,186476464,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,6,6,true,18,0,18874348,1048575,1979,100,100,12,0,0,0,0,0,72750000,0,0,4041667,1000000000,0,23428500000000,59842964,782966823,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,6,7,true,8,0,8388598,1048575,89,10,160,13,29402050,0,29402050,0,29402050,39564733,0,0,4945592,1000000000,0,55904857049600,1077753,10000000000,⟨false,0,0,0,0,0,0,0,2088124268254092,197823385912313382⟩⟩,
 ⟨6,6,7,true,8,0,89,10,1979,100,80,16,0,0,0,0,0,95000000,0,0,11875000,1000000000,0,15743000000000,8434356,7274776021,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,6,7,true,10,0,10485748,1048575,1979,100,40,8,0,0,0,0,0,8984375001,0,0,898437501,100000000000,0,395699999988800,6821496,6941955847,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,6,7,true,12,0,12582898,1048575,1979,100,40,6,0,0,0,0,0,65416667,0,0,5451389,1000000000,0,3792333331200,3613166,264186471,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,6,7,true,14,0,14680048,1048575,1979,100,8,6,0,0,0,0,0,109684794,0,0,7834629,1000000000,0,256875374080,47909287,721818861,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,6,7,true,16,0,16777198,1048575,1979,100,10,2,0,0,0,0,0,16,0,0,1,1000,0,222400,14955820,9659466611,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,6,7,true,18,0,18874348,1048575,1979,100,100,12,0,0,0,0,0,72750000,0,0,4041667,1000000000,0,24156000000000,54511092,935916905,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,6,8,true,9,0,9437173,1048575,19,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,6,8,true,9,0,19,2,1979,100,100,15,0,0,0,0,0,0,7584000000,0,842666667,100000000000,0,2372520000000000,447581,4425811075,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,6,8,true,10,0,10485748,1048575,1979,100,40,8,0,0,0,0,0,0,8984375000,0,898437501,100000000000,0,395699999990400,8116156,8259657949,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,6,8,true,12,0,12582898,1048575,1979,100,40,6,0,0,0,0,0,0,65416667,0,5451389,1000000000,0,3792333331200,12860078,940300677,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,6,8,true,14,0,14680048,1048575,1979,100,8,6,0,0,0,0,0,0,109653663,0,7832405,1000000000,0,256887897728,43351113,652554560,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,6,8,true,16,0,16777198,1048575,1979,100,10,2,0,0,0,0,0,0,16,0,1,1000,0,222400,4313638,2786042149,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,6,8,true,18,0,18874348,1048575,1979,100,100,12,0,0,0,0,0,0,72750000,0,4041667,1000000000,0,24156000000000,34925598,599647985,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,6,10,true,11,0,11534323,1048575,1979,100,40,6,0,0,0,0,37287846,37287846,63492648,0,5772059,1000000000,0,3767705873600,5691710,860346811,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,6,10,true,12,0,12582898,1048575,1979,100,20,4,0,0,0,0,0,0,64166667,0,5347223,1000000000,0,964333332800,5625398,425077713,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,6,10,true,14,0,14680048,1048575,1979,100,8,6,0,0,0,0,0,0,109653663,0,7832405,1000000000,0,256887897728,22616347,340438770,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,6,10,true,16,0,16777198,1048575,1979,100,10,2,0,0,0,0,0,0,16,0,1,1000,0,222400,4313638,2786042149,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
]
theorem certsT3_0Block7_ok:certsT3_0Block7.all checkT3Entry=true:=by decide +kernel
def certsT3_0Block8:List T3Cert:=[
 ⟨6,6,10,true,18,0,18874348,1048575,1979,100,50,7,0,0,0,0,0,0,72000001,0,4000001,1000000000,0,6090999980000,46131070,804979633,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,6,12,true,13,0,13631473,1048575,1979,100,20,4,0,0,0,0,28313756,28313756,65855264,0,5065790,1000000000,0,969736839200,16781436,850291475,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,6,12,true,14,0,14680048,1048575,1979,100,8,6,0,0,0,0,0,0,109653663,0,7832405,1000000000,0,256887897728,50505475,760247483,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,6,12,true,16,0,16777198,1048575,1979,100,10,2,0,0,0,0,0,0,16,0,1,1000,0,222400,4313638,2786042149,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,6,12,true,18,0,18874348,1048575,1979,100,40,6,0,0,0,0,0,0,71484375,0,3971355,1000000000,0,3915000000000,46049549,811702478,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,6,14,false,0,0,15728623,1048575,1979,100,10,6,517414919,86235820,0,0,130000000,86235820,130000000,0,0,1000000000,0,428000000000,2047459,66950592,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,6,16,false,0,0,17825773,1048575,1979,100,10,3,12589057471,2098176245,0,0,5500000000,2098176245,5500000000,0,0,100000000000,0,28100000000100,19693295,1580426286,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,6,18,false,0,0,19922923,1048575,1979,100,10,6,780000000,130000000,0,0,130000001,130000001,130000000,0,0,1000000000,0,428000000000,6533263,48353501,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨8,2,2,false,0,0,10485748,1048575,1979,100,10,2,0,0,0,0,29,29,0,0,0,1000,0,210700,4780023,746919232,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨8,2,3,false,0,0,10485748,1048575,1979,100,8,6,0,0,0,0,227118765,0,0,32445538,0,1000000000,0,216857596160,34286614,894562931,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
]
theorem certsT3_0Block8_ok:certsT3_0Block8.all checkT3Entry=true:=by decide +kernel
def certsT3_0:List T3Cert:=certsT3_0Block0 ++ certsT3_0Block1 ++ certsT3_0Block2 ++ certsT3_0Block3 ++ certsT3_0Block4 ++ certsT3_0Block5 ++ certsT3_0Block6 ++ certsT3_0Block7 ++ certsT3_0Block8
theorem certsT3_0_ok:certsT3_0.all checkT3Entry=true:=by
 simp only[certsT3_0,List.all_append,certsT3_0Block0_ok,certsT3_0Block1_ok,certsT3_0Block2_ok,certsT3_0Block3_ok,certsT3_0Block4_ok,certsT3_0Block5_ok,certsT3_0Block6_ok,certsT3_0Block7_ok,certsT3_0Block8_ok,Bool.true_and]
