import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
set_option linter.all false

set_option Elab.async false
section
/-!
The large-gap interpolation certificate from the Astra 4 round-three analysis.
The moment calculations adapt the proof in `StrongFourthGates6430`.
-/
namespace ProximityPrize.SubmissionBinaryLower.BUltra1X42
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
 if k=0 then 1215 else if k=1 then 1041 else if k=2 then 867 else 1131
def sourceWeight (t v profile:ℕ):ℕ:=2613202919+813*v-174*t-174*min 17300 ((profile-429000)/5)
noncomputable def orderCount (k:I→ℕ) (j:ℕ):ℕ:=
 (Finset.univ.filter fun i=> k i=j).card
theorem sourceWeight_cast (t v profile:ℕ) (ht:t≤629145):
  (sourceWeight t v profile:ℤ)=2613202919-174*((min 17300 ((profile-429000)/5):ℕ):ℤ)-174*(t:ℤ)+813*(v:ℤ):=by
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
  rankKerD 1215 407=512414236∧localMoment 1215 407=488503206990:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem source_rank1:
  rankKerD 1041 407=366828523∧localMoment 1041 407=307694245718:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem source_rank2:
  rankKerD 867 407=245917750∧localMoment 867 407=178258509526:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem source_rank3:
  rankKerD 1131 407=439050778∧localMoment 1131 407=394259901638:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem cofactor_rank0:
  rankKerD 1215 406=511348680∧localMoment 1215 406=487295817210:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem cofactor_rank1:
  rankKerD 1040 406=365321155∧localMoment 1040 406=306050325335:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem cofactor_rank2:
  rankKerD 865 406=244191755∧localMoment 865 406=176592933460:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem cofactor_rank3:
  rankKerD 1128 406=435639975∧localMoment 1128 406=390171948327:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem regular_source_rank:
  rankKerD 915 407=276807886∧localMoment 915 407=209326617590:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem regular_cofactor_rank:
  rankKerD 913 406=274937795∧localMoment 913 406=207445865572:=
 fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private def costAt (q T H d k:ℕ):ℤ:=
 (rankKerD d 407:ℤ)*((T:ℤ)+1)-q*localMoment d 407 -
  ((rankKerD (d-k) 406:ℤ)*((T:ℤ)-H+1)-q*localMoment (d-k) 406)
private def localCost (q T H k:ℕ):ℤ:=costAt q T H (depth k) k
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
  affineMoments 1048575 407 2521 408 =
   ![83436,22638968,0,23738644551116,7252155910365938,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem source_mid:
  affineMoments 1048575 407 2521 2520 =
   ![944076,1282186136,0,1344468141311372,2275590363884905298,0,0,0]:=by
 apply extendPairReceipt 1048575 407 2521 408 1056 0 407 0 408 0 0 (by decide) _ _ source_early
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem source_full:
  affineMoments 1048575 407 2521 2521 =
   ![944483,1283211776,0,1345543601691751,2278300524043460378,0,0,0]:=by
 rw[show (2521:ℕ)=2520+1 by decide,momentsNext,source_mid]
 decide +kernel
private theorem source_moments:
  moments 1048575 407 2521 =
   (944483,1283211776,1345543601691751,2278300524043460378):=by
 rw[moments_eq_affineMoments,source_full];rfl
private theorem cofactor_early:
  affineMoments 1048575 406 2516 407 =
   ![83028,22472912,0,23564522463944,7181288220886934,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactor_mid:
  affineMoments 1048575 406 2516 2515 =
   ![939930,1273978810,0,1335862145722150,2256521674546630760,0,0,0]:=by
 apply extendPairReceipt 1048575 406 2516 407 1054 0 406 0 407 0 0 (by decide) _ _ cofactor_early
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofactor_full:
  affineMoments 1048575 406 2516 2516 =
   ![940336,1274999900,0,1336932835086685,2259214458298436285,0,0,0]:=by
 rw[show (2516:ℕ)=2515+1 by decide,momentsNext,cofactor_mid]
 decide +kernel
private theorem cofactor_moments:
  moments 1048575 406 2516 =
   (940336,1274999900,1336932835086685,2259214458298436285):=by
 rw[moments_eq_affineMoments,cofactor_full];rfl
private def sourceDimension (q T:ℕ) (W:ℤ):ℤ:=
 (W+1)*(((T:ℤ)+1)*944483-q*1283211776) -
  (((T:ℤ)+1)*1345543601691751-q*2278300524043460378)
private def cofactorDimension (q T H:ℕ) (W WF:ℤ):ℤ:=
 (W-WF+2)*(((T:ℤ)-H+1)*940336-q*1274999900) -
  (((T:ℤ)-H+1)*1336932835086685-q*2259214458298436285)
private def margin (q H:ℕ) (W WF n₀ n₁ v:ℤ):ℤ:=
 let T:=9500000*q
 sourceDimension q T (W+143880192)-cofactorDimension q T H (W+143880192) WF -
  2*(groupedCost q T H n₀ n₁ v+1498752*
   (costAt q T H 915 2-localCost q T H 2+54960*((T:ℤ)+407*H+1)))
private theorem endpoint_positive (q:ℕ) (hq:q=1∨q=2) (upper:Bool)
  (t n₀ n₁ v:ℕ) (lower:0≤t) (gap:429000+0*v≤t+4*n₀+2*n₁):
  0 < margin q ((if upper then 42 else 0)*q)
   ((2613202919-174*((min 17300 (((t+4*n₀+2*n₁)-429000)/5):ℕ):ℤ))-174*(t:ℤ)+813*(v:ℤ)) ((t:ℤ)+5242874) n₀ n₁ v:=by
 have hl:(0:ℤ)≤(t:ℤ):=by exact_mod_cast lower
 have hg:429000+0*(v:ℤ)≤(t:ℤ)+4*(n₀:ℤ)+2*(n₁:ℤ):=by
  exact_mod_cast gap
 have hn₀:0≤(n₀:ℤ):=by positivity
 have hn₁:0≤(n₁:ℤ):=by positivity
 have hv:0≤(v:ℤ):=by positivity
 have band: 5*(2613202919-174*((min 17300 (((t+4*n₀+2*n₁)-429000)/5):ℕ):ℤ))≥
   5*2613202919-174*((t:ℤ)+4*n₀+2*n₁-429000):=by omega
 generalize (2613202919-174*((min 17300 (((t+4*n₀+2*n₁)-429000)/5):ℕ):ℤ))=W at band ⊢
 rcases hq with rfl | rfl<;>cases upper <;>
  norm_num[margin,sourceDimension,cofactorDimension,groupedCost,localCost,costAt,depth,
   regular_source_rank.1,regular_source_rank.2,regular_cofactor_rank.1,regular_cofactor_rank.2,
   source_rank0.1,source_rank0.2,source_rank1.1,source_rank1.2,source_rank2.1,
   source_rank2.2,source_rank3.1,source_rank3.2,cofactor_rank0.1,cofactor_rank0.2,
   cofactor_rank1.1,cofactor_rank1.2,cofactor_rank2.1,cofactor_rank2.2,
   cofactor_rank3.1,cofactor_rank3.2] <;>
  linarith only[hl,hg,hn₀,hn₁,hv,band]
private theorem margin_positive (q H:ℕ) (hq:q=1∨q=2) (height:H≤42*q)
  (t n₀ n₁ v:ℕ) (ht:t≤629145) (lower:0≤t) (gap:429000+0*v≤t+4*n₀+2*n₁):
  0 < margin q H (sourceWeight t v (t+4*n₀+2*n₁)) (t+5242874:ℕ) n₀ n₁ v:=by
 let M:=fun H=> margin q H (sourceWeight t v (t+4*n₀+2*n₁)) (t+5242874:ℕ) n₀ n₁ v
 have p0:0<M 0:=by
  simpa only [M,sourceWeight_cast t v (t+4*n₀+2*n₁) ht,Nat.cast_add,Nat.cast_ofNat,Bool.false_eq_true,
   ite_false,zero_mul] using endpoint_positive q hq false t n₀ n₁ v lower gap
 have p1:0<M (42*q):=by
  simpa only [M,sourceWeight_cast t v (t+4*n₀+2*n₁) ht,Nat.cast_add,Nat.cast_ofNat,ite_true] using
   endpoint_positive q hq true t n₀ n₁ v lower gap
 have eq:(42*(q:ℤ))*M H =
   (42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  unfold M margin sourceDimension cofactorDimension groupedCost localCost costAt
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
private theorem source_linear (W q T:ℕ) (hW:1048575*2520≤W) (r:q*2520≤T+1):
  (linearDimension 1048575 W 407 q T 2520 1:ℤ)=sourceDimension q T W:=by
 have h:=dimension_eq_moments 1048575 W 407 q T 2520 1 (by decide) (by decide) hW r
 dsimp only at h
 rw[source_moments] at h
 dsimp only at h
 zify at h
 unfold sourceDimension
 linear_combination h
private theorem cofactor_linear (W WF q T H:ℕ) (hWF:WF≤W) (hT:H≤T)
  (hW:1048575*2515≤W-WF) (r:q*2515≤T-H+1):
  (linearDimension 1048575 (W-WF) 406 q (T-H) 2515 2:ℤ) =
   cofactorDimension q T H W WF:=by
 have h:=dimension_eq_moments 1048575 (W-WF) 406 q (T-H) 2515 2
  (by decide) (by decide) hW r
 dsimp only at h
 rw[cofactor_moments] at h
 dsimp only at h
 zify [hWF,hT] at h
 unfold cofactorDimension
 linear_combination h
private theorem sourceWeight_low (t v p:ℕ) (ht:t≤629145):
  2644601681≤sourceWeight t v p+143880192:=by
 unfold sourceWeight
 omega
theorem slot_surplus (q H WF:ℕ) (hq:q=1∨q=2) (height:H≤42*q)
  (lo:5242874≤WF) (hl:5242874≤WF) (hi:WF<5872020) (k:I→ℕ) (cap: ∀ i,k i≤3)
  (gap:429000+0*orderCount k 3≤WF-5242874+4*orderCount k 0+2*orderCount k 1)
  (R:Finset I) (size:R.card=1498752) (reg:∀ i∈R,k i=2):
  let W:=sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)+143880192
  let T:=9500000*q
  let m:=fun i:I=>depth (k i)+(if i∈R then 48 else 0)
  (∑ i,Fintype.card (Seeds (m i) 407 q T)) +
    1498752*(54960*(T+407*H+1)) +
    Fintype.card (TotalSlots wY (W-WF) 406 q (T-H) 2515) <
   Fintype.card (TotalSlots wY W 407 q T 2520) +
    ∑ i,Fintype.card (Seeds (m i-k i) 406 q (T-H)):=by
 dsimp only
 let W:=sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)+143880192
 let T:=9500000*q
 let m:=fun i:I=>depth (k i)+(if i∈R then 48 else 0)
 change (∑ i,Fintype.card (Seeds (m i) 407 q T)) +
   1498752*(54960*(T+407*H+1)) +
   Fintype.card (TotalSlots wY (W-WF) 406 q (T-H) 2515) <
  Fintype.card (TotalSlots wY W 407 q T 2520) +
   ∑ i,Fintype.card (Seeds (m i-k i) 406 q (T-H))
 have hT:H≤T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have width:2644601681≤W:=sourceWeight_low (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) (by omega)
 have hsW:1048575*2520≤W:=by omega
 have hcW:1048575*2515≤W-WF:=by omega
 have hWF:WF≤W:=by omega
 have hsT:q*2520≤T+1:=by unfold T;rcases hq with rfl | rfl<;>decide
 have hcT:q*2515≤T-H+1:=by unfold T;rcases hq with rfl | rfl<;>omega
 have hloc (i:I):
   costAt q T H (m i) (k i) =
    (Fintype.card (Seeds (m i) 407 q T):ℤ) -
     Fintype.card (Seeds (m i-k i) 406 q (T-H)):=by
  have hd:m i≤1263:=by unfold m depth;split_ifs<;>decide
  have hc:=Nat.sub_le (m i) (k i)
  have hrs:q*(407+2*m i)≤T+1:=by
   unfold T;rcases hq with rfl | rfl<;>omega
  have hrc:q*(406+2*(m i-k i))≤T-H+1:=by
   unfold T;rcases hq with rfl | rfl<;>omega
  have a:=seeds_exact _ _ _ _ hrs
  have b:=seeds_exact _ _ _ _ hrc
  unfold costAt
  zify [hT] at a b
  linarith only[a,b]
 have shift (i:I):costAt q T H (m i) (k i)=localCost q T H (k i)+
    (if i∈R then costAt q T H 915 2-localCost q T H 2 else 0):=by
  by_cases hi:i∈R
  ·unfold m
   rw[if_pos hi,if_pos hi,reg i hi,add_comm (localCost _ _ _ _),sub_add_cancel]
   rfl
  ·simp only[m,if_neg hi,add_zero,localCost]
 have grouped:(∑ i,costAt q T H (m i) (k i)) =
   groupedCost q T H (orderCount k 0) (orderCount k 1) (orderCount k 3)+
    1498752*(costAt q T H 915 2-localCost q T H 2):=by
  simp only[shift,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
   Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,size,Nat.cast_ofNat,grouped_cost q T H k cap]
 have low:=(linearDimension_bounds 1048575 W 407 q T 2520 (by decide) hsW).1
 have high:=(linearDimension_bounds 1048575 (W-WF) 406 q (T-H) 2515 (by decide) hcW).2
 have hp:=margin_positive q H hq height (WF-5242874) (orderCount k 0) (orderCount k 1)
  (orderCount k 3) (by omega) (by omega) gap
 rw[Nat.sub_add_cancel lo] at hp
 have hlin:(linearDimension 1048575 (W-WF) 406 q (T-H) 2515 2:ℤ) +
   2*((∑ i,costAt q T H (m i) (k i))+((1498752*(54960*(T+407*H+1)):ℕ):ℤ)) <
   (linearDimension 1048575 W 407 q T 2520 1:ℤ):=by
  rw[source_linear W q T hsW hsT,cofactor_linear W WF q T H hWF hT hcW hcT,grouped]
  unfold margin at hp
  dsimp only[T,W] at hp ⊢
  push_cast at hp ⊢
  linarith only[hp]
 simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
 change (∑ i,Fintype.card (Seeds (m i) 407 q T)) +
   1498752*(54960*(T+407*H+1)) +
   Fintype.card (TotalSlots 1048575 (W-WF) 406 q (T-H) 2515) <
  Fintype.card (TotalSlots 1048575 W 407 q T 2520) +
   ∑ i,Fintype.card (Seeds (m i-k i) 406 q (T-H))
 omega
end Low35
end ProximityPrize.SubmissionBinaryLower.BUltra1X42
end
namespace ProximityPrize.SubmissionBinaryLower.BUltra1X42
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
  (Az:Finset I) (many:1477620≤Az.card) (forced: ∀ i,k i=3→i∈Az)
  (gap:((54600-(orderCount k 3:ℤ)/40-((min 17300 (((WF-5242874+4*orderCount k 0+2*orderCount k 1)-429000)/5):ℕ):ℤ))-(orderCount k 3:ℤ)/3)≤G_val WF k Az+((Az.card-1477620:ℕ):ℤ)):
  sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) < ∑ i∈Az,2*depth (k i):=by
 have term (i:I):((2*depth (k i):ℕ):ℤ) =
   2256-174*charge (k i)+(if k i=3 then 876 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth]
 have hsum:((∑ i∈Az,2*depth (k i):ℕ):ℤ) =
   2256*(Az.card:ℤ)-174*(∑ i∈Az,charge (k i))+876*(orderCount k 3:ℤ):=by
  rw[Nat.cast_sum]
  simp only[term,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,sum_indicator,third_filter k Az forced,orderCount]
  ring
 have hW:=sourceWeight_cast (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) (by omega)
 rw[gap_eq_charge] at gap
 omega
/-- At the intermediate profile, count the two low orders explicitly.
Only these positions can pay below the order-two charge. -/
private theorem gap_le (WF:ℕ) (hi:WF<5872020) (k:I→ℕ) (Az:Finset I)
  (many:1477620≤Az.card) (low:orderCount k 0+orderCount k 1≤350000):
  G_val WF k Az≤1790585:=by
 have term (i:I): (3:ℤ)-(if k i=0 then 4 else 0)-(if k i=1 then 2 else 0)≤charge (k i):=by
  unfold charge
  split_ifs <;> omega
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=>term i)
 simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,sum_indicator] at h
 have count_le (j:ℕ):(Az.filter fun i=> k i=j).card≤orderCount k j:=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have h₀:=count_le 0
 have h₁:=count_le 1
 rw[gap_eq_charge]
 omega
theorem fit_order (k:I→ℕ) (cap: ∀ i,k i≤3)
  (Az:Finset I) (forced: ∀ i,k i=3→i∈Az) (ord:I→ℕ)
  (hord: ∀ i,resultantOrder (depth (k i)) (k i) 407≤ord i):
  2256*(Az.card:ℤ)+233*(∑ i∈Az,charge (k i))+876*(orderCount k 3:ℤ) ≤
   ∑ i∈Az,(ord i:ℤ):=by
 have term (i:I):2256+233*charge (k i)+(if k i=3 then 876 else 0) ≤
   (ord i:ℤ):=by
  have h:(resultantOrder (depth (k i)) (k i) 407:ℤ)≤(ord i:ℤ):=by
   exact_mod_cast hord i
  have hk:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth,resultantOrder] at h ⊢<;>exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=> term i)
 simp only[Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,
  sum_indicator,third_filter k Az forced] at h
 rw[orderCount,mul_comm 2256 (Az.card:ℤ),mul_comm 876]
 exact h
theorem weight_cap (WF v W:ℕ) {profile:ℕ} (hi:WF<5872020) (hv:v≤82800)
  (hW:W≤sourceWeight (WF-5242874) v profile+407*(WF-(wY-1))):
  W≤4534190204:=by
 change W≤sourceWeight (WF-5242874) v profile+407*(WF-1048574) at hW
 unfold sourceWeight at hW
 omega
theorem deficit (WF W:ℕ) (lo:5242874≤WF) (hi:WF<5872020)
  (k:I→ℕ) (Az:Finset I) (ord:I→ℕ)
  (hW:W≤sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)+407*(WF-(wY-1)))
  (many:1477620≤Az.card) (low:orderCount k 0+orderCount k 1≤350000)
  (hord:2256*(Az.card:ℤ)+233*(∑ i∈Az,charge (k i))+876*(orderCount k 3:ℤ) ≤
   ∑ i∈Az,(ord i:ℤ)):
  (W:ℤ)-(∑ i∈Az,(ord i:ℤ))+2*(1128:ℤ)*((Az.card:ℤ)-1477620) ≤
   426706704:=by
 have hg:=gap_le WF hi k Az many low
 rw[gap_eq_charge] at hg
 have hWs:=sourceWeight_cast (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) (by omega)
 change W≤_+407*(WF-1048574) at hW
 omega
end
section
open B6407IntFarkas (CapWitness)
def priceWitness (q:ℕ):CapWitness:=if q=1 then ⟨true,1612,1934524853,150,87,428958,16708063764,18640487073,0,0⟩ else ⟨true,1612,1934524853,150,87,428958,16708063764,28928001683,0,0⟩
theorem allowance_receipt (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 1128 5422 4534190204 426706704 q
   (9517094*q) (199900000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
section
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

/-- Remove up to 350000 low-order sites and spend the full charge on exceptions
and order-three sites. The remaining sites support the common regular equations. -/
theorem choose_regular {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (charge:B6407LabelAlphabet.charge f<248400)
  (low:orderCount f.k 0+orderCount f.k 1≤350000):
  ∃ R:Finset I,R⊆B6407MixedTotal.regular f ∧ R.card=1498752:=by
 have sumk:=B6407GateOrdinary.sum_by_k (Finset.univ:Finset I) f.k (model_order_cap f) (fun _=> 1)
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryIRSProfile.card_index,mul_one] at sumk
 change 2097152=orderCount f.k 0+orderCount f.k 1+orderCount f.k 2+orderCount f.k 3 at sumk
 change (B6407LabelAlphabet.exceptions f).card+3*orderCount f.k 3<248400 at charge
 have cover:(Finset.univ.filter fun i:I=>f.k i=2)⊆
    B6407MixedTotal.regular f ∪ B6407LabelAlphabet.exceptions f:=by
  intro i hi
  have ki:=(Finset.mem_filter.mp hi).2
  by_cases h:B6407LabelFibre.exceptional f i
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ki,h⟩)
  ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ki,h⟩)
 have pair:orderCount f.k 2≤(B6407MixedTotal.regular f).card+(B6407LabelAlphabet.exceptions f).card:=
  (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
 exact Finset.exists_subset_card_eq (show 1498752≤(B6407MixedTotal.regular f).card by omega)

/-- Spend the extra depth at the selected sites on regular equations.
After clearing their factors the weight and line orders recover the original
bounds, while the extra depth remains in the interpolation dimension. -/
theorem regular_capture {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (R:Finset I) (sub:R⊆B6407MixedTotal.regular f) (size:R.card=1498752)
  (d:ℕ→ℕ) (s b J T W₀:ℕ) (hs:1≤s) (hT:mixed q f.F≤T) (hJ:2*(d 2+b)≤J+s)
  (excess:
   let H:=mixed q f.F
   let W:=W₀+2*b*1498752
   let m:=fun i:I=>d (f.k i)+(if i∈R then b else 0)
   (∑ i,Fintype.card (Seeds (m i) s q T)) +
    1498752*(feeRows (d 2+b) s b J*(T+s*H+1)) +
    Fintype.card (TotalSlots wY (W-f.WF) (s-1) q (T-H) (J-5)) <
   Fintype.card (TotalSlots wY W s q T J) +
    ∑ i,Fintype.card (Seeds (m i-f.k i) (s-1) q (T-H))):
  ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤J+4*s ∧
   E.card≤1498752*mixed q f.F ∧
   (∀ j a,((Q.coeff j).coeff a).natDegree≤T+s*mixed q f.F) ∧
   weightedSupportDegree Q wY≤W₀+s*(f.WF-(wY-1)) ∧
   (∀ i,resultantOrder (d (f.k i)) (f.k i) s≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) ∧
   ∀ z∉E,∀ (P:K[X]) (Az:Finset I),P.natDegree≤wY→evalContact (evalZContact f.F z) P=0→
    (∀ i,i∈Az↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z)→
    W₀<(∑ i∈Az,2*d (f.k i))→triEval Q z P=0:=by
 let H:=mixed q f.F
 let W:=W₀+2*b*1498752
 let mark:=fun i:I=>if i∈R then b else 0
 let m:=fun i:I=>d (f.k i)+mark i
 let JB:=W/(wY-1)
 have kreg (r:R):f.k r.val=2:=(Finset.mem_filter.mp (sub r.property)).2.1
 have regF (r:R):evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain r.val)≠0:=
  (Finset.mem_filter.mp (sub r.property)).2.2
 have regDepth (r:R):m r.val=d 2+b:=by simp only[m,mark,kreg,if_pos r.property]
 have hcard:Fintype.card ↥R=1498752:=(Fintype.card_coe R).trans size
 have testSum:(∑ r:R,Fintype.card (B6402RegularSystem.Tests (m r.val) s b J (T+s*H))) =
    1498752*(feeRows (d 2+b) s b J*(T+s*H+1)):=by
  simp only[regDepth,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,hcard,
   B6402RegularSystem.card_tests (d 2+b) s b J (T+s*H) hJ (by omega),feeRows]
 have exRows:Fintype.card (ExceptionalRows Empty s JB T H Empty.elim)=0:=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
 have exCols:Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
 have surplus:
   (∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r:R,Fintype.card (B6402RegularSystem.Tests (m r.val) s b J (T+s*H))) +
    Fintype.card (ExceptionalRows Empty s JB T H Empty.elim) +
    Fintype.card (TotalSlots wY (W-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-5)) <
   Fintype.card (TotalSlots wY W s q T J) +
    (∑ i,Fintype.card (Seeds (m i-f.k i) (s-1) q (T-H))) +
    Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim):=by
  rw[exRows,exCols,f.fw,testSum,add_zero,add_zero]
  exact excess
 obtain ⟨u,v,proper,total,primary,regular,_⟩:=
  B6407MixedTotal.interpolate (w:=wY) (W:=W) (WF:=f.WF)
   (s:=s) (q:=q) (T:=T) (H:=H) (J:=J) (JB:=JB)
   (by decide) hs hT (le_refl JB)
   BinaryIRSProfile.domain (linePow u₀ u₁ q) (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
   f.k m (fun r:R=>r.val) (Empty.elim:Empty→I) (fun _=>b) Empty.elim
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.lifted
   (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.degree f.ord f.exactOrd
   Empty.elim Empty.elim Empty.elim (fun r=>r.elim) (fun r=>r.elim)
   (fun r=>r.elim) (fun r=>r.elim) surplus
 have resultDegree:=B6407MixedTotal.resultant_ordinate_cap f.F (source q T u) s J
  (f.degree 0) f.quartic.le total
 have marks (i:I) (hi:mark i≠0):∃ r:R,r.val=i∧b=mark i:=by
  have h:i∈R:=by by_contra hn;exact hi (if_neg hn)
  exact ⟨⟨i,h⟩,rfl,by simp only[mark,if_pos h]⟩
 obtain ⟨Q,E,nonzero,degree,ecard,seed,spatial,order,root⟩:=
  cleared_from_solution
   (w:=wY) (W:=W) (WF:=f.WF) (s:=s) (q:=q) (T:=T) (H:=H)
   (J:=J) (by decide) hs
   BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (fun r:R=>r.val) (Empty.elim:Empty→I)
   R b f.k m mark (fun _=>b) Empty.elim Empty.elim
   (fun i hi=>⟨⟨i,hi⟩,rfl,rfl⟩) (fun i hi=>Or.inl (marks i hi))
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.quartic f.ord
   kreg regF u v proper resultDegree primary regular
   Empty.elim (fun r=>r.elim) (fun r=>r.elim)
 rw[hcard] at ecard
 refine ⟨Q,E,nonzero,degree,ecard,seed,?_,?_,?_⟩
 ·rw[size] at spatial
  unfold W at spatial
  omega
 ·intro i
  have h:=order i
  by_cases hi:i∈R
  ·have ki:=kreg ⟨i,hi⟩
   change f.k i=2 at ki
   simp only[m,mark,if_pos hi,ki,resultantOrder,show (2:ℕ)≠0 by decide,ite_false] at h ⊢
   omega
  ·simpa only[m,mark,if_neg hi,add_zero] using h
 ·intro z hz P Az pd van agree load
  apply root z hz P Az pd van agree
  have term (i:I):(if i∈Az then 2*m i else 2*mark i) =
     (if i∈Az then 2*d (f.k i) else 0)+(if i∈R then 2*b else 0):=by
   unfold m mark
   split_ifs<;>omega
  simp only[term,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
   Finset.univ_inter,Finset.sum_const,smul_eq_mul,size]
  unfold W
  omega

structure Capture {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (Q:BiPoly (Polynomial K)) (E:Finset K):Prop where
 exceptions:E.card≤63000000*q
 nonzero:Q≠0
 degree:Q.natDegree≤5422
 seed: ∀ j a,((Q.coeff j).coeff a).natDegree≤9517094*q
 spatial:weightedSupportDegree Q wY ≤
  sourceWeight (f.WF-5242874) (orderCount f.k 3) (f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)+407*(f.WF-(wY-1))
 order: ∀ i,resultantOrder (depth (f.k i)) (f.k i) 407 ≤
  lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
 roots: ∀ (z:K),z∉E→∀ (P:K[X]) (Az:Finset I),P.natDegree≤wY →
  evalContact (evalZContact f.F z) P=0 →
  (∀ i,i∈Az↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
  1477620≤Az.card→(∀ i,f.k i=3→i∈Az) →
  ((54600-(orderCount f.k 3:ℤ)/40-((min 17300 (((f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)-429000)/5):ℕ):ℤ))-(orderCount f.k 3:ℤ)/3)≤G_val f.WF f.k Az+((Az.card-1477620:ℕ):ℤ)→triEval Q z P=0
theorem capture {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (lo:5242874≤f.WF) (hi:f.WF<5872020) (hl:5242874≤f.WF) (band:f.WF<5872020)
  (height:mixed q f.F≤42*q) (charge:B6407LabelAlphabet.charge f<248400)
  (low:orderCount f.k 0+orderCount f.k 1≤350000)
  (profile:429000+0*orderCount f.k 3 ≤
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1):
  ∃ Q E,Capture f Q E:=by
 let H:=mixed q f.F
 let T:=9500000*q
 have hT:H≤T:=height.trans (Nat.mul_le_mul_right q (by decide))
 obtain ⟨R,sub,size⟩:=BUltra1X42.choose_regular f charge low
 have reg (i:I) (hi:i∈R):f.k i=2:=(Finset.mem_filter.mp (sub hi)).2.1
 have excess:=Low35.slot_surplus q H f.WF hq height lo hl band f.k (model_order_cap f) profile R size reg
 obtain ⟨Q,E,nonzero,degree,ecard,seed,spatial,order,root⟩:=
  BUltra1X42.regular_capture f R sub size depth 407 48 2520 T
   (sourceWeight (f.WF-5242874) (orderCount f.k 3) (f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)) (by decide) hT (by decide) excess
 have hseed:T+407*H≤9517094*q:=by
  calc
   T+407*H≤T+407*(42*q):=Nat.add_le_add_left (Nat.mul_le_mul_left 407 height) _
   _=_:=by unfold T;ring
 refine ⟨Q,E,?_⟩
 constructor
 ·omega
 ·exact nonzero
 ·exact degree.trans (by decide)
 ·exact fun j a=>(seed j a).trans hseed
 ·exact spatial
 ·exact order
 ·intro z hz P Az pd van agree many forced gap
  exact root z hz P Az pd van agree (fit_load f.WF lo hi f.k (model_order_cap f) Az many forced gap)
end
section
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
  (height:mixed q f.F≤42*q) (charge:B6407LabelAlphabet.charge f<248400)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (bad: ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
  (hl:5242874≤f.WF) (hu:f.WF<5872020)
  (low:orderCount f.k 0+orderCount f.k 1≤350000)
  (profile:429000+0*orderCount f.k 3 ≤
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)
  (gap: ∀ z∈S,((54600-(orderCount f.k 3:ℤ)/40-((min 17300 (((f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)-429000)/5):ℕ):ℤ))-(orderCount f.k 3:ℤ)/3)≤G_val f.WF f.k (Az z)+(((Az z).card-1477620:ℕ):ℤ)):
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
  have hv:orderCount f.k 3≤82800:=by
   change (B6407LabelAlphabet.exceptions f).card+3*orderCount f.k 3<248400 at charge
   omega
  have cap:=model_order_cap f
  obtain ⟨Q,E,cert⟩:=capture hq f lo hi hl hu height charge low profile
  have back (z:K) (hz:z∈S\E):z∈S:=(Finset.mem_sdiff.mp hz).1
  have van (z:K) (hm:z∈S\E):triEval Q z (P z)=0:=by
   have hz:=back z hm
   exact cert.roots z (Finset.mem_sdiff.mp hm).2 (P z) (Az z) (deg z hz) (onF z hz)
    (fun i=> by rw[eval_linePow];exact agree z hz i) (many z hz) (forced z hz) (gap z hz)
  have defBound (z:K) (hz:z∈S):
    (weightedSupportDegree Q wY:ℤ) -
     (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
     2*(1128:ℤ)*((Az z).card-(A:ℤ))≤426706704:=
   deficit f.WF _ lo hi f.k (Az z) _ cert.spatial (many z hz) low (fit_order f.k cap (Az z) (forced z hz) _ cert.order)
  have ticket:SliceTicket u₀ u₁ q (S\E) P Az (199900000000000000*q):=
   .lineOrder Q 1128 5422 (9517094*q) 4534190204 426706704 (priceWitness q)
    (allowance_receipt q hq) cert.nonzero cert.degree cert.seed
    (weight_cap f.WF _ _ hi hv cert.spatial) van (fun z hz=>defBound z (back z hz))
  have good:=ticket.card_le hq (fun z hz=>deg z (back z hz)) (fun z hz=>many z (back z hz))
   (fun z hz=>agree z (back z hz)) (fun z hz=>bad z (back z hz))
  have total:S.card≤(S\E).card+E.card:=Finset.card_le_card_sdiff_add_card
  have exc:=cert.exceptions
  omega
 ·rw[Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.card_empty]
  exact Nat.zero_le _
