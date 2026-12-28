import ProximityPrize.SubmissionBinaryLower.GroupOfLarge1X42Labels6430
import ProximityPrize.SubmissionBinaryLower.GroupOfUltra0X42Labels6430
import ProximityPrize.SubmissionBinaryLower.Binary6410CertsT1T2
import ProximityPrize.SubmissionBinaryLower.GradedTail6410
import ProximityPrize.SubmissionBinaryLower.NativeJetProtocol6407
set_option Elab.async false
set_option linter.all false
section
section
namespace ProximityPrize.SubmissionBinaryLower.u53
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucz ueS ubt
open udH udR
open ucF (cut)
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "I" => BinaryIRSProfile.Index
def depth (k:ℕ):ℕ:=
 if k=0 then 2874 else if k=1 then 2872 else if k=2 then 2870 else 3438
def sourceWeight (t v:ℕ):ℕ:=8478516481+1140*v-2*t
noncomputable def orderCount (k:I->ℕ) (j:ℕ):ℕ:=
 (Finset.univ.filter fun i=> k i=j).card
theorem uoZ (t v:ℕ) (ht:t<=629145):
  (sourceWeight t v:ℤ)=8478516481-2*(t:ℤ)+1140*(v:ℤ):=by
 unfold sourceWeight
 rw[Nat.cast_sub (by omega)]
 push_cast
 ring
private theorem uj1 (w s n:ℕ):
  moments w s n =
   (affineMoments w s n n 0,affineMoments w s n n 1,
    affineMoments w s n n 3,affineMoments w s n n 4):=by
 have hterm: ∀ d∈Finset.range n,
   momentsAt w s d =
    (ukP w s n d 0,ukP w s n d 1,
     ukP w s n d 3,ukP w s n d 4):=by
  intro d hd
  have hlt:d<n:=Finset.mem_range.mp hd
  have hcut:cut n d=0:=Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
  have hdw:diagonalWidth s n d=gradeCount s d:=by
   simp[diagonalWidth,gradeCount,hcut]
  have hch:uqr w s n d=gradeCharge w s d:=by
   simp[uqr,usn,gradeCharge,hcut,hdw,gradeCount,
    Nat.mul_comm]
  simp[momentsAt,ukP,hdw,hch]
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
private theorem uut:
  rankKerD 2874 1260=8465400345/\localMoment 2874 1260=20055708958025:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuu:
  rankKerD 2872 1260=8452501018/\localMoment 2872 1260=20014090050747:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuv:
  rankKerD 2870 1260=8439611775/\localMoment 2870 1260=19972529065965:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuw:
  rankKerD 3438 1260=12505392411/\localMoment 3438 1260=34255890762933:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuH:
  rankKerD 2874 1259=8459965665/\localMoment 2874 1259=20039546813665:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuI:
  rankKerD 2871 1259=8440633914/\localMoment 2871 1259=19977189687525:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuJ:
  rankKerD 2868 1259=8421324834/\localMoment 2868 1259=19914962738267:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuK:
  rankKerD 3435 1259=12473513940/\localMoment 3435 1259=34139215730405:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private def localCost (q T H k:ℕ):ℤ:=
 (rankKerD (depth k) 1260:ℤ)*((T:ℤ)+1)-q*localMoment (depth k) 1260 -
  ((rankKerD (depth k-k) 1259:ℤ)*((T:ℤ)-H+1) -
   q*localMoment (depth k-k) 1259)
private def groupedCost (q T H:ℕ) (n₀ n₁ v:ℤ):ℤ:=
 let c:=localCost q T H 2
 2097152*c+n₀*(localCost q T H 0-c)+n₁*(localCost q T H 1-c) +
  v*(localCost q T H 3-c)
private theorem u2F (q T H:ℕ) (k:I->ℕ) (cap: ∀ i,k i≤3):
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
private theorem u3A:
  affineMoments 1048575 1260 8084 1261 =
   ![795691,668380440,0,700846685682780,662475329641647795,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem source_mid:
  affineMoments 1048575 1260 8084 8083 =
   ![9394822,40839222612,0,42822982100884080,232406088123699012765,0,0,0]:=by
 apply udB 1048575 1260 8084 1261 3411 0 1260 0 1261 0 0 (by decide) _ _ u3A
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem u3B:
  affineMoments 1048575 1260 8084 8084 =
   ![9396082,40849407192,0,42833661396064410,232492408866641620155,0,0,0]:=by
 rw[show (8084:ℕ)=8083+1 by decide,momentsNext,source_mid]
 decide +kernel
private theorem ufc:
  moments 1048575 1260 8084 =
   (9396082,40849407192,42833661396064410,232492408866641620155):=by
 rw[uj1,u3B];rfl
private theorem u1n:
  affineMoments 1048575 1259 8079 1260 =
   ![794430,666791580,0,699180647602710,660376121660759595,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAEH:
  affineMoments 1048575 1259 8079 8078 =
   ![9381701,40756467948,0,42736207641637181,231791122829462480193,0,0,0]:=by
 apply udB 1048575 1259 8079 1260 3409 0 1259 0 1260 0 0 (by decide) _ _ u1n
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem u1o:
  affineMoments 1048575 1259 8079 8079 =
   ![9382960,40766638150,0,42746871860407420,231877268388688470835,0,0,0]:=by
 rw[show (8079:ℕ)=8078+1 by decide,momentsNext,uAEH]
 decide +kernel
private theorem ufa:
  moments 1048575 1259 8079 =
   (9382960,40766638150,42746871860407420,231877268388688470835):=by
 rw[uj1,u1o];rfl
private def sourceDimension (q T:ℕ) (W:ℤ):ℤ:=
 (W+1)*(((T:ℤ)+1)*9396082-q*40849407192) -
  (((T:ℤ)+1)*42833661396064410-q*232492408866641620155)
private def cofactorDimension (q T H:ℕ) (W WF:ℤ):ℤ:=
 (W-WF+2)*(((T:ℤ)-H+1)*9382960-q*40766638150) -
  (((T:ℤ)-H+1)*42746871860407420-q*231877268388688470835)
private def margin (q H:ℕ) (W WF n₀ n₁ v:ℤ):ℤ:=
 let T:=20999697*q
 sourceDimension q T W-cofactorDimension q T H W WF-2*groupedCost q T H n₀ n₁ v
private theorem uuN (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
  (t n₀ n₁ v:ℕ) (tHigh:t<=629145) (lower:325800<= t) (gap:325641+2*v<= t+4*n₀+2*n₁):
  0 < margin q ((if upper then 42 else 0)*q)
   (8478516481-2*(t:ℤ)+1140*(v:ℤ)) ((t:ℤ)+5242874) n₀ n₁ v:=by
 have hhigh:(t:ℤ)<=629145:=by exact_mod_cast tHigh
 have hl:(325800:ℤ)<=(t:ℤ):=by exact_mod_cast lower
 have hg:325641+2*(v:ℤ)<=(t:ℤ)+4*(n₀:ℤ)+2*(n₁:ℤ):=by
  exact_mod_cast gap
 have hn₀:0<=(n₀:ℤ):=by positivity
 have hn₁:0<=(n₁:ℤ):=by positivity
 have hv:0<=(v:ℤ):=by positivity
 rcases hq with rfl | rfl<;>cases upper <;>
  norm_num[margin,sourceDimension,cofactorDimension,groupedCost,localCost,depth,
   uut.1,uut.2,uuu.1,uuu.2,uuv.1,
   uuv.2,uuw.1,uuw.2,uuH.1,uuH.2,
   uuI.1,uuI.2,uuJ.1,uuJ.2,
   uuK.1,uuK.2] <;>
  linarith only[hl,hhigh,hg,hn₀,hn₁,hv]
private theorem u2O (q H:ℕ) (hq:q=1\/q=2) (height:H<=42*q)
  (t n₀ n₁ v:ℕ) (ht:t<=629145) (tHigh:t<=629145) (lower:325800<= t) (gap:325641+2*v<= t+4*n₀+2*n₁):
  0 < margin q H (sourceWeight t v) (t+5242874:ℕ) n₀ n₁ v:=by
 let M:=fun H=> margin q H (sourceWeight t v) (t+5242874:ℕ) n₀ n₁ v
 have p0:0<M 0:=by
  simpa only [M,uoZ t v ht,Nat.cast_add,Nat.cast_ofNat,Bool.false_eq_true,
   ite_false,zero_mul] using uuN q hq false t n₀ n₁ v tHigh lower gap
 have p1:0<M (42*q):=by
  simpa only [M,uoZ t v ht,Nat.cast_add,Nat.cast_ofNat,ite_true] using
   uuN q hq true t n₀ n₁ v tHigh lower gap
 have eq:(42*(q:ℤ))*M H =
   (42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  unfold M margin sourceDimension cofactorDimension groupedCost localCost
  push_cast
  ring
 have h₀:0<=42*(q:ℤ)-H:=by omega
 have h₁:0<=(H:ℤ):=by positivity
 have hp:0<42*(q:ℤ):=by omega
 have hR:0<(42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  rcases (show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with h | h
  ·exact add_pos_of_nonneg_of_pos (mul_nonneg h₀ p0.le) (mul_pos h p1)
  ·exact add_pos_of_pos_of_nonneg (mul_pos h p0) (mul_nonneg h₁ p1.le)
 have hpM:0<(42*(q:ℤ))*M H:=by rw[eq];exact hR
 exact pos_of_mul_pos_right hpM hp.le
private theorem upv (W q T:ℕ) (hW:1048575*8083<= W) (r:q*8083<= T+1):
  (linearDimension 1048575 W 1260 q T 8083 1:ℤ)=sourceDimension q T W:=by
 have h:=ulF 1048575 W 1260 q T 8083 1 (by decide) (by decide) hW r
 dsimp only at h
 rw[ufc] at h
 dsimp only at h
 zify at h
 unfold sourceDimension
 linear_combination h
private theorem upn (W WF q T H:ℕ) (hWF:WF<= W) (hT:H<= T)
  (hW:1048575*8078<= W-WF) (r:q*8078<= T-H+1):
  (linearDimension 1048575 (W-WF) 1259 q (T-H) 8078 2:ℤ) =
   cofactorDimension q T H W WF:=by
 have h:=ulF 1048575 (W-WF) 1259 q (T-H) 8078 2
  (by decide) (by decide) hW r
 dsimp only at h
 rw[ufa] at h
 dsimp only at h
 zify [hWF,hT] at h
 unfold cofactorDimension
 linear_combination h
theorem u24 (q H WF:ℕ) (hq:q=1\/q=2) (height:H<=42*q)
  (lo:5242874≤ WF) (hl:5568674≤ WF) (hi:WF<5872020) (k:I->ℕ) (cap: ∀ i,k i≤3)
  (gap:325641+2*orderCount k 3<= WF-5242874+4*orderCount k 0+2*orderCount k 1):
  let W:=sourceWeight (WF-5242874) (orderCount k 3)
  let T:=20999697*q
  (∑ i,Fintype.card (Seeds (depth (k i)) 1260 q T)) +
    Fintype.card (TotalSlots wY (W-WF) 1259 q (T-H) 8078) <
   Fintype.card (TotalSlots wY W 1260 q T 8083) +
    ∑ i,Fintype.card (Seeds (depth (k i)-k i) 1259 q (T-H)):=by
 dsimp only
 let W:=sourceWeight (WF-5242874) (orderCount k 3)
 let T:=20999697*q
 change (∑ i,Fintype.card (Seeds (depth (k i)) 1260 q T)) +
   Fintype.card (TotalSlots wY (W-WF) 1259 q (T-H) 8078) <
  Fintype.card (TotalSlots wY W 1260 q T 8083) +
   ∑ i,Fintype.card (Seeds (depth (k i)-k i) 1259 q (T-H))
 have hT:H<= T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have hsW:1048575*8083<= W:=by dsimp[W,sourceWeight];omega
 have hcW:1048575*8078<= W-WF:=by dsimp[W,sourceWeight];omega
 have hWF:WF<= W:=by omega
 have hsT:q*8083<= T+1:=by unfold T;rcases hq with rfl | rfl<;>decide
 have hcT:q*8078<= T-H+1:=by unfold T;rcases hq with rfl | rfl<;>omega
 have hloc (i:I):
   localCost q T H (k i) =
    (Fintype.card (Seeds (depth (k i)) 1260 q T):ℤ) -
     Fintype.card (Seeds (depth (k i)-k i) 1259 q (T-H)):=by
  have hd:depth (k i)<=3438:=by unfold depth;split_ifs<;>decide
  have hc:=Nat.sub_le (depth (k i)) (k i)
  have hrs:q*(1260+2*depth (k i))<= T+1:=by
   unfold T;rcases hq with rfl | rfl<;>omega
  have hrc:q*(1259+2*(depth (k i)-k i))<= T-H+1:=by
   unfold T;rcases hq with rfl | rfl<;>omega
  have a:=udb _ _ _ _ hrs
  have b:=udb _ _ _ _ hrc
  unfold localCost
  zify [hT] at a b
  linarith only[a,b]
 have low:=(uki 1048575 W 1260 q T 8083 (by decide) hsW).1
 have high:=(uki 1048575 (W-WF) 1259 q (T-H) 8078 (by decide) hcW).2
 have hp:=u2O q H hq height (WF-5242874) (orderCount k 0) (orderCount k 1)
  (orderCount k 3) (by omega) (by omega) (by omega) gap
 rw[Nat.sub_add_cancel lo] at hp
 change 0 < margin q H W WF (orderCount k 0) (orderCount k 1) (orderCount k 3) at hp
 have hlin:(linearDimension 1048575 (W-WF) 1259 q (T-H) 8078 2:ℤ) +
   2*(∑ i,localCost q T H (k i))<(linearDimension 1048575 W 1260 q T 8083 1:ℤ):=by
  rw[upv W q T hsW hsT,upn W WF q T H hWF hT hcW hcT,
   u2F q T H k cap]
  unfold margin at hp
  dsimp only[T]
  linarith only[hp]
 simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
 change (∑ i,Fintype.card (Seeds (depth (k i)) 1260 q T)) +
   Fintype.card (TotalSlots 1048575 (W-WF) 1259 q (T-H) 8078) <
  Fintype.card (TotalSlots 1048575 W 1260 q T 8083) +
   ∑ i,Fintype.card (Seeds (depth (k i)-k i) 1259 q (T-H))
 omega
end Low35
end ProximityPrize.SubmissionBinaryLower.u53
end
namespace ProximityPrize.SubmissionBinaryLower.u53
section
open ubl (wY)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open udD (G_val)
open ucU (charge)
open uda (resultantOrder)
open scoped BigOperators Classical
set_option maxRecDepth 6500
local notation "I" => BinaryIRSProfile.Index
private theorem uqT (k:I->ℕ) (Az:Finset I) (j:ℕ) (c:ℤ):
  (∑ i∈Az,if k i=j then c else 0)=((Az.filter fun i=> k i=j).card:ℤ)*c:=by
 rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
private theorem urF (k:I->ℕ) (Az:Finset I) (forced: ∀ i,k i=3->i∈Az):
  Az.filter (fun i=> k i=3)=Finset.univ.filter (fun i=> k i=3):=by
 ext i
 simp only[Finset.mem_filter,Finset.mem_univ,true_and]
 exact ⟨And.right,fun h=> ⟨forced i h,h⟩⟩
theorem upq (WF:ℕ) (k:I->ℕ) (Az:Finset I):
  G_val WF k Az=(WF:ℤ)-1048574 - ∑ i∈Az,charge (k i):=by
 have hsum:(∑ i∈Az,charge (k i)) =
   (((Az.filter fun i=> k i=1).card+3*(Az.filter fun i=> k i=2).card +
    5*(Az.filter fun i=> 3<= k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> k i=0).card:ℤ):=by
  have term (i:I):charge (k i)=(if k i=1 then (1:ℤ) else 0) +
    (if k i=2 then 3 else 0)+(if 3<= k i then 5 else 0)-(if k i=0 then 1 else 0):=by
   unfold charge
   split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast
  ring
 unfold G_val
 rw[hsum,show ((wY-1:ℕ):ℤ)=1048574 by decide]
 ring
theorem u2k (WF:ℕ) (lo:5242874≤ WF) (k:I->ℕ) (cap: ∀ i,k i≤3)
  (Az:Finset I) (many:1476980≤ Az.card) (forced: ∀ i,k i=3->i∈Az)
  (gap:89001<= G_val WF k Az):
  325641+2*orderCount k 3<= WF-5242874+4*orderCount k 0+2*orderCount k 1:=by
 have term (i:I):charge (k i)=3-(if k i=0 then 4 else 0) -
   (if k i=1 then 2 else 0)+(if k i=3 then 2 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge]
 have hsum:(∑ i∈Az,charge (k i)) =
   3*(Az.card:ℤ)-4*((Az.filter fun i=> k i=0).card:ℤ) -
    2*((Az.filter fun i=> k i=1).card:ℤ)+2*(orderCount k 3:ℤ):=by
  simp only[term,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
   uqT,urF k Az forced,orderCount]
  ring
 have count_le (j:ℕ):(Az.filter fun i=> k i=j).card<= orderCount k j:=by
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have h₀:=count_le 0
 have h₁:=count_le 1
 rw[upq,hsum] at gap
 omega
theorem uAkj (WF:ℕ) (lo:5242874≤ WF) (k:I->ℕ) (cap: ∀ i,k i≤3)
  (Az:Finset I) (many:1476980≤ Az.card) (forced: ∀ i,k i=3->i∈Az)
  (narrow43:WF-5242874+4*orderCount k 0+2*orderCount k 1<428600):
  G_val WF k Az<=191959:=by
 have term (i:I):charge (k i)=3-(if k i=0 then 4 else 0) -
   (if k i=1 then 2 else 0)+(if k i=3 then 2 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge]
 have hsum:(∑ i∈Az,charge (k i)) =
   3*(Az.card:ℤ)-4*((Az.filter fun i=> k i=0).card:ℤ) -
    2*((Az.filter fun i=> k i=1).card:ℤ)+2*(orderCount k 3:ℤ):=by
  simp only[term,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
   uqT,urF k Az forced,orderCount]
  ring
 have count_le (j:ℕ):(Az.filter fun i=> k i=j).card<= orderCount k j:=by
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have h₀:=count_le 0
 have h₁:=count_le 1
 rw[upq,hsum]
 omega
theorem fit_load (WF:ℕ) (lo:5242874<= WF) (hi:WF<5872020)
  (k:I->ℕ) (cap: ∀ i,k i≤3)
  (Az:Finset I) (many:1476980≤ Az.card) (forced: ∀ i,k i=3->i∈Az)
  (gap:89001<= G_val WF k Az):
  sourceWeight (WF-5242874) (orderCount k 3) < ∑ i∈Az,2*depth (k i):=by
 have term (i:I):((2*depth (k i):ℕ):ℤ) =
   5746-2*charge (k i)+(if k i=3 then 1140 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth]
 have hsum:((∑ i∈Az,2*depth (k i):ℕ):ℤ) =
   5746*(Az.card:ℤ)-2*(∑ i∈Az,charge (k i))+1140*(orderCount k 3:ℤ):=by
  rw[Nat.cast_sum]
  simp only[term,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,uqT,urF k Az forced,orderCount]
  ring
 have hW:=uoZ (WF-5242874) (orderCount k 3) (by omega)
 rw[upq] at gap
 omega
theorem fit_order (k:I->ℕ) (cap: ∀ i,k i≤3)
  (Az:Finset I) (forced: ∀ i,k i=3->i∈Az) (ord:I->ℕ)
  (hord: ∀ i,resultantOrder (depth (k i)) (k i) 1260≤ ord i):
  5746*(Az.card:ℤ)+1258*(∑ i∈Az,charge (k i))+1140*(orderCount k 3:ℤ) <=
   ∑ i∈Az,(ord i:ℤ):=by
 have term (i:I):5746+1258*charge (k i)+(if k i=3 then 1140 else 0) <=
   (ord i:ℤ):=by
  have h:(resultantOrder (depth (k i)) (k i) 1260:ℤ)<=(ord i:ℤ):=by
   exact_mod_cast hord i
  have hk:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth,resultantOrder] at h ⊢<;>exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=> term i)
 simp only[Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,
  uqT,urF k Az forced] at h
 rw[orderCount,mul_comm 5746 (Az.card:ℤ),mul_comm 1140]
 exact h
theorem weight_cap (WF v W:ℕ) (hi:WF<5872020) (hv:v<=91857)
  (hW:W<= sourceWeight (WF-5242874) v+1260*(WF-(wY-1))):
  W<=14659515871:=by
 change W<= sourceWeight (WF-5242874) v+1260*(WF-1048574) at hW
 unfold sourceWeight at hW
 omega
theorem deficit (WF W:ℕ) (lo:5242874<= WF) (hi:WF<5872020)
  (k:I->ℕ) (Az:Finset I) (ord:I->ℕ)
  (hW:W<= sourceWeight (WF-5242874) (orderCount k 3)+1260*(WF-(wY-1)))
  (bounded:G_val WF k Az<=191959)
  (hord:5746*(Az.card:ℤ)+1258*(∑ i∈Az,charge (k i))+1140*(orderCount k 3:ℤ) <=
   ∑ i∈Az,(ord i:ℤ)):
  (W:ℤ)-(∑ i∈Az,(ord i:ℤ))+2*(2873:ℤ)*((Az.card:ℤ)-1476980) <=
   241662423:=by
 have hg:=bounded
 rw[upq] at hg
 have hWs:=uoZ (WF-5242874) (orderCount k 3) (by omega)
 change W<=_+1260*(WF-1048574) at hW
 omega
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ
open ucK ucz uck udC
open udD (G_val)
open ubx (linePow)
open udH uda
open ucV BCHKSSubstitutionVanish
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem uo3 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
  f.k i<=3:=
 BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
structure Capture {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (Q:BiPoly (Polynomial K)):Prop where
 nonzero:Q≠0
 degree:Q.natDegree<=13123
 seed: ∀ j a,((Q.coeff j).coeff a).natDegree≤21052617*q
 spatial:ubm Q wY <=
  sourceWeight (f.WF-5242874) (orderCount f.k 3)+1260*(f.WF-(wY-1))
 order: ∀ i,resultantOrder (depth (f.k i)) (f.k i) 1260 ≤
  lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
 roots: ∀ (z:K) (P:K[X]) (Az:Finset I),P.natDegree≤ wY ->
  evalContact (ubu f.F z) P=0 ->
  (∀ i,i∈Az↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) ->
  1476980≤ Az.card->(∀ i,f.k i=3->i∈Az) ->
  89001<= G_val f.WF f.k Az->triEval Q z P=0
theorem capture {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (lo:5242874<= f.WF) (hi:f.WF<5872020) (hl:5568674<= f.WF) (band:f.WF<5872020)
  (height:mixed q f.F<=42*q)
  (profile:325641+2*orderCount f.k 3 <=
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1):
  ∃ Q,Capture f Q:=by
 let H:=mixed q f.F
 let T:=20999697*q
 let W:=sourceWeight (f.WF-5242874) (orderCount f.k 3)
 let m:=fun i=> depth (f.k i)
 let JB:=W/(wY-1)
 have hT:H<= T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have excess:=Low35.u24 q H f.WF hq height lo hl band f.k (uo3 f) profile
 change (∑ i,Fintype.card (Seeds (m i) 1260 q T)) +
   Fintype.card (TotalSlots wY (W-f.WF) 1259 q (T-H) 8078) <
  Fintype.card (TotalSlots wY W 1260 q T 8083) +
   ∑ i,Fintype.card (Seeds (m i-f.k i) 1259 q (T-H)) at excess
 have exRows:Fintype.card (ExceptionalRows Empty 1260 JB T H Empty.elim)=0:=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
 have exCols:
   Fintype.card (ExceptionalColumns Empty 1260 JB T H Empty.elim Empty.elim)=0:=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
 have surplus:
   (∑ i,Fintype.card (Seeds (m i) 1260 q T)) +
    (∑ r:Empty,Fintype.card (ubo.Tests (m (r.elim:I))
     1260 (r.elim:ℕ) 8083 (T+1260*H))) +
    Fintype.card (ExceptionalRows Empty 1260 JB T H Empty.elim) +
    Fintype.card (TotalSlots wY (W-wdeg wY f.F) 1259 q (T-mixed q f.F) 8078) <
   Fintype.card (TotalSlots wY W 1260 q T 8083) +
    (∑ i,Fintype.card (Seeds (m i-f.k i) 1259 q (T-H))) +
    Fintype.card (ExceptionalColumns Empty 1260 JB T H Empty.elim Empty.elim):=by
  rw[exRows,exCols,f.fw]
  simpa only [Finset.sum_empty,Finset.univ_eq_empty,add_zero] using excess
 obtain ⟨u,v,proper,total,primary,regular,_⟩:=
  udj.interpolate (w:=wY) (W:=W) (WF:=f.WF)
   (s:=1260) (q:=q) (T:=T) (H:=H) (J:=8083) (JB:=JB)
   (by decide) (by decide) hT (le_refl JB)
   BinaryIRSProfile.domain (linePow u₀ u₁ q) (ubx.ugF u₀ u₁ q)
   f.k m (Empty.elim:Empty->I) (Empty.elim:Empty->I) Empty.elim Empty.elim
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.degree f.ord f.exactOrd
   Empty.elim Empty.elim Empty.elim (fun r=> r.elim) (fun r=> r.elim)
   (fun r=> r.elim) (fun r=> r.elim) surplus
 have resultDegree:=udj.uq4 f.F (source q T u) 1260 8083
  (f.degree 0) f.quartic.le total
 obtain ⟨Q,E,nonzero,degree,ecard,seed,spatial,order,root⟩:=
  urR
   (w:=wY) (W:=W) (WF:=f.WF) (s:=1260) (q:=q) (T:=T) (H:=H)
   (J:=8083) (by decide) (by decide)
   BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (Empty.elim:Empty->I) (Empty.elim:Empty->I)
   ∅ 0 f.k m (fun _=> 0) Empty.elim Empty.elim Empty.elim
   (fun _ h=> (Finset.notMem_empty _ h).elim) (fun _ h=> (h rfl).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.quartic f.ord
   (fun r=> r.elim) (fun r=> r.elim) u v proper resultDegree primary regular
   Empty.elim (fun r=> r.elim) (fun r=> r.elim)
 have he:E = ∅ :=by
  apply Finset.card_eq_zero.mp
  simpa only [Fintype.card_empty,zero_mul,nonpos_iff_eq_zero] using ecard
 have hseed:T+1260*H<=21052617*q:=by
  calc
   T+1260*H<= T+1260*(42*q):=Nat.add_le_add_left (Nat.mul_le_mul_left 1260 height) _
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
  have load:=fit_load f.WF lo hi f.k (uo3 f) Az many forced gap
  apply root z (by simp[he]) P Az pd van agree
  simp only[Nat.mul_zero]
  rw[← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  exact load
end
section
open udo (CapWitness)
def priceWitness (q:ℕ):CapWitness:=⟨true,924,2282721888,411,170,428235,9486688698,(if q=1 then 11767313434 else 18792359055),0,0⟩
theorem u1f (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 2873 13123 14659515871 241662423 q
   (21052617*q) (200000000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ ucK
open udD (G_val)
open ubx (A ufs linePow udz)
open ucb
open ucV BCHKSSubstitutionVanish
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem labels {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (lo:5242874<= f.WF) (hi:f.WF<5872020)
  (height:mixed q f.F<=42*q) (charge:uc1.charge f<275571)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (bad: ∀ z∈S,ufs u₀ u₁ (Az z))
  (hl:5568674<= f.WF) (hu:f.WF<5872020)
  (narrow43:f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1<428600)
  (gap: ∀ z∈S,89001≤ G_val f.WF f.k (Az z)):
  S.card<=200000000000000000*q:=by
 by_cases nonempty:S.Nonempty
 ·obtain ⟨z₀,hz₀⟩:=nonempty
  let d (z:K) (hz:z∈S):NativeAt f z (P z) (Az z):=Classical.choice (native z hz)
  have deg (z:K) (hz:z∈S):(P z).natDegree<= wY:=
   (d z hz).message ▸ (d z hz).D.hPdeg
  have onF (z:K) (hz:z∈S):evalContact (ubu f.F z) (P z)=0:=by
   rw[← (d z hz).message,← (d z hz).contact]
   unfold ubY.ubN.F
   exact (d z hz).D.hFvan
  have many (z:K) (hz:z∈S):A<=(Az z).card:=
   (d z hz).fitSet ▸ (d z hz).D.hAz_card
  have agree (z:K) (hz:z∈S) (i:I):
    i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=by
   rw[← (d z hz).fitSet,(d z hz).fullFits,(d z hz).message,(d z hz).received]
  have forced (z:K) (hz:z∈S) (i:I) (h:f.k i=3):i∈Az z:=by
   rw[← (d z hz).fitSet]
   exact (d z hz).forcedFits i ((d z hz).orders ▸ h)
  have hv:orderCount f.k 3<=91857:=by
   change (uc1.exceptions f).card+3*orderCount f.k 3<275571 at charge
   omega
  have cap:=uo3 f
  have profile:=u2k f.WF lo f.k cap (Az z₀) (many z₀ hz₀) (forced z₀ hz₀) (gap z₀ hz₀)
  obtain ⟨Q,cert⟩:=capture hq f lo hi hl hu height profile
  have van (z:K) (hz:z∈S):triEval Q z (P z)=0:=
   cert.roots z (P z) (Az z) (deg z hz) (onF z hz)
    (fun i=> by rw[udz];exact agree z hz i) (many z hz) (forced z hz) (gap z hz)
  have defBound (z:K) (hz:z∈S):
    (ubm Q wY:ℤ) -
     (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
     2*(2873:ℤ)*((Az z).card-(A:ℤ))<=241662423:=
   deficit f.WF _ lo hi f.k (Az z) _ cert.spatial
    (uAkj f.WF lo f.k cap (Az z) (many z hz) (forced z hz) narrow43) (fit_order f.k cap (Az z) (forced z hz) _ cert.order)
  have ticket:SliceTicket u₀ u₁ q S P Az (200000000000000000*q):=
   .lineOrder Q 2873 13123 (21052617*q) 14659515871 241662423 (priceWitness q)
    (u1f q hq) cert.nonzero cert.degree cert.seed
    (weight_cap f.WF _ _ hi hv cert.spatial) van defBound
  exact ticket.card_le hq deg many agree bad
 ·rw[Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.card_empty]
  exact Nat.zero_le _
end
end ProximityPrize.SubmissionBinaryLower.u53
namespace ProximityPrize.SubmissionBinaryLower.uAQV
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ ucK
open udD (G_val)
open ubx (A ufs linePow udz)
open ucb
open ucV BCHKSSubstitutionVanish
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem labels {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (lo:5242874<= f.WF) (hi:f.WF<5872020)
  (height:mixed q f.F<=42*q) (charge:uc1.charge f<275571)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (bad: ∀ z∈S,ufs u₀ u₁ (Az z))
  (narrow43:f.WF-5242874+4*ul9.orderCount f.k 0+2*ul9.orderCount f.k 1<428600)
  (gap: ∀ z∈S,(if ul9.shortBand f.WF f.k then 80501 else 89001)≤ G_val f.WF f.k (Az z)):
  S.card<=200000000000000000*q:=by
 by_cases h0:ul9.shortBand f.WF f.k
 ·exact ul9.labels hq f lo hi height charge S P Az native bad lo h0 narrow43 (by simpa only [if_pos h0] using gap)
 by_cases h1:f.WF<5568674
 ·exact uwQ.labels hq f lo hi height charge S P Az native bad (by omega) (by omega) narrow43 (by simpa only [if_neg h0] using gap)
 exact u53.labels hq f lo hi height charge S P Az native bad (by omega) (by omega) narrow43 (by simpa only [if_neg h0] using gap)
end ProximityPrize.SubmissionBinaryLower.uAQV
namespace ProximityPrize.SubmissionBinaryLower.uAnp
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq ucZ ucK
open ubx (A ufs linePow)
open udD (G_val uxR uu2)
open ucb
open scoped Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem wf_bounds {F:ContactPoly (Polynomial K)}
  (hirr:Irreducible F) (hslope:F.natDegree=1)
  (hquart:(F.coeff 1).natDegree=4)
  (hlt:(wdeg wY F:ℚ)/(wY:ℚ)<28/5):
  5242874<= wdeg wY F/\wdeg wY F<5872020:=by
 have hf1_ne:F.coeff 1≠0:=by
  rw[← hslope,Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr hirr.ne_zero
 have hw1:utP.wdegBiDom wY (F.coeff 1)+(wY-1)<= wdeg wY F:=by
  simpa only [one_mul] using uxR (le_rfl:wdeg wY F<= wdeg wY F) 1 hf1_ne
 have h1:=uu2 wY (F.coeff 1) hf1_ne
 rw[hquart] at h1
 have hwQ:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
 have hmul:(wdeg wY F:ℚ)*5<28*(wY:ℚ):=by
  have:=(div_lt_div_iff₀ hwQ (by norm_num:(0:ℚ)<5)).mp hlt
  linarith
 have hnat:wdeg wY F*5<28*wY:=by exact_mod_cast hmul
 have hw:wY=1048575:=rfl
 rw[hw] at hw1 h1 hnat ⊢
 omega
private theorem uDHm (core:JetStabilizedPricing)
  {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (seed:wYZ q f.F<=1902) (lo:5242874<= f.WF)
  (hi:f.WF<5872020) (height:mixed q f.F<=42*q)
  (charge:uc1.charge f<275571)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤ wY)
  (onF: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (many: ∀ z∈S,A≤(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (bad: ∀ z∈S,ufs u₀ u₁ (Az z)):
  S.card<=6_140_000_000_000_000_000*q:=by
 classical
 obtain ⟨excluded,loss,native⟩:=
  uBEw hq f lo hi.le seed (by omega) S P Az deg onF many agree
 let retained:=S \ excluded
 let very:Prop:=540000<= f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1
 let ultra:Prop:=428600<= f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1
 let threshold:ℤ:=if ultra then ((if very then (41000-((min 8300 (3*((f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1)-540000)/10):ℕ):ℤ)-(ucg.count f.k 3:ℤ)/204) else (54600-(ucg.count f.k 3:ℤ)/40-((min 16800 (((f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1)-428600)/5):ℕ):ℤ)))-(ucg.count f.k 3:ℤ)/3) else (if ul9.shortBand f.WF f.k then 80501 else 89001)
 have gt:threshold<=(if ul9.shortBand f.WF f.k then 80501 else 89001):=by
  unfold threshold
  by_cases hu:ultra
  ·rw [if_pos hu]
   have bound (a b c:ℕ) :
     (if very then (41000-(a:ℤ)-(c:ℤ)/204) else (54600-(c:ℤ)/40-(b:ℤ)))-(c:ℤ)/3<=54600:=by
    split<;>omega
   refine le_trans (bound _ _ _) ?_
   split<;>decide
  ·rw [if_neg hu]
 let large:=retained.filter fun z=> threshold<= G_val f.WF f.k (Az z)+(if ultra then (((Az z).card-1476980:ℕ):ℤ) else 0)
 let small:=retained.filter fun z=> G_val f.WF f.k (Az z)+(if ultra then (((Az z).card-1476980:ℕ):ℤ) else 0)<threshold
 have largeBound:large.card<=200_000_000_000_000_000*q:=by
  by_cases hu:ultra
  ·by_cases hv:very
   ·have profile:540000+0*usg.orderCount f.k 3 <=
      f.WF-5242874+4*usg.orderCount f.k 0+2*usg.orderCount f.k 1:=by
     simpa only [very,ucg.count,usg.orderCount,zero_mul,Nat.add_zero] using hv
    exact (usg.labels hq f lo hi height charge large P Az
     (fun z hz=> native z (Finset.mem_filter.mp hz).1)
     (fun z hz=> bad z (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1)
     (by omega) (by omega) profile (fun z hz=> by simpa only [threshold,if_pos hu,if_pos hv,show usg.orderCount=ucg.count from rfl] using (Finset.mem_filter.mp hz).2)).trans (Nat.mul_le_mul_right q (by decide))
   ·have profile:428600+0*upB.orderCount f.k 3 <=
      f.WF-5242874+4*upB.orderCount f.k 0+2*upB.orderCount f.k 1:=by
     simpa only [ultra,ucg.count,upB.orderCount,zero_mul,Nat.add_zero] using hu
    exact (upB.labels hq f lo hi height charge large P Az
     (fun z hz=> native z (Finset.mem_filter.mp hz).1)
     (fun z hz=> bad z (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1)
     (by omega) (by omega) (by have z:=lt_of_not_ge hv;change _<540000 at z;unfold upB.orderCount;unfold ucg.count at z;omega) profile (fun z hz=> by simpa only [threshold,if_pos hu,if_neg hv,show upB.orderCount=ucg.count from rfl] using (Finset.mem_filter.mp hz).2)).trans (Nat.mul_le_mul_right q (by decide))
  exact uAQV.labels hq f lo hi height charge large P Az
    (fun z hz=> native z (Finset.mem_filter.mp hz).1)
    (fun z hz=> bad z (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1)
    (by have z:=lt_of_not_ge hu;change _<428600 at z;unfold ul9.orderCount;unfold ucg.count at z;omega) (fun z hz=> by simpa only [threshold,if_neg hu,add_zero] using (Finset.mem_filter.mp hz).2)
 have back {z:K} (hz:z∈small):z∈S:=
  (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1
 have smallBound:small.card<=5_940_000_000_000_000_000*q-500_000_000*q:=
  uBXY hq
   (uCal core hq f lo hi seed height charge small P Az
    (fun z hz=> native z (Finset.mem_filter.mp hz).1) (fun z hz=> bad z (back hz))
    (fun z hz=> by
     have raw:=lt_of_lt_of_le (Finset.mem_filter.mp hz).2 gt
     have pos:0<=(if ultra then (((Az z).card-1476980:ℕ):ℤ) else 0):=by split<;>positivity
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
   rcases lt_or_ge (G_val f.WF f.k (Az z)+(if ultra then (((Az z).card-1476980:ℕ):ℤ) else 0)) threshold with gap | gap
   ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr,gap⟩)
   ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr,gap⟩)
 have total:=(Finset.card_le_card cover).trans
  ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le large small) _))
 omega
private theorem uCNS (core:JetStabilizedPricing)
  {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (seed:wYZ q f.F<=1902) (lo:5242874<= f.WF) (hi:f.WF<5872020)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree≤ wY)
  (onF: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (many: ∀ z∈S,A≤(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (bad: ∀ z∈S,ufs u₀ u₁ (Az z)):
  S.card<=6_140_000_000_000_000_000*q:=by
 have fitted z hz i hi:=(agree z hz i).mp hi
 by_cases dense:124*q+1<= mixed q f.F
 ·have bound:=uAYd.uCNr hq f seed lo hi.le dense
   S P Az deg many fitted onF bad
  omega
 by_cases sparse:40*q+1<= mixed q f.F
 ·rcases uDcw f lo hi.le seed (by omega) S P Az deg onF many agree with small | orders
  ·rcases hq with rfl|rfl <;> omega
  have bound:=uAYd.uCNs hq f seed lo hi.le
   sparse orders S P Az deg many fitted onF bad
  omega
 rcases ujq.uCR0 hq f (by omega) S P Az deg onF many agree bad with
  bound | twiceCharge
 ·omega
 have charge:uc1.charge f<275571:=by
  unfold uc1.charge ujq.twiceCharge at *
  omega
 exact uDHm core hq f seed lo hi (by omega) charge S P Az deg onF many agree bad
theorem uCS8 (core:ucb.JetStabilizedPricing):
  uACw.LinearFactorBound 6_140_000_000_000_000_000 12_280_000_000_000_000_000:=by
 classical
 intro u₀ u₁ q hq F irr invariant slope hw _ hz S P Az deg onF many agree bad
 let W:=wdeg wY F
 obtain ⟨fc,hF_eq,_⟩:=
  (upr (wY:=wY) (W:=W) (s:=1) (by decide) F).mp
   ⟨invariant,slope.le,le_rfl⟩
 by_cases case4:(F.coeff 1).natDegree=4/\(F.coeff 0).natDegree<=5/\(W:ℚ)/wY<28/5
 ·obtain ⟨hquart,hdeg0,hlt⟩:=case4
  have ⟨hlo,hhi⟩:=wf_bounds irr slope hquart hlt
  have hdeg_all: ∀ j,(F.coeff j).natDegree≤5:=by
   intro j
   rcases (show j=0\/j=1\/2<= j by omega) with rfl | rfl | hj2
   ·exact hdeg0
   ·omega
   ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega:F.natDegree<j)];simp
  let Loc (i:I):LocalPoly (Polynomial K):=
   ucz.localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) fc
  have hLoc_ne (i:I):Loc i≠0:=
   ukB.u4m (Polynomial.C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ q i) fc
    (hF_eq ▸ irr.ne_zero)
  let k (i:I):ℕ:=ukB.exactTwOrd (Loc i)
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
   lifted:=uzn.u7W irr (by omega)
   degree:=hdeg_all
   quartic:=hquart
   k:=k
   ord:=fun i=> ukB.u5r (hLoc_ne i)
   exactOrd:=fun i=> ukB.uyc (hLoc_ne i)
   lower:=(by decide:wY-1<=5242874).trans hlo
  }
  have hcard_cap:S.card<=6_140_000_000_000_000_000*q:=
   uCNS core hq f (f.qz.trans (by decide)) hlo hhi S P Az deg onF many agree bad
  have hQ:(S.card:ℚ)<=((6_140_000_000_000_000_000*q:ℕ):ℚ):=by exact_mod_cast hcard_cap
  rcases hq with rfl | rfl<;>(simp only[↓reduceIte,show (2:ℕ)≠1 by decide];norm_num at hQ ⊢;linarith)
 ·have hW_cMax:(W:ℚ)/(wY:ℚ)<= uxT.cMax:=by
   rw[div_le_iff₀ (by decide:(0:ℚ)<wY)]
   have hnat:W<=20751299:=by omega
   have h:(W:ℚ)<=20751299:=by exact_mod_cast hnat
   norm_num[wY,uxT.cMax]
   linarith
  have seed:wYZ q F<=468:=by omega
  have ci:=uxT.uDbL (D_ZF:=468) u₀ u₁ hq hW_cMax le_rfl fc
   (hF_eq ▸ uzn.u7W irr (by omega))
   (hF_eq ▸ slope) (by rw[← hF_eq]) (hF_eq ▸ seed) S P Az deg (hF_eq ▸ onF) many agree bad (hF_eq ▸ case4)
  rcases hq with rfl | rfl<;>(simp only[↓reduceIte,show (2:ℕ)≠1 by decide];exact ci.trans (by norm_num))
end ProximityPrize.SubmissionBinaryLower.uAnp
