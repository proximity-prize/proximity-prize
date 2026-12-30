import ProximityPrize.SubmissionBinaryLower.FourthCostLemmas52
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.upB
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
 if k=0 then 1215 else if k=1 then 1041 else if k=2 then 867 else 1131
def sourceWeight (t v a:ℕ):ℕ:=2611037159+813*v-174*t-174*min 16800 ((a-430000)/5)
noncomputable def orderCount (k:I->ℕ)(j:ℕ):ℕ:=
 (Finset.univ.filter fun i=> k i=j).card
lemma uoZ (t v a:ℕ)(b:t<=629145):
  (sourceWeight t v a:ℤ)=2611037159-174*((min 16800 ((a-430000)/5):ℕ):ℤ)-174*(t:ℤ)+813*(v:ℤ):=by unfold sourceWeight;omega
private lemma uj1 (w s n:ℕ):
  moments w s n =
   (affineMoments w s n n 0,affineMoments w s n n 1,
    affineMoments w s n n 3,affineMoments w s n n 4):=by
 have a: ∀ d∈Finset.range n,
   momentsAt w s d =
    (ukP w s n d 0,ukP w s n d 1,
     ukP w s n d 3,ukP w s n d 4):=by
  intro d hd;have f:d<n:=Finset.mem_range.mp hd;have b:cut n d=0:=Nat.sub_eq_zero_of_le (Nat.le_of_lt f)
  have c:diagonalWidth s n d=gradeCount s d:=by
   simp[diagonalWidth,gradeCount,b]
  have e:uqr w s n d=gradeCharge w s d:=by
   simp[uqr,usn,gradeCharge,b,c,gradeCount,
    Nat.mul_comm]
  simp[momentsAt,ukP,c,e]
 have h1:(moments w s n).1=affineMoments w s n n 0:=by
  unfold moments affineMoments;change (AddMonoidHom.fst ℕ (ℕ × ℕ × ℕ)) (∑ d∈Finset.range n,momentsAt w s d)=_;rw[map_sum,Finset.sum_apply];exact Finset.sum_congr rfl (fun d hd=> by rw[a d hd];rfl)
 have h2:(moments w s n).2.1=affineMoments w s n n 1:=by
  unfold moments affineMoments
  change ((AddMonoidHom.fst ℕ (ℕ × ℕ)).comp (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))
   (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply];exact Finset.sum_congr rfl (fun d hd=> by rw[a d hd];rfl)
 have h3:(moments w s n).2.2.1=affineMoments w s n n 3:=by
  unfold moments affineMoments
  change ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply];exact Finset.sum_congr rfl (fun d hd=> by rw[a d hd];rfl)
 have h4:(moments w s n).2.2.2=affineMoments w s n n 4:=by
  unfold moments affineMoments
  change ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply];exact Finset.sum_congr rfl (fun d hd=> by rw[a d hd];rfl)
 ext<;>assumption
private lemma uut:
  rankKerD 1215 407=512414236/\localMoment 1215 407=488503206990:=
 ubt.ubs' (by decide +kernel)
private lemma uuu:
  rankKerD 1041 407=366828523/\localMoment 1041 407=307694245718:=
 ubt.ubs' (by decide +kernel)
private lemma uuv:
  rankKerD 867 407=245917750/\localMoment 867 407=178258509526:=
 ubt.ubs' (by decide +kernel)
private lemma uuw:
  rankKerD 1131 407=439050778/\localMoment 1131 407=394259901638:=
 ubt.ubs' (by decide +kernel)
private lemma uuH:
  rankKerD 1215 406=511348680/\localMoment 1215 406=487295817210:=
 ubt.ubs' (by decide +kernel)
private lemma uuI:
  rankKerD 1040 406=365321155/\localMoment 1040 406=306050325335:=
 ubt.ubs' (by decide +kernel)
private lemma uuJ:
  rankKerD 865 406=244191755/\localMoment 865 406=176592933460:=
 ubt.ubs' (by decide +kernel)
private lemma uuK:
  rankKerD 1128 406=435639975/\localMoment 1128 406=390171948327:=
 ubt.ubs' (by decide +kernel)
private lemma uAHg:
  rankKerD 915 407=276807886/\localMoment 915 407=209326617590:=
 ubs' (by decide +kernel)
private lemma uAHf:
  rankKerD 913 406=274937795/\localMoment 913 406=207445865572:=
 ubs' (by decide +kernel)
private def costAt (q T H d k:ℕ):ℤ:=
 (rankKerD d 407:ℤ)*((T:ℤ)+1)-q*localMoment d 407 -
  ((rankKerD (d-k) 406:ℤ)*((T:ℤ)-H+1)-q*localMoment (d-k) 406)
private def localCost (q T H k:ℕ):ℤ:=costAt q T H (depth k) k
private def groupedCost (q T H:ℕ)(n₀ n₁ v:ℤ):ℤ:=
 let c:=localCost q T H 2
 2097152*c+n₀*(localCost q T H 0-c)+n₁*(localCost q T H 1-c) +
  v*(localCost q T H 3-c)
private lemma u2F (q T H:ℕ)(k:I->ℕ)(cap: ∀ i,k i<=3):
  (∑ i,localCost q T H (k i)) =
   groupedCost q T H (orderCount k 0) (orderCount k 1) (orderCount k 3):=by
 let c:=localCost q T H 2
 have a (i:I):
   localCost q T H (k i) =
   c+(if k i=0 then localCost q T H 0-c else 0) +
    (if k i=1 then localCost q T H 1-c else 0) +
    (if k i=3 then localCost q T H 3-c else 0):=by
  have b:=cap i
  interval_cases k i<;>simp[c]
 simp only[a,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryIRSProfile.card_index,
  orderCount,groupedCost,c]
 rfl
namespace Low35
private lemma u3A:
  affineMoments 1048575 407 2520 408 =
   ![83436,22638968,0,23738644551116,7252155910365938,0,0,0]:=
 uel' (by decide +kernel)
private lemma u3B:
  affineMoments 1048575 407 2520 2520 =
   ![944076,1282186136,0,0x4c6c961f9858c,0x1f9485611da96352,0,0,0]:=udB_m u3A (by decide +kernel)
private lemma ufc:
  moments 1048575 407 2520 =
   (944076,1282186136,0x4c6c961f9858c,0x1f9485611da96352):=by
 rw[uj1,u3B];rfl
private lemma u1n:
  affineMoments 1048575 406 2515 407 =
   ![83028,22472912,0,23564522463944,7181288220886934,0,0,0]:=
 uel' (by decide +kernel)
private lemma u1o:
  affineMoments 1048575 406 2515 2515 =
   ![939930,1273978810,0,0x4bef5a4aa2726,0x1f50c681e7525068,0,0,0]:=udB_m u1n (by decide +kernel)
private lemma ufa:
  moments 1048575 406 2515 =
   (939930,1273978810,0x4bef5a4aa2726,0x1f50c681e7525068):=by
 rw[uj1,u1o];rfl
private def sourceDimension (q T:ℕ)(W:ℤ):ℤ:=
 (W+1)*(((T:ℤ)+1)*944076-q*1282186136) -
  (((T:ℤ)+1)*0x4c6c961f9858c-q*0x1f9485611da96352)
private def cofactorDimension (q T H:ℕ)(W WF:ℤ):ℤ:=
 (W-WF+2)*(((T:ℤ)-H+1)*939930-q*1273978810) -
  (((T:ℤ)-H+1)*0x4bef5a4aa2726-q*0x1f50c681e7525068)
private def margin (q H:ℕ)(W WF n₀ n₁ v:ℤ):ℤ:=
 let T:=12440865*q
 sourceDimension q T (W+144480000)-cofactorDimension q T H (W+144480000) WF -
  2*(groupedCost q T H n₀ n₁ v+1505000*
   (costAt q T H 915 2-localCost q T H 2+54912*((T:ℤ)+407*H+1)))
private lemma uuN (q:ℕ)(h:q=1\/q=2)(upper:Bool)(t n₀ n₁ v:ℕ)(d:0<=t)(e:430000+0*v<=t+4*n₀+2*n₁):
  0 < margin q ((if upper then 42 else 0)*q)
   ((2611037159-174*((min 16800 (((t+4*n₀+2*n₁)-430000)/5):ℕ):ℤ))-174*(t:ℤ)+813*(v:ℤ)) ((t:ℤ)+5242874) n₀ n₁ v:=by
 have g:(0:ℤ)<=(t:ℤ):=by exact_mod_cast d
 have f:430000+0*(v:ℤ)<=(t:ℤ)+4*(n₀:ℤ)+2*(n₁:ℤ):=by
  exact_mod_cast e
 have b:0<=(n₀:ℤ):=by positivity
 have c:0<=(n₁:ℤ):=by positivity
 have i:0<=(v:ℤ):=by positivity
 have a: 5*(2611037159-174*((min 16800 (((t+4*n₀+2*n₁)-430000)/5):ℕ):ℤ))>=
   5*2611037159-174*((t:ℤ)+4*n₀+2*n₁-430000):=by omega
 generalize (2611037159-174*((min 16800 (((t+4*n₀+2*n₁)-430000)/5):ℕ):ℤ))=W at a ⊢
 rcases h with rfl | rfl<;>cases upper <;>
  norm_num[margin,sourceDimension,cofactorDimension,groupedCost,localCost,costAt,depth,
   uAHg.1,uAHg.2,uAHf.1,uAHf.2,
   uut.1,uut.2,uuu.1,uuu.2,uuv.1,
   uuv.2,uuw.1,uuw.2,uuH.1,uuH.2,
   uuI.1,uuI.2,uuJ.1,uuJ.2,
   uuK.1,uuK.2] <;>
  linarith only[g,f,b,c,i,a]
private lemma u2O (q H:ℕ)(c:q=1\/q=2)(height:H<=42*q)(t n₀ n₁ v:ℕ)(d:t<=629145)(a:0<=t)(b:430000+0*v<=t+4*n₀+2*n₁):
  0 < margin q H (sourceWeight t v (t+4*n₀+2*n₁)) (t+5242874:ℕ) n₀ n₁ v:=by
 let M:=fun H=> margin q H (sourceWeight t v (t+4*n₀+2*n₁)) (t+5242874:ℕ) n₀ n₁ v
 have p0:0<M 0:=by
  simpa only[M,uoZ t v (t+4*n₀+2*n₁) d,Nat.cast_add,Nat.cast_ofNat,Bool.false_eq_true,
   ite_false,zero_mul] using uuN q c false t n₀ n₁ v a b
 have p1:0<M (42*q):=by
  simpa only[M,uoZ t v (t+4*n₀+2*n₁) d,Nat.cast_add,Nat.cast_ofNat,ite_true] using
   uuN q c true t n₀ n₁ v a b
 have eq:(42*(q:ℤ))*M H =
   (42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  unfold M margin sourceDimension cofactorDimension groupedCost localCost costAt
  push_cast
  ring
 have e:0<=42*(q:ℤ)-H:=by omega
 have f:0<=(H:ℤ):=by positivity
 have j:0<42*(q:ℤ):=by omega
 have i:0<(42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  rcases (show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with h | h
  .exact add_pos_of_nonneg_of_pos (mul_nonneg e p0.le) (mul_pos h p1)
  .exact add_pos_of_pos_of_nonneg (mul_pos h p0) (mul_nonneg f p1.le)
 have g:0<(42*(q:ℤ))*M H:=by rw[eq];exact i
 exact pos_of_mul_pos_right g j.le
private lemma upv (W q T:ℕ)(a:1048575*2519<=W)(r:q*2519<=T+1):
  (linearDimension 1048575 W 407 q T 2519 1:ℤ)=sourceDimension q T W:=by
 have h:=ulF 1048575 W 407 q T 2519 1 (by decide) (by decide) a r
 dsimp only at h;rw[ufc] at h;dsimp only at h
 zify at h
 unfold sourceDimension;linear_combination h
private lemma upn (W WF q T H:ℕ)(a:WF<=W)(b:H<=T)(c:1048575*2514<=W-WF)(r:q*2514<=T-H+1):
  (linearDimension 1048575 (W-WF) 406 q (T-H) 2514 2:ℤ) =
   cofactorDimension q T H W WF:=by
 have h:=ulF 1048575 (W-WF) 406 q (T-H) 2514 2
  (by decide) (by decide) c r
 dsimp only at h;rw[ufa] at h;dsimp only at h
 zify [a,b] at h
 unfold cofactorDimension;linear_combination h
private lemma uDcp (t v p:ℕ)(a:t<=629145):
  2642469521<=sourceWeight t v p+144480000:=by unfold sourceWeight;omega
lemma u24 (q H WF:ℕ)(e:q=1\/q=2)(height:H<=42*q)(z:5242874<=WF)(hl:5242874<=WF)(c:WF<5872020)(k:I->ℕ)(cap: ∀ i,k i<=3)(r:430000+0*orderCount k 3<=WF-5242874+4*orderCount k 0+2*orderCount k 1)(R:Finset I)(p:R.card=1505000)(y:∀ i∈R,k i=2):
  let W:=sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)+144480000;let T:=12440865*q;let m:=fun i:I=>depth (k i)+(if i∈R then 48 else 0)
  (∑ i,Fintype.card (Seeds (m i) 407 q T)) +
    1505000*(54912*(T+407*H+1)) +
    Fintype.card (TotalSlots wY (W-WF) 406 q (T-H) 2514) <
   Fintype.card (TotalSlots wY W 407 q T 2519) +
    ∑ i,Fintype.card (Seeds (m i-k i) 406 q (T-H)):=by
 dsimp only;let W:=sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)+144480000;let T:=12440865*q;let m:=fun i:I=>depth (k i)+(if i∈R then 48 else 0)
 change (∑ i,Fintype.card (Seeds (m i) 407 q T)) +
   1505000*(54912*(T+407*H+1)) +
   Fintype.card (TotalSlots wY (W-WF) 406 q (T-H) 2514) <
  Fintype.card (TotalSlots wY W 407 q T 2519) +
   ∑ i,Fintype.card (Seeds (m i-k i) 406 q (T-H))
 have h:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have width:2642469521<=W:=uDcp (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) (by omega)
 have g:1048575*2519<=W:=by omega
 have f:1048575*2514<=W-WF:=by omega
 have s:WF<=W:=by omega
 have x:q*2519<=T+1:=by unfold T;rcases e with rfl | rfl<;>decide
 have t:q*2514<=T-H+1:=by unfold T;rcases e with rfl | rfl<;>omega
 have o (i:I):
   costAt q T H (m i) (k i) =
    (Fintype.card (Seeds (m i) 407 q T):ℤ) -
     Fintype.card (Seeds (m i-k i) 406 q (T-H)):=by
  have hd:m i<=1263:=by unfold m depth;split_ifs<;>decide
  have hc:=Nat.sub_le (m i) (k i)
  have w:q*(407+2*m i)<=T+1:=by
   unfold T;rcases e with rfl | rfl<;>omega
  have v:q*(406+2*(m i-k i))<=T-H+1:=by
   unfold T;rcases e with rfl | rfl<;>omega
  have a:=udb _ _ _ _ w;have b:=udb _ _ _ _ v;unfold costAt
  zify [h] at a b
  linarith only[a,b]
 have l (i:I):costAt q T H (m i) (k i)=localCost q T H (k i)+
    (if i∈R then costAt q T H 915 2-localCost q T H 2 else 0):=by
  by_cases c:i∈R
  .unfold m
   rw[if_pos c,if_pos c,y i c,add_comm (localCost _ _ _ _),sub_add_cancel]
   rfl
  .simp only[m,if_neg c,add_zero,localCost]
 have j:(∑ i,costAt q T H (m i) (k i)) =
   groupedCost q T H (orderCount k 0) (orderCount k 1) (orderCount k 3)+
    1505000*(costAt q T H 915 2-localCost q T H 2):=by
  simp only[l,Finset.sum_add_distrib,<-Finset.sum_filter,Finset.filter_mem_eq_inter,
   Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,p,Nat.cast_ofNat,u2F q T H k cap]
 have ab:=(uki 1048575 W 407 q T 2519 (by decide) g).1
 have aa:=(uki 1048575 (W-WF) 406 q (T-H) 2514 (by decide) f).2
 have d:=u2O q H e height (WF-5242874) (orderCount k 0) (orderCount k 1)
  (orderCount k 3) (by omega) (by omega) r
 rw[Nat.sub_add_cancel z] at d
 have n:(linearDimension 1048575 (W-WF) 406 q (T-H) 2514 2:ℤ) +
   2*((∑ i,costAt q T H (m i) (k i))+((1505000*(54912*(T+407*H+1)):ℕ):ℤ)) <
   (linearDimension 1048575 W 407 q T 2519 1:ℤ):=by
  rw[upv W q T g x,upn W WF q T H s h f t,j];unfold margin at d;dsimp only[T,W] at d ⊢
  push_cast at d ⊢
  linarith only[d]
 simp only[o,Finset.sum_sub_distrib,<- Nat.cast_sum] at n
 change (∑ i,Fintype.card (Seeds (m i) 407 q T)) +
   1505000*(54912*(T+407*H+1)) +
   Fintype.card (TotalSlots 1048575 (W-WF) 406 q (T-H) 2514) <
  Fintype.card (TotalSlots 1048575 W 407 q T 2519) +
   ∑ i,Fintype.card (Seeds (m i-k i) 406 q (T-H))
 omega
end Low35
end ProximityPrize.SubmissionBinaryLower.upB
end
namespace ProximityPrize.SubmissionBinaryLower.upB
section
open ubl (wY)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open udD (G_val)
open ucU (charge)
open uda (resultantOrder)
open scoped BigOperators Classical
set_option maxRecDepth 6500
local notation "I" => BinaryIRSProfile.Index
private lemma uqT (k:I->ℕ)(Az:Finset I)(j:ℕ)(c:ℤ):
  (∑ i∈Az,if k i=j then c else 0)=((Az.filter fun i=> k i=j).card:ℤ)*c:=by
 rw[<- Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
private lemma urF (k:I->ℕ)(Az:Finset I)(a: ∀ i,k i=3→i∈Az):
  Az.filter (fun i=> k i=3)=Finset.univ.filter (fun i=> k i=3):=by ext i;simp only[Finset.mem_filter,Finset.mem_univ,true_and];exact ⟨And.right,fun h=> ⟨a i h,h⟩⟩
lemma upq (WF:ℕ)(k:I->ℕ)(Az:Finset I):
  G_val WF k Az=(WF:ℤ)-1048574 - ∑ i∈Az,charge (k i):=by
 have a:(∑ i∈Az,charge (k i)) =
   (((Az.filter fun i=> k i=1).card+3*(Az.filter fun i=> k i=2).card +
    5*(Az.filter fun i=> 3<=k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> k i=0).card:ℤ):=by
  have b (i:I):charge (k i)=(if k i=1 then (1:ℤ) else 0) +
    (if k i=2 then 3 else 0)+(if 3<=k i then 5 else 0)-(if k i=0 then 1 else 0):=by
   unfold charge;split_ifs<;>omega
  simp only[b,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast
  ring
 unfold G_val;rw[a,show ((wY-1:ℕ):ℤ)=1048574 by decide]
 ring
lemma fit_load (WF:ℕ)(j:5242874<=WF)(g:WF<5872020)(k:I->ℕ)(cap: ∀ i,k i<=3)(Az:Finset I)(e:1476660<=Az.card)(a: ∀ i,k i=3→i∈Az)(c:((54600-(orderCount k 3:ℤ)/40-((min 16800 (((WF-5242874+4*orderCount k 0+2*orderCount k 1)-430000)/5):ℕ):ℤ))-(orderCount k 3:ℤ)/3)<=G_val WF k Az+((Az.card-1476660:ℕ):ℤ)):
  sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) < ∑ i∈Az,2*depth (k i):=by
 have b (i:I):((2*depth (k i):ℕ):ℤ) =
   2256-174*charge (k i)+(if k i=3 then 876 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth]
 have d:((∑ i∈Az,2*depth (k i):ℕ):ℤ) =
   2256*(Az.card:ℤ)-174*(∑ i∈Az,charge (k i))+876*(orderCount k 3:ℤ):=by
  rw[Nat.cast_sum]
  simp only[b,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   Finset.sum_const,nsmul_eq_mul,<- Finset.mul_sum,uqT,urF k Az a,orderCount]
  ring
 have f:=uoZ (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) (by omega)
 rw[upq] at c;omega
private lemma gap_le (WF:ℕ)(g:WF<5872020)(k:I->ℕ)(Az:Finset I)(e:1476660<=Az.card)(f:orderCount k 0+orderCount k 1<=302500):
  G_val WF k Az<=1712745:=by
 have b (i:I): (3:ℤ)-(if k i=0 then 4 else 0)-(if k i=1 then 2 else 0)<=charge (k i):=by
  unfold charge;split_ifs <;> omega
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=>b i)
 simp only[Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,uqT] at h
 have a (j:ℕ):(Az.filter fun i=> k i=j).card<=orderCount k j:=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have c:=a 0;have d:=a 1;rw[upq];omega
lemma fit_order (k:I->ℕ)(cap: ∀ i,k i<=3)(Az:Finset I)(b: ∀ i,k i=3→i∈Az)(a:I->ℕ)(c: ∀ i,resultantOrder (depth (k i)) (k i) 407<=a i):
  2256*(Az.card:ℤ)+233*(∑ i∈Az,charge (k i))+876*(orderCount k 3:ℤ) <=
   ∑ i∈Az,(a i:ℤ):=by
 have d (i:I):2256+233*charge (k i)+(if k i=3 then 876 else 0) <=
   (a i:ℤ):=by
  have h:(resultantOrder (depth (k i)) (k i) 407:ℤ)<=(a i:ℤ):=by
   exact_mod_cast c i
  have e:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth,resultantOrder] at h ⊢<;>exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=> d i)
 simp only[Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,<- Finset.mul_sum,
  uqT,urF k Az b] at h
 rw[orderCount,mul_comm 2256 (Az.card:ℤ),mul_comm 876];exact h
lemma weight_cap (WF v W:ℕ) {a:ℕ}(c:WF<5872020)(d:v<=96471)(b:W<=sourceWeight (WF-5242874) v a+407*(WF-(wY-1))):
  W<=4543138967:=by change W<=sourceWeight (WF-5242874) v a+407*(WF-1048574) at b;unfold sourceWeight at b;omega
lemma deficit (WF W:ℕ)(j:5242874<=WF)(f:WF<5872020)(k:I->ℕ)(Az:Finset I)(a:I->ℕ)(d:W<=sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)+407*(WF-(wY-1)))(b:1476660<=Az.card)(c:orderCount k 0+orderCount k 1<=302500)(g:2256*(Az.card:ℤ)+233*(∑ i∈Az,charge (k i))+876*(orderCount k 3:ℤ) <=
   ∑ i∈Az,(a i:ℤ)):
  (W:ℤ)-(∑ i∈Az,(a i:ℤ))+2*(1128:ℤ)*((Az.card:ℤ)-1476660) <=
   408569984:=by have e:=gap_le WF f k Az b c;rw[upq] at e;have h:=uoZ (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) (by omega);change W<=_+407*(WF-1048574) at d;omega
end
section
open udo (CapWitness)
def priceWitness (q:ℕ):CapWitness:=⟨true,1556,2062050733,141,88,427997,16034584213,(if q=1 then 18094537794 else 28172840722),0,0⟩
lemma u1f (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 1128 4147 4543138967 408569984 q
   (12457959*q) (0x2c62ffdaa99c000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
section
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
lemma uo3 {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(i:I):
  f.k i<=3:=
 BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
lemma uArm {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(charge:uc1.charge f<289413)(e:orderCount f.k 0+orderCount f.k 1<=302500+2*orderCount f.k 3):
  ∃ R:Finset I,R⊆udj.regular f /\ R.card=1505000:=by
 have a:=ucg.sum_by_k (Finset.univ:Finset I) f.k (uo3 f) (fun _=> 1)
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryIRSProfile.card_index,mul_one] at a;change 2097152=orderCount f.k 0+orderCount f.k 1+orderCount f.k 2+orderCount f.k 3 at a;change (uc1.exceptions f).card+3*orderCount f.k 3<289413 at charge
 have c:(Finset.univ.filter fun i:I=>f.k i=2)⊆
    udj.regular f ∪ uc1.exceptions f:=by
  intro i hi;have b:=(Finset.mem_filter.mp hi).2
  by_cases h:ueK.exceptional f i
  .exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,h⟩)
  .exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,h⟩)
 have d:orderCount f.k 2<=(udj.regular f).card+(uc1.exceptions f).card:=
  (Finset.card_le_card c).trans (Finset.card_union_le _ _)
 exact Finset.exists_subset_card_eq (show 1505000<=(udj.regular f).card by omega)
lemma uBEg {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(R:Finset I)(o:R⊆udj.regular f)(l:R.card=1505000)(d:ℕ->ℕ)(s b J T e:ℕ)(p:1<=s)(hT:mixed q f.F<=T)(hJ:2*(d 2+b)<=J+s)(ae:
   let H:=mixed q f.F;let W:=e+2*b*1505000;let m:=fun i:I=>d (f.k i)+(if i∈R then b else 0)
   (∑ i,Fintype.card (Seeds (m i) s q T)) +
    1505000*(feeRows (d 2+b) s b J*(T+s*H+1)) +
    Fintype.card (TotalSlots wY (W-f.WF) (s-1) q (T-H) (J-5)) <
   Fintype.card (TotalSlots wY W s q T J) +
    ∑ i,Fintype.card (Seeds (m i-f.k i) (s-1) q (T-H))):
  ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=J+4*s /\
   E.card<=1505000*mixed q f.F /\
   (∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*mixed q f.F) /\
   ubm Q wY<=e+s*(f.WF-(wY-1)) /\
   (∀ i,resultantOrder (d (f.k i)) (f.k i) s<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) /\
   ∀ z∉E,∀ (P:K[X]) (Az:Finset I),P.natDegree<=wY->evalContact (ubu f.F z) P=0->
    (∀ i,i∈Az↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z)->
    e<(∑ i∈Az,2*d (f.k i))->triEval Q z P=0:=by
 let H:=mixed q f.F;let W:=e+2*b*1505000;let c:=fun i:I=>if i∈R then b else 0
 let m:=fun i:I=>d (f.k i)+c i
 let JB:=W/(wY-1);have g (r:R):f.k r.val=2:=(Finset.mem_filter.mp (o r.property)).2.1
 have af (r:R):evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain r.val)≠0:=
  (Finset.mem_filter.mp (o r.property)).2.2
 have y (r:R):m r.val=d 2+b:=by simp only[m,c,g,if_pos r.property]
 have n:Fintype.card ↥R=1505000:=(Fintype.card_coe R).trans l
 have ab:(∑ r:R,Fintype.card (ubo.Tests (m r.val) s b J (T+s*H))) =
    1505000*(feeRows (d 2+b) s b J*(T+s*H+1)):=by
  simp only[y,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,n,
   ubo.card_tests (d 2+b) s b J (T+s*H) hJ (by omega),feeRows]
 have ad:Fintype.card (ExceptionalRows Empty s JB T H Empty.elim)=0:=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
 have ac:Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
 have aa:
   (∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r:R,Fintype.card (ubo.Tests (m r.val) s b J (T+s*H))) +
    Fintype.card (ExceptionalRows Empty s JB T H Empty.elim) +
    Fintype.card (TotalSlots wY (W-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-5)) <
   Fintype.card (TotalSlots wY W s q T J) +
    (∑ i,Fintype.card (Seeds (m i-f.k i) (s-1) q (T-H))) +
    Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim):=by
  rw[ad,ac,f.fw,ab,add_zero,add_zero];exact ae
 obtain ⟨u,v,proper,total,primary,regular,_⟩:=
  udj.interpolate (w:=wY) (W:=W) (WF:=f.WF)
   (s:=s) (q:=q) (T:=T) (H:=H) (J:=J) (JB:=JB)
   (by decide) p hT (le_refl JB)
   BinaryIRSProfile.domain (linePow u₀ u₁ q) (ubx.ugF u₀ u₁ q)
   f.k m (fun r:R=>r.val) (Empty.elim:Empty->I) (fun _=>b) Empty.elim
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.degree f.ord f.exactOrd
   Empty.elim Empty.elim Empty.elim (fun r=>r.elim) (fun r=>r.elim)
   (fun r=>r.elim) (fun r=>r.elim) aa
 have x:=udj.uq4 f.F (source q T u) s J
  (f.degree 0) f.quartic.le total
 have marks (i:I) (hi:c i≠0):∃ r:R,r.val=i/\b=c i:=by
  have h:i∈R:=by by_contra hn;exact hi (if_neg hn)
  exact ⟨⟨i,h⟩,rfl,by simp only[c,if_pos h]⟩
 obtain ⟨Q,E,nonzero,degree,ecard,seed,spatial,order,root⟩:=
  urR
   (w:=wY) (W:=W) (WF:=f.WF) (s:=s) (q:=q) (T:=T) (H:=H)
   (J:=J) (by decide) p
   BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (fun r:R=>r.val) (Empty.elim:Empty->I)
   R b f.k m c (fun _=>b) Empty.elim Empty.elim
   (fun i hi=>⟨⟨i,hi⟩,rfl,rfl⟩) (fun i hi=>Or.inl (marks i hi))
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.quartic f.ord
   g af u v proper x primary regular
   Empty.elim (fun r=>r.elim) (fun r=>r.elim)
 rw[n] at ecard;refine ⟨Q,E,nonzero,degree,ecard,seed,?_,?_,?_⟩
 .rw[l] at spatial
  unfold W at spatial;omega
 .intro i
  have h:=order i
  by_cases hi:i∈R
  .have t:=g ⟨i,hi⟩
   change f.k i=2 at t;simp only[m,c,if_pos hi,t,resultantOrder,show (2:ℕ)≠0 by decide,ite_false] at h ⊢
   omega
  .simpa only[m,c,if_neg hi,add_zero] using h
 .intro z hz P Az pd van agree load
  apply root z hz P Az pd van agree
  have ag (i:I):(if i∈Az then 2*m i else 2*c i) =
     (if i∈Az then 2*d (f.k i) else 0)+(if i∈R then 2*b else 0):=by
   unfold m c;split_ifs<;>omega
  simp only[ag,Finset.sum_add_distrib,<-Finset.sum_filter,Finset.filter_mem_eq_inter,
   Finset.univ_inter,Finset.sum_const,smul_eq_mul,l]
  unfold W;omega
structure Capture {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (Q:BiPoly (Polynomial K)) (E:Finset K):Prop where
 exceptions:E.card<=63210000*q
 nonzero:Q≠0
 degree:Q.natDegree<=4147
 seed: ∀ j a,((Q.coeff j).coeff a).natDegree<=12457959*q
 spatial:ubm Q wY <=
  sourceWeight (f.WF-5242874) (orderCount f.k 3) (f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)+407*(f.WF-(wY-1))
 order: ∀ i,resultantOrder (depth (f.k i)) (f.k i) 407 <=
  lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
 roots: ∀ (z:K),z∉E->∀ (P:K[X]) (Az:Finset I),P.natDegree<=wY ->
  evalContact (ubu f.F z) P=0 ->
  (∀ i,i∈Az↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) ->
  1476660<=Az.card->(∀ i,f.k i=3→i∈Az) ->
  ((54600-(orderCount f.k 3:ℤ)/40-((min 16800 (((f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)-430000)/5):ℕ):ℤ))-(orderCount f.k 3:ℤ)/3)<=G_val f.WF f.k Az+((Az.card-1476660:ℕ):ℤ)->triEval Q z P=0
lemma capture {u₀ u₁:I->K} {q:ℕ}(o:q=1\/q=2)(f:Model u₀ u₁ q)(c:5242874<=f.WF)(b:f.WF<5872020)(n:5242874<=f.WF)(h:f.WF<5872020)(height:mixed q f.F<=42*q)(charge:uc1.charge f<289413)(p:orderCount f.k 0+orderCount f.k 1<=302500)(d:430000+0*orderCount f.k 3 <=
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1):
  ∃ Q E,Capture f Q E:=by
 let H:=mixed q f.F
 let T:=12440865*q
 have m:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 obtain ⟨R,sub,size⟩:=upB.uArm f charge (by omega)
 have l (i:I) (b:i∈R):f.k i=2:=(Finset.mem_filter.mp (sub b)).2.1
 have e:=Low35.u24 q H f.WF o height c n h f.k (uo3 f) d R size l
 obtain ⟨Q,E,nonzero,degree,ecard,seed,spatial,order,root⟩:=
  upB.uBEg f R sub size depth 407 48 2519 T
   (sourceWeight (f.WF-5242874) (orderCount f.k 3) (f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)) (by decide) m (by decide) e
 have g:T+407*H<=12457959*q:=by
  calc
   T+407*H<=T+407*(42*q):=Nat.add_le_add_left (Nat.mul_le_mul_left 407 height) _
   _=_:=by unfold T;ring
 refine ⟨Q,E,?_⟩
 constructor
 .omega
 .exact nonzero
 .exact degree.trans (by decide)
 .exact fun j a=>(seed j a).trans g
 .exact spatial
 .exact order
 .intro z hz P Az pd van agree many forced gap
  exact root z hz P Az pd van agree (fit_load f.WF c b f.k (uo3 f) Az many forced gap)
end
section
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
lemma labels {u₀ u₁:I->K} {q:ℕ}(c:q=1\/q=2)(f:Model u₀ u₁ q)(m:5242874<=f.WF)(b:f.WF<5872020)(height:mixed q f.F<=42*q)(charge:uc1.charge f<289413)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(p: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(s: ∀ z∈S,ufs u₀ u₁ (Az z))(w:5242874<=f.WF)(x:f.WF<5872020)(l:orderCount f.k 0+orderCount f.k 1<=302500)(o:430000+0*orderCount f.k 3 <=
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)(t: ∀ z∈S,((54600-(orderCount f.k 3:ℤ)/40-((min 16800 (((f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)-430000)/5):ℕ):ℤ))-(orderCount f.k 3:ℤ)/3)<=G_val f.WF f.k (Az z)+(((Az z).card-1476660:ℕ):ℤ)):
  S.card<=0x2c68af0bb140000*q:=by
 by_cases e:S.Nonempty
 .obtain ⟨z₀,hz₀⟩:=e
  let d (z:K) (hz:z∈S):NativeAt f z (P z) (Az z):=Classical.choice (p z hz)
  have deg (z:K) (hz:z∈S):(P z).natDegree<=wY:=
   (d z hz).message ▸ (d z hz).D.hPdeg
  have v (z:K) (hz:z∈S):evalContact (ubu f.F z) (P z)=0:=by
   rw[<- (d z hz).message,<- (d z hz).contact];unfold ubY.ubN.F;exact (d z hz).D.hFvan
  have a (z:K) (hz:z∈S):A<=(Az z).card:=
   (d z hz).fitSet ▸ (d z hz).D.hAz_card
  have j (z:K) (hz:z∈S) (i:I):
    i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=by
   rw[<- (d z hz).fitSet,(d z hz).fullFits,(d z hz).message,(d z hz).received]
  have g (z:K) (hz:z∈S) (i:I) (h:f.k i=3):i∈Az z:=by
   rw[<- (d z hz).fitSet];exact (d z hz).forcedFits i ((d z hz).orders ▸ h)
  have y:orderCount f.k 3<=96471:=by
   change (uc1.exceptions f).card+3*orderCount f.k 3<289413 at charge;omega
  have cap:=uo3 f;obtain ⟨Q,E,cert⟩:=capture c f m b w x height charge l o;have back (z:K) (hz:z∈S\E):z∈S:=(Finset.mem_sdiff.mp hz).1
  have van (z:K) (hm:z∈S\E):triEval Q z (P z)=0:=by
   have hz:=back z hm
   exact cert.roots z (Finset.mem_sdiff.mp hm).2 (P z) (Az z) (deg z hz) (v z hz)
    (fun i=> by rw[udz];exact j z hz i) (a z hz) (g z hz) (t z hz)
  have n (z:K) (hz:z∈S):
    (ubm Q wY:ℤ) -
     (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
     2*(1128:ℤ)*((Az z).card-(A:ℤ))<=408569984:=
   deficit f.WF _ m b f.k (Az z) _ cert.spatial (a z hz) l (fit_order f.k cap (Az z) (g z hz) _ cert.order)
  have r:SliceTicket u₀ u₁ q (S\E) P Az (0x2c62ffdaa99c000*q):=
   .lineOrder Q 1128 4147 (12457959*q) 4543138967 408569984 (priceWitness q)
    (u1f q c) cert.nonzero cert.degree cert.seed
    (weight_cap f.WF _ _ b y cert.spatial) van (fun z hz=>n z (back z hz))
  have ab:=r.card_le c (fun z hz=>deg z (back z hz)) (fun z hz=>a z (back z hz))
   (fun z hz=>j z (back z hz)) (fun z hz=>s z (back z hz))
  have aa:S.card<=(S\E).card+E.card:=Finset.card_le_card_sdiff_add_card;have exc:=cert.exceptions;omega
 .rw[Finset.not_nonempty_iff_eq_empty.mp e,Finset.card_empty]
  exact Nat.zero_le _
