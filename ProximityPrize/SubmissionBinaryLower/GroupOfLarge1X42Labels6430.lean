import ProximityPrize.SubmissionBinaryLower.GroupOfCrossPlan430
import ProximityPrize.SubmissionBinaryLower.GroupOfLarge0X42Profiles6430
set_option Elab.async false
set_option linter.all false
noncomputable section
set_option autoImplicit false
section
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
def sourceWeight77 (t v profile:ℕ):ℕ:=2611217639+813*v-174*t-174*min 16800 ((profile-428600)/5)
theorem uoZ77 (t v profile:ℕ) (ht:t<=629145):
 (sourceWeight77 t v profile:ℤ)=2611217639-174*((min 16800 ((profile-428600)/5):ℕ):ℤ)-174*(t:ℤ)+813*(v:ℤ):=by
 unfold sourceWeight77
 omega
private theorem uut:
 rankKerD 1215 407=512414236/\localMoment 1215 407=488503206990:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuu:
 rankKerD 1041 407=366828523/\localMoment 1041 407=307694245718:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuv:
 rankKerD 867 407=245917750/\localMoment 867 407=178258509526:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuw:
 rankKerD 1131 407=439050778/\localMoment 1131 407=394259901638:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuH:
 rankKerD 1215 406=511348680/\localMoment 1215 406=487295817210:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuI:
 rankKerD 1040 406=365321155/\localMoment 1040 406=306050325335:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuJ:
 rankKerD 865 406=244191755/\localMoment 865 406=176592933460:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuK:
 rankKerD 1128 406=435639975/\localMoment 1128 406=390171948327:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uAHg:
 rankKerD 915 407=276807886/\localMoment 915 407=209326617590:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uAHf:
 rankKerD 913 406=274937795/\localMoment 913 406=207445865572:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private def costAt (q T H d k:ℕ):ℤ:=
 (rankKerD d 407:ℤ)*((T:ℤ)+1)-q*localMoment d 407 -
  ((rankKerD (d-k) 406:ℤ)*((T:ℤ)-H+1)-q*localMoment (d-k) 406)
private def localCost (q T H k:ℕ):ℤ:=costAt q T H (depth k) k
private def groupedCost (q T H:ℕ) (n₀ n₁ v:ℤ):ℤ:=
 let c:=localCost q T H 2
 2097152*c+n₀*(localCost q T H 0-c)+n₁*(localCost q T H 1-c) +
  v*(localCost q T H 3-c)
private theorem u2F (q T H:ℕ) (k:I->ℕ) (cap: ∀ i,k i<=3):
 (∑ i,localCost q T H (k i))=
  groupedCost q T H (orderCount k 0) (orderCount k 1) (orderCount k 3):=by
 let c:=localCost q T H 2
 have term (i:I):
  localCost q T H (k i)=
  c+(if k i=0 then localCost q T H 0-c else 0) +
   (if k i=1 then localCost q T H 1-c else 0) +
   (if k i=3 then localCost q T H 3-c else 0):=by
  have hk:=cap i
  interval_cases k i<;>simp[c]
 simp only[term,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryIRSProfile.card_index,
  orderCount,groupedCost,c]
 rfl
namespace Low77
private theorem u3A:
 affineMoments 1048575 407 2520 408=
  ![83436,22638968,0,23738644551116,7252155910365938,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem u3B:
 affineMoments 1048575 407 2520 2520=
  ![944076,1282186136,0,0x4c6c961f9858c,0x1f9485611da96352,0,0,0]:=by
 apply udB 1048575 407 2520 408 1056 0 407 0 408 0 0 (by decide) _ _ u3A
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc:
 moments 1048575 407 2520=
  (944076,1282186136,0x4c6c961f9858c,0x1f9485611da96352):=by
 rw[ul9.uj1,u3B];rfl
private theorem u1n:
 affineMoments 1048575 406 2515 407=
  ![83028,22472912,0,23564522463944,7181288220886934,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem u1o:
 affineMoments 1048575 406 2515 2515=
  ![939930,1273978810,0,0x4bef5a4aa2726,0x1f50c681e7525068,0,0,0]:=by
 apply udB 1048575 406 2515 407 1054 0 406 0 407 0 0 (by decide) _ _ u1n
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa:
 moments 1048575 406 2515=
  (939930,1273978810,0x4bef5a4aa2726,0x1f50c681e7525068):=by
 rw[ul9.uj1,u1o];rfl
private def sourceDimension (q T:ℕ) (W:ℤ):ℤ:=
 (W+1)*(((T:ℤ)+1)*944076-q*1282186136) -
  (((T:ℤ)+1)*0x4c6c961f9858c-q*0x1f9485611da96352)
private def cofactorDimension (q T H:ℕ) (W WF:ℤ):ℤ:=
 (W-WF+2)*(((T:ℤ)-H+1)*939930-q*1273978810) -
  (((T:ℤ)-H+1)*0x4bef5a4aa2726-q*0x1f50c681e7525068)
private def margin (q H:ℕ) (W WF n₀ n₁ v:ℤ):ℤ:=
 let T:=62812000*q
 sourceDimension q T (W+144480000)-cofactorDimension q T H (W+144480000) WF -
  2*(groupedCost q T H n₀ n₁ v+1505000*
   (costAt q T H 915 2-localCost q T H 2+54912*((T:ℤ)+407*H+1)))
private theorem uuN (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
 (t n₀ n₁ v:ℕ) (lower:0<=t) (gap:428600+0*v<=t+4*n₀+2*n₁):
 0 < margin q ((if upper then 42 else 0)*q)
  ((2611217639-174*((min 16800 (((t+4*n₀+2*n₁)-428600)/5):ℕ):ℤ))-174*(t:ℤ)+813*(v:ℤ)) ((t:ℤ)+5242874) n₀ n₁ v:=by
 have hg:428600+0*(v:ℤ)<=(t:ℤ)+4*(n₀:ℤ)+2*(n₁:ℤ):=by
  exact_mod_cast gap
 have hn₀:0<=(n₀:ℤ):=by positivity
 have hn₁:0<=(n₁:ℤ):=by positivity
 have hv:0<=(v:ℤ):=by positivity
 have band:5*(2611217639-174*((min 16800 (((t+4*n₀+2*n₁)-428600)/5):ℕ):ℤ))>=
  5*2611217639-174*((t:ℤ)+4*n₀+2*n₁-428600):=by omega
 generalize (2611217639-174*((min 16800 (((t+4*n₀+2*n₁)-428600)/5):ℕ):ℤ))=W at band ⊢
 rcases hq with rfl | rfl<;>cases upper <;>
  norm_num[margin,sourceDimension,cofactorDimension,groupedCost,localCost,costAt,depth,
   uAHg.1,uAHg.2,uAHf.1,uAHf.2,
   uut.1,uut.2,uuu.1,uuu.2,uuv.1,
   uuv.2,uuw.1,uuw.2,uuH.1,uuH.2,
   uuI.1,uuI.2,uuJ.1,uuJ.2,
   uuK.1,uuK.2] <;>
  linarith only[hg,hn₀,hn₁,hv,band]
private theorem u2O (q H:ℕ) (hq:q=1\/q=2) (height:H<=42*q)
 (t n₀ n₁ v:ℕ) (ht:t<=629145) (lower:0<=t) (gap:428600+0*v<=t+4*n₀+2*n₁):
 0 < margin q H (sourceWeight77 t v (t+4*n₀+2*n₁)) (t+5242874:ℕ) n₀ n₁ v:=by
 let M:=fun H=> margin q H (sourceWeight77 t v (t+4*n₀+2*n₁)) (t+5242874:ℕ) n₀ n₁ v
 have p0:0<M 0:=by
  simpa only [M,uoZ77 t v (t+4*n₀+2*n₁) ht,Nat.cast_add,Nat.cast_ofNat,Bool.false_eq_true,
   ite_false,zero_mul] using uuN q hq false t n₀ n₁ v lower gap
 have p1:0<M (42*q):=by
  simpa only [M,uoZ77 t v (t+4*n₀+2*n₁) ht,Nat.cast_add,Nat.cast_ofNat,ite_true] using
   uuN q hq true t n₀ n₁ v lower gap
 have eq:(42*(q:ℤ))*M H=
  (42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  unfold M margin sourceDimension cofactorDimension groupedCost localCost costAt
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
private theorem upv (W q T:ℕ) (hW:1048575*2519<=W) (r:q*2519<=T+1):
 (linearDimension 1048575 W 407 q T 2519 1:ℤ)=sourceDimension q T W:=by
 have h:=ulF 1048575 W 407 q T 2519 1 (by decide) (by decide) hW r
 dsimp only at h
 rw[ufc] at h
 dsimp only at h
 zify at h
 unfold sourceDimension
 linear_combination h
private theorem upn (W WF q T H:ℕ) (hWF:WF<=W) (hT:H<=T)
 (hW:1048575*2514<=W-WF) (r:q*2514<=T-H+1):
 (linearDimension 1048575 (W-WF) 406 q (T-H) 2514 2:ℤ)=
  cofactorDimension q T H W WF:=by
 have h:=ulF 1048575 (W-WF) 406 q (T-H) 2514 2
  (by decide) (by decide) hW r
 dsimp only at h
 rw[ufa] at h
 dsimp only at h
 zify [hWF,hT] at h
 unfold cofactorDimension
 linear_combination h
private theorem uDcp (t v p:ℕ) (ht:t<=629145):
 2643303209<=sourceWeight77 t v p+144480000:=by
 unfold sourceWeight77
 omega
theorem u24 (q H WF:ℕ) (hq:q=1\/q=2) (height:H<=42*q)
 (lo:5242874<=WF) (hl:5242874<=WF) (hi:WF<5872020) (k:I->ℕ) (cap: ∀ i,k i<=3)
 (top:WF-5242874+4*orderCount k 0+2*orderCount k 1<541200)
 (gap:428600+0*orderCount k 3<=WF-5242874+4*orderCount k 0+2*orderCount k 1)
 (R:Finset I) (size:R.card=1505000) (reg:∀ i∈R,k i=2):
 let W:=sourceWeight77 (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)+144480000
 let T:=62812000*q
 let m:=fun i:I=>depth (k i)+(if i∈R then 48 else 0)
 (∑ i,Fintype.card (Seeds (m i) 407 q T)) +
  1505000*(54912*(T+407*H+1)) +
  Fintype.card (TotalSlots wY (W-WF) 406 q (T-H) 2514) <
  Fintype.card (TotalSlots wY W 407 q T 2519) +
   ∑ i,Fintype.card (Seeds (m i-k i) 406 q (T-H)):=by
 dsimp only
 let W:=sourceWeight77 (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)+144480000
 let T:=62812000*q
 let m:=fun i:I=>depth (k i)+(if i∈R then 48 else 0)
 change (∑ i,Fintype.card (Seeds (m i) 407 q T)) +
  1505000*(54912*(T+407*H+1)) +
  Fintype.card (TotalSlots wY (W-WF) 406 q (T-H) 2514) <
  Fintype.card (TotalSlots wY W 407 q T 2519) +
   ∑ i,Fintype.card (Seeds (m i-k i) 406 q (T-H))
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have width:2643303209<=W:=uDcp (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) (by omega)
 have hsW:1048575*2519<=W:=by omega
 have hcW:1048575*2514<=W-WF:=by omega
 have hWF:WF<=W:=by omega
 have hsT:q*2519<=T+1:=by unfold T;rcases hq with rfl | rfl<;>decide
 have hcT:q*2514<=T-H+1:=by unfold T;rcases hq with rfl | rfl<;>omega
 have hloc (i:I):
  costAt q T H (m i) (k i)=
   (Fintype.card (Seeds (m i) 407 q T):ℤ) -
    Fintype.card (Seeds (m i-k i) 406 q (T-H)):=by
  have hd:m i<=1263:=by unfold m depth;split_ifs<;>decide
  have hc:=Nat.sub_le (m i) (k i)
  have hrs:q*(407+2*m i)<=T+1:=by
   unfold T;rcases hq with rfl | rfl<;>omega
  have hrc:q*(406+2*(m i-k i))<=T-H+1:=by
   unfold T;rcases hq with rfl | rfl<;>omega
  have a:=udb _ _ _ _ hrs
  have b:=udb _ _ _ _ hrc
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
 have grouped:(∑ i,costAt q T H (m i) (k i))=
  groupedCost q T H (orderCount k 0) (orderCount k 1) (orderCount k 3)+
   1505000*(costAt q T H 915 2-localCost q T H 2):=by
  simp only[shift,Finset.sum_add_distrib,<-Finset.sum_filter,Finset.filter_mem_eq_inter,
   Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,size,Nat.cast_ofNat,u2F q T H k cap]
 have low:=(uki 1048575 W 407 q T 2519 (by decide) hsW).1
 have high:=(uki 1048575 (W-WF) 406 q (T-H) 2514 (by decide) hcW).2
 have hp:=u2O q H hq height (WF-5242874) (orderCount k 0) (orderCount k 1)
  (orderCount k 3) (by omega) (by omega) gap
 rw[Nat.sub_add_cancel lo] at hp
 have hlin:(linearDimension 1048575 (W-WF) 406 q (T-H) 2514 2:ℤ) +
  2*((∑ i,costAt q T H (m i) (k i))+((1505000*(54912*(T+407*H+1)):ℕ):ℤ)) <
  (linearDimension 1048575 W 407 q T 2519 1:ℤ):=by
  rw[upv W q T hsW hsT,upn W WF q T H hWF hT hcW hcT,grouped]
  unfold margin at hp
  dsimp only[T,W] at hp ⊢
  push_cast at hp ⊢
  linarith only[hp]
 simp only[hloc,Finset.sum_sub_distrib,<- Nat.cast_sum] at hlin
 change (∑ i,Fintype.card (Seeds (m i) 407 q T)) +
  1505000*(54912*(T+407*H+1)) +
  Fintype.card (TotalSlots 1048575 (W-WF) 406 q (T-H) 2514) <
  Fintype.card (TotalSlots 1048575 W 407 q T 2519) +
   ∑ i,Fintype.card (Seeds (m i-k i) 406 q (T-H))
 omega
end Low77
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
theorem fit_load77 (WF:ℕ) (lo:5242874<=WF) (hi:WF<5872020)
 (k:I->ℕ) (cap: ∀ i,k i<=3)
 (Az:Finset I) (many:1476740<=Az.card) (forced: ∀ i,k i=3->i∈Az)
 (gap:((54600-(orderCount k 3:ℤ)/40-((min 16800 (((WF-5242874+4*orderCount k 0+2*orderCount k 1)-428600)/5):ℕ):ℤ))-(orderCount k 3:ℤ)/3)<=G_val WF k Az+((Az.card-1476740:ℕ):ℤ)):
 sourceWeight77 (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) < ∑ i∈Az,2*depth (k i):=by
 have term (i:I):((2*depth (k i):ℕ):ℤ)=
  2256-174*charge (k i)+(if k i=3 then 876 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth]
 have hsum:((∑ i∈Az,2*depth (k i):ℕ):ℤ)=
  2256*(Az.card:ℤ)-174*(∑ i∈Az,charge (k i))+876*(orderCount k 3:ℤ):=by
  rw[Nat.cast_sum]
  simp only[term,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   Finset.sum_const,nsmul_eq_mul,<- Finset.mul_sum,ul9.uqT,ul9.urF k Az forced,orderCount]
  ring
 have hW:=uoZ77 (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) (by omega)
 rw[upq] at gap
 omega
private theorem gap_le77 (WF:ℕ) (hi:WF<5872020) (k:I->ℕ) (Az:Finset I)
 (many:1476740<=Az.card) (top:WF-5242874+4*orderCount k 0+2*orderCount k 1<541200):
 G_val WF k Az<=305279:=by
 have term (i:I):(3:ℤ)-(if k i=0 then 4 else 0)-(if k i=1 then 2 else 0)<=charge (k i):=by
  unfold charge
  split_ifs <;> omega
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=>term i)
 simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,ul9.uqT] at h
 have count_le (j:ℕ):(Az.filter fun i=> k i=j).card<=orderCount k j:=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have h₀:=count_le 0
 have h₁:=count_le 1
 rw[upq]
 omega
theorem weight_cap77 (WF v W:ℕ) {profile:ℕ} (hi:WF<5872020) (hv:v<=95320)
 (hW:W<=sourceWeight77 (WF-5242874) v profile+407*(WF-(wY-1))):
 W<=4542383684:=by
 change W<=sourceWeight77 (WF-5242874) v profile+407*(WF-1048574) at hW
 unfold sourceWeight77 at hW
 omega
theorem deficit77 (WF W:ℕ) (lo:5242874<=WF) (hi:WF<5872020)
 (k:I->ℕ) (Az:Finset I) (ord:I->ℕ)
 (hW:W<=sourceWeight77 (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)+407*(WF-(wY-1)))
 (many:1476740<=Az.card) (top:WF-5242874+4*orderCount k 0+2*orderCount k 1<541200)
 (hord:2256*(Az.card:ℤ)+233*(∑ i∈Az,charge (k i))+876*(orderCount k 3:ℤ)<=
  ∑ i∈Az,(ord i:ℤ)):
 (W:ℤ)-(∑ i∈Az,(ord i:ℤ))+2*(1128:ℤ)*((Az.card:ℤ)-1476740)<=
  80630406:=by
 have hg:=gap_le77 WF hi k Az many top
 rw[upq] at hg
 have hWs:=uoZ77 (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) (by omega)
 change W<=_+407*(WF-1048574) at hW
 omega
end
section
open udo (CapWitness)
def priceWitness77 (q:ℕ):CapWitness:=⟨true,309,1977543005,147,372,427793,3181075225,(if q=1 then 5156521078 else 8723561783),0,0⟩
theorem u1f77 (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 1128 4147 4542383684 80630406 q
  (62829094*q) (0x2c62ffdaa99c000*q) (priceWitness77 q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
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
theorem uArm77 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (charge:uc1.charge f<285963)
 (low:orderCount f.k 0+orderCount f.k 1<=304000+2*orderCount f.k 3):
 ∃ R:Finset I,R⊆udj.regular f/\R.card=1505000:=by
 have sumk:=ucg.sum_by_k (Finset.univ:Finset I) f.k (uo3 f) (fun _=> 1)
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryIRSProfile.card_index,mul_one] at sumk
 change 2097152=orderCount f.k 0+orderCount f.k 1+orderCount f.k 2+orderCount f.k 3 at sumk
 change (uc1.exceptions f).card+3*orderCount f.k 3<285963 at charge
 have cover:(Finset.univ.filter fun i:I=>f.k i=2)⊆
  udj.regular f ∪ uc1.exceptions f:=by
  intro i hi
  have ki:=(Finset.mem_filter.mp hi).2
  by_cases h:ueK.exceptional f i
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ki,h⟩)
  ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ki,h⟩)
 have pair:orderCount f.k 2<=(udj.regular f).card+(uc1.exceptions f).card:=
  (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
 exact Finset.exists_subset_card_eq (show 1505000<=(udj.regular f).card by omega)
structure Capture77 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (Q:BiPoly (Polynomial K)) (E:Finset K):Prop where
 exceptions:E.card<=63210000*q
 nonzero:Q≠0
 degree:Q.natDegree<=4147
 seed: ∀ j a,((Q.coeff j).coeff a).natDegree<=62829094*q
 spatial:ubm Q wY<=
  sourceWeight77 (f.WF-5242874) (orderCount f.k 3) (f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)+407*(f.WF-(wY-1))
 order: ∀ i,resultantOrder (depth (f.k i)) (f.k i) 407<=
  lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
 roots: ∀ (z:K),z∉E->∀ (P:K[X]) (Az:Finset I),P.natDegree<=wY->
  evalContact (ubu f.F z) P=0->
  (∀ i,i∈Az↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z)->
  1476740<=Az.card->(∀ i,f.k i=3->i∈Az)->
  ((54600-(orderCount f.k 3:ℤ)/40-((min 16800 (((f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)-428600)/5):ℕ):ℤ))-(orderCount f.k 3:ℤ)/3)<=G_val f.WF f.k Az+((Az.card-1476740:ℕ):ℤ)->triEval Q z P=0
theorem capture77 {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (lo:5242874<=f.WF) (hi:f.WF<5872020) (hl:5242874<=f.WF) (band:f.WF<5872020)
 (height:mixed q f.F<=42*q) (charge:uc1.charge f<285963)
 (low:orderCount f.k 0+orderCount f.k 1<=304000)
 (top:f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1<541200)
 (profile:428600+0*orderCount f.k 3<=
  f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1):
 ∃ Q E,Capture77 f Q E:=by
 let H:=mixed q f.F
 let T:=62812000*q
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 obtain ⟨R,sub,size⟩:=upB.uArm77 f charge (by omega)
 have reg (i:I) (hi:i∈R):f.k i=2:=(Finset.mem_filter.mp (sub hi)).2.1
 have excess:=Low77.u24 q H f.WF hq height lo hl band f.k (uo3 f) top profile R size reg
 obtain ⟨Q,E,nonzero,degree,ecard,seed,spatial,order,root⟩:=
  upB.uBEg f R sub size depth 407 48 2519 T
   (sourceWeight77 (f.WF-5242874) (orderCount f.k 3) (f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)) (by decide) hT (by decide) excess
 have hseed:T+407*H<=62829094*q:=by
  calc
   T+407*H<=T+407*(42*q):=Nat.add_le_add_left (Nat.mul_le_mul_left 407 height) _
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
  exact root z hz P Az pd van agree (fit_load77 f.WF lo hi f.k (uo3 f) Az many forced gap)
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
theorem labels77 {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (lo:5242874<=f.WF) (hi:f.WF<5872020)
 (height:mixed q f.F<=42*q) (charge:uc1.charge f<285963)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (bad: ∀ z∈S,ufs u₀ u₁ (Az z))
 (hl:5242874<=f.WF) (hu:f.WF<5872020)
 (low:orderCount f.k 0+orderCount f.k 1<=304000)
 (top:f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1<541200)
 (profile:428600+0*orderCount f.k 3<=
  f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)
 (gap: ∀ z∈S,((54600-(orderCount f.k 3:ℤ)/40-((min 16800 (((f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)-428600)/5):ℕ):ℤ))-(orderCount f.k 3:ℤ)/3)<=G_val f.WF f.k (Az z)+(((Az z).card-1476740:ℕ):ℤ)):
 S.card<=0x2c68af0bb140000*q:=by
 by_cases nonempty:S.Nonempty
 ·obtain ⟨z₀,hz₀⟩:=nonempty
  let d (z:K) (hz:z∈S):NativeAt f z (P z) (Az z):=Classical.choice (native z hz)
  have deg (z:K) (hz:z∈S):(P z).natDegree<=wY:=
   (d z hz).message ▸ (d z hz).D.hPdeg
  have onF (z:K) (hz:z∈S):evalContact (ubu f.F z) (P z)=0:=by
   rw[<- (d z hz).message,<- (d z hz).contact]
   unfold ubY.ubN.F
   exact (d z hz).D.hFvan
  have many (z:K) (hz:z∈S):A<=(Az z).card:=
   (d z hz).fitSet ▸ (d z hz).D.hAz_card
  have agree (z:K) (hz:z∈S) (i:I):
   i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=by
   rw[<- (d z hz).fitSet,(d z hz).fullFits,(d z hz).message,(d z hz).received]
  have forced (z:K) (hz:z∈S) (i:I) (h:f.k i=3):i∈Az z:=by
   rw[<- (d z hz).fitSet]
   exact (d z hz).forcedFits i ((d z hz).orders ▸ h)
  have hv:orderCount f.k 3<=95320:=by
   change (uc1.exceptions f).card+3*orderCount f.k 3<285963 at charge
   omega
  have cap:=uo3 f
  obtain ⟨Q,E,cert⟩:=capture77 hq f lo hi hl hu height charge low top profile
  have back (z:K) (hz:z∈S\E):z∈S:=(Finset.mem_sdiff.mp hz).1
  have van (z:K) (hm:z∈S\E):triEval Q z (P z)=0:=by
   have hz:=back z hm
   exact cert.roots z (Finset.mem_sdiff.mp hm).2 (P z) (Az z) (deg z hz) (onF z hz)
    (fun i=> by rw[udz];exact agree z hz i) (many z hz) (forced z hz) (gap z hz)
  have defBound (z:K) (hz:z∈S):
   (ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(1128:ℤ)*((Az z).card-(A:ℤ))<=80630406:=
   deficit77 f.WF _ lo hi f.k (Az z) _ cert.spatial (many z hz) top (fit_order f.k cap (Az z) (forced z hz) _ cert.order)
  have ticket:SliceTicket u₀ u₁ q (S\E) P Az (0x2c62ffdaa99c000*q):=
   .lineOrder Q 1128 4147 (62829094*q) 4542383684 80630406 (priceWitness77 q)
    (u1f77 q hq) cert.nonzero cert.degree cert.seed
    (weight_cap77 f.WF _ _ hi hv cert.spatial) van (fun z hz=>defBound z (back z hz))
  have good:=ticket.card_le hq (fun z hz=>deg z (back z hz)) (fun z hz=>many z (back z hz))
   (fun z hz=>agree z (back z hz)) (fun z hz=>bad z (back z hz))
  have total:S.card<=(S\E).card+E.card:=Finset.card_le_card_sdiff_add_card
  have exc:=cert.exceptions
  omega
 ·rw[Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.card_empty]
  exact Nat.zero_le _
end
end
end ProximityPrize.SubmissionBinaryLower.upB
end
section
namespace ProximityPrize.SubmissionBinaryLower.ul9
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
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
theorem uo3 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
 f.k i<=3:=
 BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
structure Capture {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (Q:BiPoly (Polynomial K)) (E:Finset K):Prop where
 exceptions:E.card<=63210000*q
 nonzero:Q≠0
 degree:Q.natDegree<=16899
 seed: ∀ j a,((Q.coeff j).coeff a).natDegree<=35564238*q
 spatial:ubm Q wY<=
  sourceWeight (f.WF-5242874) (orderCount f.k 3)+1734*(f.WF-(wY-1))
 order: ∀ i,resultantOrder (depth (f.k i)) (f.k i) 1734<=
  lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
 roots: ∀ (z:K),z∉E->∀ (P:K[X]) (Az:Finset I),P.natDegree<=wY->
  evalContact (ubu f.F z) P=0->
  (∀ i,i∈Az↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z)->
  1476740<=Az.card->(∀ i,f.k i=3->i∈Az)->
  82301<=G_val f.WF f.k Az->triEval Q z P=0
theorem capture {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (lo:5242874<=f.WF) (hi:f.WF<5872020) (hl:5242874<=f.WF) (band:shortBand f.WF f.k)
 (height:mixed q f.F<=42*q) (charge:uc1.charge f<285963)
 (narrow43:f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1<428600)
 (profile:318221+2*orderCount f.k 3<=
  f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1):
 ∃ Q E,Capture f Q E:=by
 let H:=mixed q f.F
 let T:=35491410*q
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have low:orderCount f.k 0+orderCount f.k 1<=304000+2*orderCount f.k 3:=by
  omega
 obtain ⟨R,sub,size⟩:=upB.uArm77 f charge low
 have reg (i:I) (hi:i∈R):f.k i=2:=(Finset.mem_filter.mp (sub hi)).2.1
 have excess:=Low35.u24 q H f.WF hq height lo f.k (uo3 f) band.2 narrow43 profile R size reg
 obtain ⟨Q,E,nonzero,degree,ecard,seed,spatial,order,root⟩:=
  upB.uBEg f R sub size depth 1734 181 9963 T
   (sourceWeight (f.WF-5242874) (orderCount f.k 3)) (by decide) hT (by decide) excess
 have hseed:T+1734*H<=35564238*q:=by
  calc
   T+1734*H<=T+1734*(42*q):=Nat.add_le_add_left (Nat.mul_le_mul_left 1734 height) _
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
  exact root z hz P Az pd van agree (fit_load f.WF lo hi f.k (uo3 f) Az many forced gap)
end ProximityPrize.SubmissionBinaryLower.ul9
end
section
namespace ProximityPrize.SubmissionBinaryLower.ul9
open udo (CapWitness)
def priceWitness (q:ℕ):CapWitness:=⟨true,546,1983547117,573,272,427893,5614452988,(if q=1 then 7595902953 else 12385661860),0,0⟩
theorem u1f (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 5957 16899 17759059335 142709933 q
  (35564238*q) (0x2c62ffdaa99c000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
end ProximityPrize.SubmissionBinaryLower.ul9
end
section
namespace ProximityPrize.SubmissionBinaryLower.ul9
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
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
theorem labels {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (lo:5242874<=f.WF) (hi:f.WF<5872020)
 (height:mixed q f.F<=42*q) (charge:uc1.charge f<285963)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (bad: ∀ z∈S,ufs u₀ u₁ (Az z))
 (hl:5242874<=f.WF) (hu:shortBand f.WF f.k)
 (narrow43:f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1<428600)
 (gap: ∀ z∈S,82301<=G_val f.WF f.k (Az z)):
 S.card<=0x2c68af0bb140000*q:=by
 by_cases nonempty:S.Nonempty
 ·obtain ⟨z₀,hz₀⟩:=nonempty
  let d (z:K) (hz:z∈S):NativeAt f z (P z) (Az z):=Classical.choice (native z hz)
  have deg (z:K) (hz:z∈S):(P z).natDegree<=wY:=
   (d z hz).message ▸ (d z hz).D.hPdeg
  have onF (z:K) (hz:z∈S):evalContact (ubu f.F z) (P z)=0:=by
   rw[<- (d z hz).message,<- (d z hz).contact]
   unfold ubY.ubN.F
   exact (d z hz).D.hFvan
  have many (z:K) (hz:z∈S):A<=(Az z).card:=
   (d z hz).fitSet ▸ (d z hz).D.hAz_card
  have agree (z:K) (hz:z∈S) (i:I):
   i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=by
   rw[<- (d z hz).fitSet,(d z hz).fullFits,(d z hz).message,(d z hz).received]
  have forced (z:K) (hz:z∈S) (i:I) (h:f.k i=3):i∈Az z:=by
   rw[<- (d z hz).fitSet]
   exact (d z hz).forcedFits i ((d z hz).orders ▸ h)
  have hv:orderCount f.k 3<=95320:=by
   change (uc1.exceptions f).card+3*orderCount f.k 3<285963 at charge
   omega
  have cap:=uo3 f
  have profile:=u2k f.WF lo f.k cap (Az z₀) (many z₀ hz₀) (forced z₀ hz₀) (gap z₀ hz₀)
  obtain ⟨Q,E,cert⟩:=capture hq f lo hi hl hu height charge narrow43 profile
  have back (z:K) (hz:z∈S\E):z∈S:=(Finset.mem_sdiff.mp hz).1
  have van (z:K) (hm:z∈S\E):triEval Q z (P z)=0:=by
   have hz:=back z hm
   exact cert.roots z (Finset.mem_sdiff.mp hm).2 (P z) (Az z) (deg z hz) (onF z hz)
    (fun i=>by rw[udz];exact agree z hz i) (many z hz) (forced z hz) (gap z hz)
  have defBound (z:K) (hz:z∈S):
   (ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(5957:ℤ)*((Az z).card-(A:ℤ))<=142709933:=
   deficit f.WF _ lo hi f.k (Az z) _ cert.spatial
    (gap z hz) (fit_order f.k cap (Az z) (forced z hz) _ cert.order)
  have ticket:SliceTicket u₀ u₁ q (S\E) P Az (0x2c62ffdaa99c000*q):=
   .lineOrder Q 5957 16899 (35564238*q) 17759059335 142709933 (priceWitness q)
    (u1f q hq) cert.nonzero cert.degree cert.seed
    (weight_cap f.WF _ _ hi hv cert.spatial) van (fun z hz=>defBound z (back z hz))
  have good:=ticket.card_le hq (fun z hz=>deg z (back z hz)) (fun z hz=>many z (back z hz))
   (fun z hz=>agree z (back z hz)) (fun z hz=>bad z (back z hz))
  have total:S.card<=(S\E).card+E.card:=Finset.card_le_card_sdiff_add_card
  have exc:=cert.exceptions
  omega
 ·rw[Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.card_empty]
  exact Nat.zero_le _
end ProximityPrize.SubmissionBinaryLower.ul9
end
section
namespace ProximityPrize.SubmissionBinaryLower.uwQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucz ueS ubt
open udH udR
open ucF (cut)
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "I" =>BinaryIRSProfile.Index
def depth (k:ℕ):ℕ:=
 if k=0 then 5029 else if k=1 then 4269 else if k=2 then 3509 else 3778
def sourceWeight (t v:ℕ):ℕ:=10613057279+2058*v-760*t
noncomputable def orderCount (k:I->ℕ) (j:ℕ):ℕ:=
 (Finset.univ.filter fun i=>k i=j).card
theorem uoZ (t v:ℕ) (ht:t<=629145):
 (sourceWeight t v:ℤ)=10613057279-760*(t:ℤ)+2058*(v:ℤ):=by
 unfold sourceWeight
 rw[Nat.cast_sub (by omega)]
 push_cast
 ring
private theorem uut:
 rankKerD 5029 1524=33309538415/\localMoment 5029 1524=0x75c67c1ce71b:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuu:
 rankKerD 4269 1524=23418689035/\localMoment 4269 1524=79299953487195:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuv:
 rankKerD 3509 1524=15288942055/\localMoment 3509 1524=44140853022235:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuw:
 rankKerD 3778 1524=17965090169/\localMoment 3778 1524=55034089536767:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuH:
 rankKerD 5029 1523=33290746215/\localMoment 5029 1523=0x75b29a947673:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuI:
 rankKerD 4268 1523=23393958718/\localMoment 4268 1523=79191973898305:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuJ:
 rankKerD 3507 1523=15261752908/\localMoment 3507 1523=44036459027447:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuK:
 rankKerD 3775 1523=17924366274/\localMoment 3775 1523=54867173372551:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private def localCost (q T H k:ℕ):ℤ:=
 (rankKerD (depth k) 1524:ℤ)*((T:ℤ)+1)-q*localMoment (depth k) 1524 -
  ((rankKerD (depth k-k) 1523:ℤ)*((T:ℤ)-H+1) -
   q*localMoment (depth k-k) 1523)
private def groupedCost (q T H:ℕ) (n₀ n₁ v:ℤ):ℤ:=
 let c:=localCost q T H 2
 2097152*c+n₀*(localCost q T H 0-c)+n₁*(localCost q T H 1-c) +
  v*(localCost q T H 3-c)
private theorem u2F (q T H:ℕ) (k:I->ℕ) (cap: ∀ i,k i<=3):
 (∑ i,localCost q T H (k i))=
  groupedCost q T H (orderCount k 0) (orderCount k 1) (orderCount k 3):=by
 let c:=localCost q T H 2
 have term (i:I):
  localCost q T H (k i)=
  c+(if k i=0 then localCost q T H 0-c else 0) +
   (if k i=1 then localCost q T H 1-c else 0) +
   (if k i=3 then localCost q T H 3-c else 0):=by
  have hk:=cap i
  interval_cases k i<;>simp[c]
 simp only[term,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryIRSProfile.card_index,
  orderCount,groupedCost,c]
 rfl
namespace Low35
private theorem u3A:
 affineMoments 1048575 1524 9884 1524=
  ![1162050,1179868100,0,0x4653552c2f65a,0x139dae79db1870a9,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem u3B:
 affineMoments 1048575 1524 9884 9884=
  ![13906870,73869946880,0,77458169251394270,0x1bdccef321c589c2e9,0,0,0]:=by
 apply udB 1048575 1524 9884 1524 4180 0 1525 0 1524 0 0 (by decide) _ _ u3A
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc:
 moments 1048575 1524 9884=
  (13906870,73869946880,77458169251394270,0x1bdccef321c589c2e9):=by
 rw[ul9.uj1,u3B];rfl
private theorem u1n:
 affineMoments 1048575 1523 9879 1523=
  ![1160526,1177547048,0,0x462fea9381644,0x1390834735e54dc7,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem u1o:
 affineMoments 1048575 1523 9879 9879=
  ![13890892,73746996342,0,77329246409546964,0x1bcd51dea7de8411b5,0,0,0]:=by
 apply udB 1048575 1523 9879 1523 4178 0 1524 0 1523 0 0 (by decide) _ _ u1n
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa:
 moments 1048575 1523 9879=
  (13890892,73746996342,77329246409546964,0x1bcd51dea7de8411b5):=by
 rw[ul9.uj1,u1o];rfl
private def sourceDimension (q T:ℕ) (W:ℤ):ℤ:=
 (W+1)*(((T:ℤ)+1)*13906870-q*73869946880) -
  (((T:ℤ)+1)*77458169251394270-q*0x1bdccef321c589c2e9)
private def cofactorDimension (q T H:ℕ) (W WF:ℤ):ℤ:=
 (W-WF+2)*(((T:ℤ)-H+1)*13890892-q*73746996342) -
  (((T:ℤ)-H+1)*77329246409546964-q*0x1bcd51dea7de8411b5)
private def margin (q H:ℕ) (W WF n₀ n₁ v:ℤ):ℤ:=
 let T:=23336061*q
 sourceDimension q T W-cofactorDimension q T H W WF-2*groupedCost q T H n₀ n₁ v
private theorem uuN (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
 (t n₀ n₁ v:ℕ) (tHigh:t<=326699) (lower:0<=t) (gap:328021+2*v<=t+4*n₀+2*n₁):
 0 < margin q ((if upper then 42 else 0)*q)
  (10613057279-760*(t:ℤ)+2058*(v:ℤ)) ((t:ℤ)+5242874) n₀ n₁ v:=by
 have hhigh:(t:ℤ)<=326699:=by exact_mod_cast tHigh
 have hg:328021+2*(v:ℤ)<=(t:ℤ)+4*(n₀:ℤ)+2*(n₁:ℤ):=by
  exact_mod_cast gap
 have hn₀:0<=(n₀:ℤ):=by positivity
 have hv:0<=(v:ℤ):=by positivity
 rcases hq with rfl | rfl<;>cases upper <;>
  norm_num[margin,sourceDimension,cofactorDimension,groupedCost,localCost,depth,
   uut.1,uut.2,uuu.1,uuu.2,uuv.1,
   uuv.2,uuw.1,uuw.2,uuH.1,uuH.2,
   uuI.1,uuI.2,uuJ.1,uuJ.2,
   uuK.1,uuK.2] <;>
  linarith only[hhigh,hg,hn₀,hv]
private theorem u2O (q H:ℕ) (hq:q=1\/q=2) (height:H<=42*q)
 (t n₀ n₁ v:ℕ) (ht:t<=629145) (tHigh:t<=326699) (lower:0<=t) (gap:328021+2*v<=t+4*n₀+2*n₁):
 0 < margin q H (sourceWeight t v) (t+5242874:ℕ) n₀ n₁ v:=by
 let M:=fun H=>margin q H (sourceWeight t v) (t+5242874:ℕ) n₀ n₁ v
 have p0:0<M 0:=by
  simpa only [M,uoZ t v ht,Nat.cast_add,Nat.cast_ofNat,Bool.false_eq_true,
   ite_false,zero_mul] using uuN q hq false t n₀ n₁ v tHigh lower gap
 have p1:0<M (42*q):=by
  simpa only [M,uoZ t v ht,Nat.cast_add,Nat.cast_ofNat,ite_true] using
   uuN q hq true t n₀ n₁ v tHigh lower gap
 have eq:(42*(q:ℤ))*M H=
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
private theorem upv (W q T:ℕ) (hW:1048575*9883<=W) (r:q*9883<=T+1):
 (linearDimension 1048575 W 1524 q T 9883 1:ℤ)=sourceDimension q T W:=by
 have h:=ulF 1048575 W 1524 q T 9883 1 (by decide) (by decide) hW r
 dsimp only at h
 rw[ufc] at h
 dsimp only at h
 zify at h
 unfold sourceDimension
 linear_combination h
private theorem upn (W WF q T H:ℕ) (hWF:WF<=W) (hT:H<=T)
 (hW:1048575*9878<=W-WF) (r:q*9878<=T-H+1):
 (linearDimension 1048575 (W-WF) 1523 q (T-H) 9878 2:ℤ)=
  cofactorDimension q T H W WF:=by
 have h:=ulF 1048575 (W-WF) 1523 q (T-H) 9878 2
  (by decide) (by decide) hW r
 dsimp only at h
 rw[ufa] at h
 dsimp only at h
 zify [hWF,hT] at h
 unfold cofactorDimension
 linear_combination h
theorem u24 (q H WF:ℕ) (hq:q=1\/q=2) (height:H<=42*q)
 (lo:5242874<=WF) (hl:5242874<=WF) (hi:WF<5569574) (k:I->ℕ) (cap: ∀ i,k i<=3)
 (narrow43:WF-5242874+4*orderCount k 0+2*orderCount k 1<428600)
 (gap:328021+2*orderCount k 3<=WF-5242874+4*orderCount k 0+2*orderCount k 1):
 let W:=sourceWeight (WF-5242874) (orderCount k 3)
 let T:=23336061*q
 (∑ i,Fintype.card (Seeds (depth (k i)) 1524 q T)) +
  Fintype.card (TotalSlots wY (W-WF) 1523 q (T-H) 9878) <
  Fintype.card (TotalSlots wY W 1524 q T 9883) +
   ∑ i,Fintype.card (Seeds (depth (k i)-k i) 1523 q (T-H)):=by
 dsimp only
 let W:=sourceWeight (WF-5242874) (orderCount k 3)
 let T:=23336061*q
 change (∑ i,Fintype.card (Seeds (depth (k i)) 1524 q T)) +
  Fintype.card (TotalSlots wY (W-WF) 1523 q (T-H) 9878) <
  Fintype.card (TotalSlots wY W 1524 q T 9883) +
   ∑ i,Fintype.card (Seeds (depth (k i)-k i) 1523 q (T-H))
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have hsW:1048575*9883<=W:=by dsimp[W,sourceWeight];omega
 have hcW:1048575*9878<=W-WF:=by dsimp[W,sourceWeight];omega
 have hWF:WF<=W:=by omega
 have hsT:q*9883<=T+1:=by unfold T;rcases hq with rfl | rfl<;>decide
 have hcT:q*9878<=T-H+1:=by unfold T;rcases hq with rfl | rfl<;>omega
 have hloc (i:I):
  localCost q T H (k i)=
   (Fintype.card (Seeds (depth (k i)) 1524 q T):ℤ) -
    Fintype.card (Seeds (depth (k i)-k i) 1523 q (T-H)):=by
  have hd:depth (k i)<=5029:=by unfold depth;split_ifs<;>decide
  have hc:=Nat.sub_le (depth (k i)) (k i)
  have hrs:q*(1524+2*depth (k i))<=T+1:=by
   unfold T;rcases hq with rfl | rfl<;>omega
  have hrc:q*(1523+2*(depth (k i)-k i))<=T-H+1:=by
   unfold T;rcases hq with rfl | rfl<;>omega
  have a:=udb _ _ _ _ hrs
  have b:=udb _ _ _ _ hrc
  unfold localCost
  zify [hT] at a b
  linarith only[a,b]
 have low:=(uki 1048575 W 1524 q T 9883 (by decide) hsW).1
 have high:=(uki 1048575 (W-WF) 1523 q (T-H) 9878 (by decide) hcW).2
 have hp:=u2O q H hq height (WF-5242874) (orderCount k 0) (orderCount k 1)
  (orderCount k 3) (by omega) (by omega) (by omega) gap
 rw[Nat.sub_add_cancel lo] at hp
 change 0 < margin q H W WF (orderCount k 0) (orderCount k 1) (orderCount k 3) at hp
 have hlin:(linearDimension 1048575 (W-WF) 1523 q (T-H) 9878 2:ℤ) +
  2*(∑ i,localCost q T H (k i))<(linearDimension 1048575 W 1524 q T 9883 1:ℤ):=by
  rw[upv W q T hsW hsT,upn W WF q T H hWF hT hcW hcT,
   u2F q T H k cap]
  unfold margin at hp
  dsimp only[T]
  linarith only[hp]
 simp only[hloc,Finset.sum_sub_distrib,<- Nat.cast_sum] at hlin
 change (∑ i,Fintype.card (Seeds (depth (k i)) 1524 q T)) +
  Fintype.card (TotalSlots 1048575 (W-WF) 1523 q (T-H) 9878) <
  Fintype.card (TotalSlots 1048575 W 1524 q T 9883) +
   ∑ i,Fintype.card (Seeds (depth (k i)-k i) 1523 q (T-H))
 omega
end Low35
end ProximityPrize.SubmissionBinaryLower.uwQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.uwQ
open ubl (wY)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open udD (G_val)
open ucU (charge)
open uda (resultantOrder)
open scoped BigOperators Classical
set_option maxRecDepth 6500
local notation "I" =>BinaryIRSProfile.Index
private theorem uqT (k:I->ℕ) (Az:Finset I) (j:ℕ) (c:ℤ):
 (∑ i∈Az,if k i=j then c else 0)=((Az.filter fun i=>k i=j).card:ℤ)*c:=by
 rw[<- Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
private theorem urF (k:I->ℕ) (Az:Finset I) (forced: ∀ i,k i=3->i∈Az):
 Az.filter (fun i=>k i=3)=Finset.univ.filter (fun i=>k i=3):=by
 ext i
 simp only[Finset.mem_filter,Finset.mem_univ,true_and]
 exact ⟨And.right,fun h=>⟨forced i h,h⟩⟩
theorem upq (WF:ℕ) (k:I->ℕ) (Az:Finset I):
 G_val WF k Az=(WF:ℤ)-1048574 - ∑ i∈Az,charge (k i):=by
 have hsum:(∑ i∈Az,charge (k i))=
  (((Az.filter fun i=>k i=1).card+3*(Az.filter fun i=>k i=2).card +
   5*(Az.filter fun i=>3<=k i).card:ℕ):ℤ) -
  ((Az.filter fun i=>k i=0).card:ℤ):=by
  have term (i:I):charge (k i)=(if k i=1 then (1:ℤ) else 0) +
   (if k i=2 then 3 else 0)+(if 3<=k i then 5 else 0)-(if k i=0 then 1 else 0):=by
   unfold charge
   split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast
  ring
 unfold G_val
 rw[hsum,show ((wY-1:ℕ):ℤ)=1048574 by decide]
 ring
theorem u2k (WF:ℕ) (lo:5242874<=WF) (k:I->ℕ) (cap: ∀ i,k i<=3)
 (Az:Finset I) (many:1476740<=Az.card) (forced: ∀ i,k i=3->i∈Az)
 (gap:92101<=G_val WF k Az):
 328021+2*orderCount k 3<=WF-5242874+4*orderCount k 0+2*orderCount k 1:=by
 have term (i:I):charge (k i)=3-(if k i=0 then 4 else 0) -
  (if k i=1 then 2 else 0)+(if k i=3 then 2 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge]
 have hsum:(∑ i∈Az,charge (k i))=
  3*(Az.card:ℤ)-4*((Az.filter fun i=>k i=0).card:ℤ) -
   2*((Az.filter fun i=>k i=1).card:ℤ)+2*(orderCount k 3:ℤ):=by
  simp only[term,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
   uqT,urF k Az forced,orderCount]
  ring
 have count_le (j:ℕ):(Az.filter fun i=>k i=j).card<=orderCount k j:=by
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have h₀:=count_le 0
 have h₁:=count_le 1
 rw[upq,hsum] at gap
 omega
theorem uAkj (WF:ℕ) (lo:5242874<=WF) (k:I->ℕ) (cap: ∀ i,k i<=3)
 (Az:Finset I) (many:1476740<=Az.card) (forced: ∀ i,k i=3->i∈Az)
 (narrow43:WF-5242874+4*orderCount k 0+2*orderCount k 1<428600):
 G_val WF k Az<=192679:=by
 have term (i:I):charge (k i)=3-(if k i=0 then 4 else 0) -
  (if k i=1 then 2 else 0)+(if k i=3 then 2 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge]
 have hsum:(∑ i∈Az,charge (k i))=
  3*(Az.card:ℤ)-4*((Az.filter fun i=>k i=0).card:ℤ) -
   2*((Az.filter fun i=>k i=1).card:ℤ)+2*(orderCount k 3:ℤ):=by
  simp only[term,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
   uqT,urF k Az forced,orderCount]
  ring
 have count_le (j:ℕ):(Az.filter fun i=>k i=j).card<=orderCount k j:=by
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have h₀:=count_le 0
 have h₁:=count_le 1
 rw[upq,hsum]
 omega
theorem fit_load (WF:ℕ) (lo:5242874<=WF) (hi:WF<5872020)
 (k:I->ℕ) (cap: ∀ i,k i<=3)
 (Az:Finset I) (many:1476740<=Az.card) (forced: ∀ i,k i=3->i∈Az)
 (gap:92101<=G_val WF k Az):
 sourceWeight (WF-5242874) (orderCount k 3) < ∑ i∈Az,2*depth (k i):=by
 have term (i:I):((2*depth (k i):ℕ):ℤ)=
  9298-760*charge (k i)+(if k i=3 then 2058 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth]
 have hsum:((∑ i∈Az,2*depth (k i):ℕ):ℤ)=
  9298*(Az.card:ℤ)-760*(∑ i∈Az,charge (k i))+2058*(orderCount k 3:ℤ):=by
  rw[Nat.cast_sum]
  simp only[term,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   Finset.sum_const,nsmul_eq_mul,<- Finset.mul_sum,uqT,urF k Az forced,orderCount]
  ring
 have hW:=uoZ (WF-5242874) (orderCount k 3) (by omega)
 rw[upq] at gap
 omega
theorem fit_order (k:I->ℕ) (cap: ∀ i,k i<=3)
 (Az:Finset I) (forced: ∀ i,k i=3->i∈Az) (ord:I->ℕ)
 (hord: ∀ i,resultantOrder (depth (k i)) (k i) 1524<=ord i):
 9298*(Az.card:ℤ)+764*(∑ i∈Az,charge (k i))+2058*(orderCount k 3:ℤ)<=
  ∑ i∈Az,(ord i:ℤ):=by
 have term (i:I):9298+764*charge (k i)+(if k i=3 then 2058 else 0)<=
  (ord i:ℤ):=by
  have h:(resultantOrder (depth (k i)) (k i) 1524:ℤ)<=(ord i:ℤ):=by
   exact_mod_cast hord i
  have hk:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth,resultantOrder] at h ⊢<;>exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=>term i)
 simp only[Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,<- Finset.mul_sum,
  uqT,urF k Az forced] at h
 rw[orderCount,mul_comm 9298 (Az.card:ℤ),mul_comm 2058]
 exact h
theorem weight_cap (WF v W:ℕ) (hi:WF<5872020) (hv:v<=95320)
 (hW:W<=sourceWeight (WF-5242874) v+1524*(WF-(wY-1))):
 W<=17682005819:=by
 change W<=sourceWeight (WF-5242874) v+1524*(WF-1048574) at hW
 unfold sourceWeight at hW
 omega
theorem deficit (WF W:ℕ) (lo:5242874<=WF) (hi:WF<5872020)
 (k:I->ℕ) (Az:Finset I) (ord:I->ℕ)
 (hW:W<=sourceWeight (WF-5242874) (orderCount k 3)+1524*(WF-(wY-1)))
 (bounded:G_val WF k Az<=192679)
 (hord:9298*(Az.card:ℤ)+764*(∑ i∈Az,charge (k i))+2058*(orderCount k 3:ℤ)<=
  ∑ i∈Az,(ord i:ℤ)):
 (W:ℤ)-(∑ i∈Az,(ord i:ℤ))+2*(4649:ℤ)*((Az.card:ℤ)-1476740)<=
  217203515:=by
 have hg:=bounded
 rw[upq] at hg
 have hWs:=uoZ (WF-5242874) (orderCount k 3) (by omega)
 change W<=_+1524*(WF-1048574) at hW
 omega
end ProximityPrize.SubmissionBinaryLower.uwQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.uwQ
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
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
theorem uo3 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
 f.k i<=3:=
 BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
structure Capture {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (Q:BiPoly (Polynomial K)):Prop where
 nonzero:Q≠0
 degree:Q.natDegree<=15979
 seed: ∀ j a,((Q.coeff j).coeff a).natDegree<=23400069*q
 spatial:ubm Q wY<=
  sourceWeight (f.WF-5242874) (orderCount f.k 3)+1524*(f.WF-(wY-1))
 order: ∀ i,resultantOrder (depth (f.k i)) (f.k i) 1524<=
  lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
 roots: ∀ (z:K) (P:K[X]) (Az:Finset I),P.natDegree<=wY->
  evalContact (ubu f.F z) P=0->
  (∀ i,i∈Az↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z)->
  1476740<=Az.card->(∀ i,f.k i=3->i∈Az)->
  92101<=G_val f.WF f.k Az->triEval Q z P=0
theorem capture {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (lo:5242874<=f.WF) (hi:f.WF<5872020) (hl:5242874<=f.WF) (band:f.WF<5569574)
 (height:mixed q f.F<=42*q)
 (narrow43:f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1<428600)
 (profile:328021+2*orderCount f.k 3<=
  f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1):
 ∃ Q,Capture f Q:=by
 let H:=mixed q f.F
 let T:=23336061*q
 let W:=sourceWeight (f.WF-5242874) (orderCount f.k 3)
 let m:=fun i=>depth (f.k i)
 let JB:=W/(wY-1)
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have excess:=Low35.u24 q H f.WF hq height lo hl band f.k (uo3 f) narrow43 profile
 change (∑ i,Fintype.card (Seeds (m i) 1524 q T)) +
  Fintype.card (TotalSlots wY (W-f.WF) 1523 q (T-H) 9878) <
  Fintype.card (TotalSlots wY W 1524 q T 9883) +
   ∑ i,Fintype.card (Seeds (m i-f.k i) 1523 q (T-H)) at excess
 have exRows:Fintype.card (ExceptionalRows Empty 1524 JB T H Empty.elim)=0:=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
 have exCols:
  Fintype.card (ExceptionalColumns Empty 1524 JB T H Empty.elim Empty.elim)=0:=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
 have surplus:
  (∑ i,Fintype.card (Seeds (m i) 1524 q T)) +
   (∑ r:Empty,Fintype.card (ubo.Tests (m (r.elim:I))
    1524 (r.elim:ℕ) 9883 (T+1524*H))) +
   Fintype.card (ExceptionalRows Empty 1524 JB T H Empty.elim) +
   Fintype.card (TotalSlots wY (W-wdeg wY f.F) 1523 q (T-mixed q f.F) 9878) <
  Fintype.card (TotalSlots wY W 1524 q T 9883) +
   (∑ i,Fintype.card (Seeds (m i-f.k i) 1523 q (T-H))) +
   Fintype.card (ExceptionalColumns Empty 1524 JB T H Empty.elim Empty.elim):=by
  rw[exRows,exCols,f.fw]
  simpa only [Finset.sum_empty,Finset.univ_eq_empty,add_zero] using excess
 obtain ⟨u,v,proper,total,primary,regular,_⟩:=
  udj.interpolate (w:=wY) (W:=W) (WF:=f.WF)
   (s:=1524) (q:=q) (T:=T) (H:=H) (J:=9883) (JB:=JB)
   (by decide) (by decide) hT (le_refl JB)
   BinaryIRSProfile.domain (linePow u₀ u₁ q) (ubx.ugF u₀ u₁ q)
   f.k m (Empty.elim:Empty->I) (Empty.elim:Empty->I) Empty.elim Empty.elim
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.degree f.ord f.exactOrd
   Empty.elim Empty.elim Empty.elim (fun r=>r.elim) (fun r=>r.elim)
   (fun r=>r.elim) (fun r=>r.elim) surplus
 have resultDegree:=udj.uq4 f.F (source q T u) 1524 9883
  (f.degree 0) f.quartic.le total
 obtain ⟨Q,E,nonzero,degree,ecard,seed,spatial,order,root⟩:=
  urR
   (w:=wY) (W:=W) (WF:=f.WF) (s:=1524) (q:=q) (T:=T) (H:=H)
   (J:=9883) (by decide) (by decide)
   BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (Empty.elim:Empty->I) (Empty.elim:Empty->I)
   ∅ 0 f.k m (fun _=>0) Empty.elim Empty.elim Empty.elim
   (fun _ h=>(Finset.notMem_empty _ h).elim) (fun _ h=>(h rfl).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.quartic f.ord
   (fun r=>r.elim) (fun r=>r.elim) u v proper resultDegree primary regular
   Empty.elim (fun r=>r.elim) (fun r=>r.elim)
 have he:E=∅:=by
  apply Finset.card_eq_zero.mp
  simpa only [Fintype.card_empty,zero_mul,nonpos_iff_eq_zero] using ecard
 have hseed:T+1524*H<=23400069*q:=by
  calc
   T+1524*H<=T+1524*(42*q):=Nat.add_le_add_left (Nat.mul_le_mul_left 1524 height) _
   _=_:=by unfold T;ring
 refine ⟨Q,?_⟩
 constructor
 ·exact nonzero
 ·exact degree.trans (by decide)
 ·exact fun j a=>(seed j a).trans hseed
 ·simpa only [Nat.mul_zero,zero_mul,Nat.add_zero] using spatial
 ·intro i
  simpa only [Finset.notMem_empty,ite_false,Nat.add_zero] using order i
 ·intro z P Az pd van agree many forced gap
  have load:=fit_load f.WF lo hi f.k (uo3 f) Az many forced gap
  apply root z (by simp[he]) P Az pd van agree
  simp only[Nat.mul_zero]
  rw[<- Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  exact load
end ProximityPrize.SubmissionBinaryLower.uwQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.uwQ
open udo (CapWitness)
def priceWitness (q:ℕ):CapWitness:=⟨true,830,2046365274,553,201,427964,8533848819,(if q=1 then 10578116941 else 16890391774),0,0⟩
theorem u1f (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 4649 15979 17682005819 217203515 q
  (23400069*q) (0x2c68af0bb140000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
end ProximityPrize.SubmissionBinaryLower.uwQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.uwQ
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
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
theorem labels {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (lo:5242874<=f.WF) (hi:f.WF<5872020)
 (height:mixed q f.F<=42*q) (charge:uc1.charge f<285963)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (bad: ∀ z∈S,ufs u₀ u₁ (Az z))
 (hl:5242874<=f.WF) (hu:f.WF<5569574)
 (narrow43:f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1<428600)
 (gap: ∀ z∈S,92101<=G_val f.WF f.k (Az z)):
 S.card<=0x2c68af0bb140000*q:=by
 by_cases nonempty:S.Nonempty
 ·obtain ⟨z₀,hz₀⟩:=nonempty
  let d (z:K) (hz:z∈S):NativeAt f z (P z) (Az z):=Classical.choice (native z hz)
  have deg (z:K) (hz:z∈S):(P z).natDegree<=wY:=
   (d z hz).message ▸ (d z hz).D.hPdeg
  have onF (z:K) (hz:z∈S):evalContact (ubu f.F z) (P z)=0:=by
   rw[<- (d z hz).message,<- (d z hz).contact]
   unfold ubY.ubN.F
   exact (d z hz).D.hFvan
  have many (z:K) (hz:z∈S):A<=(Az z).card:=
   (d z hz).fitSet ▸ (d z hz).D.hAz_card
  have agree (z:K) (hz:z∈S) (i:I):
   i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=by
   rw[<- (d z hz).fitSet,(d z hz).fullFits,(d z hz).message,(d z hz).received]
  have forced (z:K) (hz:z∈S) (i:I) (h:f.k i=3):i∈Az z:=by
   rw[<- (d z hz).fitSet]
   exact (d z hz).forcedFits i ((d z hz).orders ▸ h)
  have hv:orderCount f.k 3<=95320:=by
   change (uc1.exceptions f).card+3*orderCount f.k 3<285963 at charge
   omega
  have cap:=uo3 f
  have profile:=u2k f.WF lo f.k cap (Az z₀) (many z₀ hz₀) (forced z₀ hz₀) (gap z₀ hz₀)
  obtain ⟨Q,cert⟩:=capture hq f lo hi hl hu height narrow43 profile
  have van (z:K) (hz:z∈S):triEval Q z (P z)=0:=
   cert.roots z (P z) (Az z) (deg z hz) (onF z hz)
    (fun i=>by rw[udz];exact agree z hz i) (many z hz) (forced z hz) (gap z hz)
  have defBound (z:K) (hz:z∈S):
   (ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(4649:ℤ)*((Az z).card-(A:ℤ))<=217203515:=
   deficit f.WF _ lo hi f.k (Az z) _ cert.spatial
    (uAkj f.WF lo f.k cap (Az z) (many z hz) (forced z hz) narrow43) (fit_order f.k cap (Az z) (forced z hz) _ cert.order)
  have ticket:SliceTicket u₀ u₁ q S P Az (0x2c68af0bb140000*q):=
   .lineOrder Q 4649 15979 (23400069*q) 17682005819 217203515 (priceWitness q)
    (u1f q hq) cert.nonzero cert.degree cert.seed
    (weight_cap f.WF _ _ hi hv cert.spatial) van defBound
  exact ticket.card_le hq deg many agree bad
 ·rw[Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.card_empty]
  exact Nat.zero_le _
