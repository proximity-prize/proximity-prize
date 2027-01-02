import ProximityPrize.SubmissionBinaryLower.FourthCostLemmas52
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.upB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucz Sf lK
open KW LG
open BE (jS)
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "I" => BinaryIRSProfile.Index
def depth(k:ℕ):ℕ:=
 if k=0 then 1203 else if k=1 then 1029 else if k=2 then 855 else 1119
def acP(t v a:ℕ):ℕ:=2575307471+813*v-174*t-174*min 16800 ((a-428920)/5)
noncomputable def orderCount (k:I->ℕ)(j:ℕ):ℕ:=
 (Finset.univ.filter fun i=>k i=j).card
lemma uoZ(t v a:ℕ)(b:t<=629145):
  (acP t v a:ℤ)=2575307471-174*((min 16800 ((a-428920)/5):ℕ):ℤ)-174*(t:ℤ)+813*(v:ℤ):=by
 unfold acP
 omega
private lemma uj1(w s n:ℕ):
  ae3 w s n =
   (oN w s n n 0,oN w s n n 1,
    oN w s n n 3,oN w s n n 4):=by
 have a: ∀ d∈Finset.range n,
   azb w s d =
    (ukP w s n d 0,ukP w s n d 1,
     ukP w s n d 3,ukP w s n d 4):=by
  intro d b
  have g:d<n:=Finset.mem_range.mp b
  have c:jS n d=0:=Nat.sub_eq_zero_of_le (Nat.le_of_lt g)
  have e:sL s n d=aM2 s d:=by
   simp[sL,aM2,c]
  have f:uqr w s n d=a5g w s d:=by
   simp[uqr,usn,a5g,c,e,aM2,
    Nat.mul_comm]
  simp[azb,ukP,e,f]
 have h:(ae3 w s n).1=oN w s n n 0:=by
  unfold ae3 oN
  change (AddMonoidHom.fst ℕ (ℕ×ℕ×ℕ)) (∑ d∈Finset.range n,azb w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d b=>by rw[a d b];rfl)
 have j:(ae3 w s n).2.1=oN w s n n 1:=by
  unfold ae3 oN
  change ((AddMonoidHom.fst ℕ (ℕ×ℕ)).comp (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ)))
   (∑ d∈Finset.range n,azb w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d b=>by rw[a d b];rfl)
 have k:(ae3 w s n).2.2.1=oN w s n n 3:=by
  unfold ae3 oN
  change ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ×ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ)))) (∑ d∈Finset.range n,azb w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d b=>by rw[a d b];rfl)
 have l:(ae3 w s n).2.2.2=oN w s n n 4:=by
  unfold ae3 oN
  change ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ×ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ)))) (∑ d∈Finset.range n,azb w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d b=>by rw[a d b];rfl)
 ext<;>assumption
private lemma uut:
  rankKerD 1203 407=501581662/\tH 1203 407=474206856374:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuu:
  rankKerD 1029 407=357697669/\tH 1029 407=297216554782:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuv:
  rankKerD 855 407=238488616/\tH 855 407=171007279710:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuw:
  rankKerD 1119 407=429039724/\tH 1119 407=381880978702:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuH:
  rankKerD 1203 406=500540250/\tH 1203 406=473034552102:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuI:
  rankKerD 1028 406=356220025/\tH 1028 406=295618534127:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuJ:
  rankKerD 853 406=236797925/\tH 853 406=169393061152:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuK:
  rankKerD 1116 406=425680317/\tH 1116 406=377889170751:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma ekQ:
  rankKerD 907 407=271529130/\tH 907 407=203914835846:=
 oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma ekP:
  rankKerD 905 406=269683375/\tH 905 406=202071040460:=
 oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private def a5S(q T H d k:ℕ):ℤ:=
 (rankKerD d 407:ℤ)*((T:ℤ)+1)-q*tH d 407 -
  ((rankKerD (d-k) 406:ℤ)*((T:ℤ)-H+1)-q*tH (d-k) 406)
private def LU(q T H k:ℕ):ℤ:=a5S q T H (depth k) k
private def aJF(q T H:ℕ)(n₀ n₁ v:ℤ):ℤ:=
 let c:=LU q T H 2
 2097152*c+n₀*(LU q T H 0-c)+n₁*(LU q T H 1-c) +
  v*(LU q T H 3-c)
private lemma u2F(q T H:ℕ)(k:I->ℕ)(cap: ∀ i,k i<=3):
  (∑ i,LU q T H (k i)) =
   aJF q T H (orderCount k 0) (orderCount k 1) (orderCount k 3):=by
 let c:=LU q T H 2
 have a (i:I):
   LU q T H (k i) =
   c+(if k i=0 then LU q T H 0-c else 0) +
    (if k i=1 then LU q T H 1-c else 0) +
    (if k i=3 then LU q T H 3-c else 0):=by
  have b:=cap i
  interval_cases k i<;>simp[c]
 simp only[a,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryIRSProfile.card_index,
  orderCount,aJF,c]
 rfl
namespace biK
private lemma u3A:
  oN 1048575 407 2496 408 =
   ![83436,22638968,0,23738644551116,7252155910365938,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma u3B:
  oN 1048575 407 2496 2496 =
   ![934296,1257662780,0,1318753565281460,2211110557325633150,0,0,0]:=by
 apply Iq 1048575 407 2496 408 1044 0 407 0 408 0 0 (by decide) _ _ u3A
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma Vi:
  ae3 1048575 407 2496 =
   (934296,1257662780,1318753565281460,2211110557325633150):=by
 rw[uj1,u3B];rfl
private lemma u1n:
  oN 1048575 406 2491 407 =
   ![83028,22472912,0,23564522463944,7181288220886934,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma u1o:
  oN 1048575 406 2491 2491 =
   ![930174,1249564414,0,1310261822414482,2192456359542242276,0,0,0]:=by
 apply Iq 1048575 406 2491 407 1042 0 406 0 407 0 0 (by decide) _ _ u1n
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma VA:
  ae3 1048575 406 2491 =
   (930174,1249564414,1310261822414482,2192456359542242276):=by
 rw[uj1,u1o];rfl
private def aHb(q T:ℕ)(W:ℤ):ℤ:=
 (W+1)*(((T:ℤ)+1)*934296-q*1257662780) -
  (((T:ℤ)+1)*1318753565281460-q*2211110557325633150)
private def aG8(q T H:ℕ)(W WF:ℤ):ℤ:=
 (W-WF+2)*(((T:ℤ)-H+1)*930174-q*1249564414) -
  (((T:ℤ)-H+1)*1310261822414482-q*2192456359542242276)
private def ay2(q H:ℕ)(W WF n₀ n₁ v:ℤ):ℤ:=
 let T:=22982906*q
 aHb q T (W+155684152)-aG8 q T H (W+155684152) WF -
  2*(aJF q T H n₀ n₁ v+1496963*
   (a5S q T H 907 2-LU q T H 2+59280*((T:ℤ)+407*H+1)))
private lemma uuN(q:ℕ)(j:q=1\/q=2)(a:Bool)
  (t n₀ n₁ v:ℕ)(e:0<=t)(f:428920+0*v<=t+4*n₀+2*n₁):
  0 < ay2 q ((if a then 42 else 0)*q)
   ((2575307471-174*((min 16800 (((t+4*n₀+2*n₁)-428920)/5):ℕ):ℤ))-174*(t:ℤ)+813*(v:ℤ)) ((t:ℤ)+5242874) n₀ n₁ v:=by
 have h:(0:ℤ)<=(t:ℤ):=by exact_mod_cast e
 have g:428920+0*(v:ℤ)<=(t:ℤ)+4*(n₀:ℤ)+2*(n₁:ℤ):=by
  exact_mod_cast f
 have c:0<=(n₀:ℤ):=by positivity
 have d:0<=(n₁:ℤ):=by positivity
 have k:0<=(v:ℤ):=by positivity
 have b:5*(2575307471-174*((min 16800 (((t+4*n₀+2*n₁)-428920)/5):ℕ):ℤ))>=
   5*2575307471-174*((t:ℤ)+4*n₀+2*n₁-428920):=by omega
 generalize (2575307471-174*((min 16800 (((t+4*n₀+2*n₁)-428920)/5):ℕ):ℤ))=W at b ⊢
 rcases j with rfl | rfl<;>cases a<;>
  norm_num[ay2,aHb,aG8,aJF,LU,a5S,depth,
   ekQ.1,ekQ.2,ekP.1,ekP.2,
   uut.1,uut.2,uuu.1,uuu.2,uuv.1,
   uuv.2,uuw.1,uuw.2,uuH.1,uuH.2,
   uuI.1,uuI.2,uuJ.1,uuJ.2,
   uuK.1,uuK.2]<;>
  linarith only[h,g,c,d,k,b]
private lemma u2O(q H:ℕ)(f:q=1\/q=2)(height:H<=42*q)
  (t n₀ n₁ v:ℕ)(g:t<=629145)(a:0<=t)(b:428920+0*v<=t+4*n₀+2*n₁):
  0 < ay2 q H (acP t v (t+4*n₀+2*n₁)) (t+5242874:ℕ) n₀ n₁ v:=by
 let M:=fun H=>ay2 q H (acP t v (t+4*n₀+2*n₁)) (t+5242874:ℕ) n₀ n₁ v
 have j:0<M 0:=by
  simpa only[M,uoZ t v (t+4*n₀+2*n₁) g,Nat.cast_add,Nat.cast_ofNat,Bool.false_eq_true,
   ite_false,zero_mul] using uuN q f false t n₀ n₁ v a b
 have k:0<M (42*q):=by
  simpa only[M,uoZ t v (t+4*n₀+2*n₁) g,Nat.cast_add,Nat.cast_ofNat,ite_true] using
   uuN q f true t n₀ n₁ v a b
 have l:(42*(q:ℤ))*M H =
   (42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  unfold M ay2 aHb aG8 aJF LU a5S
  push_cast
  ring
 have c:0<=42*(q:ℤ)-H:=by omega
 have d:0<=(H:ℤ):=by positivity
 have n:0<42*(q:ℤ):=by omega
 have m:0<(42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  rcases(show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with h | h
  ·exact add_pos_of_nonneg_of_pos (mul_nonneg c j.le) (mul_pos h k)
  ·exact add_pos_of_pos_of_nonneg (mul_pos h j) (mul_nonneg d k.le)
 have e:0<(42*(q:ℤ))*M H:=by rw[l];exact m
 exact pos_of_mul_pos_right e n.le
private lemma upv(W q T:ℕ)(a:1048575*2495<=W)(r:q*2495<=T+1):
  (aay 1048575 W 407 q T 2495 1:ℤ)=aHb q T W:=by
 have h:=ulF 1048575 W 407 q T 2495 1 (by decide) (by decide) a r
 dsimp only at h
 rw[Vi] at h
 dsimp only at h
 zify at h
 unfold aHb
 linear_combination h
private lemma upn(W WF q T H:ℕ)(a:WF<=W)(b:H<=T)
  (c:1048575*2490<=W-WF)(r:q*2490<=T-H+1):
  (aay 1048575 (W-WF) 406 q (T-H) 2490 2:ℤ) =
   aG8 q T H W WF:=by
 have h:=ulF 1048575 (W-WF) 406 q (T-H) 2490 2
  (by decide) (by decide) c r
 dsimp only at h
 rw[VA] at h
 dsimp only at h
 zify [a,b] at h
 unfold aG8
 linear_combination h
private lemma mGH(t v p:ℕ)(a:t<=629145):
  2616823770<=acP t v p+155684152:=by
 unfold acP
 omega
lemma u24(q H WF:ℕ)(j:q=1\/q=2)(height:H<=42*q)
  (z:5242874<=WF)(D:5242874<=WF)(hi:WF<5872020)(k:I->ℕ)(cap: ∀ i,k i<=3)
  (o:428920+0*orderCount k 3<=WF-5242874+4*orderCount k 0+2*orderCount k 1)
  (R:Finset I)(n:R.card=1496963)(v:∀ i∈R,k i=2):
  let W:=acP (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)+155684152
  let T:=22982906*q
  let m:=fun i:I=>depth (k i)+(if i∈R then 52 else 0)
  (∑ i,Fintype.card (FC (m i) 407 q T)) +
    1496963*(59280*(T+407*H+1)) +
    Fintype.card (Tg wY (W-WF) 406 q (T-H) 2490) <
   Fintype.card (Tg wY W 407 q T 2495) +
    ∑ i,Fintype.card (FC (m i-k i) 406 q (T-H)):=by
 dsimp only
 let W:=acP (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)+155684152
 let T:=22982906*q
 let m:=fun i:I=>depth (k i)+(if i∈R then 52 else 0)
 change (∑ i,Fintype.card (FC (m i) 407 q T)) +
   1496963*(59280*(T+407*H+1)) +
   Fintype.card (Tg wY (W-WF) 406 q (T-H) 2490) <
  Fintype.card (Tg wY W 407 q T 2495) +
   ∑ i,Fintype.card (FC (m i-k i) 406 q (T-H))
 have x:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have w:2616823770<=W:=mGH (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) (by omega)
 have l:1048575*2495<=W:=by omega
 have e:1048575*2490<=W-WF:=by omega
 have p:WF<=W:=by omega
 have u:q*2495<=T+1:=by unfold T;rcases j with rfl | rfl<;>decide
 have r:q*2490<=T-H+1:=by unfold T;rcases j with rfl | rfl<;>omega
 have g (i:I):
   a5S q T H (m i) (k i) =
    (Fintype.card (FC (m i) 407 q T):ℤ) -
     Fintype.card (FC (m i-k i) 406 q (T-H)):=by
  have C:m i<=1263:=by unfold m depth;split_ifs<;>decide
  have B:=Nat.sub_le (m i) (k i)
  have t:q*(407+2*m i)<=T+1:=by
   unfold T;rcases j with rfl | rfl<;>omega
  have s:q*(406+2*(m i-k i))<=T-H+1:=by
   unfold T;rcases j with rfl | rfl<;>omega
  have a:=TB _ _ _ _ t
  have b:=TB _ _ _ _ s
  unfold a5S
  zify [x] at a b
  linarith only[a,b]
 have d (i:I):a5S q T H (m i) (k i)=LU q T H (k i)+
    (if i∈R then a5S q T H 907 2-LU q T H 2 else 0):=by
  by_cases hi:i∈R
  ·unfold m
   rw[if_pos hi,if_pos hi,v i hi,add_comm (LU _ _ _ _),sub_add_cancel]
   rfl
  ·simp only[m,if_neg hi,add_zero,LU]
 have c:(∑ i,a5S q T H (m i) (k i)) =
   aJF q T H (orderCount k 0) (orderCount k 1) (orderCount k 3)+
    1496963*(a5S q T H 907 2-LU q T H 2):=by
  simp only[d,Finset.sum_add_distrib,<-Finset.sum_filter,Finset.filter_mem_eq_inter,
   Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,n,Nat.cast_ofNat,u2F q T H k cap]
 have A:=(uki 1048575 W 407 q T 2495 (by decide) l).1
 have y:=(uki 1048575 (W-WF) 406 q (T-H) 2490 (by decide) e).2
 have h:=u2O q H j height (WF-5242874) (orderCount k 0) (orderCount k 1)
  (orderCount k 3) (by omega) (by omega) o
 rw[Nat.sub_add_cancel z] at h
 have f:(aay 1048575 (W-WF) 406 q (T-H) 2490 2:ℤ) +
   2*((∑ i,a5S q T H (m i) (k i))+((1496963*(59280*(T+407*H+1)):ℕ):ℤ)) <
   (aay 1048575 W 407 q T 2495 1:ℤ):=by
  rw[upv W q T l u,upn W WF q T H p x e r,c]
  unfold ay2 at h
  dsimp only[T,W] at h ⊢
  push_cast at h ⊢
  linarith only[h]
 simp only[g,Finset.sum_sub_distrib,<- Nat.cast_sum] at f
 change (∑ i,Fintype.card (FC (m i) 407 q T)) +
   1496963*(59280*(T+407*H+1)) +
   Fintype.card (Tg 1048575 (W-WF) 406 q (T-H) 2490) <
  Fintype.card (Tg 1048575 W 407 q T 2495) +
   ∑ i,Fintype.card (FC (m i-k i) 406 q (T-H))
 omega
end biK
end ProximityPrize.SubmissionBinaryLower.upB
end
namespace ProximityPrize.SubmissionBinaryLower.upB
section
open ubl (wY)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open udD (G_val)
open ucU (charge)
open MX (UL)
open scoped BigOperators Classical
set_option maxRecDepth 6500
local notation "I" => BinaryIRSProfile.Index
private lemma uqT(k:I->ℕ)(Az:Finset I)(j:ℕ)(c:ℤ):
  (∑ i∈Az,if k i=j then c else 0)=((Az.filter fun i=>k i=j).card:ℤ)*c:=by
 rw[<- Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
private lemma urF(k:I->ℕ)(Az:Finset I)(a: ∀ i,k i=3->i∈Az):
  Az.filter (fun i=>k i=3)=Finset.univ.filter (fun i=>k i=3):=by
 ext i
 simp only[Finset.mem_filter,Finset.mem_univ,true_and]
 exact⟨And.right,fun h=>⟨a i h,h⟩⟩
lemma upq(WF:ℕ)(k:I->ℕ)(Az:Finset I):
  G_val WF k Az=(WF:ℤ)-1048574 - ∑ i∈Az,charge (k i):=by
 have a:(∑ i∈Az,charge (k i)) =
   (((Az.filter fun i=>k i=1).card+3*(Az.filter fun i=>k i=2).card +
    5*(Az.filter fun i=>3<=k i).card:ℕ):ℤ) -
   ((Az.filter fun i=>k i=0).card:ℤ):=by
  have b (i:I):charge (k i)=(if k i=1 then (1:ℤ) else 0) +
    (if k i=2 then 3 else 0)+(if 3<=k i then 5 else 0)-(if k i=0 then 1 else 0):=by
   unfold charge
   split_ifs<;>omega
  simp only[b,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast
  ring
 unfold G_val
 rw[a,show ((wY-1:ℕ):ℤ)=1048574 by decide]
 ring
lemma a5z(WF:ℕ)(j:5242874<=WF)(g:WF<5872020)
  (k:I->ℕ)(cap: ∀ i,k i<=3)
  (Az:Finset I)(e:1476421<=Az.card)(a: ∀ i,k i=3->i∈Az)
  (c:((56000-(orderCount k 3:ℤ)/40-((min 16800 (((WF-5242874+4*orderCount k 0+2*orderCount k 1)-428920)/5):ℕ):ℤ))-(orderCount k 3:ℤ)/3)<=G_val WF k Az+((Az.card-1476421:ℕ):ℤ)):
  acP (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) < ∑ i∈Az,2*depth (k i):=by
 have b (i:I):((2*depth (k i):ℕ):ℤ) =
   2232-174*charge (k i)+(if k i=3 then 876 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth]
 have d:((∑ i∈Az,2*depth (k i):ℕ):ℤ) =
   2232*(Az.card:ℤ)-174*(∑ i∈Az,charge (k i))+876*(orderCount k 3:ℤ):=by
  rw[Nat.cast_sum]
  simp only[b,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   Finset.sum_const,nsmul_eq_mul,<- Finset.mul_sum,uqT,urF k Az a,orderCount]
  ring
 have f:=uoZ (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) (by omega)
 rw[upq] at c
 omega
private lemma eBH(WF:ℕ)(g:WF<5872020)(k:I->ℕ)(Az:Finset I)
  (e:1476421<=Az.card)(f:WF-5242874+4*orderCount k 0+2*orderCount k 1<541200):
  G_val WF k Az<=306236:=by
 have b (i:I):(3:ℤ)-(if k i=0 then 4 else 0)-(if k i=1 then 2 else 0)<=charge (k i):=by
  unfold charge
  split_ifs<;>omega
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=>b i)
 simp only[Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,uqT] at h
 have a (j:ℕ):(Az.filter fun i=>k i=j).card<=orderCount k j:=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have c:=a 0
 have d:=a 1
 rw[upq]
 omega
lemma bOH(k:I->ℕ)(cap: ∀ i,k i<=3)
  (Az:Finset I)(a: ∀ i,k i=3->i∈Az)(b:I->ℕ)
  (c: ∀ i,UL (depth (k i)) (k i) 407<=b i):
  2232*(Az.card:ℤ)+233*(∑ i∈Az,charge (k i))+876*(orderCount k 3:ℤ) <=
   ∑ i∈Az,(b i:ℤ):=by
 have d (i:I):2232+233*charge (k i)+(if k i=3 then 876 else 0) <=
   (b i:ℤ):=by
  have h:(UL (depth (k i)) (k i) 407:ℤ)<=(b i:ℤ):=by
   exact_mod_cast c i
  have e:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth,UL] at h ⊢<;>exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=>d i)
 simp only[Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,<- Finset.mul_sum,
  uqT,urF k Az a] at h
 rw[orderCount,mul_comm 2232 (Az.card:ℤ),mul_comm 876]
 exact h
lemma bOw(WF v W:ℕ){a:ℕ}(c:WF<5872020)(d:v<=99880)
  (b:W<=acP (WF-5242874) v a+407*(WF-(wY-1))):
  W<=4510180796:=by
 change W<=acP (WF-5242874) v a+407*(WF-1048574) at b
 unfold acP at b
 omega
lemma arE(WF W:ℕ)(j:5242874<=WF)(h:WF<5872020)
  (k:I->ℕ)(Az:Finset I)(b:I->ℕ)
  (e:W<=acP (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)+407*(WF-(wY-1)))
  (a:1476421<=Az.card)(c:WF-5242874+4*orderCount k 0+2*orderCount k 1<541200)
  (d:2232*(Az.card:ℤ)+233*(∑ i∈Az,charge (k i))+876*(orderCount k 3:ℤ) <=
   ∑ i∈Az,(b i:ℤ)):
  (W:ℤ)-(∑ i∈Az,(b i:ℤ))+2*(1116:ℤ)*((Az.card:ℤ)-1476421) <=
   90000000:=by
 have g:=eBH WF h k Az a c
 rw[upq] at g
 have f:=uoZ (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) (by omega)
 change W<=_+407*(WF-1048574) at e
 omega
end
section
open Og (aax)
def agV(q:ℕ):aax:=⟨true,281,2047058327,141,406,427440,2887241609,(if q=1 then 4932202784 else 8421841941),0,0⟩
lemma u1f(q:ℕ)(a:q=1\/q=2):
  uhe.ail 1116 4123 4510180796 90000000 q
   (23000000*q) (199900000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
section
open ubi ubw ucq ucZ
open ucK ucz uck LA
open udD (G_val)
open ubx (linePow)
open KW MX
open Fa BCHKSSubstitutionVanish
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
lemma uo3{a b:I->K}{q:ℕ}(f:Model a b q)(i:I):
  f.k i<=3:=
 bg7.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
lemma hHb{d e:I->K}{q:ℕ}(f:Model d e q)
  (charge:uc1.charge f<299640)
  (a:ℕ)(m:orderCount f.k 0+orderCount f.k 1+a<=1797513+2*orderCount f.k 3):
  ∃ R:Finset I,R⊆udj.regular f/\R.card=a:=by
 have b:=ucg.aUN (Finset.univ:Finset I) f.k (uo3 f) (fun _=>1)
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryIRSProfile.card_index,mul_one] at b
 change 2097152=orderCount f.k 0+orderCount f.k 1+orderCount f.k 2+orderCount f.k 3 at b
 change (uc1.exceptions f).card+3*orderCount f.k 3<299640 at charge
 have c:(Finset.univ.filter fun i:I=>f.k i=2)⊆
   udj.regular f∪uc1.exceptions f:=by
  intro i l
  have g:=(Finset.mem_filter.mp l).2
  by_cases h:ueK.exceptional f i
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,g,h⟩)
  ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,g,h⟩)
 have j:orderCount f.k 2<=(udj.regular f).card+(uc1.exceptions f).card:=
  (Finset.card_le_card c).trans (Finset.card_union_le _ _)
 exact Finset.exists_subset_card_eq (show a<=(udj.regular f).card by omega)
lemma hQX{l n:I->K}{q:ℕ}(f:Model l n q)
  {c:ℕ}(R:Finset I)(S:R⊆udj.regular f)(y:R.card=c)
  (d:ℕ->ℕ)(s b J T o:ℕ)(hs:1<=s)(hT:mixed q f.F<=T)(hJ:2*(d 2+b)<=J+s)
  (G:
   let H:=mixed q f.F
   let W:=o+2*b*c
   let m:=fun i:I=>d (f.k i)+(if i∈R then b else 0)
   (∑ i,Fintype.card (FC (m i) s q T)) +
    c*(MY (d 2+b) s b J*(T+s*H+1)) +
    Fintype.card (Tg wY (W-f.WF) (s-1) q (T-H) (J-5)) <
   Fintype.card (Tg wY W s q T J) +
    ∑ i,Fintype.card (FC (m i-f.k i) (s-1) q (T-H))):
  ∃ (Q:BiPoly (Polynomial K))(E:Finset K),Q≠0/\Q.natDegree<=J+4*s /\
   E.card<=c*mixed q f.F /\
   (∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*mixed q f.F) /\
   tG Q wY<=o+s*(f.WF-(wY-1)) /\
   (∀ i,UL (d (f.k i)) (f.k i) s<=Da Q (BinaryIRSProfile.domain i) (linePow l n q i)) /\
   ∀ z∉E,∀ (P:K[X])(N:Finset I),P.natDegree<=wY->evalContact (ubu f.F z) P=0->
    (∀ i,i∈N↔P.eval (BinaryIRSProfile.domain i)=(linePow l n q i).eval z)->
    o<(∑ i∈N,2*d (f.k i))->triEval Q z P=0:=by
 let H:=mixed q f.F
 let W:=o+2*b*c
 let e:=fun i:I=>if i∈R then b else 0
 let m:=fun i:I=>d (f.k i)+e i
 let JB:=W/(wY-1)
 have x (r:R):f.k r.val=2:=(Finset.mem_filter.mp (S r.property)).2.1
 have O (r:R):GU (f.F.coeff 1) (BinaryIRSProfile.domain r.val)≠0:=
  (Finset.mem_filter.mp (S r.property)).2.2
 have p (r:R):m r.val=d 2+b:=by simp only[m,e,x,if_pos r.property]
 have t:Fintype.card ↥R=c:=(Fintype.card_coe R).trans y
 have B:(∑ r:R,Fintype.card (DG.acV (m r.val) s b J (T+s*H))) =
    c*(MY (d 2+b) s b J*(T+s*H+1)):=by
  simp only[p,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,t,
   DG.aUG (d 2+b) s b J (T+s*H) hJ (by omega),MY]
 have D:Fintype.card (akd Empty s JB T H Empty.elim)=0:=by
  simp only[akd,Fintype.card_sigma,Fintype.sum_empty]
 have C:Fintype.card (alu Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[alu,Fintype.card_sigma,Fintype.sum_empty]
 have A:
   (∑ i,Fintype.card (FC (m i) s q T)) +
    (∑ r:R,Fintype.card (DG.acV (m r.val) s b J (T+s*H))) +
    Fintype.card (akd Empty s JB T H Empty.elim) +
    Fintype.card (Tg wY (W-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-5)) <
   Fintype.card (Tg wY W s q T J) +
    (∑ i,Fintype.card (FC (m i-f.k i) (s-1) q (T-H))) +
    Fintype.card (alu Empty s JB T H Empty.elim Empty.elim):=by
  rw[D,C,f.fw,B,add_zero,add_zero]
  exact G
 obtain⟨u,v,proper,total,primary,regular,_⟩:=
  udj.interpolate (w:=wY) (W:=W) (WF:=f.WF)
   (s:=s) (q:=q) (T:=T) (H:=H) (J:=J) (JB:=JB)
   (by decide) hs hT (le_refl JB)
   BinaryIRSProfile.domain (linePow l n q) (ubx.ugF l n q)
   f.k m (fun r:R=>r.val) (Empty.elim:Empty->I) (fun _=>b) Empty.elim
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.degree f.ord f.exactOrd
   Empty.elim Empty.elim Empty.elim (fun r=>r.elim) (fun r=>r.elim)
   (fun r=>r.elim) (fun r=>r.elim) A
 have g:=udj.uq4 f.F (source q T u) s J
  (f.degree 0) f.quartic.le total
 have M (i:I)(hi:e i≠0):∃ r:R,r.val=i/\b=e i:=by
  have h:i∈R:=by by_contra hn;exact hi (if_neg hn)
  exact⟨⟨i,h⟩,rfl,by simp only[e,if_pos h]⟩
 obtain⟨Q,E,nonzero,degree,ecard,seed,aBS,order,root⟩:=
  urR
   (w:=wY) (W:=W) (WF:=f.WF) (s:=s) (q:=q) (T:=T) (H:=H)
   (J:=J) (by decide) hs
   BinaryIRSProfile.domain (linePow l n q)
   (fun r:R=>r.val) (Empty.elim:Empty->I)
   R b f.k m e (fun _=>b) Empty.elim Empty.elim
   (fun i hi=>⟨⟨i,hi⟩,rfl,rfl⟩) (fun i hi=>Or.inl (M i hi))
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.quartic f.ord
   x O u v proper g primary regular
   Empty.elim (fun r=>r.elim) (fun r=>r.elim)
 rw[t] at ecard
 refine⟨Q,E,nonzero,degree,ecard,seed,?_,?_,?_⟩
 ·rw[y] at aBS
  unfold W at aBS
  omega
 ·intro i
  have h:=order i
  by_cases hi:i∈R
  ·have ki:=x ⟨i,hi⟩
   change f.k i=2 at ki
   simp only[m,e,if_pos hi,ki,UL,show (2:ℕ)≠0 by decide,ite_false] at h ⊢
   omega
  ·simpa only[m,e,if_neg hi,add_zero] using h
 ·intro z hz P N pd V L wa
  apply root z hz P N pd V L
  have U (i:I):(if i∈N then 2*m i else 2*e i) =
     (if i∈N then 2*d (f.k i) else 0)+(if i∈R then 2*b else 0):=by
   unfold m e
   split_ifs<;>omega
  simp only[U,Finset.sum_add_distrib,<-Finset.sum_filter,Finset.filter_mem_eq_inter,
   Finset.univ_inter,Finset.sum_const,smul_eq_mul,y]
  unfold W
  rw[Nat.mul_comm c (2*b)]
  omega
structure bPa {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(Q:BiPoly (Polynomial K))(E:Finset K):Prop where
 exceptions:E.card<=63210000*q
 nonzero:Q≠0
 degree:Q.natDegree<=4123
 seed: ∀ j a,((Q.coeff j).coeff a).natDegree<=23000000*q
 aBS:tG Q wY <=
  acP (f.WF-5242874) (orderCount f.k 3) (f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)+407*(f.WF-(wY-1))
 order: ∀ i,UL (depth (f.k i)) (f.k i) 407 <=
  Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
 roots: ∀ (z:K),z∉E->∀ (P:K[X])(Az:Finset I),P.natDegree<=wY ->
  evalContact (ubu f.F z) P=0 ->
  (∀ i,i∈Az↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) ->
  1476421<=Az.card->(∀ i,f.k i=3->i∈Az) ->
  ((56000-(orderCount f.k 3:ℤ)/40-((min 16800 (((f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)-428920)/5):ℕ):ℤ))-(orderCount f.k 3:ℤ)/3)<=G_val f.WF f.k Az+((Az.card-1476421:ℕ):ℤ)->triEval Q z P=0
lemma capture{m n:I->K}{q:ℕ}(x:q=1\/q=2)
  (f:Model m n q)(u:5242874<=f.WF)(p:f.WF<5872020)(w:5242874<=f.WF)(h:f.WF<5872020)
  (height:mixed q f.F<=42*q)(charge:uc1.charge f<299640)
  (A:orderCount f.k 0+orderCount f.k 1<=300550)
  (b:428920+0*orderCount f.k 3 <=
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1):
  ∃ Q E,bPa f Q E:=by
 let H:=mixed q f.F
 let T:=22982906*q
 have v:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 obtain⟨R,sub,size⟩:=upB.hHb f charge 1496963 (by omega)
 have r (i:I)(p:i∈R):f.k i=2:=(Finset.mem_filter.mp (sub p)).2.1
 have c:=biK.u24 q H f.WF x height u w h f.k (uo3 f) b R size r
 obtain⟨Q,E,nonzero,degree,ecard,seed,aBS,order,root⟩:=
  upB.hQX f R sub size depth 407 52 2495 T
   (acP (f.WF-5242874) (orderCount f.k 3) (f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)) (by decide) v (by decide) c
 have g:T+407*H<=23000000*q:=by
  calc
   T+407*H<=T+407*(42*q):=Nat.add_le_add_left (Nat.mul_le_mul_left 407 height) _
   _=_:=by unfold T;ring
 refine⟨Q,E,?_⟩
 constructor
 ·omega
 ·exact nonzero
 ·exact degree.trans (by decide)
 ·exact fun j a=>(seed j a).trans g
 ·exact aBS
 ·exact order
 ·intro z y P t B s e l d o
  exact root z y P t B s e (a5z f.WF u p f.k (uo3 f) t l d o)
end
section
open ubi ubw ucq ucZ ucK
open udD (G_val)
open ubx (A ufs linePow udz)
open ucb
open Fa BCHKSSubstitutionVanish
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
lemma KT{c e:I->K}{q:ℕ}(w:q=1\/q=2)
  (f:Model c e q)(H:5242874<=f.WF)(v:f.WF<5872020)
  (height:mixed q f.F<=42*q)(charge:uc1.charge f<299640)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (o: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (s: ∀ z∈S,ufs c e (Az z))
  (L:5242874<=f.WF)(M:f.WF<5872020)
  (x:f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1<541200)
  (n:428920+0*orderCount f.k 3 <=
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)
  (u: ∀ z∈S,((56000-(orderCount f.k 3:ℤ)/40-((min 16800 (((f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)-428920)/5):ℕ):ℤ))-(orderCount f.k 3:ℤ)/3)<=G_val f.WF f.k (Az z)+(((Az z).card-1476421:ℕ):ℤ)):
  S.card<=200000000000000000*q:=by
 by_cases b:S.Nonempty
 ·obtain⟨z₀,hz₀⟩:=b
  let d (z:K)(hz:z∈S):Hz f z (P z) (Az z):=Classical.choice (o z hz)
  have r (z:K)(hz:z∈S):(P z).natDegree<=wY:=
   (d z hz).message ▸ (d z hz).D.hPdeg
  have y (z:K)(hz:z∈S):evalContact (ubu f.F z) (P z)=0:=by
   rw[<- (d z hz).message,<- (d z hz).aed]
   unfold lY.kA.F
   exact(d z hz).D.hFvan
  have m (z:K)(hz:z∈S):A<=(Az z).card:=
   (d z hz).fitSet ▸ (d z hz).D.hAz_card
  have l (z:K)(hz:z∈S)(i:I):
    i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=c i+z^q*e i:=by
   rw[<- (d z hz).fitSet,(d z hz).fullFits,(d z hz).message,(d z hz).received]
  have g (z:K)(hz:z∈S)(i:I)(h:f.k i=3):i∈Az z:=by
   rw[<- (d z hz).fitSet]
   exact(d z hz).forcedFits i ((d z hz).orders ▸ h)
  have N:orderCount f.k 3<=99880:=by
   change (uc1.exceptions f).card+3*orderCount f.k 3<299640 at charge
   omega
  have t:=uo3 f
  obtain⟨Q,E,cert⟩:=capture w f H v L M height charge (by omega) n
  have a (z:K)(hz:z∈S\E):z∈S:=(Finset.mem_sdiff.mp hz).1
  have C (z:K)(hm:z∈S\E):triEval Q z (P z)=0:=by
   have hz:=a z hm
   exact cert.roots z (Finset.mem_sdiff.mp hm).2 (P z) (Az z) (r z hz) (y z hz)
    (fun i=>by rw[udz];exact l z hz i) (m z hz) (g z hz) (u z hz)
  have j (z:K)(hz:z∈S):
    (tG Q wY:ℤ) -
     (∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow c e q i):ℤ)) +
     2*(1116:ℤ)*((Az z).card-(A:ℤ))<=90000000:=
   arE f.WF _ H v f.k (Az z) _ cert.aBS (m z hz) x (bOH f.k t (Az z) (g z hz) _ cert.order)
  have p:adN c e q (S\E) P Az (199900000000000000*q):=
   .lineOrder Q 1116 4123 (23000000*q) 4510180796 90000000 (agV q)
    (u1f q w) cert.nonzero cert.degree cert.seed
    (bOw f.WF _ _ v N cert.aBS) C (fun z hz=>j z (a z hz))
  have G:=p.card_le w (fun z hz=>r z (a z hz)) (fun z hz=>m z (a z hz))
   (fun z hz=>l z (a z hz)) (fun z hz=>s z (a z hz))
  have B:S.card<=(S\E).card+E.card:=Finset.card_le_card_sdiff_add_card
  have J:=cert.exceptions
  omega
 ·rw[Finset.not_nonempty_iff_eq_empty.mp b,Finset.card_empty]
  exact Nat.zero_le _
