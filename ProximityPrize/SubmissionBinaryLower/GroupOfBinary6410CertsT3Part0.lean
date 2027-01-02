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
open ubi ubw ucz Sf lK
open KW LG
open BE (jS)
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "I" => BinaryIRSProfile.Index
def depth(k:ℕ):ℕ:=
 if k=0 then 2874 else if k=1 then 2872 else if k=2 then 2870 else 3438
def acP(t v:ℕ):ℕ:=8475318667+1140*v-2*t
noncomputable def orderCount (k:I->ℕ)(j:ℕ):ℕ:=
 (Finset.univ.filter fun i=>k i=j).card
lemma uoZ(t v:ℕ)(a:t<=629145):
  (acP t v:ℤ)=8475318667-2*(t:ℤ)+1140*(v:ℤ):=by
 unfold acP
 rw[Nat.cast_sub (by omega)]
 push_cast
 ring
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
  rankKerD 2874 1260=8465400345/\tH 2874 1260=20055708958025:=
 oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuu:
  rankKerD 2872 1260=8452501018/\tH 2872 1260=20014090050747:=
 oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuv:
  rankKerD 2870 1260=8439611775/\tH 2870 1260=19972529065965:=
 oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuw:
  rankKerD 3438 1260=12505392411/\tH 3438 1260=34255890762933:=
 oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuH:
  rankKerD 2874 1259=8459965665/\tH 2874 1259=20039546813665:=
 oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuI:
  rankKerD 2871 1259=8440633914/\tH 2871 1259=19977189687525:=
 oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuJ:
  rankKerD 2868 1259=8421324834/\tH 2868 1259=19914962738267:=
 oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuK:
  rankKerD 3435 1259=12473513940/\tH 3435 1259=34139215730405:=
 oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private def LU(q T H k:ℕ):ℤ:=
 (rankKerD (depth k) 1260:ℤ)*((T:ℤ)+1)-q*tH (depth k) 1260 -
  ((rankKerD (depth k-k) 1259:ℤ)*((T:ℤ)-H+1) -
   q*tH (depth k-k) 1259)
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
  oN 1048575 1260 8082 1261 =
   ![795691,668380440,0,700846685682780,662475329641647795,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ctS:
  oN 1048575 1260 8082 8081 =
   ![9392301,40818849150,0,42801618999555030,232233442215410401995,0,0,0]:=by
 apply Iq 1048575 1260 8082 1261 3410 0 1260 0 1261 0 0 (by decide) _ _ u3A
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma u3B:
  oN 1048575 1260 8082 8082 =
   ![9393561,40829031210,0,42812295652326360,232319720246455519725,0,0,0]:=by
 rw[show (8082:ℕ)=8081+1 by decide,Xp,ctS]
 decide+kernel
private lemma Vi:
  ae3 1048575 1260 8082 =
   (9393561,40829031210,42812295652326360,232319720246455519725):=by
 rw[uj1,u3B];rfl
private lemma u1n:
  oN 1048575 1259 8077 1260 =
   ![794430,666791580,0,699180647602710,660376121660759595,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma cMM:
  oN 1048575 1259 8077 8076 =
   ![9379182,40736123244,0,42714874695225462,231618827282873484219,0,0,0]:=by
 apply Iq 1048575 1259 8077 1260 3408 0 1259 0 1260 0 0 (by decide) _ _ u1n
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma u1o:
  oN 1048575 1259 8077 8077 =
   ![9380441,40746290928,0,42725536273683851,231704930190503433783,0,0,0]:=by
 rw[show (8077:ℕ)=8076+1 by decide,Xp,cMM]
 decide+kernel
private lemma VA:
  ae3 1048575 1259 8077 =
   (9380441,40746290928,42725536273683851,231704930190503433783):=by
 rw[uj1,u1o];rfl
private def aHb(q T:ℕ)(W:ℤ):ℤ:=
 (W+1)*(((T:ℤ)+1)*9393561-q*40829031210) -
  (((T:ℤ)+1)*42812295652326360-q*232319720246455519725)
private def aG8(q T H:ℕ)(W WF:ℤ):ℤ:=
 (W-WF+2)*(((T:ℤ)-H+1)*9380441-q*40746290928) -
  (((T:ℤ)-H+1)*42725536273683851-q*231704930190503433783)
private def ay2(q H:ℕ)(W WF n₀ n₁ v:ℤ):ℤ:=
 let T:=25548374*q
 aHb q T W-aG8 q T H W WF-2*aJF q T H n₀ n₁ v
private lemma uuN(q:ℕ)(k:q=1\/q=2)(a:Bool)
  (t n₀ n₁ v:ℕ)(f:t<=629145)(e:327800<=t)(g:331064+2*v<=t+4*n₀+2*n₁):
  0 < ay2 q ((if a then 42 else 0)*q)
   (8475318667-2*(t:ℤ)+1140*(v:ℤ)) ((t:ℤ)+5242874) n₀ n₁ v:=by
 have b:(t:ℤ)<=629145:=by exact_mod_cast f
 have j:(327800:ℤ)<=(t:ℤ):=by exact_mod_cast e
 have h:331064+2*(v:ℤ)<=(t:ℤ)+4*(n₀:ℤ)+2*(n₁:ℤ):=by
  exact_mod_cast g
 have c:0<=(n₀:ℤ):=by positivity
 have d:0<=(n₁:ℤ):=by positivity
 have l:0<=(v:ℤ):=by positivity
 rcases k with rfl | rfl<;>cases a<;>
  norm_num[ay2,aHb,aG8,aJF,LU,depth,
   uut.1,uut.2,uuu.1,uuu.2,uuv.1,
   uuv.2,uuw.1,uuw.2,uuH.1,uuH.2,
   uuI.1,uuI.2,uuJ.1,uuJ.2,
   uuK.1,uuK.2]<;>
  linarith only[j,b,h,c,d,l]
private lemma u2O(q H:ℕ)(g:q=1\/q=2)(height:H<=42*q)
  (t n₀ n₁ v:ℕ)(j:t<=629145)(b:t<=629145)(a:327800<=t)(c:331064+2*v<=t+4*n₀+2*n₁):
  0 < ay2 q H (acP t v) (t+5242874:ℕ) n₀ n₁ v:=by
 let M:=fun H=>ay2 q H (acP t v) (t+5242874:ℕ) n₀ n₁ v
 have k:0<M 0:=by
  simpa only[M,uoZ t v j,Nat.cast_add,Nat.cast_ofNat,Bool.false_eq_true,
   ite_false,zero_mul] using uuN q g false t n₀ n₁ v b a c
 have l:0<M (42*q):=by
  simpa only[M,uoZ t v j,Nat.cast_add,Nat.cast_ofNat,ite_true] using
   uuN q g true t n₀ n₁ v b a c
 have m:(42*(q:ℤ))*M H =
   (42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  unfold M ay2 aHb aG8 aJF LU
  push_cast
  ring
 have d:0<=42*(q:ℤ)-H:=by omega
 have e:0<=(H:ℤ):=by positivity
 have o:0<42*(q:ℤ):=by omega
 have n:0<(42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  rcases(show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with h | h
  ·exact add_pos_of_nonneg_of_pos (mul_nonneg d k.le) (mul_pos h l)
  ·exact add_pos_of_pos_of_nonneg (mul_pos h k) (mul_nonneg e l.le)
 have f:0<(42*(q:ℤ))*M H:=by rw[m];exact n
 exact pos_of_mul_pos_right f o.le
private lemma upv(W q T:ℕ)(a:1048575*8081<=W)(r:q*8081<=T+1):
  (aay 1048575 W 1260 q T 8081 1:ℤ)=aHb q T W:=by
 have h:=ulF 1048575 W 1260 q T 8081 1 (by decide) (by decide) a r
 dsimp only at h
 rw[Vi] at h
 dsimp only at h
 zify at h
 unfold aHb
 linear_combination h
private lemma upn(W WF q T H:ℕ)(a:WF<=W)(b:H<=T)
  (c:1048575*8076<=W-WF)(r:q*8076<=T-H+1):
  (aay 1048575 (W-WF) 1259 q (T-H) 8076 2:ℤ) =
   aG8 q T H W WF:=by
 have h:=ulF 1048575 (W-WF) 1259 q (T-H) 8076 2
  (by decide) (by decide) c r
 dsimp only at h
 rw[VA] at h
 dsimp only at h
 zify [a,b] at h
 unfold aG8
 linear_combination h
lemma u24(q H WF:ℕ)(f:q=1\/q=2)(height:H<=42*q)
  (t:5242874<=WF)(y:5570674<=WF)(x:WF<5671794)(k:I->ℕ)(cap: ∀ i,k i<=3)
  (j:331064+2*orderCount k 3<=WF-5242874+4*orderCount k 0+2*orderCount k 1):
  let W:=acP (WF-5242874) (orderCount k 3)
  let T:=25548374*q
  (∑ i,Fintype.card (FC (depth (k i)) 1260 q T)) +
    Fintype.card (Tg wY (W-WF) 1259 q (T-H) 8076) <
   Fintype.card (Tg wY W 1260 q T 8081) +
    ∑ i,Fintype.card (FC (depth (k i)-k i) 1259 q (T-H)):=by
 dsimp only
 let W:=acP (WF-5242874) (orderCount k 3)
 let T:=25548374*q
 change (∑ i,Fintype.card (FC (depth (k i)) 1260 q T)) +
   Fintype.card (Tg wY (W-WF) 1259 q (T-H) 8076) <
  Fintype.card (Tg wY W 1260 q T 8081) +
   ∑ i,Fintype.card (FC (depth (k i)-k i) 1259 q (T-H))
 have r:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have g:1048575*8081<=W:=by dsimp[W,acP];omega
 have c:1048575*8076<=W-WF:=by dsimp[W,acP];omega
 have l:WF<=W:=by omega
 have p:q*8081<=T+1:=by unfold T;rcases f with rfl | rfl<;>decide
 have m:q*8076<=T-H+1:=by unfold T;rcases f with rfl | rfl<;>omega
 have e (i:I):
   LU q T H (k i) =
    (Fintype.card (FC (depth (k i)) 1260 q T):ℤ) -
     Fintype.card (FC (depth (k i)-k i) 1259 q (T-H)):=by
  have w:depth (k i)<=3438:=by unfold depth;split_ifs<;>decide
  have v:=Nat.sub_le (depth (k i)) (k i)
  have o:q*(1260+2*depth (k i))<=T+1:=by
   unfold T;rcases f with rfl | rfl<;>omega
  have n:q*(1259+2*(depth (k i)-k i))<=T-H+1:=by
   unfold T;rcases f with rfl | rfl<;>omega
  have a:=TB _ _ _ _ o
  have b:=TB _ _ _ _ n
  unfold LU
  zify [r] at a b
  linarith only[a,b]
 have u:=(uki 1048575 W 1260 q T 8081 (by decide) g).1
 have s:=(uki 1048575 (W-WF) 1259 q (T-H) 8076 (by decide) c).2
 have h:=u2O q H f height (WF-5242874) (orderCount k 0) (orderCount k 1)
  (orderCount k 3) (by omega) (by omega) (by omega) j
 rw[Nat.sub_add_cancel t] at h
 change 0 < ay2 q H W WF (orderCount k 0) (orderCount k 1) (orderCount k 3) at h
 have d:(aay 1048575 (W-WF) 1259 q (T-H) 8076 2:ℤ) +
   2*(∑ i,LU q T H (k i))<(aay 1048575 W 1260 q T 8081 1:ℤ):=by
  rw[upv W q T g p,upn W WF q T H l r c m,
   u2F q T H k cap]
  unfold ay2 at h
  dsimp only[T]
  linarith only[h]
 simp only[e,Finset.sum_sub_distrib,<- Nat.cast_sum] at d
 change (∑ i,Fintype.card (FC (depth (k i)) 1260 q T)) +
   Fintype.card (Tg 1048575 (W-WF) 1259 q (T-H) 8076) <
  Fintype.card (Tg 1048575 W 1260 q T 8081) +
   ∑ i,Fintype.card (FC (depth (k i)-k i) 1259 q (T-H))
 omega
end biK
end ProximityPrize.SubmissionBinaryLower.u53
end
namespace ProximityPrize.SubmissionBinaryLower.u53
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
lemma u2k(WF:ℕ)(m:5242874<=WF)(k:I->ℕ)(cap: ∀ i,k i<=3)
  (Az:Finset I)(l:1476421<=Az.card)(b: ∀ i,k i=3->i∈Az)
  (e:96101<=G_val WF k Az):
  331064+2*orderCount k 3<=WF-5242874+4*orderCount k 0+2*orderCount k 1:=by
 have d (i:I):charge (k i)=3-(if k i=0 then 4 else 0) -
   (if k i=1 then 2 else 0)+(if k i=3 then 2 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge]
 have c:(∑ i∈Az,charge (k i)) =
   3*(Az.card:ℤ)-4*((Az.filter fun i=>k i=0).card:ℤ) -
    2*((Az.filter fun i=>k i=1).card:ℤ)+2*(orderCount k 3:ℤ):=by
  simp only[d,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
   uqT,urF k Az b,orderCount]
  ring
 have a (j:ℕ):(Az.filter fun i=>k i=j).card<=orderCount k j:=by
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have f:=a 0
 have g:=a 1
 rw[upq,c] at e
 omega
lemma fu2(WF:ℕ)(m:5242874<=WF)(k:I->ℕ)(cap: ∀ i,k i<=3)
  (Az:Finset I)(l:1476421<=Az.card)(b: ∀ i,k i=3->i∈Az)
  (c:WF-5242874+4*orderCount k 0+2*orderCount k 1<428920):
  G_val WF k Az<=193956:=by
 have e (i:I):charge (k i)=3-(if k i=0 then 4 else 0) -
   (if k i=1 then 2 else 0)+(if k i=3 then 2 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge]
 have d:(∑ i∈Az,charge (k i)) =
   3*(Az.card:ℤ)-4*((Az.filter fun i=>k i=0).card:ℤ) -
    2*((Az.filter fun i=>k i=1).card:ℤ)+2*(orderCount k 3:ℤ):=by
  simp only[e,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
   uqT,urF k Az b,orderCount]
  ring
 have a (j:ℕ):(Az.filter fun i=>k i=j).card<=orderCount k j:=by
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have f:=a 0
 have g:=a 1
 rw[upq,d]
 omega
lemma a5z(WF:ℕ)(j:5242874<=WF)(g:WF<5872020)
  (k:I->ℕ)(cap: ∀ i,k i<=3)
  (Az:Finset I)(e:1476421<=Az.card)(a: ∀ i,k i=3->i∈Az)
  (c:96101<=G_val WF k Az):
  acP (WF-5242874) (orderCount k 3) < ∑ i∈Az,2*depth (k i):=by
 have b (i:I):((2*depth (k i):ℕ):ℤ) =
   5746-2*charge (k i)+(if k i=3 then 1140 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth]
 have d:((∑ i∈Az,2*depth (k i):ℕ):ℤ) =
   5746*(Az.card:ℤ)-2*(∑ i∈Az,charge (k i))+1140*(orderCount k 3:ℤ):=by
  rw[Nat.cast_sum]
  simp only[b,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   Finset.sum_const,nsmul_eq_mul,<- Finset.mul_sum,uqT,urF k Az a,orderCount]
  ring
 have f:=uoZ (WF-5242874) (orderCount k 3) (by omega)
 rw[upq] at c
 omega
lemma bOH(k:I->ℕ)(cap: ∀ i,k i<=3)
  (Az:Finset I)(a: ∀ i,k i=3->i∈Az)(b:I->ℕ)
  (c: ∀ i,UL (depth (k i)) (k i) 1260<=b i):
  5746*(Az.card:ℤ)+1258*(∑ i∈Az,charge (k i))+1140*(orderCount k 3:ℤ) <=
   ∑ i∈Az,(b i:ℤ):=by
 have d (i:I):5746+1258*charge (k i)+(if k i=3 then 1140 else 0) <=
   (b i:ℤ):=by
  have h:(UL (depth (k i)) (k i) 1260:ℤ)<=(b i:ℤ):=by
   exact_mod_cast c i
  have e:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth,UL] at h ⊢<;>exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=>d i)
 simp only[Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,<- Finset.mul_sum,
  uqT,urF k Az a] at h
 rw[orderCount,mul_comm 5746 (Az.card:ℤ),mul_comm 1140]
 exact h
lemma bOw(WF v W:ℕ)(b:WF<5872020)(c:v<=99880)
  (a:W<=acP (WF-5242874) v+1260*(WF-(wY-1))):
  W<=14665464277:=by
 change W<=acP (WF-5242874) v+1260*(WF-1048574) at a
 unfold acP at a
 omega
lemma arE(WF W:ℕ)(h:5242874<=WF)(g:WF<5872020)
  (k:I->ℕ)(Az:Finset I)(b:I->ℕ)
  (d:W<=acP (WF-5242874) (orderCount k 3)+1260*(WF-(wY-1)))
  (a:G_val WF k Az<=193956)
  (c:5746*(Az.card:ℤ)+1258*(∑ i∈Az,charge (k i))+1140*(orderCount k 3:ℤ) <=
   ∑ i∈Az,(b i:ℤ)):
  (W:ℤ)-(∑ i∈Az,(b i:ℤ))+2*(2873:ℤ)*((Az.card:ℤ)-1476421) <=
   244188849:=by
 have f:=a
 rw[upq] at f
 have e:=uoZ (WF-5242874) (orderCount k 3) (by omega)
 change W<=_+1260*(WF-1048574) at d
 omega
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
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
structure bPa {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(Q:BiPoly (Polynomial K)):Prop where
 nonzero:Q≠0
 degree:Q.natDegree<=13123
 seed: ∀ j a,((Q.coeff j).coeff a).natDegree<=25601294*q
 aBS:tG Q wY <=
  acP (f.WF-5242874) (orderCount f.k 3)+1260*(f.WF-(wY-1))
 order: ∀ i,UL (depth (f.k i)) (f.k i) 1260 <=
  Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
 roots: ∀ (z:K)(P:K[X])(Az:Finset I),P.natDegree<=wY ->
  evalContact (ubu f.F z) P=0 ->
  (∀ i,i∈Az↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) ->
  1476421<=Az.card->(∀ i,f.k i=3->i∈Az) ->
  96101<=G_val f.WF f.k Az->triEval Q z P=0
lemma capture{d e:I->K}{q:ℕ}(S:q=1\/q=2)
  (f:Model d e q)(L:5242874<=f.WF)(O:f.WF<5872020)(R:5570674<=f.WF)(y:f.WF<5671794)
  (height:mixed q f.F<=42*q)
  (g:331064+2*orderCount f.k 3 <=
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1):
  ∃ Q,bPa f Q:=by
 let H:=mixed q f.F
 let T:=25548374*q
 let W:=acP (f.WF-5242874) (orderCount f.k 3)
 let m:=fun i=>depth (f.k i)
 let JB:=W/(wY-1)
 have M:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have c:=biK.u24 q H f.WF S height L R y f.k (uo3 f) g
 change (∑ i,Fintype.card (FC (m i) 1260 q T)) +
   Fintype.card (Tg wY (W-f.WF) 1259 q (T-H) 8076) <
  Fintype.card (Tg wY W 1260 q T 8081) +
   ∑ i,Fintype.card (FC (m i-f.k i) 1259 q (T-H)) at c
 have o:Fintype.card (akd Empty 1260 JB T H Empty.elim)=0:=by
  simp only[akd,Fintype.card_sigma,Fintype.sum_empty]
 have n:
   Fintype.card (alu Empty 1260 JB T H Empty.elim Empty.elim)=0:=by
  simp only[alu,Fintype.card_sigma,Fintype.sum_empty]
 have l:
   (∑ i,Fintype.card (FC (m i) 1260 q T)) +
    (∑ r:Empty,Fintype.card (DG.acV (m (r.elim:I))
     1260 (r.elim:ℕ) 8081 (T+1260*H))) +
    Fintype.card (akd Empty 1260 JB T H Empty.elim) +
    Fintype.card (Tg wY (W-wdeg wY f.F) 1259 q (T-mixed q f.F) 8076) <
   Fintype.card (Tg wY W 1260 q T 8081) +
    (∑ i,Fintype.card (FC (m i-f.k i) 1259 q (T-H))) +
    Fintype.card (alu Empty 1260 JB T H Empty.elim Empty.elim):=by
  rw[o,n,f.fw]
  simpa only[Finset.sum_empty,Finset.univ_eq_empty,add_zero] using c
 obtain⟨u,v,proper,total,primary,regular,_⟩:=
  udj.interpolate (w:=wY) (W:=W) (WF:=f.WF)
   (s:=1260) (q:=q) (T:=T) (H:=H) (J:=8081) (JB:=JB)
   (by decide) (by decide) M (le_refl JB)
   BinaryIRSProfile.domain (linePow d e q) (ubx.ugF d e q)
   f.k m (Empty.elim:Empty->I) (Empty.elim:Empty->I) Empty.elim Empty.elim
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.degree f.ord f.exactOrd
   Empty.elim Empty.elim Empty.elim (fun r=>r.elim) (fun r=>r.elim)
   (fun r=>r.elim) (fun r=>r.elim) l
 have b:=udj.uq4 f.F (source q T u) 1260 8081
  (f.degree 0) f.quartic.le total
 obtain⟨Q,E,nonzero,degree,ecard,seed,aBS,order,root⟩:=
  urR
   (w:=wY) (W:=W) (WF:=f.WF) (s:=1260) (q:=q) (T:=T) (H:=H)
   (J:=8081) (by decide) (by decide)
   BinaryIRSProfile.domain (linePow d e q)
   (Empty.elim:Empty->I) (Empty.elim:Empty->I)
   ∅ 0 f.k m (fun _=>0) Empty.elim Empty.elim Empty.elim
   (fun _ h=>(Finset.notMem_empty _ h).elim) (fun _ h=>(h rfl).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.quartic f.ord
   (fun r=>r.elim) (fun r=>r.elim) u v proper b primary regular
   Empty.elim (fun r=>r.elim) (fun r=>r.elim)
 have N:E = ∅ :=by
  apply Finset.card_eq_zero.mp
  simpa only[Fintype.card_empty,zero_mul,nonpos_iff_eq_zero] using ecard
 have x:T+1260*H<=25601294*q:=by
  calc
   T+1260*H<=T+1260*(42*q):=Nat.add_le_add_left (Nat.mul_le_mul_left 1260 height) _
   _=_:=by unfold T;ring
 refine⟨Q, ?_⟩
 constructor
 ·exact nonzero
 ·exact degree.trans (by decide)
 ·exact fun j a=>(seed j a).trans x
 ·simpa only[Nat.mul_zero,zero_mul,Nat.add_zero] using aBS
 ·intro i
  simpa only[Finset.notMem_empty,ite_false,Nat.add_zero] using order i
 ·intro z P G U D t B p C
  have A:=a5z f.WF L O f.k (uo3 f) G B p C
  apply root z (by simp[N]) P G U D t
  simp only[Nat.mul_zero]
  rw[<- Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  exact A
end
section
open Og (aax)
def agV(q:ℕ):aax:=⟨true,759,2062823235,455,201,427645,7802980043,(if q=1 then 9863706126 else 15826998779),0,0⟩
lemma u1f(q:ℕ)(a:q=1\/q=2):
  uhe.ail 2873 13123 14665464277 244188849 q
   (25601294*q) (200000000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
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
lemma KT{c e:I->K}{q:ℕ}(x:q=1\/q=2)
  (f:Model c e q)(u:5242874<=f.WF)(w:f.WF<5872020)
  (height:mixed q f.F<=42*q)(charge:uc1.charge f<299640)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (o: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (v: ∀ z∈S,ufs c e (Az z))
  (C:5570674<=f.WF)(G:f.WF<5872020)
  (l:f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1<428920)
  (t: ∀ z∈S,96101<=G_val f.WF f.k (Az z)):
  S.card<=200000000000000000*q:=by
 by_cases b:S.Nonempty
 ·obtain⟨z₀,hz₀⟩:=b
  let d (z:K)(hz:z∈S):Hz f z (P z) (Az z):=Classical.choice (o z hz)
  have s (z:K)(hz:z∈S):(P z).natDegree<=wY:=
   (d z hz).message ▸ (d z hz).D.hPdeg
  have y (z:K)(hz:z∈S):evalContact (ubu f.F z) (P z)=0:=by
   rw[<- (d z hz).message,<- (d z hz).aed]
   unfold lY.kA.F
   exact(d z hz).D.hFvan
  have g (z:K)(hz:z∈S):A<=(Az z).card:=
   (d z hz).fitSet ▸ (d z hz).D.hAz_card
  have m (z:K)(hz:z∈S)(i:I):
    i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=c i+z^q*e i:=by
   rw[<- (d z hz).fitSet,(d z hz).fullFits,(d z hz).message,(d z hz).received]
  have a (z:K)(hz:z∈S)(i:I)(h:f.k i=3):i∈Az z:=by
   rw[<- (d z hz).fitSet]
   exact(d z hz).forcedFits i ((d z hz).orders ▸ h)
  have E:orderCount f.k 3<=99880:=by
   change (uc1.exceptions f).card+3*orderCount f.k 3<299640 at charge
   omega
  have r:=uo3 f
  have n:=u2k f.WF u f.k r (Az z₀) (g z₀ hz₀) (a z₀ hz₀) (t z₀ hz₀)
  obtain⟨Q,cert⟩:=capture x f u w C (by omega) height n
  have B (z:K)(hz:z∈S):triEval Q z (P z)=0:=
   cert.roots z (P z) (Az z) (s z hz) (y z hz)
    (fun i=>by rw[udz];exact m z hz i) (g z hz) (a z hz) (t z hz)
  have j (z:K)(hz:z∈S):
    (tG Q wY:ℤ) -
     (∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow c e q i):ℤ)) +
     2*(2873:ℤ)*((Az z).card-(A:ℤ))<=244188849:=
   arE f.WF _ u w f.k (Az z) _ cert.aBS
    (fu2 f.WF u f.k r (Az z) (g z hz) (a z hz) l) (bOH f.k r (Az z) (a z hz) _ cert.order)
  have p:adN c e q S P Az (200000000000000000*q):=
   .lineOrder Q 2873 13123 (25601294*q) 14665464277 244188849 (agV q)
    (u1f q x) cert.nonzero cert.degree cert.seed
    (bOw f.WF _ _ w E cert.aBS) B j
  exact p.card_le x s g m v
 ·rw[Finset.not_nonempty_iff_eq_empty.mp b,Finset.card_empty]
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
open Fa BCHKSSubstitutionVanish
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
lemma KT{c d:I->K}{q:ℕ}(m:q=1\/q=2)
  (f:Model c d q)(j:5242874<=f.WF)(l:f.WF<5872020)
  (height:mixed q f.F<=42*q)(charge:uc1.charge f<299640)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (b: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (e: ∀ z∈S,ufs c d (Az z))
  (a:f.WF-5242874+4*ul9.orderCount f.k 0+2*ul9.orderCount f.k 1<428920)
  (g: ∀ z∈S,(if ul9.shortBand f.WF f.k then 86001 else 96101)<=G_val f.WF f.k (Az z)):
  S.card<=200000000000000000*q:=by
 by_cases h:ul9.shortBand f.WF f.k
 ·exact ul9.KT m f j l height charge S P Az b e j h a (by simpa only[if_pos h] using g)
 by_cases n:f.WF<5570674
 ·exact uwQ.KT m f j l height charge S P Az b e (by omega) (by omega) a (by simpa only[if_neg h] using g)
 exact u53.KT m f j l height charge S P Az b e (by omega) (by omega) a (by simpa only[if_neg h] using g)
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
private lemma iI6{F:ContactPoly (Polynomial K)}
  (d:Irreducible F)(c:F.natDegree=1)
  (b:(F.coeff 1).natDegree=4)
  (g:(wdeg wY F:ℚ)/(wY:ℚ)<28/5):
  5242874<=wdeg wY F/\wdeg wY F<5872020:=by
 have a:F.coeff 1≠0:=by
  rw[<- c,Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr d.ne_zero
 have h:utP.agy wY (F.coeff 1)+(wY-1)<=wdeg wY F:=by
  simpa only[one_mul] using uxR (le_rfl:wdeg wY F<=wdeg wY F) 1 a
 have k:=uu2 wY (F.coeff 1) a
 rw[b] at k
 have j:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
 have e:(wdeg wY F:ℚ)*5<28*(wY:ℚ):=by
  have:=(div_lt_div_iff₀ j (by norm_num:(0:ℚ)<5)).mp g
  linarith
 have f:wdeg wY F*5<28*wY:=by exact_mod_cast e
 have l:wY=1048575:=rfl
 rw[l] at h k f ⊢
 omega
private lemma mkI(G:JetStabilizedPricing)
  {s t:I->K}{q:ℕ}(E:q=1\/q=2)
  (f:Model s t q)(x:wYZ q f.F<=1902)(J:5242874<=f.WF)
  (H:f.WF<5872020)(height:mixed q f.F<=42*q)
  (charge:uc1.charge f<299640)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<=wY)
  (N: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (w: ∀ z∈S,A<=(Az z).card)
  (p: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=s i+z^q*t i)
  (r: ∀ z∈S,ufs s t (Az z)):
  S.card<=6_140_000_000_000_000_000*q:=by
 classical
 obtain⟨afx,Di,native⟩:=
  hRm E f J H.le x (by omega) S P Az deg N w p
 let j:=S \ afx
 let o:Prop:=541200<=f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1
 let e:Prop:=428920<=f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1
 let d:ℤ:=if e then ((if o then (44400-((min 8300 (3*((f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1)-541200)/10):ℕ):ℤ)-(ucg.count f.k 3:ℤ)/204) else (56000-(ucg.count f.k 3:ℤ)/40-((min 16800 (((f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1)-428920)/5):ℕ):ℤ)))-(ucg.count f.k 3:ℤ)/3) else (if ul9.shortBand f.WF f.k then 86001 else 96101)
 have V:d<=(if ul9.shortBand f.WF f.k then 86001 else 96101):=by
  unfold d
  by_cases u:e
  ·rw[if_pos u]
   have B (a b c:ℕ):
     (if o then (44400-(a:ℤ)-(c:ℤ)/204) else (56000-(c:ℤ)/40-(b:ℤ)))-(c:ℤ)/3<=56000:=by
    split<;>omega
   refine le_trans (B _ _ _) ?_
   split<;>decide
  ·rw[if_neg u]
 let h:=j.filter fun z=>d<=G_val f.WF f.k (Az z)+(if e then (((Az z).card-1476421:ℕ):ℤ) else 0)
 let m:=j.filter fun z=>G_val f.WF f.k (Az z)+(if e then (((Az z).card-1476421:ℕ):ℤ) else 0)<d
 have v:h.card<=200_000_000_000_000_000*q:=by
  by_cases u:e
  ·by_cases L:o
   ·have l:541200+0*usg.orderCount f.k 3 <=
      f.WF-5242874+4*usg.orderCount f.k 0+2*usg.orderCount f.k 1:=by
     simpa only[o,ucg.count,usg.orderCount,zero_mul,Nat.add_zero] using L
    exact(usg.KT E f J H height charge h P Az
     (fun z g=>native z (Finset.mem_filter.mp g).1)
     (fun z g=>r z (Finset.mem_sdiff.mp (Finset.mem_filter.mp g).1).1)
     (by omega) (by omega) l (fun z g=>by simpa only[d,if_pos u,if_pos L,show usg.orderCount=ucg.count from rfl] using (Finset.mem_filter.mp g).2)).trans (Nat.mul_le_mul_right q (by decide))
   ·have l:428920+0*upB.orderCount f.k 3 <=
      f.WF-5242874+4*upB.orderCount f.k 0+2*upB.orderCount f.k 1:=by
     simpa only[e,ucg.count,upB.orderCount,zero_mul,Nat.add_zero] using u
    exact(upB.KT E f J H height charge h P Az
     (fun z g=>native z (Finset.mem_filter.mp g).1)
     (fun z g=>r z (Finset.mem_sdiff.mp (Finset.mem_filter.mp g).1).1)
     (by omega) (by omega) (by have z:=lt_of_not_ge L;change _<541200 at z;unfold upB.orderCount;unfold ucg.count at z;omega) l (fun z g=>by simpa only[d,if_pos u,if_neg L,show upB.orderCount=ucg.count from rfl] using (Finset.mem_filter.mp g).2)).trans (Nat.mul_le_mul_right q (by decide))
  exact uAQV.KT E f J H height charge h P Az
    (fun z g=>native z (Finset.mem_filter.mp g).1)
    (fun z g=>r z (Finset.mem_sdiff.mp (Finset.mem_filter.mp g).1).1)
    (by have z:=lt_of_not_ge u;change _<428920 at z;unfold ul9.orderCount;unfold ucg.count at z;omega) (fun z g=>by simpa only[d,if_neg u,add_zero] using (Finset.mem_filter.mp g).2)
 have n {z:K}(g:z∈m):z∈S:=
  (Finset.mem_sdiff.mp (Finset.mem_filter.mp g).1).1
 have y:m.card<=5_940_000_000_000_000_000*q-500_000_000*q:=
  lkF E
   (l6d G E f J H x height charge m P Az
    (fun z g=>native z (Finset.mem_filter.mp g).1) (fun z g=>r z (n g))
    (fun z g=>by
     have Q:=lt_of_lt_of_le (Finset.mem_filter.mp g).2 V
     have O:0<=(if e then (((Az z).card-1476421:ℕ):ℤ) else 0):=by split<;>positivity
     exact lt_of_le_of_lt (le_add_of_nonneg_right O) Q)
    (fun u z g=>by
     have M:e:=u
     simpa only[d,if_pos M,o] using (Finset.mem_filter.mp g).2))
   (fun z g=>deg z (n g)) (fun z g=>w z (n g))
   (fun z g=>p z (n g)) (fun z g=>r z (n g))
 have C:S⊆afx∪(h∪m):=by
  intro z g
  by_cases T:z∈afx
  ·exact Finset.mem_union_left _ T
  ·have U:z∈j:=Finset.mem_sdiff.mpr ⟨g,T⟩
   apply Finset.mem_union_right
   rcases lt_or_ge (G_val f.WF f.k (Az z)+(if e then (((Az z).card-1476421:ℕ):ℤ) else 0)) d with D | D
   ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨U,D⟩)
   ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨U,D⟩)
 have R:=(Finset.card_le_card C).trans
  ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le h m) _))
 omega
private lemma lW2(p:JetStabilizedPricing)
  {h j:I->K}{q:ℕ}(r:q=1\/q=2)
  (f:Model h j q)(d:wYZ q f.F<=1902)(s:5242874<=f.WF)(o:f.WF<5872020)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<=wY)
  (g: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (b: ∀ z∈S,A<=(Az z).card)
  (a: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=h i+z^q*j i)
  (k: ∀ z∈S,ufs h j (Az z)):
  S.card<=6_140_000_000_000_000_000*q:=by
 have c z u i o:=(a z u i).mp o
 by_cases n:126*q+1<=mixed q f.F
 ·have e:=fmf.lXl r f d s o.le n
   S P Az deg b c g k
  omega
 by_cases m:40*q+1<=mixed q f.F
 ·rcases mGM f s o.le d (by omega) S P Az deg g b a with t | l
  ·rcases r with rfl|rfl<;>omega
  have e:=fmf.lXm r f d s o.le
   m l S P Az deg b c g k
  omega
 rcases ujq.lY3 r f (by omega) S P Az deg g b a k with
  e | twiceCharge
 ·omega
 have charge:uc1.charge f<299640:=by
  unfold uc1.charge ujq.twiceCharge at *
  omega
 exact mkI p r f d s o (by omega) charge S P Az deg g b a k
lemma uCS8(t:ucb.JetStabilizedPricing):
  uACw.dt7 6_140_000_000_000_000_000 12_280_000_000_000_000_000:=by
 classical
 intro c d q y F n invariant slope G _ E S P z u w o g r
 let W:=wdeg wY F
 obtain⟨fc,hF_eq,_⟩:=
  (upr (wY:=wY) (W:=W) (s:=1) (by decide) F).mp
   ⟨invariant,slope.le,le_rfl⟩
 by_cases l:(F.coeff 1).natDegree=4/\(F.coeff 0).natDegree<=5/\(W:ℚ)/wY<28/5
 ·obtain⟨hquart,hdeg0,hlt⟩:=l
  have⟨hlo,hhi⟩:=iI6 n slope hquart hlt
  have e: ∀ j,(F.coeff j).natDegree<=5:=by
   intro j
   rcases(show j=0\/j=1\/2<=j by omega) with rfl | rfl | D
   ·exact hdeg0
   ·omega
   ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega:F.natDegree<j)];simp
  let p (i:I):LocalPoly (Polynomial K):=
   ucz.localized (BinaryIRSProfile.domain i) (linePow c d q i) fc
  have a (i:I):p i≠0:=
   ukB.u4m (Polynomial.C (BinaryIRSProfile.domain i)) (linePow c d q i) fc
    (hF_eq ▸ n.ne_zero)
  let k (i:I):ℕ:=ukB.exactTwOrd (p i)
  let f:Model c d q:={
   WF:=W
   fc:=fc
   F:=F
   eq:=hF_eq
   fw:=rfl
   qz:=E.trans (by decide)
   slope:=slope
   invariant:=invariant
   irreducible:=n
   lifted:=uzn.u7W n (by omega)
   degree:=e
   quartic:=hquart
   k:=k
   ord:=fun i=>ukB.u5r (a i)
   exactOrd:=fun i=>ukB.uyc (a i)
   lower:=(by decide:wY-1<=5242874).trans hlo
  }
  have b:S.card<=6_140_000_000_000_000_000*q:=
   lW2 t y f (f.qz.trans (by decide)) hlo hhi S P z u w o g r
  have B:(S.card:ℚ)<=((6_140_000_000_000_000_000*q:ℕ):ℚ):=by exact_mod_cast b
  rcases y with rfl | rfl<;>(simp only[↓reduceIte,show (2:ℕ)≠1 by decide];norm_num at B ⊢;linarith)
 ·have m:(W:ℚ)/(wY:ℚ)<=uxT.cMax:=by
   rw[div_le_iff₀ (by decide:(0:ℚ)<wY)]
   have v:W<=20751299:=by omega
   have h:(W:ℚ)<=20751299:=by exact_mod_cast v
   norm_num[wY,uxT.cMax]
   linarith
  have x:wYZ q F<=468:=by omega
  have A:=uxT.mGb (D_ZF:=468) c d y m le_rfl fc
   (hF_eq ▸ uzn.u7W n (by omega))
   (hF_eq ▸ slope) (by rw[<- hF_eq]) (hF_eq ▸ x) S P z u (hF_eq ▸ w) o g r (hF_eq ▸ l)
  rcases y with rfl | rfl<;>(simp only[↓reduceIte,show (2:ℕ)≠1 by decide];exact A.trans (by norm_num))
