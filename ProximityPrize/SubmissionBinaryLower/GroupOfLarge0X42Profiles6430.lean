import ProximityPrize.SubmissionBinaryLower.PointExtension68
import ProximityPrize.SubmissionBinaryLower.BetaInfinity48
import ProximityPrize.SubmissionBinaryLower.WindowCharge48
import ProximityPrize.SubmissionBinaryLower.Z45OuterExteriorJetCap1_6430
set_option Elab.async false
set_option linter.all false
section UnitGroupOfLarge0X42Profiles6430
section
section
namespace ProximityPrize.SubmissionBinaryLower.ul9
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
 if k=0 then 6825 else if k=1 then 5089 else if k=2 then 3353 else 1778
def acP(t v:ℕ):ℕ:=10458072729+322*v-1736*t
noncomputable def orderCount (k:I->ℕ)(j:ℕ):ℕ:=
 (Finset.univ.filter fun i=>k i=j).card
def shortBand(WF:ℕ)(k:I->ℕ):Prop:=
 WF<5563359/\1000*(WF-5242874)+1300*(2*orderCount k 0+orderCount k 1)<=320796000+1197*orderCount k 3
lemma uoZ(t v:ℕ)(a:t<=629145):
  (acP t v:ℤ)=10458072729-1736*(t:ℤ)+322*(v:ℤ):=by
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
  rankKerD 6825 1734=71408412095/\tH 6825 1734=367999642864960:=
 oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuu:
  rankKerD 5089 1734=38142620235/\tH 5089 1734=152782302109480:=
 oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuv:
  rankKerD 3353 1734=15331339799/\tH 3353 1734=43970978627472:=
 oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuw:
  rankKerD 1778 1734=3680735624/\tH 1778 1734=6878404352247:=
 oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuH:
  rankKerD 6825 1733=71372156684/\tH 6825 1733=367786821741526:=
 oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuI:
  rankKerD 5088 1733=38107897988/\tH 5088 1733=152603790874495:=
 oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuJ:
  rankKerD 3351 1733=15304164215/\tH 3351 1733=43867061623912:=
 oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuK:
  rankKerD 1775 1733=3665178059/\tH 1775 1733=6840957074176:=
 oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma ekQ:
  rankKerD 3535 1734=17232279840/\tH 3535 1734=51461618050830:=
 oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma ekP:
  rankKerD 3533 1733=17202904058/\tH 3533 1733=51344692224170:=
 oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private def a5S(q T H d k:ℕ):ℤ:=
 (rankKerD d 1734:ℤ)*((T:ℤ)+1)-q*tH d 1734 -
  ((rankKerD (d-k) 1733:ℤ)*((T:ℤ)-H+1)-q*tH (d-k) 1733)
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
  oN 1048575 1734 9964 1735 =
   ![1505980,1740912880,0,1825476852689560,2374489016135945170,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma ctS:
  oN 1048575 1734 9964 9963 =
   ![15777446,85207583838,0,89346528982680226,598667216863653341008,0,0,0]:=by
 apply Iq 1048575 1734 9964 1735 4114 0 1734 0 1735 0 0 (by decide) _ _ u3A
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma u3B:
  oN 1048575 1734 9964 9964 =
   ![15779180,85224859680,0,89364643997202865,598847696753342393365,0,0,0]:=by
 rw[show (9964:ℕ)=9963+1 by decide,Xp,ctS]
 decide+kernel
private lemma Vi:
  ae3 1048575 1734 9964 =
   (15779180,85224859680,89364643997202865,598847696753342393365):=by
 rw[uj1,u3B];rfl
private lemma u1n:
  oN 1048575 1733 9959 1734 =
   ![1504245,1737904390,0,1822322226792055,2369018894829671500,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma cMM:
  oN 1048575 1733 9959 9958 =
   ![15760549,85073131478,0,89205545621067287,597421832475805013708,0,0,0]:=by
 apply Iq 1048575 1733 9959 1734 4112 0 1733 0 1734 0 0 (by decide) _ _ u1n
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma u1o:
  oN 1048575 1733 9959 9959 =
   ![15762282,85090388692,0,89223641102736559,597602027282267624284,0,0,0]:=by
 rw[show (9959:ℕ)=9958+1 by decide,Xp,cMM]
 decide+kernel
private lemma VA:
  ae3 1048575 1733 9959 =
   (15762282,85090388692,89223641102736559,597602027282267624284):=by
 rw[uj1,u1o];rfl
private def aHb(q T:ℕ)(W:ℤ):ℤ:=
 (W+1)*(((T:ℤ)+1)*15779180-q*85224859680) -
  (((T:ℤ)+1)*89364643997202865-q*598847696753342393365)
private def aG8(q T H:ℕ)(W WF:ℤ):ℤ:=
 (W-WF+2)*(((T:ℤ)-H+1)*15762282-q*85090388692) -
  (((T:ℤ)-H+1)*89223641102736559-q*597602027282267624284)
private def ay2(q H:ℕ)(W WF n₀ n₁ v:ℤ):ℤ:=
 let T:=41770428*q
 aHb q T (W+546123032)-aG8 q T H (W+546123032) WF -
  2*(aJF q T H n₀ n₁ v+1500338*
   (a5S q T H 3535 2-LU q T H 2+875238*((T:ℤ)+1734*H+1)))
private lemma nVj{t x y v:ℕ}
  (b:1000*t+1300*(2*x+y)<=320796000+1197*v)
  (c:320964+2*v<=t+4*x+2*y):t<=320484:=by
 have a:350*t+103*v<=112169400:=by omega
 omega
private lemma uuN(q:ℕ)(l:q=1\/q=2)(a:Bool)
  (t n₀ n₁ v:ℕ)(g:t<=320484)(e:0<=t)(f:1000*t+1300*(2*n₀+n₁)<=320796000+1197*v)
  (h:320964+2*v<=t+4*n₀+2*n₁):
  0 < ay2 q ((if a then 42 else 0)*q)
   (10458072729-1736*(t:ℤ)+322*(v:ℤ)) ((t:ℤ)+5242874) n₀ n₁ v:=by
 have b:(t:ℤ)<=320484:=by exact_mod_cast g
 have k:(0:ℤ)<=(t:ℤ):=by exact_mod_cast e
 have j:320964+2*(v:ℤ)<=(t:ℤ)+4*(n₀:ℤ)+2*(n₁:ℤ):=by
  exact_mod_cast h
 have c:0<=(n₀:ℤ):=by positivity
 have d:0<=(n₁:ℤ):=by positivity
 have m:0<=(v:ℤ):=by positivity
 have n:1000*(t:ℤ)+1300*(2*(n₀:ℤ)+(n₁:ℤ))<=320796000+1197*(v:ℤ):=by exact_mod_cast f
 rcases l with rfl | rfl<;>cases a<;>
  norm_num[ay2,aHb,aG8,aJF,LU,a5S,depth,
   ekQ.1,ekQ.2,ekP.1,ekP.2,
   uut.1,uut.2,uuu.1,uuu.2,uuv.1,
   uuv.2,uuw.1,uuw.2,uuH.1,uuH.2,
   uuI.1,uuI.2,uuJ.1,uuJ.2,
   uuK.1,uuK.2]<;>
  linarith only[k,b,j,c,d,m,n]
private lemma u2O(q H:ℕ)(j:q=1\/q=2)(height:H<=42*q)
  (t n₀ n₁ v:ℕ)(l:t<=629145)(c:t<=320484)(a:0<=t)(b:1000*t+1300*(2*n₀+n₁)<=320796000+1197*v)
  (e:320964+2*v<=t+4*n₀+2*n₁):
  0 < ay2 q H (acP t v) (t+5242874:ℕ) n₀ n₁ v:=by
 let M:=fun H=>ay2 q H (acP t v) (t+5242874:ℕ) n₀ n₁ v
 have m:0<M 0:=by
  simpa only[M,uoZ t v l,Nat.cast_add,Nat.cast_ofNat,Bool.false_eq_true,
   ite_false,zero_mul] using uuN q j false t n₀ n₁ v c a b e
 have n:0<M (42*q):=by
  simpa only[M,uoZ t v l,Nat.cast_add,Nat.cast_ofNat,ite_true] using
   uuN q j true t n₀ n₁ v c a b e
 have o:(42*(q:ℤ))*M H =
   (42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  unfold M ay2 aHb aG8 aJF LU a5S
  push_cast
  ring
 have d:0<=42*(q:ℤ)-H:=by clear*-height;omega
 have f:0<=(H:ℤ):=by positivity
 have k:0<42*(q:ℤ):=by clear*-j;omega
 have p:0<(42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  rcases(show 0<(H:ℤ)\/0<42*(q:ℤ)-H by clear*-height d k;omega) with h | h
  ·exact add_pos_of_nonneg_of_pos (mul_nonneg d m.le) (mul_pos h n)
  ·exact add_pos_of_pos_of_nonneg (mul_pos h m) (mul_nonneg f n.le)
 have g:0<(42*(q:ℤ))*M H:=by rw[o];exact p
 exact pos_of_mul_pos_right g k.le
private lemma upv(W q T:ℕ)(a:1048575*9963<=W)(r:q*9963<=T+1):
  (aay 1048575 W 1734 q T 9963 1:ℤ)=aHb q T W:=by
 have h:=ulF 1048575 W 1734 q T 9963 1 (by decide) (by decide) a r
 dsimp only at h
 rw[Vi] at h
 dsimp only at h
 zify at h
 unfold aHb
 linear_combination h
private lemma upn(W WF q T H:ℕ)(a:WF<=W)(b:H<=T)
  (c:1048575*9958<=W-WF)(r:q*9958<=T-H+1):
  (aay 1048575 (W-WF) 1733 q (T-H) 9958 2:ℤ) =
   aG8 q T H W WF:=by
 have h:=ulF 1048575 (W-WF) 1733 q (T-H) 9958 2
  (by decide) (by decide) c r
 dsimp only at h
 rw[VA] at h
 dsimp only at h
 zify [a,b] at h
 unfold aG8
 linear_combination h
lemma u24(q H WF:ℕ)(o:q=1\/q=2)(height:H<=42*q)
  (B:5242874<=WF)(k:I->ℕ)(cap: ∀ i,k i<=3)
  (d:1000*(WF-5242874)+1300*(2*orderCount k 0+orderCount k 1)<=320796000+1197*orderCount k 3)
  (g:320964+2*orderCount k 3<=WF-5242874+4*orderCount k 0+2*orderCount k 1)
  (R:Finset I)(r:R.card=1500338)(y:∀ i∈R,k i=2):
  let W:=acP (WF-5242874) (orderCount k 3)+546123032
  let T:=41770428*q
  let m:=fun i:I=>depth (k i)+(if i∈R then 182 else 0)
  (∑ i,Fintype.card (FC (m i) 1734 q T)) +
    1500338*(875238*(T+1734*H+1)) +
    Fintype.card (Tg wY (W-WF) 1733 q (T-H) 9958) <
   Fintype.card (Tg wY W 1734 q T 9963) +
    ∑ i,Fintype.card (FC (m i-k i) 1733 q (T-H)):=by
 dsimp only
 let W:=acP (WF-5242874) (orderCount k 3)+546123032
 let T:=41770428*q
 let m:=fun i:I=>depth (k i)+(if i∈R then 182 else 0)
 change (∑ i,Fintype.card (FC (m i) 1734 q T)) +
   1500338*(875238*(T+1734*H+1)) +
   Fintype.card (Tg wY (W-WF) 1733 q (T-H) 9958) <
  Fintype.card (Tg wY W 1734 q T 9963) +
   ∑ i,Fintype.card (FC (m i-k i) 1733 q (T-H))
 have z:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have f:=nVj d g
 have p:1048575*9963<=W:=by dsimp[W,acP];omega
 have h:1048575*9958<=W-WF:=by dsimp[W,acP];omega
 have t:WF<=W:=by omega
 have x:q*9963<=T+1:=by unfold T;rcases o with rfl | rfl<;>decide
 have u:q*9958<=T-H+1:=by unfold T;rcases o with rfl | rfl<;>omega
 have l (i:I):
   a5S q T H (m i) (k i) =
    (Fintype.card (FC (m i) 1734 q T):ℤ) -
     Fintype.card (FC (m i-k i) 1733 q (T-H)):=by
  have E:m i<=7007:=by unfold m depth;split_ifs<;>decide
  have D:=Nat.sub_le (m i) (k i)
  have w:q*(1734+2*m i)<=T+1:=by
   unfold T;rcases o with rfl | rfl<;>omega
  have v:q*(1733+2*(m i-k i))<=T-H+1:=by
   unfold T;rcases o with rfl | rfl<;>omega
  have a:=TB _ _ _ _ w
  have b:=TB _ _ _ _ v
  unfold a5S
  zify [z] at a b
  linarith only[a,b]
 have e (i:I):a5S q T H (m i) (k i)=LU q T H (k i)+
    (if i∈R then a5S q T H 3535 2-LU q T H 2 else 0):=by
  by_cases s:i∈R
  ·unfold m
   rw[if_pos s,if_pos s,y i s,add_comm (LU _ _ _ _),sub_add_cancel]
   rfl
  ·simp only[m,if_neg s,add_zero,LU]
 have c:(∑ i,a5S q T H (m i) (k i)) =
   aJF q T H (orderCount k 0) (orderCount k 1) (orderCount k 3)+
    1500338*(a5S q T H 3535 2-LU q T H 2):=by
  simp only[e,Finset.sum_add_distrib,<-Finset.sum_filter,Finset.filter_mem_eq_inter,
   Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,r,Nat.cast_ofNat,u2F q T H k cap]
 have C:=(uki 1048575 W 1734 q T 9963 (by decide) p).1
 have A:=(uki 1048575 (W-WF) 1733 q (T-H) 9958 (by decide) h).2
 have n:=u2O q H o height (WF-5242874) (orderCount k 0) (orderCount k 1)
  (orderCount k 3) (by omega) f (by omega) d g
 rw[Nat.sub_add_cancel B] at n
 have j:(aay 1048575 (W-WF) 1733 q (T-H) 9958 2:ℤ) +
   2*((∑ i,a5S q T H (m i) (k i))+((1500338*(875238*(T+1734*H+1)):ℕ):ℤ)) <
   (aay 1048575 W 1734 q T 9963 1:ℤ):=by
  rw[upv W q T p x,upn W WF q T H t z h u,c]
  unfold ay2 at n
  dsimp only[T,W] at n ⊢
  push_cast at n ⊢
  linarith only[n]
 simp only[l,Finset.sum_sub_distrib,<- Nat.cast_sum] at j
 change (∑ i,Fintype.card (FC (m i) 1734 q T)) +
   1500338*(875238*(T+1734*H+1)) +
   Fintype.card (Tg 1048575 (W-WF) 1733 q (T-H) 9958) <
  Fintype.card (Tg 1048575 W 1734 q T 9963) +
   ∑ i,Fintype.card (FC (m i-k i) 1733 q (T-H))
 omega
end biK
end ProximityPrize.SubmissionBinaryLower.ul9
end
namespace ProximityPrize.SubmissionBinaryLower.ul9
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
  (e:86001<=G_val WF k Az):
  320964+2*orderCount k 3<=WF-5242874+4*orderCount k 0+2*orderCount k 1:=by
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
lemma a5z(WF:ℕ)(j:5242874<=WF)(g:WF<5872020)
  (k:I->ℕ)(cap: ∀ i,k i<=3)
  (Az:Finset I)(e:1476421<=Az.card)(a: ∀ i,k i=3->i∈Az)
  (c:86001<=G_val WF k Az):
  acP (WF-5242874) (orderCount k 3) < ∑ i∈Az,2*depth (k i):=by
 have b (i:I):((2*depth (k i):ℕ):ℤ) =
   11914-1736*charge (k i)+(if k i=3 then 322 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth]
 have d:((∑ i∈Az,2*depth (k i):ℕ):ℤ) =
   11914*(Az.card:ℤ)-1736*(∑ i∈Az,charge (k i))+322*(orderCount k 3:ℤ):=by
  rw[Nat.cast_sum]
  simp only[b,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   Finset.sum_const,nsmul_eq_mul,<- Finset.mul_sum,uqT,urF k Az a,orderCount]
  ring
 have f:=uoZ (WF-5242874) (orderCount k 3) (by omega)
 rw[upq] at c
 omega
lemma bOH(k:I->ℕ)(cap: ∀ i,k i<=3)
  (Az:Finset I)(a: ∀ i,k i=3->i∈Az)(b:I->ℕ)
  (c: ∀ i,UL (depth (k i)) (k i) 1734<=b i):
  11914*(Az.card:ℤ)+(-2:ℤ)*(∑ i∈Az,charge (k i))+322*(orderCount k 3:ℤ) <=
   ∑ i∈Az,(b i:ℤ):=by
 have d (i:I):11914+(-2:ℤ)*charge (k i)+(if k i=3 then 322 else 0) <=
   (b i:ℤ):=by
  have h:(UL (depth (k i)) (k i) 1734:ℤ)<=(b i:ℤ):=by
   exact_mod_cast c i
  have e:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth,UL] at h ⊢<;>exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=>d i)
 simp only[Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,<- Finset.mul_sum,
  uqT,urF k Az a] at h
 rw[orderCount,mul_comm 11914 (Az.card:ℤ),mul_comm 322]
 exact h
lemma bOw(WF v W:ℕ)(b:WF<5872020)(c:v<=99880)
  (a:W<=acP (WF-5242874) v+1734*(WF-(wY-1))):
  W<=17763150289:=by
 change W<=acP (WF-5242874) v+1734*(WF-1048574) at a
 unfold acP at a
 omega
lemma arE(WF W:ℕ)(h:5242874<=WF)(g:WF<5872020)
  (k:I->ℕ)(Az:Finset I)(b:I->ℕ)
  (d:W<=acP (WF-5242874) (orderCount k 3)+1734*(WF-(wY-1)))
  (a:86001<=G_val WF k Az)
  (c:11914*(Az.card:ℤ)+(-2:ℤ)*(∑ i∈Az,charge (k i))+322*(orderCount k 3:ℤ) <=
   ∑ i∈Az,(b i:ℤ)):
  (W:ℤ)-(∑ i∈Az,(b i:ℤ))+2*(5957:ℤ)*((Az.card:ℤ)-1476421) <=
   149125733:=by
 have f:=a
 rw[upq] at f
 have e:=uoZ (WF-5242874) (orderCount k 3) (by omega)
 change W<=_+1734*(WF-1048574) at d
 omega
