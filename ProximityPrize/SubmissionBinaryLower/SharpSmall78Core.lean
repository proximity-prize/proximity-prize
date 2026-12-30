import ProximityPrize.SubmissionBinaryLower.SharpThin69Core
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.SharpSmall78
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 4300000
set_option maxRecDepth 18000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open ueX (uj1)
open u1U (charge_gap excTwo ue9 ud4 uoc u87 u86 u82)
private theorem ufcAux0:affineMoments 1048575 1459 8372 1460 = ![1066530,1037378180,0,1087768306404410,1190562411359626745,0,0,0]:= uel' (by decide +kernel)
private theorem ufcAux1:affineMoments 1048575 1459 8372 8372 = ![11154594,50625258500,0,53084372556226874,298894562083777003385,0,0,0]:= udB_m ufcAux0 (by decide +kernel)
private theorem ufcAux2:affineMoments 1048575 1459 8372 8373 = ![11156053,50637473248,0,53097180634547363,299001791315476137293,0,0,0]:= udB_s ufcAux1 (by decide +kernel)
private theorem ufcAux3:affineMoments 1048575 1459 8372 9831 = ![12220393,60066283189,518155461,62983993983183398,386719398473802378344,4945205803545356031,4716120802491,378123282999]:= udB_t ufcAux2 (by decide +kernel)
theorem ufc:affineMoments 1048575 1459 8372 9832 = ![12220394,60066293020,518156920,62984004291722764,386719499817052885490,4945220843704291025,4716135145920,378125411680]:= udB_s ufcAux3 (by decide +kernel)
private theorem ufaAux0:affineMoments 1048575 1458 8368 1459 = ![1065070,1035248040,0,1085534695918980,1187303573661384375,0,0,0]:= uel' (by decide +kernel)
private theorem ufaAux1:affineMoments 1048575 1458 8368 8369 = ![11143305,50554657440,0,53010342063009360,298369158226397571060,0,0,0]:= udB_m ufaAux0 (by decide +kernel)
theorem ufa:affineMoments 1048575 1458 8368 9827 = ![12206187,59965946595,517092579,62878783555591938,385880899605137667342,4932622968809083578,4704120863253,377090162181]:= udB_t ufaAux1 (by decide +kernel)
theorem uA5h:rankKerD 2821 1459=9131939639/\localMoment 2821 1459=22035039919075:=
 ubt.ubs' (by decide +kernel)
theorem uA5f:rankKerD 2820 1458=9119865759/\localMoment 2820 1458=21996346381916:=
 ubt.ubs' (by decide +kernel)
theorem uA5g:rankKerD 2821 1458=9127031005/\localMoment 2821 1458=22019552822267:=
 ubt.ubs' (by decide +kernel)
theorem uA5e:rankKerD 2819 1458=9112703430/\localMoment 2819 1458=21973156393445:=
 ubt.ubs' (by decide +kernel)
theorem uA67:rankKerD 3485 1459=14536897315/\localMoment 3485 1459=41375557105955:=
 ubt.ubs' (by decide +kernel)
theorem uA66:rankKerD 3483 1458=14510568258/\localMoment 3483 1458=41276001344445:=
 ubt.ubs' (by decide +kernel)
theorem uA65:rankKerD 3492 1459=14600732562/\localMoment 3492 1459=41624226733833:=
 ubt.ubs' (by decide +kernel)
theorem uA64:rankKerD 3490 1458=14574324034/\localMoment 3490 1458=41524215742156:=
 ubt.ubs' (by decide +kernel)
theorem uA71:rankKerD 3570 1459=15321716085/\localMoment 3570 1459=44463155464575:=
 ubt.ubs' (by decide +kernel)
theorem uA70:rankKerD 3567 1458=15285071148/\localMoment 3567 1458=44320860725057:=
 ubt.ubs' (by decide +kernel)
def affineWeight (n₀ n₁ n₃ E N:ℤ):ℤ:=
 11145693703-1342*(n₀+n₁)+156*n₃-1342*E+1328*N
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 1459:ℤ)*(T+1)-q*(localMoment m 1459) -
  ((rankKerD (m-k) 1458:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 1458))
theorem tail_debt {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 ↥(udc f) 1459 9831 T H (fun _=> 664)):ℤ) -
   Fintype.card (ud7 ↥(udc f) 1459 9831 T H (fun _=> 664) (fun _=>1)) <=
   ((udc f).card:ℤ)*(1409672*((T:ℤ)+1)+16956486992*H):=by
 exact u82 1459 9831 (by decide) (udc f) T H ht 664 _ _ (by norm_num) (by norm_num)
noncomputable def weight {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(2821*A+671*(regular f).card+749*(three f).card+664*(udc f).card)-1
noncomputable def primaryDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 2821+(if i∈regular f then 671 else 0)+(if i∈three f then 749 else 0)+(if i∈udc f then 664 else 0)
noncomputable def missDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 671 else 0)+(if i∈udc f then 664 else 0)
theorem uf1 (nr n₀ n₁ n₃ E N:ℕ) (part:n₀+n₁+n₃+nr+E=2097152):
  ((2*(2821*1476660+671*nr+749*n₃+664*N)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E N:=by
 have po:1<=2*(2821*1476660+671*nr+749*n₃+664*N):=by omega
 zify [po];unfold affineWeight;omega
theorem ugs {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A<=Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*2821 else 0) +
    (if i∈regular f then 2*671 else 0) +
    (if i∈three f then 2*749 else 0) +
    (if i∈udc f then 2*664 else 0):=by
  by_cases hA:i∈Az
  .by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈udc f <;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,primaryDepth]
  .have nt:i ∉ three f:=fun ht=> hA (forced ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈udc f <;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,missDepth]
 have hsum (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weight;have hA:A=1476660:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1476660<=a)=>
  (by omega:2*(2821*1476660+671*r+749*t+664*e)-1 <
   a*(2*2821)+r*(2*671)+t*(2*749)+e*(2*664)))
  Az.card (regular f).card (three f).card (udc f).card many
theorem order_at (k r t e l:ℕ) (hk:k<=3)
  (eq:resultantOrder (2821+r+t+e) k 1459<=l+2*r):
  (2*2821:ℤ)+2*(t:ℤ)+2*(e:ℤ)+1459*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
theorem ugm {u₀ u₁:I->K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 2821 0 +
   (count f.k 1:ℤ)*localCost q T H 2821 1 +
   ((exceptionalCount f:ℤ)-(udc f).card)*localCost q T H 2821 2 +
   ((udc f).card:ℤ)*localCost q T H 3485 2 +
   ((regular f).card:ℤ)*localCost q T H 3492 2 +
   (count f.k 3:ℤ)*localCost q T H 3570 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 2821 0 else 0) +
   (if i∈s1 then localCost q T H 2821 1 else 0) +
   (if i∈s2e then localCost q T H 2821 2 else 0) +
   (if i∈udc f then localCost q T H 3485 2 - localCost q T H 2821 2 else 0) +
   (if i∈s2r then localCost q T H 3492 2 else 0) +
   (if i∈s3 then localCost q T H 3570 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=> h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=> h (Finset.mem_filter.mp ht).2
  have thin (ne:i∉excTwo f):i∉udc f:=fun hi=>ne (uoc f hi)
  interval_cases hki:f.k i
  .have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,nt,primaryDepth]
  .have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,nt,primaryDepth]
  .have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   .have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 hex
    have he:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    by_cases hx:i∈udc f <;> simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,primaryDepth,hx] <;> ring
   .have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ excTwo f:=fun h=> hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,thin he,nt,primaryDepth]
  .have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,ht,primaryDepth]
 simp only[hpart,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,s2e,s2r,s3]
 rw[ud4]; unfold count; ring
theorem ugg {α:Type*} (s:Finset α) (f g:α->ℕ):
  (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
theorem uex (S:Finset I):
  ∃ r:Fin S.card->I,(∀ j,r j∈S)/\(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property, ?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
theorem ueH {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈regular f):f.k i=2 /\
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primaryDepth f i=3492/\missDepth f i=671:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=> (by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ udc f:=fun he=> fibre.2 (Finset.mem_filter.mp (uoc f he)).2.2
 refine ⟨fibre.1,fibre.2, ?_, ?_⟩
 .simp[primaryDepth,h,nt,ne]
 .simp[missDepth,h,ne]
theorem exc_site {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈udc f):f.k i=2/\exceptional f i/\missDepth f i=664:=by
 have fibre:=(Finset.mem_filter.mp (uoc f h)).2
 have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 fibre.2
 exact ⟨fibre.1,fibre.2,by simp[missDepth,nr,h]⟩
theorem depth_le {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
  primaryDepth f i<=4905:=by
 unfold primaryDepth;split_ifs<;>omega
theorem ugn {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i<=3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152 /\
  (three f).card=count f.k 3:=by
 classical
 have sumk:=ucg.sum_by_k (Finset.univ:Finset I) f.k kcap (fun _=> 1)
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at sumk
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at sumk
 have regs:(regular f).card<=count f.k 2:=by
  unfold regular count;apply Finset.card_le_card;intro i hi'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi').2.1⟩
 have h3:(three f).card=count f.k 3:=by unfold three count;congr 1
 refine ⟨?_,h3⟩
 have hec:exceptionalCount f=count f.k 2-(regular f).card:=rfl
 exact (fun a b c d r e (h1:2097152=a+b+c+d) (h2:r<=c) (h3:e=c-r)=>
  (by omega:a+b+d+r+e=2097152)) _ _ _ _ _ _ sumk regs hec
theorem three_mem {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) {i:I} (hi:i∈three f):
  f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] excTwo regular three count exceptionalCount
theorem ugy {wf r t e:ℕ} (h:wf<=5671510):
  wf<=2*(2821*1476660+671*r+749*t+664*e)-1:=by omega
theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
theorem ugk {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
  Fintype.card (GradedSlots w W₁ s q T J d h₀) =
  Fintype.card (GradedSlots w W₂ s q T J d h₀):=by cases h;rfl
theorem ugx {n b:ℕ} (a:Fin n->ℕ) (s v J q T:ℕ)
  (same: ∀j,a j=b):
  (∑j,Fintype.card (ubo.TightTests (a j) s v J q T)) =
  n*Fintype.card (ubo.TightTests b s v J q T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]

end ProximityPrize.SubmissionBinaryLower.SharpSmall78
