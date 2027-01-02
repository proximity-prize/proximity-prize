import ProximityPrize.SubmissionBinaryLower.GroupOfSquarePayment6430
import ProximityPrize.SubmissionBinaryLower.TopBand70
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd Sc LA ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => LocalPoly (Polynomial K)
open scoped Classical
def gapMix81 (j k:ℕ):ℤ:=(aIe 12045 j k:ℤ)-aIe 12040 j k
theorem gap_sumMix81 (j h:ℕ) (he:j+h<=2226):
  2*(∑k∈Finset.range h,gapMix81 j k)<=5*h+1:=by
 have e:∑k∈Finset.range h,gapMix81 j k =
   2*h+(aIe 12045 j 0:ℤ)-aIe 12045 j h:=by
  induction h with
  | zero=>simp
  | succ h ih=>
   rw[Finset.sum_range_succ,ih (by omega)]
   unfold gapMix81 aIe
   omega
 rw[e]
 unfold aIe
 omega
theorem sharedMix81 (q T H j k:ℕ) (he:j+k<=2226) (hH:H<=42*q):
  block q T j k (aIe 12045 j k)-block q (T-H) j k (aIe 12040 j k) -
  (block q T j k (aQJ 5903 j k)-block q (T-H) j k (aQJ 5901 j k)) <=
   (gapMix81 j k-2)*(T+1)+610000*q:=by
 have hu:=hFo q T H j k (aIe 12040 j k) (aIe 12045 j k) (by unfold aIe;omega)
 have hl:=hFn q T H j k (aQJ 5901 j k) (aQJ 5903 j k)
  (by unfold aQJ;omega) (by unfold aQJ;omega)
 have diff:(aQJ 5903 j k:ℤ)-aQJ 5901 j k=2:=by unfold aQJ;omega
 have kO:(aIe 12040 j k:ℤ)*H<=550000*q:=by
  have he:=Nat.mul_le_mul (show aIe 12040 j k<=13000 by unfold aIe;omega) hH
  exact_mod_cast (show aIe 12040 j k *H<=550000*q by omega)
 rw [diff] at hl
 unfold gapMix81
 linarith only [hu,hl,kO]
theorem fee_boundMix81 (q T H j h:ℕ) (he:j+h=2226) (hH:H<=42*q):
  2*(kO q T H j h (aIe 12045) (aIe 12040)-kO q T H j h (aQJ 5903) (aQJ 5901))<=
  (3*(h:ℤ)-1985)*(T+1)+(1220000*(h:ℤ)+730000000)*q:=by
 have hu:=hFo q T H j h 0 (aIe 12045 j h) (by omega)
 have hl:=hFn q T H j h 0 (aQJ 5903 j h) (by omega) (by unfold aQJ;omega)
 have n1:(aIe 12045 j h:ℤ)=4910:=by unfold aIe;omega
 have n2:(aQJ 5903 j h:ℤ)=5903-h:=by unfold aQJ;omega
 have z:block q (T-H) j h 0=0:=by simp [block]
 rw[n1,z] at hu
 rw[n2,z] at hl
 push_cast at hu hl
 have sum:line q T j (aIe 12045) h-line q (T-H) j (aIe 12040) h-
   (line q T j (aQJ 5903) h-line q (T-H) j (aQJ 5901) h) <=
   ((∑k∈Finset.range h,gapMix81 j k)-2*h)*(T+1)+610000*h*q:=by
  have l:=Finset.sum_le_sum (s:=Finset.range h)
   (fun k hk=>sharedMix81 q T H j k (by have:=Finset.mem_range.mp hk;omega) hH)
  simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.sum_mul,Finset.sum_const,
   Finset.card_range,nsmul_eq_mul] at l
  unfold line
  linarith only[l]
 have g:=mul_le_mul_of_nonneg_right (gap_sumMix81 j h he.le) (show (0:ℤ)<=T+1 by positivity)
 have step (N:ℕ→ℕ→ℕ):line q T j N (h+1)=line q T j N h+block q T j h (N j h):=
  Finset.sum_range_succ _ _
 unfold kO
 rw[step,step]
 linarith only[hu,hl,sum,g,show (0:ℤ)<=q by positivity,show (0:ℤ)<=(h:ℤ)*q by positivity]
theorem pay_eachMix81 (q T H:ℕ) (hH:H<=42*q) :
    count 2226 238 q T (aIe 12045)-count 2225 238 q (T-H) (aIe 12040) -
    (count 2226 238 q T (aQJ 5903)-count 2225 238 q (T-H) (aQJ 5901)) <=
    (989527:ℤ)*(T+1)+5000000000000*q:=by
  have sumBound (n:ℕ) (hn:n<=1988):
      4*∑h∈Finset.range n,(kO q T H (2226-h) h (aIe 12045) (aIe 12040)-
        kO q T H (2226-h) h (aQJ 5903) (aQJ 5901)) <=
      (3*(n:ℤ)*(n-1)-3970*n)*(T+1)+(1220000*(n:ℤ)*(n-1)+1460000000*n)*q:=by
    induction n with
    | zero=>simp
    | succ n ih=>
      rw[Finset.sum_range_succ]
      push_cast
      linarith only[ih (by omega),fee_boundMix81 q T H (2226-n) n (by omega) hH]
  have h:=sumBound 1988 le_rfl
  rw [Finset.sum_sub_distrib] at h
  rw [f1W q T H 238 2226 (by decide),f1W q T H 238 2226 (by decide)]
  change 4*((∑h∈Finset.range (2226-238),_)-(∑h∈Finset.range (2226-238),_))<=_ at h
  push_cast at h
  linarith only[h,show (0:ℤ)<=q by positivity]
theorem uAmoMix81 (q T H:ℕ) (hH:H<=42*q) :
    (Fintype.card (aod (pad 12045) 5903 2226 238 12045 q T):ℤ)-
      Fintype.card (aod (pad 12045-2) 5901 2225 238 12040 q (T-H)) <=
    (Fintype.card (FC 5903 2226 q T):ℤ)-Fintype.card (FC 5901 2225 q (T-H))+
     ((989527:ℤ)*(T+1)+5000000000000*q):=by
  rw[fRh _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
     fRh _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide),
     fRi 5903 2226 238 q T (by decide),fRi 5901 2225 238 q (T-H) (by decide)]
  push_cast
  rw [ctI,ctI,ctI,ctI]
  linarith only[pay_eachMix81 q T H hH]
end
end ProximityPrize.SubmissionBinaryLower.uia
namespace ProximityPrize.SubmissionBinaryLower.une
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY jF)
open ubi ubw ucq ucZ
open ucK uck ucz LA Sc Sf
open ucb LG BE sY
open MX lY Og
open KW
open BE (jS)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open Ef (tM HV)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open ueX (uj1)
private theorem uowMix81:
  oN 1048575 2226 12046 2226 =
   ![2478651,3676665650,0,3855257845615925,6434425344332978825,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uoxMix81:
  oN 1048575 2226 12046 12046 =
   ![24342881,159688876360,0,167445737361431015,1357970661896840875475,0,0,0]:=by
 apply Iq 1048575 2226 12046 2226 4910 0 2227 0 2226 0 0 (by decide) _ _ uowMix81
 ·intro j hj
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uoyMix81:
  ae3 1048575 2226 12046 =
   (24342881,159688876360,167445737361431015,1357970661896840875475):=by
 rw[uj1,uoxMix81];rfl
private theorem uotMix81:
  oN 1048575 2225 12041 2225 =
   ![2476425,3671712800,0,3850064413403600,6422869957660555700,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uouMix81:
  oN 1048575 2225 12041 12041 =
   ![24321933,159484796156,0,167231743995753800,1355671379125235104100,0,0,0]:=by
 apply Iq 1048575 2225 12041 2225 4908 0 2226 0 2225 0 0 (by decide) _ _ uotMix81
 ·intro j hj
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uovMix81:
  ae3 1048575 2225 12041 =
   (24321933,159484796156,167231743995753800,1355671379125235104100):=by
 rw[uj1,uouMix81];rfl
theorem un8Mix81(W q T:ℕ)(h:1048575*12045<=W)(r:q*12045<=T+1):
  (aay 1048575 W 2226 q T 12045 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*24342881-q*159688876360) -
    (((T:ℤ)+1)*167445737361431015-q*1357970661896840875475):=by
 have ss:=ulF 1048575 W 2226 q T 12045 1 (by decide) (by decide) h r
 dsimp only at ss;rw[uoyMix81] at ss;dsimp only at ss;zify at ss;linear_combination ss
theorem un5Mix81(W WF q T H:ℕ)(hW:WF<=W)(hT:H<=T)
  (h:1048575*12040<=W-WF)(r:q*12040<=T-H+1):
  (aay 1048575 (W-WF) 2225 q (T-H) 12040 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*24321933-q*159484796156) -
    (((T:ℤ)-H+1)*167231743995753800-q*1355671379125235104100):=by
 have cs:=ulF 1048575 (W-WF) 2225 q (T-H) 12040 2 (by decide) (by decide) h r
 dsimp only at cs;rw[uovMix81] at cs;dsimp only at cs;zify [hW,hT] at cs;linear_combination cs
def priceWitnessMix81(q:ℕ):aax:=
 ⟨true,839,6039231441,237,160,427686,8619450597,(if q=1 then 14622282716 else 24953082451),0,0⟩
theorem pricedMix81(q:ℕ)(hq:q=1\/q=2):
  uhe.ail 3994 20949 22364016884 271435999 q (580093492*q)
   (5936200000000000000*q) (priceWitnessMix81 q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
theorem uA8DMix81:rankKerD 3994 2226=27464701526/\tH 3994 2226=95602493099084:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uA8BMix81:rankKerD 3993 2225=27439858846/\tH 3993 2225=95487186188813:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uA8CMix81:rankKerD 3994 2225=27455159715/\tH 3994 2225=95558173400180:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uA8AMix81:rankKerD 3992 2225=27424562428/\tH 3992 2225=95416234523132:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uA38Mix81:rankKerD 5903 2226=64803302140/\tH 5903 2226=306352894716577:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uA36Mix81:rankKerD 5901 2225=64731523276/\tH 5901 2225=305903823728825:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uA37Mix81:rankKerD 5902 2225=64755316653/\tH 5902 2225=306058844306852:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uA8HMix81:rankKerD 4233 2226=31250698375/\tH 4233 2226=113616487731087:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uA8GMix81:rankKerD 4231 2225=31206997221/\tH 4231 2225=113404638837195:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uA35Mix81:rankKerD 4926 2226=43666548052/\tH 4926 2226=178459253892876:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uA34Mix81:rankKerD 4923 2225=43592432251/\tH 4923 2225=178053892216023:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
def affineWeightMix81(n₀ n₁ n₃ E N:ℤ):ℤ:=
 12796089603-478*(n₀+n₁)+1386*n₃-478*E+3818*N
def localCostMix81(q T H m k:ℕ):ℤ:=
 (rankKerD m 2226:ℤ)*(T+1)-q*(tH m 2226) -
  ((rankKerD (m-k) 2225:ℤ)*((T:ℤ)-H+1)-q*(tH (m-k) 2225))
def sourcePartMix81(q h:ℕ)(W tau:ℤ):ℤ:=
 let T:ℤ:=580000000*q
 (W+1)*((T+1)*24342881-q*159688876360-h*0) -
  (T+1)*167445737361431015+q*1357970661896840875475+h*0 -
  tau*((T+1)*0-q*0-h*0)
def cofactorPartMix81(q H h:ℕ)(W WF tau:ℤ):ℤ:=
 let T:ℤ:=580000000*q
 (W-WF+2)*((T-H+1)*24321933-q*159484796156-h*0) -
  (T-H+1)*167231743995753800+q*1355671379125235104100+h*0 -
  tau*((T-H+1)*0-q*0-h*0)
def groupedDebtMix81(q H:ℕ)(n₀ n₁ n₃ nᵣ E N M zc:ℤ):ℤ:=
 let T:ℕ:=580000000*q
 n₀*localCostMix81 q T H 3994 0 +
 (n₁-M)*localCostMix81 q T H 3994 1 +
 M*localCostMix81 q T H 5903 1 +
 M*(14420586*((T:ℤ)+2226*H+1)) +
 (E-N)*localCostMix81 q T H 3994 2 +
 N*localCostMix81 q T H 5903 2 +
 nᵣ*localCostMix81 q T H 4233 2 +
 n₃*localCostMix81 q T H 4926 3 +
 nᵣ*((MY 4233 2226 239 12045)*((T:ℤ)+2226*H+1)-25894285310*q) +
 N*(989527*((T:ℤ)+1)+5000000000000*q+4098623*((T:ℤ)+1)+79789461230*H)-zc*4098623*((T:ℤ)+1)
def outerCostMix81(q:ℕ)(de:ℤ):ℤ:=2377*5*(150*de*(580505722*q+1)+9124469321*(300*42*q))
def rawMarginMix81(q H h:ℕ)(t n₀ n₁ n₃ E tau N M zc de:ℤ):ℤ:=
 let W:=affineWeightMix81 n₀ n₁ n₃ E (N+M)+300*de
 sourcePartMix81 q h W tau-cofactorPartMix81 q H h W (t+5242874) tau -
  2*groupedDebtMix81 q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E N M zc-2*outerCostMix81 q de
def udxMix81(q:ℕ)(t n₀ n₁ n₃ E tau N M zc de:ℤ):Prop:=
 1048575*12045+0*tau<=affineWeightMix81 n₀ n₁ n₃ E (N+M)+300*de /\
 1048575*12040+0*tau<=affineWeightMix81 n₀ n₁ n₃ E (N+M)+300*de-(t+5242874) /\
 0 < rawMarginMix81 q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de /\
 0 < rawMarginMix81 q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de /\
 0 < rawMarginMix81 q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de
attribute [local irreducible] rankKerD tH in
theorem cross_passMix81(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau N M zc de:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)(ht:0<=t)
  (ec:E+3*n₃<=299639)(mn:0<=M)(small:0<=N)(nt:N<=20000)(zn:0<=zc)(dn:0<=de)(mm:M<=20000)(dd:de<=10000)(mix73:3818*(N+M)+300*de<=80000000)
  (room:0<=22776286-t+3818*N+300*de-478*n₀-478*n₁+2820*n₃)
  (row:320034184000<=1000000*t+2516032*n₀+1257832*n₁-1188497*n₃+267075*N+111657*de):
  udxMix81 q t n₀ n₁ n₃ E tau N M zc de:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeightMix81;linarith only[mn,dn,room,ec,ht]
 ·unfold affineWeightMix81;linarith only[mn,dn,room,ec,hz]
 all_goals
  rcases hq with rfl | rfl<;>
   norm_num[rawMarginMix81,outerCostMix81,affineWeightMix81,sourcePartMix81,cofactorPartMix81,groupedDebtMix81,localCostMix81,MY,
    uA37Mix81.1,uA37Mix81.2,uA8DMix81.1,uA8DMix81.2,uA8BMix81.1,uA8BMix81.2,uA8CMix81.1,uA8CMix81.2,uA8AMix81.1,uA8AMix81.2,uA38Mix81.1,uA38Mix81.2,uA36Mix81.1,uA36Mix81.2,uA8HMix81.1,uA8HMix81.2,uA8GMix81.1,uA8GMix81.2,uA35Mix81.1,uA35Mix81.2,uA34Mix81.1,uA34Mix81.2]<;>
   linarith only[ht,room,zn,dn,dd,mm,mix73,ec,mn,small,nt,row,hn0,hn1,hv,he,hz]
theorem ugrMix81(q H h:ℕ)(hq:q=1\/q=2)
  (hlo:5*q<=H)(hhi:H<=42*q)(hseed:h+5*q<=H)
  (t n₀ n₁ n₃ E tau N M zc de:ℤ)(pass:udxMix81 q t n₀ n₁ n₃ E tau N M zc de):
  0 < rawMarginMix81 q H h t n₀ n₁ n₃ E tau N M zc de:=by
 obtain⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < rawMarginMix81 q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de:=c0
 have p1:0 < rawMarginMix81 q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de:=c1
 have p2:0 < rawMarginMix81 q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de:=c2
 have eq:37*(q:ℤ)*rawMarginMix81 q H h t n₀ n₁ n₃ E tau N M zc de =
   (42*(q:ℤ)-H)*rawMarginMix81 q (5*q) 0 t n₀ n₁ n₃ E tau N M zc de +
   ((H:ℤ)-5*q-h)*rawMarginMix81 q (42*q) 0 t n₀ n₁ n₃ E tau N M zc de +
   (h:ℤ)*rawMarginMix81 q (42*q) (37*q) t n₀ n₁ n₃ E tau N M zc de:=by
  unfold rawMarginMix81 outerCostMix81 sourcePartMix81 cofactorPartMix81 groupedDebtMix81 localCostMix81;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! jR
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) jR
 rcases(show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
theorem tail_debtMix81 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (zc:Finset I) (sub:zc⊆PB f) (T H:ℕ) (ht:H<=T):
  (Fintype.card (ud2 ↥(PB f) 238 12045 T H (fun _=>1909)):ℤ) -
   Fintype.card (ud7 ↥(PB f) 238 12045 T H (fun _=>1909) (uty zc)) <=
   ((PB f).card:ℤ)*(4098623*((T:ℤ)+1)+79789461230*H)-(zc.card:ℤ)*4098623*((T:ℤ)+1):=by
 exact u82 238 12045 (by decide) (PB f) zc sub T H ht 1909 _ _ (by norm_num) (by norm_num)
noncomputable def weightMix81 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(3994*A+239*(regular f).card+932*(three f).card+1909*(extra f).card)-1
noncomputable def primaryDepthMix81 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 3994+(if i∈regular f then 239 else 0)+(if i∈three f then 932 else 0)+(if i∈extra f then 1909 else 0)
noncomputable def missDepthMix81 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 239 else 0)+(if i∈extra f then 1909 else 0)
theorem uf1Mix81 (nr n₀ n₁ n₃ E N:ℕ) (part:n₀+n₁+n₃+nr+E=2097152):
  ((2*(3994*1476421+239*nr+932*n₃+1909*N)-1:ℕ):ℤ) =
   affineWeightMix81 n₀ n₁ n₃ E N:=by
 have po:1<=2*(3994*1476421+239*nr+932*n₃+1909*N):=by omega
 zify [po];unfold affineWeightMix81;omega
theorem ugsMix81 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A<=Az.card) (forced:three f⊆Az):
  weightMix81 f < ∑ i:I,if i∈Az then 2*primaryDepthMix81 f i else 2*missDepthMix81 f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepthMix81 f i else 2*missDepthMix81 f i) =
    (if i∈Az then 2*3994 else 0) +
    (if i∈regular f then 2*239 else 0) +
    (if i∈three f then 2*932 else 0) +
    (if i∈extra f then 2*1909 else 0):=by
  by_cases hA:i∈Az
  ·by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈extra f<;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,primaryDepthMix81]
  ·have nt:i ∉ three f:=fun ht=>hA (forced ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈extra f<;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,missDepthMix81]
 have hsum (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weightMix81;have hA:A=1476421:=rfl;rw[hA] at many ⊢
 exact(fun a r t e (ha:1476421<=a)=>
  (by omega:2*(3994*1476421+239*r+932*t+1909*e)-1 <
   a*(2*3994)+r*(2*239)+t*(2*932)+e*(2*1909)))
  Az.card (regular f).card (three f).card (extra f).card many
theorem order_atMix81 (k r t e l:ℕ) (hk:k<=3)
  (eq:UL (3994+r+t+e) k 2226<=l+2*r):
  (2*3994:ℤ)+2*(t:ℤ)+2*(e:ℤ)+2226*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[UL] at eq<;>omega
theorem uglMix81 (w wf nr nt ne u73:ℕ) (h1:wf<=5677590) (h2:3818*ne+u73<=80000000/\nt<=99880)
  (h3:w+2*239*nr<=2*(3994*1476421+239*nr+932*nt+1909*ne)-1+u73+2226*(wf-1048574)):
  w<=22364016884:=by
 have up:wf-1048574<=4629016:=Nat.sub_le_sub_right h1 1048574
 have topMix81:w+2*239*nr<=2*(3994*1476421+239*nr+932*nt+1909*ne)+u73+2226*4629016 :=
  h3.trans (Nat.add_le_add (Nat.add_le_add_right (Nat.sub_le _ _) _) (Nat.mul_le_mul_left 2226 up))
 linarith only [topMix81,h2.1,h2.2]
theorem ufwMix81 {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {u73:ℕ} (hi:f.WF<=5677590) (charge:3818*(extra f).card+u73<=80000000/\(three f).card<=99880)
  (wt:tG Q wY+2*239*(regular f).card<=weightMix81 f+u73+2226*(f.WF-(wY-1))):
  tG Q wY<=22364016884:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weightMix81 at wt
 have hA:A=1476421:=rfl
 rw[hA] at wt
 exact uglMix81 _ _ _ _ _ _ hi charge wt
theorem ufvMix81 {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i<=3) (forced:three f⊆Az) {u73:ℕ} (hexc:3818*(extra f).card+u73<=80000000)
  (wt:tG Q wY+2*239*(regular f).card<=weightMix81 f+u73+2226*(f.WF-(wY-1)))
  (ordQ: ∀ i,UL (primaryDepthMix81 f i) (f.k i) 2226<=Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 478 else 0))
  (gapHi:G_val f.WF f.k Az<86001):
  (tG Q wY:ℤ) -
   (∑ i∈Az,(Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(3994:ℤ)*((Az.card:ℤ)-(A:ℤ))<=271435999:=by
 classical
 have site (i:I):
   (7988:ℤ)+(if i∈three f then (1864:ℤ) else 0)+(if i∈extra f then (3818:ℤ) else 0)+2226*(2*(f.k i:ℤ)-1) <=
    Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_atMix81 (f.k i) (if i∈regular f then 239 else 0) (if i∈three f then 932 else 0)
   (if i∈extra f then 1909 else 0)
   (Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
   (by simpa only [primaryDepthMix81,mul_ite,mul_zero] using ordQ i)
  push_cast at h;norm_num[mul_ite,mul_zero] at h ⊢;exact h
 have sumL:=Finset.sum_le_sum (s:=Az) (fun i _=>site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at sumL
 simp only[nsmul_eq_mul] at sumL
 have cg:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (f.k i):=
  (aWv f.WF f.k Az).symm
 have chEq:(∑ i∈Az,ucU.charge (f.k i)) = ∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (kcap i)]
 rw[chEq] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have wI:(tG Q wY:ℤ)+478*((regular f).card:ℤ) <=
   2*(3994*1476421+239*((regular f).card:ℤ)+932*((three f).card:ℤ)+1909*((extra f).card:ℤ))-1+u73+2226*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1<=2*(3994*1476421+239*(regular f).card+932*(three f).card+1909*(extra f).card):=
   (fun r t e=>(by omega:1<=2*(3994*1476421+239*r+932*t+1909*e))) _ _ _
  have hW:(weightMix81 f:ℤ)=2*(3994*1476421+239*((regular f).card:ℤ)+932*((three f).card:ℤ)+1909*((extra f).card:ℤ))-1:=by
   unfold weightMix81;have hA:A=1476421:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=86000:=by omega
 have hEC:3818*((extra f).card:ℤ)+u73<=80000000:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)<=((Az∩extra f).card:ℤ):=by positivity
 change _-_+2*(3994:ℤ)*((Az.card:ℤ)-(1476421:ℕ))<=(271435999:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
theorem ugmMix81 {u₀ u₁:I->K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
  (∑ i:I,localCostMix81 q T H (primaryDepthMix81 f i) (f.k i)) =
   (count f.k 0:ℤ)*localCostMix81 q T H 3994 0 +
   ((count f.k 1:ℤ)-(ones f).card)*localCostMix81 q T H 3994 1 +
   ((ones f).card:ℤ)*localCostMix81 q T H 5903 1 +
   ((tM f:ℤ)-(PB f).card)*localCostMix81 q T H 3994 2 +
   ((PB f).card:ℤ)*localCostMix81 q T H 5903 2 +
   ((regular f).card:ℤ)*localCostMix81 q T H 4233 2 +
   (count f.k 3:ℤ)*localCostMix81 q T H 4926 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=OL f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have hpart: ∀ i:I,
   localCostMix81 q T H (primaryDepthMix81 f i) (f.k i) =
   (if i∈s0 then localCostMix81 q T H 3994 0 else 0) +
   (if i∈s1 then localCostMix81 q T H 3994 1 else 0) +
   (if i∈ones f then localCostMix81 q T H 5903 1-localCostMix81 q T H 3994 1 else 0) +
   (if i∈s2e then localCostMix81 q T H 3994 2 else 0) +
   (if i∈PB f then localCostMix81 q T H 5903 2-localCostMix81 q T H 3994 2 else 0) +
   (if i∈s2r then localCostMix81 q T H 4233 2 else 0) +
   (if i∈s3 then localCostMix81 q T H 4926 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ OL f:=fun he=>h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=>h (Finset.mem_filter.mp ht).2
  have thin (ne:i∉OL f):i∉PB f:=fun hi=>ne (uoc f hi)
  have no (hn:f.k i≠1):i∉ones f:=fun h=>hn (dyO h)
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,nt,primaryDepthMix81,extra,no (by decide)]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   by_cases hm:i∈ones f<;>simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,nt,primaryDepthMix81,extra,hm]<;>ring
  ·have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   ·have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 hex
    have he:i∈OL f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    by_cases hx:i∈PB f<;>simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,primaryDepthMix81,hx,extra,no (by decide)]<;>ring
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ OL f:=fun h=>hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,thin he,nt,primaryDepthMix81,extra,no (by decide)]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,thin ne,ht,primaryDepthMix81,extra,no (by decide)]
 simp only[hpart,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,s2e,s2r,s3]
 rw[ud4];unfold count;ring
theorem ueHMix81 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈regular f):f.k i=2 /\
  GU (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primaryDepthMix81 f i=4233/\missDepthMix81 f i=239:=by
 have alk:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=>(by decide:(2:ℕ)≠3) (alk.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ PB f:=fun he=>alk.2 (Finset.mem_filter.mp (uoc f he)).2.2
 have no:i∉ones f:=fun ho=>(by decide:(2:ℕ)≠1) (alk.1.symm.trans (dyO ho))
 refine⟨alk.1,alk.2, ?_, ?_⟩
 ·simp[primaryDepthMix81,h,nt,ne,extra,no]
 ·simp[missDepthMix81,h,ne,extra,no]
theorem exc_siteMix81 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈PB f):f.k i=2/\exceptional f i/\missDepthMix81 f i=1909:=by
 have alk:=(Finset.mem_filter.mp (uoc f h)).2
 have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 alk.2
 exact⟨alk.1,alk.2,by simp[missDepthMix81,nr,h,extra]⟩
theorem u7mMix81 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈ones f):f.k i=1 /\ ¬exceptional f i /\
   ((f.F.coeff 0).coeff 5).eval (Polynomial.C (BinaryIRSProfile.domain i))=0 /\
   und.quartic f.F (BinaryIRSProfile.domain i)=0 /\
   primaryDepthMix81 f i=5903/\missDepthMix81 f i=1909:=by
 obtain⟨k,n,hd,h5⟩:=(Finset.mem_filter.mp h).2
 have nr:i∉regular f:=fun hr=>(by decide:(1:ℕ)≠2) (k.symm.trans (Finset.mem_filter.mp hr).2.1)
 have nt:i∉three f:=fun ht=>(by decide:(1:ℕ)≠3) (k.symm.trans (Finset.mem_filter.mp ht).2)
 have h4:=Polynomial.coeff_eq_zero_of_natDegree_lt hd
 rw [GU,Polynomial.coeff_map] at h4 h5
 exact⟨k,n,h5,h4,by simp [primaryDepthMix81,extra,h,nt,nr],by simp [missDepthMix81,extra,h,nr]⟩
theorem depth_leMix81 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
  primaryDepthMix81 f i<=7074:=by
 unfold primaryDepthMix81;split_ifs<;>omega
theorem hT_auxMix81 {q H:ℕ} (hq:q=1\/q=2) (hH:H<=42*q):H<=580000000*q:=by
 rcases hq with rfl | rfl<;>omega
theorem ugyMix81 {wf r t e:ℕ} (h:wf<=5677590):
 wf<=2*(3994*1476421+239*r+932*t+1909*e)-1:=by omega
theorem ugwMix81 {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
  q*(12045+2226)+h*2226<=580000000*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugvMix81 {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
  q*(12045+2226-5)+h*2225<=580000000*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugpMix81 {q pd:ℕ} (hq:q=1\/q=2) (hd:pd<=7074):
  q*(2226+2*pd)<=580000000*q+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugqMix81 {q H pd k:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hd:pd<=7074):
  q*(2225+2*(pd-k))<=580000000*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
theorem ugtMix81 {q H d:ℕ} (hq:q=1\/q=2) (hH:H<=42*q)
  (h1:d<=580000000*q+2226*H):d<=580093492*q:=by
 rcases hq with rfl | rfl<;>omega
open uia (aod pad bmv uAmoMix81)
noncomputable def topMix81 {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ:=
 if i∈PB f then 238 else 2226
theorem uCn4Mix81{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(T H:ℕ)(hH:H<=42*q) :
   ((∑i,Fintype.card (aod (pad 12045) (primaryDepthMix81 f i) 2226 (topMix81 f i) (uia.uo0 12045 2226 (topMix81 f i)) q T):ℕ):ℤ)-
     ((∑i,Fintype.card (aod (pad 12045-f.k i) (primaryDepthMix81 f i-f.k i) 2225 (topMix81 f i) (uia.uo0 12045 2226 (topMix81 f i)-5) q (T-H)):ℕ):ℤ) <=
   ((∑i,Fintype.card (FC (primaryDepthMix81 f i) 2226 q T):ℕ):ℤ)-
     ((∑i,Fintype.card (FC (primaryDepthMix81 f i-f.k i) 2225 q (T-H)):ℕ):ℤ) +
     ((PB f).card:ℤ)*(989527*((T:ℤ)+1)+5000000000000*q):=by
  have pt (i:I):
     (Fintype.card (aod (pad 12045) (primaryDepthMix81 f i) 2226 (topMix81 f i) (uia.uo0 12045 2226 (topMix81 f i)) q T):ℤ)-
     Fintype.card (aod (pad 12045-f.k i) (primaryDepthMix81 f i-f.k i) 2225 (topMix81 f i) (uia.uo0 12045 2226 (topMix81 f i)-5) q (T-H)) <=
     (Fintype.card (FC (primaryDepthMix81 f i) 2226 q T):ℤ)-
     Fintype.card (FC (primaryDepthMix81 f i-f.k i) 2225 q (T-H)) +
     (if i∈PB f then 989527*((T:ℤ)+1)+5000000000000*q else 0):=by
    by_cases h:i∈PB f
    · have hk:=(exc_siteMix81 f i h).1
      have nr:i∉regular f:=fun a=>(Finset.mem_filter.mp a).2.2 (exc_siteMix81 f i h).2.1
      have nt:i∉three f:=fun a=>(by decide:(2:ℕ)≠3) (hk.symm.trans (Finset.mem_filter.mp a).2)
      have em:primaryDepthMix81 f i=5903:=by simp[primaryDepthMix81,nr,nt,h,extra]
      have et:topMix81 f i=238:=if_pos h
      rw[et,em,hk,if_pos h,uia.uo0,if_pos (by decide)]
      exact uAmoMix81 q T H hH
    have lim:primaryDepthMix81 f i<=6000:=by
      by_cases h1:i∈ones f
      ·rw[(u7mMix81 f i h1).2.2.2.2.1];decide
      · simp only[primaryDepthMix81,extra,Finset.mem_union,h,h1,or_self,ite_false]
        split_ifs<;>omega
    have et:topMix81 f i=2226:=if_neg h
    rw[et,if_neg h,add_zero,uia.uo0,if_neg (by decide),bmv _ _ _ _ _ _ (by unfold pad;omega) (by omega)]
    have extra:Fintype.card (aod (pad 12045-f.k i) (primaryDepthMix81 f i-f.k i) 2225 2226 14266 q (T-H))=
        Fintype.card (FC (primaryDepthMix81 f i-f.k i) 2225 q (T-H)):=by
      refine uia.abl (uia.b2k _ _ _ _ _ _ _) (uia.bJT _ _ _ _) ?_
      rintro⟨⟨k,j,a,b⟩,i'⟩
      simp only[uia.Cell,uia.depth,uia.aW8,uia.bgV,ukq.akE,pad]
      omega
    rw[extra]
  have h:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>pt i)
  rw[Finset.sum_add_distrib,<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,nsmul_eq_mul] at h
  simp only[ugg] at h
  exact h
private theorem cap320Mix81{r n e d:ℕ}(hr:r+n<=2097152)(hn:n<=99880)(hc:3818*e+300*d<=80000000) :
  2*(3994*1476421+239*r+932*n+1909*e)-1+300*d+(12045-4)*434716<2*9124469321:=by
 have hs:=Nat.sub_le (2*(3994*1476421+239*r+932*n+1909*e)) 1
 linarith only[hr,hn,hc,hs]
theorem ugZMix81{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(window:Xo f)
  (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5677590)(n3:(three f).card<=99880)
  (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gapMix81: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (hexc:(extra f).card<=60000)
  (hE:K[X][X])(gate:uiU.Gate f.F hE (mixed q f.F))
  (deg:hE.natDegree<=434716)(mix73:3818*(extra f).card+300*hE.natDegree<=80000000)(safe:∀z∈S,uiU.a5V BinaryIRSProfile.domain f.F hE z)
  (pass:udxMix81 q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree (PB f).card (ones f).card (uo7 f).card hE.natDegree):
  PC u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=TS d
 let T:=580000000*q
 have height:H<=42*q:=window.height
 have hT:H<=T:=hT_auxMix81 hq height
 have hseed:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 obtain⟨part,h3⟩:=ugn f kcap
 have oldW:(weightMix81 f:ℤ)=affineWeightMix81 (count f.k 0) (count f.k 1) (count f.k 3) (tM f) ((PB f).card+(ones f).card):=by
  unfold weightMix81;have hA:A=1476421:=rfl
  rw[hA,h3,bmf,<-Nat.cast_add];exact uf1Mix81 (regular f).card _ _ _ _ _ part
 let W:=weightMix81 f+300*hE.natDegree
 have hW_eq:(W:ℤ)=affineWeightMix81 (count f.k 0) (count f.k 1) (count f.k 3) (tM f)
    ((PB f).card+(ones f).card)+300*hE.natDegree:=by
  unfold W;push_cast;rw[oldW]
 have roomS:1048575*12045<=W:=by
  have t:=pass.1;rw[<- hW_eq,zero_mul,add_zero] at t;exact_mod_cast t
 have hWF_le:f.WF<=W:=by
  clear*-roomS hi;omega
 have roomC:1048575*12040<=W-f.WF:=by
  have t:=pass.2.1;rw[<- hW_eq,zero_mul,add_zero] at t
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[t]
 have sr:q*12045<=T+1:=by dsimp only[T];clear*-hq;omega
 have cr:q*12040<=T-H+1:=by dsimp only[T];clear*-hq height;omega
 have lowG:(aay 1048575 (W) 2226 q T 12045 1:ℤ)<=
   2*(Fintype.card (Tg wY (W) 2226 q T 12045):ℤ):=by
  exact_mod_cast (uki wY (W) 2226 q T 12045 (by decide) roomS).1
 have highG:2*(Fintype.card (Tg wY (W-f.WF) 2225 q (T-H) 12040):ℤ)<=
   (aay 1048575 (W-f.WF) 2225 q (T-H) 12040 2:ℤ):=by
  exact_mod_cast (uki wY (W-f.WF) 2225 q (T-H) 12040 (by decide) roomC).2
 have se:(aay 1048575 (W) 2226 q T 12045 1:ℤ)=sourcePartMix81 q h (W) d.natDegree:=by
  rw[un8Mix81 _ _ _ roomS sr]
  unfold sourcePartMix81 T;push_cast;ring
 have ce:(aay 1048575 (W-f.WF) 2225 q (T-H) 12040 2:ℤ)=cofactorPartMix81 q H h (W) f.WF d.natDegree:=by
  rw[un5Mix81 _ _ _ _ _ hWF_le hT roomC cr]
  unfold cofactorPartMix81 T;push_cast;ring
 have pos:=ugrMix81 q H h hq hlo height hseed _ _ _ _ _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(tM f:ℤ):=
  bmo part
 have bGr (i:I):localCostMix81 q T H (primaryDepthMix81 f i) (f.k i) =
   (Fintype.card (FC (primaryDepthMix81 f i) 2226 q T):ℤ) -
    Fintype.card (FC (primaryDepthMix81 f i-f.k i) 2225 q (T-H)):=by
  have hd:=depth_leMix81 f i
  have r1:q*(2226+2*primaryDepthMix81 f i)<=T+1:=ugpMix81 hq hd
  have r2:q*(2225+2*(primaryDepthMix81 f i-f.k i))<=T-H+1:=ugqMix81 hq height hd
  have a:=TB (primaryDepthMix81 f i) 2226 q T r1
  have b:=TB (primaryDepthMix81 f i-f.k i) 2225 q (T-H) r2
  unfold localCostMix81;zify [hT] at a b;linarith only[a,b]
 have budget:(aay 1048575 (W-f.WF) 2225 q (T-H) 12040 2:ℤ) +
   2*outerCostMix81 q hE.natDegree +
   2*((∑ i,localCostMix81 q T H (primaryDepthMix81 f i) (f.k i)) +
    ((ones f).card:ℤ)*(14420586*((T:ℤ)+2226*H+1)) +
    ((regular f).card:ℤ)*((MY 4233 2226 239 12045)*((T:ℤ)+2226*H+1)-25894285310*q)+
    ((PB f).card:ℤ)*(989527*((T:ℤ)+1)+5000000000000*q+4098623*((T:ℤ)+1)+79789461230*H)-((uo7 f).card:ℤ)*4098623*((T:ℤ)+1)) <
   (aay 1048575 (W) 2226 q T 12045 1:ℤ):=by
  rw[se,ce,ugmMix81 f T H kcap]
  unfold rawMarginMix81 groupedDebtMix81 at pos;rw[<- hW_eq,<- hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;push_cast at pos ⊢;linarith only[pos]
 simp only[bGr] at budget;rw[ugg] at budget
 have rr:(Fintype.card (DG.aap 4233 2226 239 12045 q (T+2226*H)):ℤ) =
   (MY 4233 2226 239 12045:ℤ)*((T:ℤ)+2226*H+1)-25894285310*q:=by
  have hc:q*(12045+4*2226)<=T+2226*H+1:=by
   dsimp only[T]
   clear*-hq
   omega
  have ct:=DG.uvV 4233 2226 239 12045 q (T+2226*H) (by decide) (by decide) hc
  have tm:DG.usd 4233 2226 239 12045=155365711860:=by decide
  rw[tm] at ct
  generalize Fintype.card (DG.aap 4233 2226 239 12045 q (T+2226*H))=nn at ct ⊢
  clear*-ct
  zify at ct
  norm_num [MY] at ct ⊢
  linarith only[ct]
 have rone:(Fintype.card (uom.bcY 5903 2226 1909 12045 (T+2226*H)):ℤ) =
    14420586*((T:ℤ)+2226*H+1):=by
  rw [uom.count _ _ _ _ _ (by decide) (by decide)]
  norm_num
 have td:=tail_debtMix81 f (uo7 f) (fyv f) T H hT
 have totalRows:=uCn4Mix81 f T H height
 have nr:Module.finrank K (uiU.Batch hE 2226 150 9124469321 (580505722*q+1) H)<=
   2377*5*(150*hE.natDegree*(580505722*q+1)+9124469321*(300*(42*q))):=by
  exact(uiU.bOc gate.ht gate.hn ..).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 300 height)) _))
 have nrI:(Module.finrank K (uiU.Batch hE 2226 150 9124469321 (580505722*q+1) H):ℤ)<=outerCostMix81 q hE.natDegree:=by
  have p:=Int.ofNat_le.mpr nr
  unfold outerCostMix81;push_cast at p;linarith only[p]
 have num_surp:
   (∑ i,Fintype.card (aod (pad 12045) (primaryDepthMix81 f i) 2226 (topMix81 f i) (uia.uo0 12045 2226 (topMix81 f i)) q T)) +
    ((regular f).card*Fintype.card (DG.aap 4233 2226 239 12045 q (T+2226*H)) +
      (ones f).card*Fintype.card (uom.bcY 5903 2226 1909 12045 (T+2226*H))) +
    Fintype.card (ud2 ↥(PB f) 238 12045 T H (fun _=>1909)) +
    Module.finrank K (uiU.Batch hE 2226 150 9124469321 (580505722*q+1) H)+
    Fintype.card (Tg wY (W-f.WF) 2225 q (T-H) 12040) <
   Fintype.card (Tg wY (W) 2226 q T 12045) +
    (∑ i,Fintype.card (aod (pad 12045-f.k i) (primaryDepthMix81 f i-f.k i) 2225 (topMix81 f i) (uia.uo0 12045 2226 (topMix81 f i)-5) q (T-H))) +
    Fintype.card (ud7 ↥(PB f) 238 12045 T H (fun _=>1909) (uty (uo7 f))):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr,rone];push_cast at budget td totalRows ⊢;linarith only[lowG,highG,budget,td,totalRows,nrI]
 obtain⟨r,rmem,ronto⟩:=uex (regular f)
 let e:↥(PB f)->I:=Subtype.val
 have emem (i:↥(PB f)):e i∈PB f:=i.property
 have eonto (i:I)(hi:i∈PB f):∃ j,e j=i:=⟨⟨i,hi⟩,rfl⟩
 have ex65 (i:↥(PB f)):∃ r:ℕ,r<=5/\∃ L:Nu K,L≠0/\Pl L 0 (uty (uo7 f) i) H /\
    (localized (BinaryIRSProfile.domain (e i)) (linePow u₀ u₁ q (e i)) f.fc).coeff 0=
       (Polynomial.X:Nu K)^r*L:=by
  by_cases p:i.val∈uo7 f
  ·rw[uty,if_pos p]
   exact fyu f le_rfl _ p
  ·rw[uty,if_neg p]
   exact uxN f le_rfl _ (emem i)
 choose er er5 L Ln Lb Lf using ex65
 have facts (j:Fin (regular f).card):=ueHMix81 f (r j) (rmem j)
 obtain⟨o,omem,oonto⟩:=uex (ones f)
 have onefacts (j:Fin (ones f).card):=u7mMix81 f (o j) (omem j)
 let hybrid:Fin (regular f).card ⊕ Fin (ones f).card->I:=Sum.elim r o
 let lU:Fin (regular f).card ⊕ Fin (ones f).card->ℕ:=Sum.elim (fun _=>239) (fun _=>1909)
 have num_full:
   (∑ i,Fintype.card (aod (pad 12045) (primaryDepthMix81 f i) 2226 (topMix81 f i) (uia.uo0 12045 2226 (topMix81 f i)) q T)) +
    (∑ j,Fintype.card (uom.aWw (f.k (hybrid j)) (primaryDepthMix81 f (hybrid j)) 2226 (lU j) 12045 q (T+2226*H))) +
    Fintype.card (ud2 ↥(PB f) 238 12045 T H (fun _=>1909)) +
    Module.finrank K (uiU.Batch hE 2226 150 9124469321 (580505722*q+1) H)+
    Fintype.card (Tg wY (W-wdeg wY f.F) 2225 q (T-mixed q f.F) 12040) <
   Fintype.card (Tg wY (W) 2226 q T 12045) +
    (∑ i,Fintype.card (aod (pad 12045-f.k i) (primaryDepthMix81 f i-f.k i) 2225 (topMix81 f i) (uia.uo0 12045 2226 (topMix81 f i)-5) q (T-H))) +
    Fintype.card (ud7 ↥(PB f) 238 12045 T H (fun _=>1909) (uty (uo7 f))):=by
  have tc:(∑ j,Fintype.card (uom.aWw (f.k (hybrid j)) (primaryDepthMix81 f (hybrid j)) 2226 (lU j) 12045 q (T+2226*H))) =
     (regular f).card*Fintype.card (DG.aap 4233 2226 239 12045 q (T+2226*H))+(ones f).card*Fintype.card (uom.bcY 5903 2226 1909 12045 (T+2226*H)):=by
   rw [Fintype.sum_sum_type]
   apply congrArg₂ (· + ·)
   · have hh (j:Fin (regular f).card):f.k (hybrid (.inl j))=2:=(facts j).1
     have pp (j:Fin (regular f).card):primaryDepthMix81 f (hybrid (.inl j))=4233:=(facts j).2.2.1
     simp only[hh,pp,uom.b0b,lU,Sum.elim_inl,Finset.sum_const,
       Finset.card_univ,Fintype.card_fin,smul_eq_mul]
   · have hh (j:Fin (ones f).card):f.k (hybrid (.inr j))=1:=(onefacts j).1
     have pp (j:Fin (ones f).card):primaryDepthMix81 f (hybrid (.inr j))=5903:=(onefacts j).2.2.2.2.1
     simp only[hh,pp,uom.erk,lU,Sum.elim_inr,Finset.sum_const,
       Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  have gc:Fintype.card (Tg wY (W-wdeg wY f.F) 2225 q (T-mixed q f.F) 12040) =
    Fintype.card (Tg wY (W-f.WF) 2225 q (T-H) 12040):=
   ugk (congrArg (W - ·) f.fw) _ _ _ _ _ 0 0
  rw[tc,gc];exact num_surp
 have cover (i:I)(hi':i∈regular f): ∃ j,hybrid j=i/\lU j=239:=by
  obtain⟨j,hj⟩:=ronto i hi';exact⟨.inl j,hj,rfl⟩
 have HO (i:I)(non:missDepthMix81 f i≠0):
   (∃ j,hybrid j=i/\lU j=missDepthMix81 f i)\/(∃ j,e j=i/\1909=missDepthMix81 f i):=by
  by_cases hr:i∈regular f
  ·obtain⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨.inl j,hj,(ueHMix81 f i hr).2.2.2.symm⟩
  by_cases he:i∈PB f
  ·obtain⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_siteMix81 f i he).2.2.symm⟩
  by_cases ho:i∈ones f
  ·obtain⟨j,hj⟩:=oonto i ho;exact Or.inl ⟨.inr j,hj,(u7mMix81 f i ho).2.2.2.2.2.symm⟩
  ·simp[missDepthMix81,hr,he,ho,extra] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 have rcap:(regular f).card+(ones f).card<=2097152:=by
  have hs:=bF5 f;clear*-hs part;omega
 have lm:W+(12045-4)*434716<2*9124469321:=by
  unfold W weightMix81
  have hA:A=1476421:=rfl
  rw[hA];exact cap320Mix81 (by rw[h3];clear*-part;omega) n3 mix73
 have ln:T+(12045-4)*H<580505722*q+1:=by
  unfold T;clear*-height;omega
 have hwcap:wdeg wY f.F<=434716+5*wY:=by
  rw[f.fw];exact hi.trans (by decide)
 obtain⟨Q,E,proper,qcap,ec,sc,wt₀,ordQ,capQ⟩:=udj.caf
  (J:=12045) (JB:=12045) (by decide:1<wY) (by decide) hT le_rfl (by decide)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) hybrid e (regular f) 239 f.k (primaryDepthMix81 f) (missDepthMix81 f)
  lU (fun _=>1909) er cover HO f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  (urD f.F f.slope (f.degree 0) f.quartic) (by
   rintro(j|j)
   ·exact Or.inl (facts j).1
   ·exact Or.inr ⟨(onefacts j).1,(onefacts j).2.2.1,(onefacts j).2.2.2.1⟩)
  (by rintro(j|j);exact(facts j).2.1;exact(onefacts j).2.1)
  L (uty (uo7 f)) (fun j=>by unfold uty;split<;>decide) Ln er5 Lb Lf (fun j=>(exc_siteMix81 f (e j) (emem j)).2.1)
  238 (by decide) (topMix81 f) (fun i=>by unfold topMix81;split<;>decide) (fun i=>if_pos (emem i))
  (fun i h=>eonto i (by by_contra hz;have hh:topMix81 f i=2226:=if_neg hz;rw[hh] at h;omega))
  (fun i=>(depth_leMix81 f i).trans (by decide)) (fun i=>by decide) gate hwcap lm ln num_full
 have wt:tG Q wY+2*239*(regular f).card<=weightMix81 f+300*hE.natDegree+2226*(f.WF-(wY-1)):=by
  exact wt₀
 have rcard:(regular f).card+(ones f).card<=2097152:=by
  have hs:=bF5 f;clear*-hs part;omega
 rw[Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree<=580093492*q:=fun j a=>
  ugtMix81 hq height (sc j a)
 have dDc:3818*(extra f).card+300*hE.natDegree<=80000000/\(three f).card<=99880:=⟨mix73,n3⟩
 have qw:tG Q wY<=22364016884:=ufwMix81 hi dDc wt
 have forced (z:K)(hz:z∈S):three f⊆Az z:=by
  obtain⟨dz⟩:=native z hz;intro i hi';rw[<- dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact a5u f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain⟨dz⟩:=native z hzS
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (ubu f.F z) (P z)=0:=by
   rw[<- dz.message,<- dz.aed];unfold lY.kA.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,<- dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (safe z hzS) (P z) (Az z) pd root fit
   (by unfold W;have hh:=ugsMix81 f (Az z) many (forced z hzS);clear*-hh;omega)
 have arE (z:K)(hz:z∈S \ E):
   (tG Q wY:ℤ) -
    (∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(3994:ℤ)*((Az z).card-(A:ℤ))<=271435999:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufvMix81 kcap (forced z hzS) mix73 wt ordQ (gapMix81 z hzS)
 let cost:=5936200000000000000*q
 have ticket:adN u₀ u₁ q (S \ E) P Az cost:=
  adN.lineOrder Q 3994 20949 (580093492*q) 22364016884 271435999
   (priceWitnessMix81 q) (pricedMix81 q hq) proper qcap upper qw roots arE
 refine⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset, ?_,fun _=>ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end ProximityPrize.SubmissionBinaryLower.une
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY jF)
open ubi ubw ucZ ucK
open udD (G_val)
open lY ubQ sY ujF
open LG BE
open udj (three regular)
open ucg (count ueQ)
open Ef (tM)
open Fl (ji Ec)
section
open BetaKernel.aBJ
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
variable {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}
open ucl
def mixGuard81 (D:kA):Prop:=
 ((urW D).card:ℤ)+(D.n1:ℤ)<=20000 ∧
 0<=22776286-((D.W_F:ℤ)-5242874)-478*(D.n0:ℤ)-478*(D.n1:ℤ)+2820*(D.n3:ℤ)+3818*((urW D).card:ℤ)+300*((uiU.aC2 D).card:ℤ) ∧
 0<=6391483-((D.W_F:ℤ)-5242874)-172*(D.n0:ℤ)-172*(D.n1:ℤ)+1070*(D.n3:ℤ) ∧
 3173567970000<=10000000*((D.W_F:ℤ)-5242874)+25276482*(D.n0:ℤ)+12633427*(D.n1:ℤ)-11886707*(D.n3:ℤ) ∧
 320034184000<=1000000*((D.W_F:ℤ)-5242874)+2516032*(D.n0:ℤ)+1257832*(D.n1:ℤ)-1188497*(D.n3:ℤ)+267075*((urW D).card:ℤ)+111657*((uiU.aC2 D).card:ℤ)
set_option maxHeartbeats 6500000 in
theorem mixPayment81(hq:q=1\/q=2)(window:Xo f)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (ready:uiU.al8 f S)(hzS:z∈S)
  (row:mixGuard81 d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 unfold mixGuard81 at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,u52.di3 d] at row
 obtain⟨small,room,aw,short,jS⟩:=row
 obtain⟨hE,gateE,hd,safe⟩:=ready
 have oc:((uiU.aC2 d.D).card:ℤ)<=hE.natDegree:=
   Int.ofNat_le.mpr (uiU.dz4 d (safe z hzS).1 (safe z hzS).2)
 have n3:(three f).card<=99880:=by clear*-ev;omega
 have lowW:5242874≤f.WF:=window.lower
 have pp:PC u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
  by_cases de:hE.natDegree<=10000
  ·have ones:=une.bF5 f
   have ee:(PB f).card+(une.ones f).card<=20000:=by clear*-small ones;omega
   have ms:3818*(une.extra f).card+300*hE.natDegree<=80000000:=by
    rw[une.bmf];clear*-ee de;omega
   apply une.ugZMix81 hq f window cap upper n3 den red S P Az native gap
     (by rw[une.bmf];clear*-ee;omega) hE gateE hd ms (fun z hz=>(safe z hz).1)
   apply une.cross_passMix81 q hq
   ·positivity
   ·positivity
   ·positivity
   ·positivity
   ·positivity
   ·clear*-lowW;omega
   ·clear*-ev threeCount;omega
   ·positivity
   ·positivity
   ·clear*-ee;omega
   ·positivity
   ·positivity
   ·clear*-ee;omega
   ·exact_mod_cast de
   ·rw[une.bmf] at ms;exact_mod_cast ms
   ·linarith only[room,oc]
   ·linarith only[jS,oc]
  ·apply ueX.eAf.byR hq f window cap upper n3 S P Az native gap
     hE gateE hd (fun z hz=>(safe z hz).1) lowW ev
   ·clear*-de aw;omega
   ·clear*-de short;omega
 obtain⟨E',n,parts,cost,sub,cov,tickets,tot⟩:=pp
 refine⟨E',n,parts,cost,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 lia
end
end ProximityPrize.SubmissionBinaryLower.ucb
