import ProximityPrize.SubmissionBinaryLower.FreshPayer49
import ProximityPrize.SubmissionBinaryLower.HighFactor6410
import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407
import ProximityPrize.SubmissionBinaryLower.GateShort41B
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ut2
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
set_option maxHeartbeats 3200000
set_option maxRecDepth 34000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
open Residual6477
def zWP3 (t n m v E z:ℤ):Prop:=
 t<=256227/\
 v<=9639/\
 0<=-2534*n-2534*m+3370*v-3353*z-2534*E+982863832/\
 0<=-t-2534*n-2534*m+3370*v-3352*z-2534*E+982863833/\
 0 < 34941499328968067*t+82876706340682706*n+41434713830631802*m-42190687809957724*v-3080132902771547*z+69280477308*E-10129042393084608185817/\
 0 < 34941496969555656*t+82877228168977098*n+41435238457262982*m-42186646533838350*v-3080365260371283*z+596704949106*E-10129842050134167197554/\
 0 < 34941264611955920*t+82877755211291288*n+41435765499577172*m-42187347454358800*v-3079900337183526*z+1123747263296*E-10130533872250647674780/\
 0 < 69882998594168231*t+165753412530117374*n+82869427585646290*m-84381375542918200*v-6160265799921789*z+138560954616*E-20258084767685556940449/\
 0 < 69882993875343409*t+165754456186706158*n+82870476838908650*m-84373292990679452*v-6160730515121261*z+1193409898212*E-20259684081784674963923/\
 0 < 69882529160143937*t+165755510271334538*n+82871530923537030*m-84374694831720352*v-6159800668745747*z+2247494526592*E-20261067726017635918375
def live25 (t n m v E z:ℤ):Prop:=
 t<=256227/\
 v<=9639/\
 0<=-2534*n-2534*m+3370*v-3353*z-2534*E+989155282/\
 0<=-t-2534*n-2534*m+3370*v-3352*z-2534*E+989155283/\
 0 < 34930478692258652*t+82876709012168378*n+41434715140764442*m-42210099482533456*v-3080133037682867*z+69229498296*E-10126370327591187796989/\
 0 < 34930476333590496*t+82877230840181496*n+41435239767114348*m-42206062600776876*v-3080365395282603*z+596653688820*E-10127168070554526733357/\
 0 < 34930243975990760*t+82877757882495686*n+41435766809428538*m-42206763521297326*v-3079900472094846*z+1123696003010*E-10127861201218902873833/\
 0 < 69860957320769516*t+165753417873088718*n+82869430205911570*m-84420198888034240*v-6160266069744429*z+138458996592*E-20252740636703593138443/\
 0 < 69860952603433204*t+165754461529114954*n+82870479458611382*m-84412125124521080*v-6160730784943901*z+1193307377640*E-20254336122630271011179/\
 0 < 69860487888233732*t+165755515613743334*n+82871533543239762*m-84413526965561980*v-6159800938568387*z+2247392006020*E-20255722383959023292131
def Ridge6477 (t n m v E z:ℤ):Prop:=zWP3 t n m v E z\/live25 t n m v E z
def shape (J T refund:ℕ):Plan:=
 ⟨6478,3353,1267,2952,0,J,T,34112169126,275951899,5939900000000000000,refund,0,0⟩
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1054,10861536251,201,129,428036,10835166639,(if q=1 then 21694605738 else 37972741796),0,0⟩
private theorem loc0:rankKerD 6478 3353=110606694253/\localMoment 6478 3353=613056658311350:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc1:rankKerD 6478 3352=110580824397/\localMoment 6478 3352=612869128852224:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc2:rankKerD 6477 3352=110543009035/\localMoment 6477 3352=612587794802366:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc3:rankKerD 6476 3352=110505200378/\localMoment 6476 3352=612306547609078:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc4:rankKerD 7745 3353=163918510454/\localMoment 7745 3353=1043961905851691:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc5:rankKerD 7743 3352=163786252552/\localMoment 7743 3352=1042841677367294:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc6:rankKerD 9430 3353=251499308929/\localMoment 9430 3353=1880061052351286:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc7:rankKerD 9427 3352=251263568310/\localMoment 9427 3352=1877707530186966:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
namespace zWP3
private theorem ufc0:affineMoments 1048575 3353 19024 3354=![5626335,12576734170,0,0x2eda17592d6639,0x1cc489361190341fb,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:affineMoments 1048575 3353 19024 19024=![58175680,600525084620,0,0x8bd20b7b18643dc,0x1b4d9ebb6c7a6c5ebb2,0,0,0]:=by
 apply udB 1048575 3353 19024 3354 7835 0 3353 0 3354 0 0 (by decide) _ _ ufc0
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc2:affineMoments 1048575 3353 19024 19025=![58179033,600588872092,0,0x8bd5d8cca633260,0x1b4eb94528f48c29cf2,0,0,0]:=by
 rw[show (19025:ℕ)=19024+1 by decide,momentsNext,ufc1]
 decide +kernel
private theorem ufc3:affineMoments 1048575 3353 19024 22377=![63800337,713814112468,6285553080,0xa632970742d00d8,0x236c1c1ee9c074913d8,0x7656e15d359c74166,130115659408752,10539297614832]:=by
 apply udB 1048575 3353 19024 19025 1676 1 3353 2 3351 2 (-2) (by decide) _ _ ufc2
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc:affineMoments 1048575 3353 19024 22378=![63800338,713814134845,6285556433,0xa632975eabc9c56,0x236c1c3cc247607ac86,0x7656e5d6138b2d6b4,130115734438833,10539308857441]:=by
 rw[show (22378:ℕ)=22377+1 by decide,momentsNext,ufc3]
 decide +kernel
private theorem ufa0:affineMoments 1048575 3352 19020 3353=![5622981,12565488208,0,0x2ecf5dc18ecc88,0x1cbbc1a8e3cb842b2,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:affineMoments 1048575 3352 19020 19021=![58149951,600158442030,0,0x8bbc30f71a3a22a,0x1b483c0a45bed76f5a6,0,0,0]:=by
 apply udB 1048575 3352 19020 3353 7834 0 3352 0 3353 0 0 (by decide) _ _ ufa0
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa:affineMoments 1048575 3352 19020 22373=![63767903,713291824198,6279935128,0xa613758cf928e8e,0x23637cff7bb4f74b3a4,0x7635398706ebaa84e,129971109500440,10526743365880]:=by
 apply udB 1048575 3352 19020 19021 1676 1 3351 2 3351 2 (-2) (by decide) _ _ ufa1
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 6478 32436 34112169126 275951899 q (548100085*q)
  (5939900000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl <;> decide +kernel
theorem refund:ubo.usd 7745 3353 1267 19024=6*292646357605:=by decide +kernel
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) {t n m v E z:ℤ} (row:zWP3 t n m v E z):
 (shape 19024 547959259 292646357605).Pass q t n m v E z:=by
 obtain ⟨_,_,ws,wc,r0,r1,r2,r3,r4,r5⟩:=row
 refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
 ·norm_num [Plan.affineWeight,shape];clear * - ws;omega
 ·norm_num [Plan.affineWeight,shape];clear * - wc;omega
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num [Plan.rawMargin,Plan.affineWeight,Plan.sourcePart,Plan.cofactorPart,Plan.part,
    Plan.groupedDebt,Plan.localCost,shape,feeRows,ufc,ufa,loc0.1,loc0.2,loc1.1,loc1.2,loc2.1,loc2.2,loc3.1,loc3.2,loc4.1,loc4.2,loc5.1,loc5.2,loc6.1,loc6.2,loc7.1,loc7.2] <;> omega
end zWP3
namespace live25
private theorem ufc0:affineMoments 1048575 3353 19018 3354=![5626335,12576734170,0,0x2eda17592d6639,0x1cc489361190341fb,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:affineMoments 1048575 3353 19018 19018=![58155559,600142373138,0,0x8bbb3bc5eb89fe9,0x1b46ffdffa8abdf97eb,0,0,0]:=by
 apply udB 1048575 3353 19018 3354 7832 0 3353 0 3354 0 0 (by decide) _ _ ufc0
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc2:affineMoments 1048575 3353 19018 19019=![58158912,600206140492,0,0x8bbf08c8e35dd03,0x1b481a3c19099bcc56f,0,0,0]:=by
 rw[show (19019:ℕ)=19018+1 by decide,momentsNext,ufc1]
 decide +kernel
private theorem ufc3:affineMoments 1048575 3353 19018 22371=![63780216,713397653044,6285553080,0xa619c45e50250cb,0x236440c8fddc6f8e0f5,0x764e197a2fcaad3b6,130077946090272,10539297614832]:=by
 apply udB 1048575 3353 19018 19019 1676 1 3353 2 3351 2 (-2) (by decide) _ _ ufc2
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc:affineMoments 1048575 3353 19018 22372=![63780217,713397675415,6285556433,0xa619c4b5b31ec4f,0x236440e6d24a93be101,0x764e1df2bf236b79a,130078021100235,10539308857441]:=by
 rw[show (22372:ℕ)=22371+1 by decide,momentsNext,ufc3]
 decide +kernel
private theorem ufa0:affineMoments 1048575 3352 19014 3353=![5622981,12565488208,0,0x2ecf5dc18ecc88,0x1cbbc1a8e3cb842b2,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:affineMoments 1048575 3352 19014 19015=![58129836,599775905016,0,0x8ba563eb7130620,0x1b419e3906b4628ad06,0,0,0]:=by
 apply udB 1048575 3352 19014 3353 7831 0 3352 0 3353 0 0 (by decide) _ _ ufa0
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa:affineMoments 1048575 3352 19014 22367=![63747788,712875579472,6279935128,0xa5faa62ab044944,0x235ba323129332554bc,0x762c73a657b9be3de,129933429889672,10526743365880]:=by
 apply udB 1048575 3352 19014 19015 1676 1 3351 2 3351 2 (-2) (by decide) _ _ ufa1
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;clear * - hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 6478 32430 34112169126 275951899 q (548100103*q)
  (5939900000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl <;> decide +kernel
theorem refund:ubo.usd 7745 3353 1267 19018=6*292399798138:=by decide +kernel
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) {t n m v E z:ℤ} (row:live25 t n m v E z):
 (shape 19018 547959277 292399798138).Pass q t n m v E z:=by
 obtain ⟨_,_,ws,wc,r0,r1,r2,r3,r4,r5⟩:=row
 refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
 ·norm_num [Plan.affineWeight,shape];clear * - ws;omega
 ·norm_num [Plan.affineWeight,shape];clear * - wc;omega
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num [Plan.rawMargin,Plan.affineWeight,Plan.sourcePart,Plan.cofactorPart,Plan.part,
    Plan.groupedDebt,Plan.localCost,shape,feeRows,ufc,ufa,loc0.1,loc0.2,loc1.1,loc1.2,loc2.1,loc2.2,loc3.1,loc3.2,loc4.1,loc4.2,loc5.1,loc5.2,loc6.1,loc6.2,loc7.1,loc7.2] <;> omega
end live25
theorem ridgeBudget (q:ℕ):5939900000000000000*q+2097152*(42*q)<=uhT q:=by
 unfold uhT escapeReserve wcl
 omega
theorem weightBound (w wf nr nt:ℕ) (ht:wf<=5499101) (hv:nt<=9639)
 (h:w+2*1267*nr<=2*(6478*1476740+1267*nr+2952*nt)-1+3353*(wf-1048574)):
 w<=34112169126:=by
 have sub:wf-1048574<=4450527:=Nat.sub_le_sub_right ht 1048574
 have one:1<=2*(6478*1476740+1267*nr+2952*nt):=by exact Nat.succ_le_iff.mpr (by positivity)
 have eq:=Nat.sub_add_cancel one
 linarith only [eq,h,sub,hv]
private def full (J T refund:ℕ):Plan:={shape J T refund with W:=35189813487}
private theorem geometry (J T refund:ℕ) (lo:19018<=J) (hi:J<=19024) (seed:547959259<=T)
 (eq:ubo.usd 7745 3353 1267 J=6*refund):(full J T refund).Valid:=by
 refine ⟨by dsimp only [full,shape];decide,by dsimp only [full,shape];decide,?_,?_,eq,?_,by dsimp only [full,shape];decide,?_,by dsimp only [full,shape],?_⟩
 ·change 4<=J;omega
 ·change 2*7745<=J+3353;omega
 ·change J+42*3353+2*10697+42<=T;omega
 ·intro v e h
  change 2*(6478*1476740+2952*v+0*e)+3353*(5669630-1048574)<=35189813487+1
  clear * - h;omega
 ·simp [full,shape]
attribute [local irreducible] rankKerD localMoment
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 3353:ℤ)*(T+1)-q*(localMoment m 3353) -
  ((rankKerD (m-k) 3352:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 3352))
theorem charge_gap (wf:ℕ) (k:I->ℕ) (Az:Finset I):
 (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (k i)=G_val wf k Az:=by
 classical
 have hsum:(∑ i∈Az,ucU.charge (k i))=
  (((Az.filter fun i=>k i=1).card+3*(Az.filter fun i=>k i=2).card +
   5*(Az.filter fun i=>3<=k i).card:ℕ):ℤ) -
  ((Az.filter fun i=>k i=0).card:ℤ):=by
  have term (i:I):ucU.charge (k i)=(if k i=1 then (1:ℤ) else 0) +
   (if k i=2 then 3 else 0)+(if 3<=k i then 5 else 0) -
   (if k i=0 then 1 else 0):=by
   unfold ucU.charge;split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold G_val
 rw[hsum]
 ring
noncomputable def excTwo {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i:I=>f.k i=2/\exceptional f i
theorem ud4 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
 (excTwo f).card=exceptionalCount f:=by
 classical
 let B:=Finset.univ.filter (fun i:I=>f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
 have s:B.filter (fun i=> ¬exceptional f i)=regular f:=by unfold B regular;rw[Finset.filter_filter]
 have e:B.filter (exceptional f)=excTwo f:=by unfold B excTwo;rw[Finset.filter_filter]
 rw[s,e] at eq
 have hec:exceptionalCount f=B.card-(regular f).card:=rfl
 omega
noncomputable def weight {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(6478*A+1267*(regular f).card+2952*(three f).card)-1
noncomputable def primaryDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 6478+(if i∈regular f then 1267 else 0)+(if i∈three f then 2952 else 0)
noncomputable def missDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 1267 else 0)
theorem ugs {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (Az:Finset I) (many:A<=Az.card) (forced:three f ⊆ Az):
 weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
  (if i∈Az then 2*primaryDepth f i else 2*missDepth f i)=
   (if i∈Az then 2*6478 else 0) +
   (if i∈regular f then 2*1267 else 0) +
   (if i∈three f then 2*2952 else 0):=by
  by_cases hA:i∈Az
  ·by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>
    simp only[hA,hR,hT,ite_true,ite_false,primaryDepth]
  ·have nt:i ∉ three f:=fun ht=>hA (forced ht)
   by_cases hR:i∈regular f<;>
    simp only[hA,hR,nt,ite_true,ite_false,missDepth]
 have hsum (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weight;have hA:A=1476740:=rfl;rw[hA] at many ⊢
 exact (fun a r t (ha:1476740<=a)=>
  (by omega:2*(6478*1476740+1267*r+2952*t)-1 <
   a*(2*6478)+r*(2*1267)+t*(2*2952)))
  Az.card (regular f).card (three f).card many
theorem order_at (k r t l:ℕ) (hk:k<=3)
 (eq:resultantOrder (6478+r+t) k 3353<=l+2*r):
 (2*6478:ℤ)+2*(t:ℤ)+3353*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
theorem ufv {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
 {Az:Finset I} (kcap: ∀ i,f.k i<=3) (forced:three f ⊆ Az)
 (wt:ubm Q wY+2*1267*(regular f).card<=weight f+3353*(f.WF-(wY-1)))
 (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 3353<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2534 else 0))
 (gapHi:G_val f.WF f.k Az<82301):
 (ubm Q wY:ℤ) -
  (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
  2*(6478:ℤ)*((Az.card:ℤ)-(A:ℤ))<=275951899:=by
 classical
 have site (i:I):
  (12956:ℤ)+(if i∈three f then (5904:ℤ) else 0)+3353*(2*(f.k i:ℤ)-1)<=
   lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 1267 else 0) (if i∈three f then 2952 else 0)
   (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
   (by simpa only [primaryDepth,mul_ite,mul_zero] using ordQ i)
  push_cast at h;norm_num[mul_ite,mul_zero] at h ⊢;exact h
 have sumL:=Finset.sum_le_sum (s:=Az) (fun i _=>site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
  Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at sumL
 simp only[nsmul_eq_mul] at sumL
 have cg:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (f.k i):=
  (charge_gap f.WF f.k Az).symm
 have chEq:(∑ i∈Az,ucU.charge (f.k i))=∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (kcap i)]
 rw[chEq] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have wI:(ubm Q wY:ℤ)+2534*((regular f).card:ℤ)<=
  2*(6478*1476740+1267*((regular f).card:ℤ)+2952*((three f).card:ℤ))-1+3353*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1<=2*(6478*1476740+1267*(regular f).card+2952*(three f).card):=
   Nat.succ_le_iff.mpr (by positivity)
  have hW:(weight f:ℤ)=2*(6478*1476740+1267*((regular f).card:ℤ)+2952*((three f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476740:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=82300:=by clear * - cg gapHi;omega
 change _-_+2*(6478:ℤ)*((Az.card:ℤ)-(1476740:ℕ))<=(275951899:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG]
theorem ugm {u₀ u₁:I->K} {q:ℕ}
 (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
 (∑ i:I,localCost q T H (primaryDepth f i) (f.k i))=
  (count f.k 0:ℤ)*localCost q T H 6478 0 +
  (count f.k 1:ℤ)*localCost q T H 6478 1 +
  (exceptionalCount f:ℤ)*localCost q T H 6478 2 +
  ((regular f).card:ℤ)*localCost q T H 7745 2 +
  (count f.k 3:ℤ)*localCost q T H 9430 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have hpart: ∀ i:I,
  localCost q T H (primaryDepth f i) (f.k i)=
  (if i∈s0 then localCost q T H 6478 0 else 0) +
  (if i∈s1 then localCost q T H 6478 1 else 0) +
  (if i∈s2e then localCost q T H 6478 2 else 0) +
  (if i∈s2r then localCost q T H 7745 2 else 0) +
  (if i∈s3 then localCost q T H 9430 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=>h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=>h (Finset.mem_filter.mp ht).2
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  ·have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   ·have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 hex
    have he:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,primaryDepth]
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ excTwo f:=fun h=>hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,ht,primaryDepth]
 simp only[hpart,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,s2e,s2r,s3]
 rw[ud4];unfold count;ring
theorem ugg {α:Type*} (s:Finset α) (f g:α->ℕ):
 (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
theorem uex (S:Finset I):
 ∃ r:Fin S.card->I,(∀ j,r j∈S)/\(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=>(e r).val,fun r=>(e r).property,?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
theorem ueH {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (i:I) (h:i∈regular f):f.k i=2/\
 evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primaryDepth f i=7745/\missDepth f i=1267:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=>(by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 refine ⟨fibre.1,fibre.2,?_,?_⟩
 ·simp[primaryDepth,h,nt]
 ·simp[missDepth,h]
theorem depth_le {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
 primaryDepth f i<=10697:=by
 unfold primaryDepth;split_ifs<;>omega
theorem ugn {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i<=3):
 count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152/\
 (three f).card=count f.k 3:=by
 classical
 have sumk:=ucg.sum_by_k (Finset.univ:Finset I) f.k kcap (fun _=>1)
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
theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
 (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
theorem ugk {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
 Fintype.card (GradedSlots w W₁ s q T J d h₀)=
 Fintype.card (GradedSlots w W₂ s q T J d h₀):=by cases h;rfl
theorem ugx {n b:ℕ} (a:Fin n->ℕ) (s v J q T:ℕ)
 (same: ∀j,a j=b):
 (∑j,Fintype.card (ubo.TightTests (a j) s v J q T))=
 n*Fintype.card (ubo.TightTests b s v J q T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
private theorem payCore (J T₀ refund:ℕ) (lo:19018<=J) (hi:J<=19024) (seed:547959259<=T₀)
 (eq:ubo.usd 7745 3353 1267 J=6*refund)
 {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
  (price:uhe.allowance 6478 (J+4*3353) 34112169126 275951899 q ((T₀+3353*42)*q)
   (5939900000000000000*q) (priceWitness q)=true)
  (ht:(f.WF:ℤ)-5242874<=256227) (hv:(count f.k 3:ℤ)<=9639)
  (pass:(shape J T₀ refund).Pass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=T₀*q
 have height:H<=42*q:=window.height
 have hseed:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 obtain ⟨part,h3⟩:=ugn f kcap
 have high:f.WF<=5499101:=by clear * - ht;omega
 have wf:f.WF<=5669630:=high.trans (by decide)
 have n3:(three f).card<=9639:=by rw[h3];exact_mod_cast hv
 let plan:=full J T₀ refund
 have hp:plan.Valid:=geometry J T₀ refund lo hi seed eq
 obtain ⟨hT,sr,cr,hc,localBound⟩:=plan.seedBounds hp q H h height hseed
 change H<=T at hT
 have hW_eq:(weight f:ℤ)=plan.affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
  unfold weight
  rw[show A=1476740 from rfl,h3]
  simpa only [plan,full,shape,zero_mul,add_zero] using plan.weightEq hp (regular f).card _ _ _ _ part
 have roomS:1048575*(J+3353)+3353*d.natDegree<=weight f:=by
  have hw:1048575*((J:ℤ)+3353)+3353*d.natDegree<=plan.affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=pass.1.1
  rw[<-hW_eq] at hw
  exact_mod_cast hw
 have hWF_le:f.WF<=weight f:=by
  unfold weight;rw[show A=1476740 from rfl]
  exact wf.trans (by simpa only [plan,full,shape,zero_mul,add_zero] using plan.weightLarge hp (regular f).card (three f).card 0)
 have roomC:1048575*(J-4+3352)+3352*d.natDegree<=weight f-f.WF:=by
  have hw:=pass.1.2
  change 1048575*(((J-4:ℕ):ℤ)+3352)+3352*d.natDegree<=plan.affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f)-(((f.WF:ℤ)-5242874)+5242874) at hw
  rw[<-hW_eq] at hw
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[hw]
 have lowG:rectangleDimension 1048575 (weight f) 3353 q T J d.natDegree h 1<=
  2*(Fintype.card (GradedSlots wY (weight f) 3353 q T J d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f) 3353 q T J d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 3352 q (T-H) (J-4) d.natDegree h):ℤ)<=
  rectangleDimension 1048575 (weight f-f.WF) 3352 q (T-H) (J-4) d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f-f.WF) 3352 q (T-H) (J-4) d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 3353 q T J d.natDegree h 1=plan.sourcePart q h (weight f) d.natDegree:=
  plan.sourceEq hp _ _ _ _
 have ce:rectangleDimension 1048575 (weight f-f.WF) 3352 q (T-H) (J-4) d.natDegree h 2=
  plan.cofactorPart q H h (weight f) f.WF d.natDegree:=
  plan.cofactorEq hp _ _ _ _ _ _ hWF_le hT
 have pos:=plan.ugr q H h hq hlo height hseed ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
  (count f.k 3) (exceptionalCount f) d.natDegree pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i)=
  (Fintype.card (Seeds (primaryDepth f i) 3353 q T):ℤ) -
   Fintype.card (Seeds (primaryDepth f i-f.k i) 3352 q (T-H)):=by
  have hd:=depth_le f i
  have bound:q*(3353+2*10697)<=T-H+1:=localBound
  have r1:q*(3353+2*primaryDepth f i)<=T+1:=
   (Nat.mul_le_mul_left q (by clear * - hd;omega:3353+2*primaryDepth f i<=3353+2*10697)).trans
    (bound.trans (Nat.add_le_add_right (Nat.sub_le _ _) 1))
  have r2:q*(3352+2*(primaryDepth f i-f.k i))<=T-H+1:=
   (Nat.mul_le_mul_left q (by clear * - hd;omega:3352+2*(primaryDepth f i-f.k i)<=3353+2*10697)).trans bound
  have a:=udb (primaryDepth f i) 3353 q T r1
  have b:=udb (primaryDepth f i-f.k i) 3352 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 3352 q (T-H) (J-4) d.natDegree h 2 +
  2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
   ((regular f).card:ℤ)*((feeRows 7745 3353 1267 J)*((T:ℤ)+3353*H+1)-(refund:ℤ)*q)) <
  rectangleDimension 1048575 (weight f) 3353 q T J d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold Plan.rawMargin Plan.groupedDebt at pos
  rw[<-hW_eq,<-hnr,sub_add_cancel] at pos
  simp only [plan,full,shape,T,Nat.cast_zero,zero_mul,mul_zero,add_zero] at pos
  rw[<-sub_pos,<-sub_sub]
  exact pos
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.TightTests 7745 3353 1267 J q (T+3353*H)):ℤ)=
  (feeRows 7745 3353 1267 J:ℤ)*((T:ℤ)+3353*H+1)-(refund:ℤ)*q:=plan.regularCost hp q T H hc
 have num_surp:
  (∑ i,Fintype.card (Seeds (primaryDepth f i) 3353 q T)) +
   (regular f).card*Fintype.card (ubo.TightTests 7745 3353 1267 J q (T+3353*H)) +
   Fintype.card (GradedSlots wY (weight f-f.WF) 3352 q (T-H) (J-4) d.natDegree h) <
  Fintype.card (GradedSlots wY (weight f) 3353 q T J d.natDegree h) +
   (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 3352 q (T-H))):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget ⊢;linarith only[lowG,highG,budget]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 let e:Empty->I:=Empty.elim
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have num_full:
  (∑ i,Fintype.card (Seeds (primaryDepth f i) 3353 q T)) +
   (∑ j,Fintype.card (ubo.TightTests (primaryDepth f (r j)) 3353 1267 J q (T+3353*H))) +
   Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 3352 q (T-mixed q f.F) (J-4) d.natDegree h) <
  Fintype.card (GradedSlots wY (weight f) 3353 q T J d.natDegree h) +
   (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 3352 q (T-H))):=by
  have tc:(∑ j,Fintype.card (ubo.TightTests (primaryDepth f (r j)) 3353 1267 J q (T+3353*H)))=
   (regular f).card*Fintype.card (ubo.TightTests 7745 3353 1267 J q (T+3353*H)):=by
   exact ugx (fun j=>primaryDepth f (r j)) _ _ _ _ _ (fun j=>(facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 3352 q (T-mixed q f.F) (J-4) d.natDegree h)=
   Fintype.card (GradedSlots wY (weight f-f.WF) 3352 q (T-H) (J-4) d.natDegree h):=
   ugk (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i/\(1267:ℕ)=1267:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
  (∃ j,r j=i/\1267=missDepth f i)\/(∃ j,e j=i/\0=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  simp[missDepth,hr] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=uda.uAFu
  (W:=weight f) (s:=3353) (q:=q) (T:=T) (H:=H) (J:=J) (JB:=J+3353)
  (by decide:1<wY) (by decide) hT (Or.inr le_rfl)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1267 f.k (primaryDepth f) (missDepth f)
  (fun _=>1267) (fun _=>0) (fun _=>0) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=>(facts j).1) (fun j=>(facts j).2.1)
  (fun _=>0) (fun _=>0) (fun i=>nomatch i) (fun i=>nomatch i) (fun i=>nomatch i)
  (fun i=>nomatch i) (fun i=>nomatch i) (fun i=>nomatch i)
  (by simpa only [ud2,ud7,Fintype.card_sigma,Fintype.sum_empty,add_zero] using num_full)
 have rcard:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper:∀ j a,((Q.coeff j).coeff a).natDegree≤(T₀+3353*42)*q:=by
  intro j a
  apply (sc j a).trans
  change T₀*q+3353*H<=(T₀+3353*42)*q
  rw [Nat.add_mul,Nat.mul_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 3353 height) _
 have qw:ubm Q wY<=34112169126:=by
  unfold weight at wt
  rw[show A=1476740 from rfl,show wY-1=1048574 by decide] at wt
  exact weightBound _ _ _ _ high n3 wt
 have forced (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[<- dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact three_mem f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (ubu f.F z) (P z)=0:=by
   rw[<- dz.message,<- dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,<- dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
   (ugs f (Az z) many (forced z hzS))
 have deficit (z:K) (hz:z∈S \ E):
  (ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(6478:ℤ)*((Az z).card-(A:ℤ))<=275951899:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z hzS) wt ordQ (gap z hzS)
 let cost:=5939900000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 6478 (J+4*3353) ((T₀+3353*42)*q) 34112169126 275951899
   (priceWitness q) price proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset,?_,fun _=>ticket,?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm]
  exact (Nat.add_le_add_left exc cost).trans (ridgeBudget q)
theorem zWP3.pay {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (row:zWP3 ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 exact payCore 19024 547959259 292646357605 (by decide) (by decide) (by decide)
  zWP3.refund hq f window kcap d red S P Az native gap (zWP3.priced q hq)
  row.1 row.2.1 (zWP3.cross_pass q hq row)
theorem live25.pay {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (row:live25 ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 exact payCore 19018 547959277 292399798138 (by decide) (by decide) (by decide)
  live25.refund hq f window kcap d red S P Az native gap (live25.priced q hq)
  row.1 row.2.1 (live25.cross_pass q hq row)
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (row:Ridge6477 ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 rcases row with row|row
 ·exact zWP3.pay hq f window kcap d red S P Az native gap row
 ·exact live25.pay hq f window kcap d red S P Az native gap row
end ProximityPrize.SubmissionBinaryLower.ut2
