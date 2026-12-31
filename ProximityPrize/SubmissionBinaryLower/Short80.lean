import ProximityPrize.SubmissionBinaryLower.TopBand70
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ueX.Short80
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz udC ueS
open udH uda udR
open ucF (cut)
open udj (regular three interpolate uxF)
open ucg (count)
open ubx (linePow udz)
open udo (CapWitness)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
private theorem uow:
  affineMoments 1048575 1264 6794 1265 =
   ![800745,674761120,0,707537304023440,670922248540226980,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem u2C:
  affineMoments 1048575 1264 6794 6793 =
   ![7790901,28834605948,0,30235242178511796,138288853687085203228,0,0,0]:=by
 apply udB 1048575 1264 6794 1265 2764 0 1264 0 1265 0 0 (by decide) _ _ uow
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uox:
  affineMoments 1048575 1264 6794 6794 =
   ![7792165,28843192300,0,30244245611761980,138350014009153703140,0,0,0]:=by
 rw[show (6794:ℕ)=6793+1 by decide,momentsNext,u2C]
 decide+kernel
private theorem uoy:
  moments 1048575 1264 6794 =
   (7792165,28843192300,30244245611761980,138350014009153703140):=by
 rw[uj1,uox];rfl
private theorem uot:
  affineMoments 1048575 1263 6789 1264 =
   ![799480,673162160,0,705860675340920,668802989885521700,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem u2B:
  affineMoments 1048575 1263 6789 6788 =
   ![7779054,28769438678,0,30166909419345992,137874608563900400558,0,0,0]:=by
 apply udB 1048575 1263 6789 1264 2762 0 1263 0 1264 0 0 (by decide) _ _ uot
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uou:
  affineMoments 1048575 1263 6789 6789 =
   ![7780317,28778011922,0,30175899107876339,137935630569644395994,0,0,0]:=by
 rw[show (6789:ℕ)=6788+1 by decide,momentsNext,u2B]
 decide+kernel
private theorem uov:
  moments 1048575 1263 6789 =
   (7780317,28778011922,30175899107876339,137935630569644395994):=by
 rw[uj1,uou];rfl
private theorem uym:
  rankKerD 2253 1264=4956814939/\localMoment 2253 1264=9748747957412:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uyn:
  rankKerD 2253 1263=4953786253/\localMoment 2253 1263=9740785162740:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uyo:
  rankKerD 2252 1263=4948891138/\localMoment 2252 1263=9727962983112:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uyp:
  rankKerD 2251 1263=4943998550/\localMoment 2251 1263=9715152185092:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uyq:
  rankKerD 2386 1264=5630832339/\localMoment 2386 1264=11558977647030:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uyr:
  rankKerD 2384 1263=5616894760/\localMoment 2384 1263=11520833305300:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uyk:
  rankKerD 2763 1264=7784518354/\localMoment 2763 1264=17889973107092:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uyl:
  rankKerD 2760 1263=7761031564/\localMoment 2760 1263=17817757483196:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
def priceWitness(q:ℕ):CapWitness:=
 ⟨true,366,10617990953,76,308,427618,3760404141,(if q=1 then 14376297942 else 26873466439),0,0⟩
theorem priced(q:ℕ)(hq:q=1\/q=2):
  uhe.allowance 2253 11849 12608863797 115223999 q (1570053088*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
noncomputable def ufJ {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(de:ℕ):ℕ:=
 4506*A6430+266*(regular f).card+652*de+1020*(three f).card -
  1
noncomputable def ucC {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ:=
 if f.k i=0 then 2253
 else if f.k i=1 then 2253
 else if f.k i=2 then (if i∈regular f then 2386 else 2253)
 else 2763
noncomputable def ufg {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ:=
 if i∈regular f then 133 else 0
def uc6(q T H m k:ℕ):ℤ:=
 (rankKerD m 1264:ℤ)*(T+1)-q*localMoment m 1264 -
  ((rankKerD (m-k) 1263:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 1263)
def uhE(q T H:ℕ)(n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 2253 0 +
 (n₁:ℤ)*uc6 q T H 2253 1 +
 (nₑ:ℤ)*uc6 q T H 2253 2 +
 (nᵣ:ℤ)*uc6 q T H 2386 2 +
 (n₃:ℤ)*uc6 q T H 2763 3
def ueB(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ nᵣ nₑ de:ℕ):ℤ:=
 let T:=1570000000*q
 ((W+1)*(((T:ℤ)+1)*7792165-q*28843192300) -
  (((T:ℤ)+1)*30244245611761980-q*138350014009153703140)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*7780317-q*28778011922) -
  (((T:ℤ)-H+1)*30175899107876339-q*137935630569644395994)) -
 2*(uhE q T H n₀ n₁ n₃ nᵣ nₑ +
  (nᵣ:ℤ)*((feeRows 2386 1264 133 6793:ℤ)*((T:ℤ)+1264*H+1)-4609418373*q) +
  1591*5*(326*(de:ℤ)*(1570285138*q+1)+5116000000*(652*(42*(q:ℤ)))))
def ug6(q:ℕ)(upper:Bool)(t n₀ n₁ n₃ nₑ de:ℤ):ℤ:=
 if q=1 then
  if upper then
   -3903761048773037169276+12215068592995081*t+30733352242010700*n₀+15362717187769386*n₁-14531547624973504*n₃+16890557642*nₑ+3983722167273428*de
  else
   -3903757596075788140080+12215068919768395*t+30733335195625092*n₀+15362699730194118*n₁-14531662171533268*n₃-977995018*nₑ+3983509111072700*de
 else
  if upper then
   -7807522095061041554484+24430137178209845*t+61466704464445994*n₀+30725434365753596*n₁-29063095240691166*n₃+33781115284*nₑ+7967444332008620*de
  else
   -7807515189666543496092+24430137831756473*t+61466670371674778*n₀+30725399450603060*n₁-29063324333810694*n₃-1955990036*nₑ+7967018219607164*de
theorem unk(q:ℕ)(hq:q=1\/q=2)(upper:Bool)
  (t:ℤ)(n₀ n₁ n₃ nᵣ nₑ de:ℕ)(partition:n₀+n₁+n₃+nᵣ+nₑ=2097152):
  ueB q (4506*A6430-1+266*(nᵣ:ℤ)+652*(de:ℤ)+1020*(n₃:ℤ))
   (t+5242874) ((if upper then 42 else 0)*q) n₀ n₁ n₃ nᵣ nₑ de =
  ug6 q upper t n₀ n₁ n₃ nₑ de:=by
 have part:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases hq with rfl | rfl<;>cases upper<;>
  norm_num[ueB,ug6,uhE,uc6,feeRows,A6430,
   uym.1,uym.2,uyn.1,uyn.2,
   uyo.1,uyo.2,uyp.1,uyp.2,
   uyq.1,uyq.2,uyr.1,uyr.2,
   uyk.1,uyk.2,uyl.1,uyl.2,part]<;>
  ring
private theorem usC(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ nᵣ nₑ de:ℕ)
  (hp:0<q)(hi:H<=42*q)
  (p0:0<ueB q W WF 0 n₀ n₁ n₃ nᵣ nₑ de)
  (p1:0<ueB q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ de):
  0<ueB q W WF H n₀ n₁ n₃ nᵣ nₑ de:=by
 have eq:(42*(q:ℤ))*ueB q W WF H n₀ n₁ n₃ nᵣ nₑ de =
   ((42*(q:ℤ))-H)*ueB q W WF 0 n₀ n₁ n₃ nᵣ nₑ de +
   (H:ℤ)*ueB q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ de:=by
  unfold ueB uhE uc6
  push_cast;ring
 by_contra! hle
 have hL:42*(q:ℤ)*ueB q W WF H n₀ n₁ n₃ nᵣ nₑ de<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0<=(H:ℤ):=Int.natCast_nonneg H
 have h2:0<=42*(q:ℤ)-H:=by omega
 rcases(show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with a | a
 ·have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
theorem ok9(q:ℕ)(hq:q=1\/q=2)(t:ℤ)(n₀ n₁ n₃ nₑ de:ℕ)
  (hv:nₑ+3*n₃<=296264)
  (row:3195856837851<=10000000*t+25160181*n₀+12576842*n₁-11896505*n₃+3261143*de):
  0<ug6 q false t n₀ n₁ n₃ nₑ de/\0<ug6 q true t n₀ n₁ n₃ nₑ de:=by
 rcases hq with rfl | rfl<;>norm_num[ug6]<;>constructor<;>
  linarith only[row,show (nₑ:ℤ)+3*n₃<=296264 by omega,Int.natCast_nonneg n₀,
   Int.natCast_nonneg n₁,Int.natCast_nonneg n₃,Int.natCast_nonneg nₑ,Int.natCast_nonneg de]
open ueF ucb udR ucF uby ubY udo
open uia (Pick pad all_pick)
open ucu (exceptionalCount)
open ubx (A)
private theorem un8(W q T:ℕ)(h:1048575*6793<=W)(r:q*6793<=T+1):
  (linearDimension 1048575 W 1264 q T 6793 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*7792165-q*28843192300) -
    (((T:ℤ)+1)*30244245611761980-q*138350014009153703140):=by
 have ss:=ulF 1048575 W 1264 q T 6793 1 (by decide) (by decide) h r
 dsimp only at ss;rw[uoy] at ss;dsimp only at ss;zify at ss;linear_combination ss
private theorem un5(W WF q T H:ℕ)(hW:WF<=W)(hT:H<=T)
  (h:1048575*6788<=W-WF)(r:q*6788<=T-H+1):
  (linearDimension 1048575 (W-WF) 1263 q (T-H) 6788 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*7780317-q*28778011922) -
    (((T:ℤ)-H+1)*30175899107876339-q*137935630569644395994):=by
 have cs:=ulF 1048575 (W-WF) 1263 q (T-H) 6788 2 (by decide) (by decide) h r
 dsimp only at cs;rw[uov] at cs;dsimp only at cs;zify [hW,hT] at cs;linear_combination cs
private theorem un7{u₀ u₁:I->K}{q:ℕ}
  (f:Model u₀ u₁ q)(T H:ℕ)(kcap: ∀ i,f.k i<=3):
  (∑ i:I,uc6 q T H (ucC f i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card
    (Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card:=by
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have hpart: ∀ i:I,
   uc6 q T H (ucC f i) (f.k i) =
    (if i∈s0 then uc6 q T H 2253 0 else 0) +
    (if i∈s1 then uc6 q T H 2253 1 else 0) +
    (if i∈s2e then uc6 q T H 2253 2 else 0) +
    (if i∈s2r then uc6 q T H 2386 2 else 0) +
    (if i∈s3 then uc6 q T H 2763 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC]
  ·by_cases hr:i∈regular f<;>simp[s0,s1,s2e,s2r,s3,hki,hr,ucC]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC]
 simp only[hpart,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private theorem urQ{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i<=3)(Az:Finset I):
  (f.WF:ℤ)-1048574 - ∑ i∈Az,(2*(f.k i:ℤ)-1)=G_val f.WF f.k Az:=by
 have hsum:(∑ i∈Az,(2*(f.k i:ℤ)-1)) =
   (((Az.filter fun i=>f.k i=1).card+3*(Az.filter fun i=>f.k i=2).card +
    5*(Az.filter fun i=>3<=f.k i).card:ℕ):ℤ) -
   ((Az.filter fun i=>f.k i=0).card:ℤ):=by
  have term (i:I):(2*(f.k i:ℤ)-1)=(if f.k i=1 then (1:ℤ) else 0) +
    (if f.k i=2 then 3 else 0)+(if 3<=f.k i then 5 else 0) -
    (if f.k i=0 then 1 else 0):=by
   have hk:=kcap i;interval_cases f.k i<;>norm_num
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold G_val;rw[hsum,show ((wY-1:ℕ):ℤ)=1048574 by decide];ring
private theorem un6{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i<=3)(wfLo:5242874<=f.WF)(wfHi:f.WF<=5675552)
  (Az:Finset I)(many:A6430<=Az.card)(forced:three f⊆Az)
  (de:ℕ):
  ufJ f de < 2*326*de + ∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:=by
 have hsite (i:I):
   (if i∈Az then 2*ucC f i else 2*ufg f i) =
    (if i∈Az then 4506 else 0)+(if i∈regular f then 266 else 0) +
    (if i∈three f then 1020 else 0):=by
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  by_cases hA:i∈Az
  ·interval_cases hki:f.k i
   ·have nr:=notreg (by decide);simp[hA,hki,nr,three,ucC]
   ·have nr:=notreg (by decide);simp[hA,hki,nr,three,ucC]
   ·by_cases hr:i∈regular f<;>simp[hA,hki,hr,three,ucC]
   ·have nr:=notreg (by decide);simp[hA,hki,nr,three,ucC]
  ·have nt:i ∉ three f:=fun ht=>hA (forced ht)
   by_cases hr:i∈regular f<;>simp[hA,hr,nt,ufg]
 have hsum:((∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ) =
   4506*(Az.card:ℤ)+266*((regular f).card:ℤ)+1020*((three f).card:ℤ):=by
  simp only[hsite,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,
   Finset.sum_const,smul_eq_mul];push_cast;ring
 have hW:(ufJ f de:ℤ) =
   4506*A6430-1+266*((regular f).card:ℤ)+1020*((three f).card:ℤ)+652*de:=by
  unfold ufJ A6430;omega
 apply Int.ofNat_lt.mp;rw[Nat.cast_add,hsum,hW]
 have hA:(1476501:ℤ)<=(Az.card:ℤ):=by exact_mod_cast many
 have hA6430:(A6430:ℤ)=1476501:=rfl
 rw[hA6430];omega
theorem shortPaid9{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (hE:K[X][X])(gate:uiU.Gate f.F hE (mixed q f.F))
  (deg:hE.natDegree<=10000)(safe:∀z∈S,uiU.Clear BinaryIRSProfile.domain f.F hE z)
  (wfLo:5242874<=f.WF)(evCap:exceptionalCount f+3*(three f).card<=296264)
  (aw:0<=9179738-((f.WF:ℤ)-5242874)-266*count f.k 0-266*count f.k 1+1552*count f.k 3+652*hE.natDegree)
  (row:3195856837851<=10000000*((f.WF:ℤ)-5242874)+25160181*count f.k 0+12576842*count f.k 1-11896505*count f.k 3+3261143*hE.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let T:=1570000000*q
 let W:=ufJ f hE.natDegree
 have height:H<=42*q:=window.height
 let exc2:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 obtain⟨part,h3eq⟩:=une.ugn f kcap
 have hpart:count f.k 0+count f.k 1+count f.k 3+(regular f).card+exc2.card=2097152:=by
  have hp: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
   intro i;have hk:=kcap i
   have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   ·simp[notreg (by decide)]
   ·simp[notreg (by decide)]
   ·by_cases hr:i∈regular f<;>simp[hr]
   ·simp[notreg (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=>hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at hs
  have hreg:(Finset.univ.filter fun i:I=>i∈regular f)=regular f:=by ext i;simp
  rw[hreg] at hs;exact hs
 have ee:exc2.card=exceptionalCount f:=by clear*-hpart part;omega
 have hEvCap:exc2.card+3*count f.k 3<=296264:=by rw[ee,<- h3eq];exact evCap
 have hpass:=ok9 q hq ((f.WF:ℤ)-5242874) _ _ _ _ hE.natDegree hEvCap row
 have hWint:(W:ℤ)=4506*A6430-1+266*((regular f).card:ℤ)+652*(hE.natDegree:ℤ)+1020*(count f.k 3:ℤ):=by
  dsimp only[W,ufJ,A6430];rw[h3eq];omega
 have hs9:1048575*6793<=W/\1048575*6788<=W-f.WF/\f.WF<=W:=by
  clear*-hWint hpart hEvCap aw wfLo
  unfold A6430 at hWint
  omega
 obtain⟨hsr,hcr,hWle⟩:=hs9
 have hp0:0<ueB q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hE.natDegree:=by
  have he:=unk q hq false ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hE.natDegree hpart
  rw[ite_eq_right Bool.false_ne_true,<- hWint,zero_mul,show (f.WF:ℤ)-5242874+5242874=(f.WF:ℤ) by ring] at he
  exact he.symm ▸ hpass.1
 have hp1:0<ueB q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hE.natDegree:=by
  have he:=unk q hq true ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hE.natDegree hpart
  rw[ite_eq_left rfl,<- hWint,show (f.WF:ℤ)-5242874+5242874=(f.WF:ℤ) by ring] at he
  exact he.symm ▸ hpass.2
 have hpos:0<ueB q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hE.natDegree:=
  usC q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hE.natDegree
   (by rcases hq with rfl | rfl<;>decide) height hp0 hp1
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have hrt:q*6793<=T+1:=by rcases hq with rfl | rfl<;>decide
 have hrc:q*6788<=T-H+1:=by rcases hq with rfl | rfl<;>omega
 have hloc (i:I):
   uc6 q T H (ucC f i) (f.k i) =
    (Fintype.card (Seeds (ucC f i) 1264 q T):ℤ) -
     Fintype.card (Seeds (ucC f i-f.k i) 1263 q (T-H)):=by
  have hd:ucC f i<=2763:=by unfold ucC;split_ifs<;>omega
  have hr1:q*(1264+2*ucC f i)<=T+1:=by rcases hq with rfl | rfl<;>omega
  have hr2:q*(1263+2*(ucC f i-f.k i))<=T-H+1:=by
   have:=Nat.sub_le (ucC f i) (f.k i)
   rcases hq with rfl | rfl<;>omega
  have a:=udb (ucC f i) 1264 q T hr1
  have b:=udb (ucC f i-f.k i) 1263 q (T-H) hr2
  unfold uc6;zify [hT] at a b;linarith only[a,b]
 have hlow:=(uki wY W 1264 q T 6793 (by decide) hsr).1
 have hhigh:=(uki wY (W-f.WF) 1263 q (T-H) 6788 (by decide) hcr).2
 have hse:=un8 W q T hsr hrt
 have hce:=un5 W f.WF q T H hWle hT hcr hrc
 let R:= ↥(regular f)
 have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
 have hRdepth (r:R):ucC f r.val=2386:=by
  have hr:=(Finset.mem_filter.mp r.property).2.1
  simp[ucC,hr,r.property]
 have rr:(Fintype.card (ubo.TightTests 2386 1264 133 6793 q (T+1264*H)):ℤ) =
   (feeRows 2386 1264 133 6793:ℤ)*((T:ℤ)+1264*H+1)-4609418373*q:=by
  have hc:q*(6793+4*1264)<=T+1264*H+1:=by
   dsimp only[T]
   clear*-hq
   omega
  have ct:=ubo.uvV 2386 1264 133 6793 q (T+1264*H) (by decide) (by decide) hc
  have tm:ubo.usd 2386 1264 133 6793=27656510238:=by decide
  rw[tm] at ct
  generalize Fintype.card (ubo.TightTests 2386 1264 133 6793 q (T+1264*H))=nn at ct ⊢
  clear*-ct
  zify at ct
  norm_num [feeRows] at ct ⊢
  linarith only[ct]
 have nr:Module.finrank K (uiU.Batch hE 1264 326 5116000000 (1570285138*q+1) H)<=
   1591*5*(326*hE.natDegree*(1570285138*q+1)+5116000000*(652*(42*q))):=by
  exact(uiU.batch_rank78 gate.ht gate.hn ..).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 652 height)) _))
 have hsurp:
   (∑ i:I,Fintype.card (Seeds (ucC f i) 1264 q T))+
   (regular f).card*Fintype.card (ubo.TightTests 2386 1264 133 6793 q (T+1264*H))+
   Module.finrank K (uiU.Batch hE 1264 326 5116000000 (1570285138*q+1) H)+
   Fintype.card (TotalSlots wY (W-wdeg wY f.F) 1263 q (T-mixed q f.F) (6793-5)) <
   Fintype.card (TotalSlots wY W 1264 q T 6793)+
   (∑ i:I,Fintype.card (Seeds (ucC f i-f.k i) 1263 q (T-H))):=by
  rw[f.fw]
  have hlin:
    (linearDimension wY (W-f.WF) 1263 q (T-H) 6788 2:ℤ) +
    2*((∑ i:I,uc6 q T H (ucC f i) (f.k i)) +
    ((regular f).card:ℤ)*Fintype.card (ubo.TightTests 2386 1264 133 6793 q (T+1264*H)) +
    1591*5*(326*(hE.natDegree:ℤ)*(1570285138*q+1)+5116000000*(652*(42*(q:ℤ))))) <
    (linearDimension wY W 1264 q T 6793 1:ℤ):=by
   rw[un7 f T H kcap,rr]
   change (linearDimension 1048575 (W-f.WF) 1263 q (T-H) 6788 2:ℤ)+_ <
    (linearDimension 1048575 W 1264 q T 6793 1:ℤ)
   rw[hse,hce]
   unfold ueB at hpos
   dsimp only[T,H,W,exc2] at hpos ⊢
   linarith only[hpos]
  simp only[hloc,Finset.sum_sub_distrib,<- Nat.cast_sum] at hlin
  have h1:2*(Fintype.card (TotalSlots wY (W-f.WF) 1263 q (T-H) 6788):ℤ)<=
    (linearDimension wY (W-f.WF) 1263 q (T-H) 6788 2:ℤ):=by exact_mod_cast hhigh
  have h2:(linearDimension wY W 1264 q T 6793 1:ℤ)<=
    2*(Fintype.card (TotalSlots wY W 1264 q T 6793):ℤ):=by exact_mod_cast hlow
  change _+Fintype.card (TotalSlots wY (W-f.WF) 1263 q (T-H) 6788) < _
  zify at nr ⊢
  simp only[Nat.cast_sum] at hlin
  linarith only[hlin,nr,h1,h2]
 have hdepth (i:I):ucC f i<=2763:=by unfold ucC;split_ifs<;>omega
 have full (i:I):Fintype.card (Pick (pad 6793) (ucC f i) 1264 1264 (uia.uo0 6793 1264 1264) q T)=
   Fintype.card (Seeds (ucC f i) 1264 q T):=by
  have u:=hdepth i
  rw[uia.uo0,if_neg (by decide),all_pick _ _ _ _ _ _ (by unfold pad;omega) (by omega)]
 have full' (i:I):Fintype.card (Pick (pad 6793-f.k i) (ucC f i-f.k i) 1263 1264 (uia.uo0 6793 1264 1264-5) q (T-H))=
   Fintype.card (Seeds (ucC f i-f.k i) 1263 q (T-H)):=by
  have lim:=hdepth i
  rw[uia.uo0,if_neg (by decide)]
  refine uia.same (uia.picked _ _ _ _ _ _ _) (uia.seeds _ _ _ _) ?_
  rintro⟨⟨k,j,a,b⟩,i'⟩
  simp only[uia.Cell,uia.depth,uia.chosen,uia.within,ukq.localWeight,pad]
  omega
 have reg2 (r:R):f.k r.val=2:=(Finset.mem_filter.mp r.property).2.1
 have tt:(∑ r:R,Fintype.card (uom.Sites (f.k r.val) (ucC f r.val) 1264 133 6793 q (T+1264*H)))=
   (regular f).card*Fintype.card (ubo.TightTests 2386 1264 133 6793 q (T+1264*H)):=by
  simp only[reg2,hRdepth,uom.sites_two,Finset.sum_const,Finset.card_univ,hRcard,smul_eq_mul]
 have lm:W+(6793-4)*432678<2*5116000000:=by
  clear*-deg n3 hpart h3eq
  unfold W ufJ A6430
  omega
 have ln:T+(6793-4)*H<1570285138*q+1:=by unfold T;clear*-height;omega
 have hwcap:wdeg wY f.F<=432678+5*wY:=by rw[f.fw];exact hi.trans (by decide)
 obtain⟨Q,E,qn,qd,exc,zcap,wt,ord,capQ⟩:=udj.uBdm
  (W:=W) (J:=6793) (JB:=6793) (bd:=326) (s:=1264) (by decide:1<wY) (by decide) hT le_rfl (by decide)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) (Subtype.val:R->I) (Empty.elim:Empty->I)
  (regular f) 133 f.k (ucC f) (ufg f) (fun _=>133) (fun _=>0) (fun _=>0)
  (fun i hi=>⟨⟨i,hi⟩,rfl,rfl⟩)
  (fun i hi=>by
   left
   by_cases hr:i∈regular f
   ·exact⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
   ·exact(hi (by simp[ufg,hr])).elim)
  f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  (urD f.F f.slope (f.degree 0) f.quartic)
  (fun r=>Or.inl (reg2 r)) (fun r=>(Finset.mem_filter.mp r.property).2.2)
  (fun _=>0) (fun _=>0) (fun r=>nomatch r) (fun r=>nomatch r) (fun r=>nomatch r)
  (fun r=>nomatch r) (fun r=>nomatch r) (fun r=>nomatch r)
  0 (by decide) (fun _=>1264) (fun _=>by decide) (fun r=>nomatch r)
  (fun _ h=>(lt_irrefl _ h).elim) (fun i=>(hdepth i).trans (by decide)) (fun _=>by decide)
  gate hwcap lm ln (by
   have v2:Fintype.card (ud2 Empty 0 6793 T H (fun _=>0))=0:=by simp [ud2]
   have v7:Fintype.card (ud7 Empty 0 6793 T H (fun _=>0) (fun _=>0))=0:=by simp [ud7]
   simp only[full,full',tt,v2,v7,add_zero]
   rw[<- tt] at hsurp
   exact hsurp)
 have hEcard:E.card<=2097152*(42*q):=by
  have hRle:Fintype.card R<=2097152:=by
   rw[hRcard];exact(Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
  exact exc.trans (Nat.mul_le_mul hRle height)
 have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree<=1570053088*q:=by
  intro j a
  have:T+1264*H<=1570053088*q:=by dsimp only[T,H];omega
  exact(zcap j a).trans this
 have hWmax:ubm Q wY<=12608863797:=by
  have h1:ubm Q wY+266*(regular f).card <=
    W+1264*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
  clear*-h1 deg n3 hi
  unfold W ufJ A6430 at h1
  omega
 have forced (z:K)(hz:z∈S):three f⊆Az z:=by
  obtain⟨dz⟩:=native z hz;intro i hi';rw[<- dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact(Finset.mem_filter.mp hi').2
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain⟨dz⟩:=native z hzS
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (ubu f.F z) (P z)=0:=by
   rw[<- dz.message,<- dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,<- dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (safe z hzS) (P z) (Az z) pd root fit
   (un6 f kcap wfLo hi (Az z) many (forced z hzS) hE.natDegree)
 have hDef: ∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(2253:ℤ)*((Az z).card-(A6430:ℤ))<=115223999:=by
  intro z hz
  have hsite (i:I):
    (4506:ℤ)+1264*ucU.charge (f.k i) +
     (if i∈three f then (1020:ℤ) else 0) <=
     lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
   have o:=ord i;have hk:=kcap i
   have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
   unfold resultantOrder ucC at o;unfold ucU.charge
   rw[min_eq_left hk]
   interval_cases h:f.k i
   ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
   ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
   ·by_cases hr:i∈regular f<;>simp[h,hr,three] at o ⊢<;>omega
   ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
  have hsumL:=Finset.sum_le_sum (fun i (_:i∈Az z)=>hsite i)
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (forced z hz),
   Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at hsumL
  simp only[nsmul_eq_mul] at hsumL
  have hcg:=urQ f kcap (Az z)
  have hgg:=gap z hz
  rw[<- hcg] at hgg
  have hfl:wY-1<=f.WF:=f.lower
  have hintW:(ubm Q wY:ℤ)+266*((regular f).card:ℤ) <=
    (4506*A6430-1+266*((regular f).card:ℤ) +
     652*hE.natDegree+1020*((three f).card:ℤ)) +
    1264*((f.WF:ℤ)-1048574):=by
   have:=Int.ofNat_le.mpr wt
   push_cast [Nat.cast_sub hfl] at this
   rw[hWint,<- h3eq,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
   linarith only[this]
  have hce:(∑ i∈Az z,ucU.charge (f.k i)) = ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
   Finset.sum_congr rfl fun i _=>by unfold ucU.charge;rw[min_eq_left (kcap i)]
  rw[hce] at hsumL
  push_cast at hsumL hgg ⊢
  change _<=(115223999:ℤ)
  dsimp only[A6430] at hintW ⊢
  have di:(hE.natDegree:ℤ)<=10000:=by omega
  have gi:G_val f.WF f.k (Az z)<=86000:=by have:=gap z hz;omega
  rw[<- hcg] at gi
  linarith only[hintW,hsumL,gi,di]
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 2253 11849 (1570053088*q) 12608863797 115223999
   (priceWitness q) (priced q hq) qn (qd.trans (by decide)) hSeed hWmax roots
   (fun z hz=>hDef z (Finset.mem_sdiff.mp hz).1)
 refine⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset, ?_,fun _=>ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left hEcard cost
end ProximityPrize.SubmissionBinaryLower.ueX.Short80
namespace ProximityPrize.SubmissionBinaryLower.ueX.Short82
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz udC ueS
open udH uda udR
open ucF (cut)
open udj (regular three interpolate uxF)
open ucg (count)
open ubx (linePow udz)
open udo (CapWitness)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
private theorem uow:
  affineMoments 1048575 5272 27586 5273 =
   ![13904901,48871092048,0,51244980908685576,202635465758169938898,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem u2C:
  affineMoments 1048575 5272 27586 27585 =
   ![131544921,1981520166196,0,2077772173763739172,38612849092264026597418,0,0,0]:=by
 apply udB 1048575 5272 27586 5273 11156 0 5272 0 5273 0 0 (by decide) _ _ uow
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uox:
  affineMoments 1048575 5272 27586 27586 =
   ![131550193,1981665594316,0,2077924666040773816,38617055591726027252158,0,0,0]:=by
 rw[show (27586:ℕ)=27585+1 by decide,momentsNext,u2C]
 decide+kernel
private theorem uoy:
  moments 1048575 5272 27586 =
   (131550193,1981665594316,2077924666040773816,38617055591726027252158):=by
 rw[uj1,uox];rfl
private theorem uot:
  affineMoments 1048575 5271 27581 5272 =
   ![13899628,48843292792,0,51215831317725004,202481789114625803314,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem u2B:
  affineMoments 1048575 5271 27581 27580 =
   ![131496250,1980426613030,0,2076625501439784940,38584538111240711198140,0,0,0]:=by
 apply udB 1048575 5271 27581 5272 11154 0 5271 0 5272 0 0 (by decide) _ _ uot
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uou:
  affineMoments 1048575 5271 27581 27581 =
   ![131501521,1980571987210,0,2076777937156689355,38588742288312934963840,0,0,0]:=by
 rw[show (27581:ℕ)=27580+1 by decide,momentsNext,u2B]
 decide+kernel
private theorem uov:
  moments 1048575 5271 27581 =
   (131501521,1980571987210,2076777937156689355,38588742288312934963840):=by
 rw[uj1,uou];rfl
private theorem uym:
  rankKerD 9226 5272=345022650763/\localMoment 9226 5272=2792663436708908:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uyn:
  rankKerD 9226 5271=344972267577/\localMoment 9226 5271=2792115441260096:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uyo:
  rankKerD 9225 5271=344888892215/\localMoment 9225 5271=2791218114217190:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uyp:
  rankKerD 9224 5271=344805527396/\localMoment 9224 5271=2790320981692634:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uyq:
  rankKerD 9698 5272=385559159847/\localMoment 9698 5272=3238371929648484:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uyr:
  rankKerD 9696 5271=385325639672/\localMoment 9696 5271=3235756615877506:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uyk:
  rankKerD 11155 5272=525508507606/\localMoment 11155 5272=4911366874562870:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uyl:
  rankKerD 11152 5271=525117870432/\localMoment 11152 5271=4906482326563538:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
def priceWitness(q:ℕ):CapWitness:=
 ⟨true,1397,10774121794,309,117,427809,14357045547,(if q=1 then 25129070189 else 43080765399),0,0⟩
theorem priced(q:ℕ)(hq:q=1\/q=2):
  uhe.allowance 9226 48673 52018821257 453391999 q (412896032*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
noncomputable def ufJ {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(de:ℕ):ℕ:=
 18452*A6430+944*(regular f).card+0*de+3858*(three f).card -
  1
noncomputable def ucC {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ:=
 if f.k i=0 then 9226
 else if f.k i=1 then 9226
 else if f.k i=2 then (if i∈regular f then 9698 else 9226)
 else 11155
noncomputable def ufg {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ:=
 if i∈regular f then 472 else 0
def uc6(q T H m k:ℕ):ℤ:=
 (rankKerD m 5272:ℤ)*(T+1)-q*localMoment m 5272 -
  ((rankKerD (m-k) 5271:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 5271)
def uhE(q T H:ℕ)(n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 9226 0 +
 (n₁:ℤ)*uc6 q T H 9226 1 +
 (nₑ:ℤ)*uc6 q T H 9226 2 +
 (nᵣ:ℤ)*uc6 q T H 9698 2 +
 (n₃:ℤ)*uc6 q T H 11155 3
def ueB(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ nᵣ nₑ de:ℕ):ℤ:=
 let T:=412674608*q
 ((W+1)*(((T:ℤ)+1)*131550193-q*1981665594316) -
  (((T:ℤ)+1)*2077924666040773816-q*38617055591726027252158)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*131501521-q*1980571987210) -
  (((T:ℤ)-H+1)*2076777937156689355-q*38588742288312934963840)) -
 2*(uhE q T H n₀ n₁ n₃ nᵣ nₑ +
  (nᵣ:ℤ)*((feeRows 9698 5272 472 27585:ℤ)*((T:ℤ)+5272*H+1)-274263388236*q) +
  5273*5*(0*(de:ℤ)*(413833010*q+1)+20722785965*(0*(42*(q:ℤ)))))
def ug6(q:ℕ)(upper:Bool)(t n₀ n₁ n₃ nₑ de:ℤ):ℤ:=
 if q=1 then
  if upper then
   -17303231687586431201672+54265352666529197*t+137616315445125938*n₀+68804327275575242*n₁-65710792673193634*n₃+1040372907608*nₑ+0*de
  else
   -17303397802852100669864+54265358189593079*t+137615227199215718*n₀+68803232026134614*n₁-65718056668920790*n₃-61879177816*nₑ+0*de
 else
  if upper then
   -34606463333247609638892+108530705201556873*t+275232630556771514*n₀+137608654384420846*n₁-131421585187136230*n₃+2080745815216*nₑ+0*de
  else
   -34606795563778948575276+108530716247684637*t+275230454064951074*n₀+137606463885539590*n₁-131436113178590542*n₃-123758355632*nₑ+0*de
theorem unk(q:ℕ)(hq:q=1\/q=2)(upper:Bool)
  (t:ℤ)(n₀ n₁ n₃ nᵣ nₑ de:ℕ)(partition:n₀+n₁+n₃+nᵣ+nₑ=2097152):
  ueB q (18452*A6430-1+944*(nᵣ:ℤ)+0*(de:ℤ)+3858*(n₃:ℤ))
   (t+5242874) ((if upper then 42 else 0)*q) n₀ n₁ n₃ nᵣ nₑ de =
  ug6 q upper t n₀ n₁ n₃ nₑ de:=by
 have part:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases hq with rfl | rfl<;>cases upper<;>
  norm_num[ueB,ug6,uhE,uc6,feeRows,A6430,
   uym.1,uym.2,uyn.1,uyn.2,
   uyo.1,uyo.2,uyp.1,uyp.2,
   uyq.1,uyq.2,uyr.1,uyr.2,
   uyk.1,uyk.2,uyl.1,uyl.2,part]<;>
  ring
private theorem usC(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ nᵣ nₑ de:ℕ)
  (hp:0<q)(hi:H<=42*q)
  (p0:0<ueB q W WF 0 n₀ n₁ n₃ nᵣ nₑ de)
  (p1:0<ueB q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ de):
  0<ueB q W WF H n₀ n₁ n₃ nᵣ nₑ de:=by
 have eq:(42*(q:ℤ))*ueB q W WF H n₀ n₁ n₃ nᵣ nₑ de =
   ((42*(q:ℤ))-H)*ueB q W WF 0 n₀ n₁ n₃ nᵣ nₑ de +
   (H:ℤ)*ueB q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ de:=by
  unfold ueB uhE uc6
  push_cast;ring
 by_contra! hle
 have hL:42*(q:ℤ)*ueB q W WF H n₀ n₁ n₃ nᵣ nₑ de<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0<=(H:ℤ):=Int.natCast_nonneg H
 have h2:0<=42*(q:ℤ)-H:=by omega
 rcases(show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with a | a
 ·have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
theorem ok9(q:ℕ)(hq:q=1\/q=2)(t:ℤ)(n₀ n₁ n₃ nₑ de:ℕ)
  (hv:nₑ+3*n₃<=296264)
  (row:3188667082041<=10000000*t+25359682*n₀+12679033*n₁-12110500*n₃+0*de):
  0<ug6 q false t n₀ n₁ n₃ nₑ de/\0<ug6 q true t n₀ n₁ n₃ nₑ de:=by
 rcases hq with rfl | rfl<;>norm_num[ug6]<;>constructor<;>
  linarith only[row,show (nₑ:ℤ)+3*n₃<=296264 by omega,Int.natCast_nonneg n₀,
   Int.natCast_nonneg n₁,Int.natCast_nonneg n₃,Int.natCast_nonneg nₑ,Int.natCast_nonneg de]
open ueF ucb udR ucF uby ubY udo
open uia (Pick pad all_pick)
open ucu (exceptionalCount)
open ubx (A)
private theorem un8(W q T:ℕ)(h:1048575*27585<=W)(r:q*27585<=T+1):
  (linearDimension 1048575 W 5272 q T 27585 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*131550193-q*1981665594316) -
    (((T:ℤ)+1)*2077924666040773816-q*38617055591726027252158):=by
 have ss:=ulF 1048575 W 5272 q T 27585 1 (by decide) (by decide) h r
 dsimp only at ss;rw[uoy] at ss;dsimp only at ss;zify at ss;linear_combination ss
private theorem un5(W WF q T H:ℕ)(hW:WF<=W)(hT:H<=T)
  (h:1048575*27580<=W-WF)(r:q*27580<=T-H+1):
  (linearDimension 1048575 (W-WF) 5271 q (T-H) 27580 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*131501521-q*1980571987210) -
    (((T:ℤ)-H+1)*2076777937156689355-q*38588742288312934963840):=by
 have cs:=ulF 1048575 (W-WF) 5271 q (T-H) 27580 2 (by decide) (by decide) h r
 dsimp only at cs;rw[uov] at cs;dsimp only at cs;zify [hW,hT] at cs;linear_combination cs
private theorem un7{u₀ u₁:I->K}{q:ℕ}
  (f:Model u₀ u₁ q)(T H:ℕ)(kcap: ∀ i,f.k i<=3):
  (∑ i:I,uc6 q T H (ucC f i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card
    (Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card:=by
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have hpart: ∀ i:I,
   uc6 q T H (ucC f i) (f.k i) =
    (if i∈s0 then uc6 q T H 9226 0 else 0) +
    (if i∈s1 then uc6 q T H 9226 1 else 0) +
    (if i∈s2e then uc6 q T H 9226 2 else 0) +
    (if i∈s2r then uc6 q T H 9698 2 else 0) +
    (if i∈s3 then uc6 q T H 11155 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC]
  ·by_cases hr:i∈regular f<;>simp[s0,s1,s2e,s2r,s3,hki,hr,ucC]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC]
 simp only[hpart,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private theorem urQ{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i<=3)(Az:Finset I):
  (f.WF:ℤ)-1048574 - ∑ i∈Az,(2*(f.k i:ℤ)-1)=G_val f.WF f.k Az:=by
 have hsum:(∑ i∈Az,(2*(f.k i:ℤ)-1)) =
   (((Az.filter fun i=>f.k i=1).card+3*(Az.filter fun i=>f.k i=2).card +
    5*(Az.filter fun i=>3<=f.k i).card:ℕ):ℤ) -
   ((Az.filter fun i=>f.k i=0).card:ℤ):=by
  have term (i:I):(2*(f.k i:ℤ)-1)=(if f.k i=1 then (1:ℤ) else 0) +
    (if f.k i=2 then 3 else 0)+(if 3<=f.k i then 5 else 0) -
    (if f.k i=0 then 1 else 0):=by
   have hk:=kcap i;interval_cases f.k i<;>norm_num
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold G_val;rw[hsum,show ((wY-1:ℕ):ℤ)=1048574 by decide];ring
private theorem un6{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i<=3)(wfLo:5242874<=f.WF)(wfHi:f.WF<=5675552)
  (Az:Finset I)(many:A6430<=Az.card)(forced:three f⊆Az)
  (de:ℕ):
  ufJ f de < 2*0*de + ∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:=by
 have hsite (i:I):
   (if i∈Az then 2*ucC f i else 2*ufg f i) =
    (if i∈Az then 18452 else 0)+(if i∈regular f then 944 else 0) +
    (if i∈three f then 3858 else 0):=by
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  by_cases hA:i∈Az
  ·interval_cases hki:f.k i
   ·have nr:=notreg (by decide);simp[hA,hki,nr,three,ucC]
   ·have nr:=notreg (by decide);simp[hA,hki,nr,three,ucC]
   ·by_cases hr:i∈regular f<;>simp[hA,hki,hr,three,ucC]
   ·have nr:=notreg (by decide);simp[hA,hki,nr,three,ucC]
  ·have nt:i ∉ three f:=fun ht=>hA (forced ht)
   by_cases hr:i∈regular f<;>simp[hA,hr,nt,ufg]
 have hsum:((∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ) =
   18452*(Az.card:ℤ)+944*((regular f).card:ℤ)+3858*((three f).card:ℤ):=by
  simp only[hsite,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,
   Finset.sum_const,smul_eq_mul];push_cast;ring
 have hW:(ufJ f de:ℤ) =
   18452*A6430-1+944*((regular f).card:ℤ)+3858*((three f).card:ℤ)+0*de:=by
  unfold ufJ A6430;omega
 apply Int.ofNat_lt.mp;rw[Nat.cast_add,hsum,hW]
 have hA:(1476501:ℤ)<=(Az.card:ℤ):=by exact_mod_cast many
 have hA6430:(A6430:ℤ)=1476501:=rfl
 rw[hA6430];omega
theorem shortPaid9{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (hE:K[X][X])(gate:uiU.Gate f.F hE (mixed q f.F))
  (deg:hE.natDegree<=432678)(safe:∀z∈S,uiU.Clear BinaryIRSProfile.domain f.F hE z)
  (wfLo:5242874<=f.WF)(evCap:exceptionalCount f+3*(three f).card<=296264)
  (aw:0<=19493348-((f.WF:ℤ)-5242874)-944*count f.k 0-944*count f.k 1+5746*count f.k 3+0*hE.natDegree)
  (row:3188667082041<=10000000*((f.WF:ℤ)-5242874)+25359682*count f.k 0+12679033*count f.k 1-12110500*count f.k 3+0*hE.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let T:=412674608*q
 let W:=ufJ f hE.natDegree
 have height:H<=42*q:=window.height
 let exc2:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 obtain⟨part,h3eq⟩:=une.ugn f kcap
 have hpart:count f.k 0+count f.k 1+count f.k 3+(regular f).card+exc2.card=2097152:=by
  have hp: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
   intro i;have hk:=kcap i
   have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   ·simp[notreg (by decide)]
   ·simp[notreg (by decide)]
   ·by_cases hr:i∈regular f<;>simp[hr]
   ·simp[notreg (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=>hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at hs
  have hreg:(Finset.univ.filter fun i:I=>i∈regular f)=regular f:=by ext i;simp
  rw[hreg] at hs;exact hs
 have ee:exc2.card=exceptionalCount f:=by clear*-hpart part;omega
 have hEvCap:exc2.card+3*count f.k 3<=296264:=by rw[ee,<- h3eq];exact evCap
 have hpass:=ok9 q hq ((f.WF:ℤ)-5242874) _ _ _ _ hE.natDegree hEvCap row
 have hWint:(W:ℤ)=18452*A6430-1+944*((regular f).card:ℤ)+0*(hE.natDegree:ℤ)+3858*(count f.k 3:ℤ):=by
  dsimp only[W,ufJ,A6430];rw[h3eq];omega
 have hs9:1048575*27585<=W/\1048575*27580<=W-f.WF/\f.WF<=W:=by
  clear*-hWint hpart hEvCap aw wfLo
  unfold A6430 at hWint
  omega
 obtain⟨hsr,hcr,hWle⟩:=hs9
 have hp0:0<ueB q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hE.natDegree:=by
  have he:=unk q hq false ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hE.natDegree hpart
  rw[ite_eq_right Bool.false_ne_true,<- hWint,zero_mul,show (f.WF:ℤ)-5242874+5242874=(f.WF:ℤ) by ring] at he
  exact he.symm ▸ hpass.1
 have hp1:0<ueB q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hE.natDegree:=by
  have he:=unk q hq true ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hE.natDegree hpart
  rw[ite_eq_left rfl,<- hWint,show (f.WF:ℤ)-5242874+5242874=(f.WF:ℤ) by ring] at he
  exact he.symm ▸ hpass.2
 have hpos:0<ueB q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hE.natDegree:=
  usC q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hE.natDegree
   (by rcases hq with rfl | rfl<;>decide) height hp0 hp1
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have hrt:q*27585<=T+1:=by rcases hq with rfl | rfl<;>decide
 have hrc:q*27580<=T-H+1:=by rcases hq with rfl | rfl<;>omega
 have hloc (i:I):
   uc6 q T H (ucC f i) (f.k i) =
    (Fintype.card (Seeds (ucC f i) 5272 q T):ℤ) -
     Fintype.card (Seeds (ucC f i-f.k i) 5271 q (T-H)):=by
  have hd:ucC f i<=11155:=by unfold ucC;split_ifs<;>omega
  have hr1:q*(5272+2*ucC f i)<=T+1:=by rcases hq with rfl | rfl<;>omega
  have hr2:q*(5271+2*(ucC f i-f.k i))<=T-H+1:=by
   have:=Nat.sub_le (ucC f i) (f.k i)
   rcases hq with rfl | rfl<;>omega
  have a:=udb (ucC f i) 5272 q T hr1
  have b:=udb (ucC f i-f.k i) 5271 q (T-H) hr2
  unfold uc6;zify [hT] at a b;linarith only[a,b]
 have hlow:=(uki wY W 5272 q T 27585 (by decide) hsr).1
 have hhigh:=(uki wY (W-f.WF) 5271 q (T-H) 27580 (by decide) hcr).2
 have hse:=un8 W q T hsr hrt
 have hce:=un5 W f.WF q T H hWle hT hcr hrc
 let R:= ↥(regular f)
 have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
 have hRdepth (r:R):ucC f r.val=9698:=by
  have hr:=(Finset.mem_filter.mp r.property).2.1
  simp[ucC,hr,r.property]
 have rr:(Fintype.card (ubo.TightTests 9698 5272 472 27585 q (T+5272*H)):ℤ) =
   (feeRows 9698 5272 472 27585:ℤ)*((T:ℤ)+5272*H+1)-274263388236*q:=by
  have hc:q*(27585+4*5272)<=T+5272*H+1:=by
   dsimp only[T]
   clear*-hq
   omega
  have ct:=ubo.uvV 9698 5272 472 27585 q (T+5272*H) (by decide) (by decide) hc
  have tm:ubo.usd 9698 5272 472 27585=1645580329416:=by decide
  rw[tm] at ct
  generalize Fintype.card (ubo.TightTests 9698 5272 472 27585 q (T+5272*H))=nn at ct ⊢
  clear*-ct
  zify at ct
  norm_num [feeRows] at ct ⊢
  linarith only[ct]
 have nr:Module.finrank K (uiU.Batch hE 5272 0 20722785965 (413833010*q+1) H)<=
   5273*5*(0*hE.natDegree*(413833010*q+1)+20722785965*(0*(42*q))):=by
  exact(uiU.batch_rank78 gate.ht gate.hn ..).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 0 height)) _))
 have hsurp:
   (∑ i:I,Fintype.card (Seeds (ucC f i) 5272 q T))+
   (regular f).card*Fintype.card (ubo.TightTests 9698 5272 472 27585 q (T+5272*H))+
   Module.finrank K (uiU.Batch hE 5272 0 20722785965 (413833010*q+1) H)+
   Fintype.card (TotalSlots wY (W-wdeg wY f.F) 5271 q (T-mixed q f.F) (27585-5)) <
   Fintype.card (TotalSlots wY W 5272 q T 27585)+
   (∑ i:I,Fintype.card (Seeds (ucC f i-f.k i) 5271 q (T-H))):=by
  rw[f.fw]
  have hlin:
    (linearDimension wY (W-f.WF) 5271 q (T-H) 27580 2:ℤ) +
    2*((∑ i:I,uc6 q T H (ucC f i) (f.k i)) +
    ((regular f).card:ℤ)*Fintype.card (ubo.TightTests 9698 5272 472 27585 q (T+5272*H)) +
    5273*5*(0*(hE.natDegree:ℤ)*(413833010*q+1)+20722785965*(0*(42*(q:ℤ))))) <
    (linearDimension wY W 5272 q T 27585 1:ℤ):=by
   rw[un7 f T H kcap,rr]
   change (linearDimension 1048575 (W-f.WF) 5271 q (T-H) 27580 2:ℤ)+_ <
    (linearDimension 1048575 W 5272 q T 27585 1:ℤ)
   rw[hse,hce]
   unfold ueB at hpos
   dsimp only[T,H,W,exc2] at hpos ⊢
   linarith only[hpos]
  simp only[hloc,Finset.sum_sub_distrib,<- Nat.cast_sum] at hlin
  have h1:2*(Fintype.card (TotalSlots wY (W-f.WF) 5271 q (T-H) 27580):ℤ)<=
    (linearDimension wY (W-f.WF) 5271 q (T-H) 27580 2:ℤ):=by exact_mod_cast hhigh
  have h2:(linearDimension wY W 5272 q T 27585 1:ℤ)<=
    2*(Fintype.card (TotalSlots wY W 5272 q T 27585):ℤ):=by exact_mod_cast hlow
  change _+Fintype.card (TotalSlots wY (W-f.WF) 5271 q (T-H) 27580) < _
  zify at nr ⊢
  simp only[Nat.cast_sum] at hlin
  linarith only[hlin,nr,h1,h2]
 have hdepth (i:I):ucC f i<=11155:=by unfold ucC;split_ifs<;>omega
 have full (i:I):Fintype.card (Pick (pad 27585) (ucC f i) 5272 5272 (uia.uo0 27585 5272 5272) q T)=
   Fintype.card (Seeds (ucC f i) 5272 q T):=by
  have u:=hdepth i
  rw[uia.uo0,if_neg (by decide),all_pick _ _ _ _ _ _ (by unfold pad;omega) (by omega)]
 have full' (i:I):Fintype.card (Pick (pad 27585-f.k i) (ucC f i-f.k i) 5271 5272 (uia.uo0 27585 5272 5272-5) q (T-H))=
   Fintype.card (Seeds (ucC f i-f.k i) 5271 q (T-H)):=by
  have lim:=hdepth i
  rw[uia.uo0,if_neg (by decide)]
  refine uia.same (uia.picked _ _ _ _ _ _ _) (uia.seeds _ _ _ _) ?_
  rintro⟨⟨k,j,a,b⟩,i'⟩
  simp only[uia.Cell,uia.depth,uia.chosen,uia.within,ukq.localWeight,pad]
  omega
 have reg2 (r:R):f.k r.val=2:=(Finset.mem_filter.mp r.property).2.1
 have tt:(∑ r:R,Fintype.card (uom.Sites (f.k r.val) (ucC f r.val) 5272 472 27585 q (T+5272*H)))=
   (regular f).card*Fintype.card (ubo.TightTests 9698 5272 472 27585 q (T+5272*H)):=by
  simp only[reg2,hRdepth,uom.sites_two,Finset.sum_const,Finset.card_univ,hRcard,smul_eq_mul]
 have lm:W+(27585-4)*432678<2*20722785965:=by
  clear*-deg n3 hpart h3eq
  unfold W ufJ A6430
  omega
 have ln:T+(27585-4)*H<413833010*q+1:=by unfold T;clear*-height;omega
 have hwcap:wdeg wY f.F<=432678+5*wY:=by rw[f.fw];exact hi.trans (by decide)
 obtain⟨Q,E,qn,qd,exc,zcap,wt,ord,capQ⟩:=udj.uBdm
  (W:=W) (J:=27585) (JB:=27585) (bd:=0) (s:=5272) (by decide:1<wY) (by decide) hT le_rfl (by decide)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) (Subtype.val:R->I) (Empty.elim:Empty->I)
  (regular f) 472 f.k (ucC f) (ufg f) (fun _=>472) (fun _=>0) (fun _=>0)
  (fun i hi=>⟨⟨i,hi⟩,rfl,rfl⟩)
  (fun i hi=>by
   left
   by_cases hr:i∈regular f
   ·exact⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
   ·exact(hi (by simp[ufg,hr])).elim)
  f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  (urD f.F f.slope (f.degree 0) f.quartic)
  (fun r=>Or.inl (reg2 r)) (fun r=>(Finset.mem_filter.mp r.property).2.2)
  (fun _=>0) (fun _=>0) (fun r=>nomatch r) (fun r=>nomatch r) (fun r=>nomatch r)
  (fun r=>nomatch r) (fun r=>nomatch r) (fun r=>nomatch r)
  0 (by decide) (fun _=>5272) (fun _=>by decide) (fun r=>nomatch r)
  (fun _ h=>(lt_irrefl _ h).elim) (fun i=>(hdepth i).trans (by decide)) (fun _=>by decide)
  gate hwcap lm ln (by
   have v2:Fintype.card (ud2 Empty 0 27585 T H (fun _=>0))=0:=by simp [ud2]
   have v7:Fintype.card (ud7 Empty 0 27585 T H (fun _=>0) (fun _=>0))=0:=by simp [ud7]
   simp only[full,full',tt,v2,v7,add_zero]
   rw[<- tt] at hsurp
   exact hsurp)
 have hEcard:E.card<=2097152*(42*q):=by
  have hRle:Fintype.card R<=2097152:=by
   rw[hRcard];exact(Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
  exact exc.trans (Nat.mul_le_mul hRle height)
 have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree<=412896032*q:=by
  intro j a
  have:T+5272*H<=412896032*q:=by dsimp only[T,H];omega
  exact(zcap j a).trans this
 have hWmax:ubm Q wY<=52018821257:=by
  have h1:ubm Q wY+944*(regular f).card <=
    W+5272*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
  clear*-h1 deg n3 hi
  unfold W ufJ A6430 at h1
  omega
 have forced (z:K)(hz:z∈S):three f⊆Az z:=by
  obtain⟨dz⟩:=native z hz;intro i hi';rw[<- dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact(Finset.mem_filter.mp hi').2
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain⟨dz⟩:=native z hzS
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (ubu f.F z) (P z)=0:=by
   rw[<- dz.message,<- dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,<- dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (safe z hzS) (P z) (Az z) pd root fit
   (un6 f kcap wfLo hi (Az z) many (forced z hzS) hE.natDegree)
 have hDef: ∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(9226:ℤ)*((Az z).card-(A6430:ℤ))<=453391999:=by
  intro z hz
  have hsite (i:I):
    (18452:ℤ)+5272*ucU.charge (f.k i) +
     (if i∈three f then (3858:ℤ) else 0) <=
     lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
   have o:=ord i;have hk:=kcap i
   have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
   unfold resultantOrder ucC at o;unfold ucU.charge
   rw[min_eq_left hk]
   interval_cases h:f.k i
   ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
   ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
   ·by_cases hr:i∈regular f<;>simp[h,hr,three] at o ⊢<;>omega
   ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
  have hsumL:=Finset.sum_le_sum (fun i (_:i∈Az z)=>hsite i)
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (forced z hz),
   Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at hsumL
  simp only[nsmul_eq_mul] at hsumL
  have hcg:=urQ f kcap (Az z)
  have hgg:=gap z hz
  rw[<- hcg] at hgg
  have hfl:wY-1<=f.WF:=f.lower
  have hintW:(ubm Q wY:ℤ)+944*((regular f).card:ℤ) <=
    (18452*A6430-1+944*((regular f).card:ℤ) +
     0*hE.natDegree+3858*((three f).card:ℤ)) +
    5272*((f.WF:ℤ)-1048574):=by
   have:=Int.ofNat_le.mpr wt
   push_cast [Nat.cast_sub hfl] at this
   rw[hWint,<- h3eq,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
   linarith only[this]
  have hce:(∑ i∈Az z,ucU.charge (f.k i)) = ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
   Finset.sum_congr rfl fun i _=>by unfold ucU.charge;rw[min_eq_left (kcap i)]
  rw[hce] at hsumL
  push_cast at hsumL hgg ⊢
  change _<=(453391999:ℤ)
  dsimp only[A6430] at hintW ⊢
  have di:(hE.natDegree:ℤ)<=432678:=by omega
  have gi:G_val f.WF f.k (Az z)<=86000:=by have:=gap z hz;omega
  rw[<- hcg] at gi
  linarith only[hintW,hsumL,gi,di]
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 9226 48673 (412896032*q) 52018821257 453391999
   (priceWitness q) (priced q hq) qn (qd.trans (by decide)) hSeed hWmax roots
   (fun z hz=>hDef z (Finset.mem_sdiff.mp hz).1)
 refine⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset, ?_,fun _=>ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left hEcard cost
end ProximityPrize.SubmissionBinaryLower.ueX.Short82
namespace ProximityPrize.SubmissionBinaryLower.ueX.Short84
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz udC ueS
open udH uda udR
open ucF (cut)
open udj (regular three interpolate uxF)
open ucg (count)
open ubx (linePow udz)
open udo (CapWitness)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
private theorem uow:
  affineMoments 1048575 4949 27489 4950 =
   ![12253725,40429123350,0,42392947802164575,157362622241634902400,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem u2C:
  affineMoments 1048575 4949 27489 27488 =
   ![123805556,1849632500058,0,1939478102526635006,35876611987868085339633,0,0,0]:=by
 apply udB 1048575 4949 27489 4950 11269 0 4949 0 4950 0 0 (by decide) _ _ uow
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uox:
  affineMoments 1048575 4949 27489 27489 =
   ![123810505,1849768538170,0,1939620748677681580,35880533045268053565745,0,0,0]:=by
 rw[show (27489:ℕ)=27488+1 by decide,momentsNext,u2C]
 decide+kernel
private theorem uoy:
  moments 1048575 4949 27489 =
   (123810505,1849768538170,1939620748677681580,35880533045268053565745):=by
 rw[uj1,uox];rfl
private theorem uot:
  affineMoments 1048575 4948 27484 4949 =
   ![12248775,40404625800,0,42367260295922100,157235494773240893625,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem u2B:
  affineMoments 1048575 4948 27484 27483 =
   ![123758274,1848586912468,0,1938381725692194232,35849796183681064550863,0,0,0]:=by
 apply udB 1048575 4948 27484 4949 11267 0 4948 0 4949 0 0 (by decide) _ _ uot
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uou:
  affineMoments 1048575 4948 27484 27484 =
   ![123763222,1848722898352,0,1938524317078270654,35853715022744602856689,0,0,0]:=by
 rw[show (27484:ℕ)=27483+1 by decide,momentsNext,u2B]
 decide+kernel
private theorem uov:
  moments 1048575 4948 27484 =
   (123763222,1848722898352,1938524317078270654,35853715022744602856689):=by
 rw[uj1,uou];rfl
private theorem uym:
  rankKerD 9016 4949=312148205264/\localMoment 9016 4949=2443404540496115:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uyn:
  rankKerD 9016 4948=312099284350/\localMoment 9016 4948=2442895709202137:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uyo:
  rankKerD 9015 4948=312022296824/\localMoment 9015 4948=2442091276320031:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uyp:
  rankKerD 9014 4948=311945319195/\localMoment 9014 4948=2441287021880835:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uyq:
  rankKerD 9632 4949=361461746772/\localMoment 9632 4949=2973727805030563:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uyr:
  rankKerD 9630 4948=361238228399/\localMoment 9630 4948=2971275785438011:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uyk:
  rankKerD 11268 4949=510666132054/\localMoment 11268 4949=4745868656093787:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uyl:
  rankKerD 11265 4948=510284877449/\localMoment 11265 4948=4741125793174531:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
def priceWitness(q:ℕ):CapWitness:=
 ⟨true,1311,10951844850,292,120,427806,13478488026,(if q=1 then 24428235724 else 42118371317),0,0⟩
theorem priced(q:ℕ)(hq:q=1\/q=2):
  uhe.allowance 9016 47284 49967972673 425613999 q (439812920*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
noncomputable def ufJ {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(de:ℕ):ℕ:=
 18032*A6430+1232*(regular f).card+0*de+4504*(three f).card -
  1
noncomputable def ucC {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ:=
 if f.k i=0 then 9016
 else if f.k i=1 then 9016
 else if f.k i=2 then (if i∈regular f then 9632 else 9016)
 else 11268
noncomputable def ufg {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ:=
 if i∈regular f then 616 else 0
def uc6(q T H m k:ℕ):ℤ:=
 (rankKerD m 4949:ℤ)*(T+1)-q*localMoment m 4949 -
  ((rankKerD (m-k) 4948:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 4948)
def uhE(q T H:ℕ)(n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 9016 0 +
 (n₁:ℤ)*uc6 q T H 9016 1 +
 (nₑ:ℤ)*uc6 q T H 9016 2 +
 (nᵣ:ℤ)*uc6 q T H 9632 2 +
 (n₃:ℤ)*uc6 q T H 11268 3
def ueB(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ nᵣ nₑ de:ℕ):ℤ:=
 let T:=439605062*q
 ((W+1)*(((T:ℤ)+1)*123810505-q*1849768538170) -
  (((T:ℤ)+1)*1939620748677681580-q*35880533045268053565745)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*123763222-q*1848722898352) -
  (((T:ℤ)-H+1)*1938524317078270654-q*35853715022744602856689)) -
 2*(uhE q T H n₀ n₁ n₃ nᵣ nₑ +
  (nᵣ:ℤ)*((feeRows 9632 4949 616 27488:ℤ)*((T:ℤ)+4949*H+1)-343034671980*q) +
  4950*5*(0*(de:ℤ)*(440759390*q+1)+20711402905*(0*(42*(q:ℤ)))))
def ug6(q:ℕ)(upper:Bool)(t n₀ n₁ n₃ nₑ de:ℤ):ℤ:=
 if q=1 then
  if upper then
   -17431562730493673094976+54405085083439310*t+135365693878296330*n₀+67679096776124450*n₁-63195478249983656*n₃+1200858852424*nₑ+0*de
  else
   -17430900773659486827160+54405090281494634*t+135364439109474198*n₀+67677835540350134*n₁-63203497470164768*n₃-66843042728*nₑ+0*de
 else
  if upper then
   -34863125421339921835912+108810170043115398*t+270731387448662350*n₀+135358193398293642*n₁-126390956356192872*n₃+2401717704848*nₑ+0*de
  else
   -34861801507671549300280+108810180439226046*t+270728877911018086*n₀+135355670926745010*n₁-126406994796555096*n₃-133686085456*nₑ+0*de
theorem unk(q:ℕ)(hq:q=1\/q=2)(upper:Bool)
  (t:ℤ)(n₀ n₁ n₃ nᵣ nₑ de:ℕ)(partition:n₀+n₁+n₃+nᵣ+nₑ=2097152):
  ueB q (18032*A6430-1+1232*(nᵣ:ℤ)+0*(de:ℤ)+4504*(n₃:ℤ))
   (t+5242874) ((if upper then 42 else 0)*q) n₀ n₁ n₃ nᵣ nₑ de =
  ug6 q upper t n₀ n₁ n₃ nₑ de:=by
 have part:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases hq with rfl | rfl<;>cases upper<;>
  norm_num[ueB,ug6,uhE,uc6,feeRows,A6430,
   uym.1,uym.2,uyn.1,uyn.2,
   uyo.1,uyo.2,uyp.1,uyp.2,
   uyq.1,uyq.2,uyr.1,uyr.2,
   uyk.1,uyk.2,uyl.1,uyl.2,part]<;>
  ring
private theorem usC(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ nᵣ nₑ de:ℕ)
  (hp:0<q)(hi:H<=42*q)
  (p0:0<ueB q W WF 0 n₀ n₁ n₃ nᵣ nₑ de)
  (p1:0<ueB q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ de):
  0<ueB q W WF H n₀ n₁ n₃ nᵣ nₑ de:=by
 have eq:(42*(q:ℤ))*ueB q W WF H n₀ n₁ n₃ nᵣ nₑ de =
   ((42*(q:ℤ))-H)*ueB q W WF 0 n₀ n₁ n₃ nᵣ nₑ de +
   (H:ℤ)*ueB q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ de:=by
  unfold ueB uhE uc6
  push_cast;ring
 by_contra! hle
 have hL:42*(q:ℤ)*ueB q W WF H n₀ n₁ n₃ nᵣ nₑ de<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0<=(H:ℤ):=Int.natCast_nonneg H
 have h2:0<=42*(q:ℤ)-H:=by omega
 rcases(show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with a | a
 ·have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
theorem ok9(q:ℕ)(hq:q=1\/q=2)(t:ℤ)(n₀ n₁ n₃ nₑ de:ℕ)
  (hv:nₑ+3*n₃<=296264)
  (row:3204031884844<=10000000*t+24880840*n₀+12439614*n₁-11617203*n₃+0*de):
  0<ug6 q false t n₀ n₁ n₃ nₑ de/\0<ug6 q true t n₀ n₁ n₃ nₑ de:=by
 rcases hq with rfl | rfl<;>norm_num[ug6]<;>constructor<;>
  linarith only[row,show (nₑ:ℤ)+3*n₃<=296264 by omega,Int.natCast_nonneg n₀,
   Int.natCast_nonneg n₁,Int.natCast_nonneg n₃,Int.natCast_nonneg nₑ,Int.natCast_nonneg de]
open ueF ucb udR ucF uby ubY udo
open uia (Pick pad all_pick)
open ucu (exceptionalCount)
open ubx (A)
private theorem un8(W q T:ℕ)(h:1048575*27488<=W)(r:q*27488<=T+1):
  (linearDimension 1048575 W 4949 q T 27488 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*123810505-q*1849768538170) -
    (((T:ℤ)+1)*1939620748677681580-q*35880533045268053565745):=by
 have ss:=ulF 1048575 W 4949 q T 27488 1 (by decide) (by decide) h r
 dsimp only at ss;rw[uoy] at ss;dsimp only at ss;zify at ss;linear_combination ss
private theorem un5(W WF q T H:ℕ)(hW:WF<=W)(hT:H<=T)
  (h:1048575*27483<=W-WF)(r:q*27483<=T-H+1):
  (linearDimension 1048575 (W-WF) 4948 q (T-H) 27483 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*123763222-q*1848722898352) -
    (((T:ℤ)-H+1)*1938524317078270654-q*35853715022744602856689):=by
 have cs:=ulF 1048575 (W-WF) 4948 q (T-H) 27483 2 (by decide) (by decide) h r
 dsimp only at cs;rw[uov] at cs;dsimp only at cs;zify [hW,hT] at cs;linear_combination cs
private theorem un7{u₀ u₁:I->K}{q:ℕ}
  (f:Model u₀ u₁ q)(T H:ℕ)(kcap: ∀ i,f.k i<=3):
  (∑ i:I,uc6 q T H (ucC f i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card
    (Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card:=by
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have hpart: ∀ i:I,
   uc6 q T H (ucC f i) (f.k i) =
    (if i∈s0 then uc6 q T H 9016 0 else 0) +
    (if i∈s1 then uc6 q T H 9016 1 else 0) +
    (if i∈s2e then uc6 q T H 9016 2 else 0) +
    (if i∈s2r then uc6 q T H 9632 2 else 0) +
    (if i∈s3 then uc6 q T H 11268 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC]
  ·by_cases hr:i∈regular f<;>simp[s0,s1,s2e,s2r,s3,hki,hr,ucC]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC]
 simp only[hpart,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private theorem urQ{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i<=3)(Az:Finset I):
  (f.WF:ℤ)-1048574 - ∑ i∈Az,(2*(f.k i:ℤ)-1)=G_val f.WF f.k Az:=by
 have hsum:(∑ i∈Az,(2*(f.k i:ℤ)-1)) =
   (((Az.filter fun i=>f.k i=1).card+3*(Az.filter fun i=>f.k i=2).card +
    5*(Az.filter fun i=>3<=f.k i).card:ℕ):ℤ) -
   ((Az.filter fun i=>f.k i=0).card:ℤ):=by
  have term (i:I):(2*(f.k i:ℤ)-1)=(if f.k i=1 then (1:ℤ) else 0) +
    (if f.k i=2 then 3 else 0)+(if 3<=f.k i then 5 else 0) -
    (if f.k i=0 then 1 else 0):=by
   have hk:=kcap i;interval_cases f.k i<;>norm_num
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold G_val;rw[hsum,show ((wY-1:ℕ):ℤ)=1048574 by decide];ring
private theorem un6{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i<=3)(wfLo:5242874<=f.WF)(wfHi:f.WF<=5675552)
  (Az:Finset I)(many:A6430<=Az.card)(forced:three f⊆Az)
  (de:ℕ):
  ufJ f de < 2*0*de + ∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:=by
 have hsite (i:I):
   (if i∈Az then 2*ucC f i else 2*ufg f i) =
    (if i∈Az then 18032 else 0)+(if i∈regular f then 1232 else 0) +
    (if i∈three f then 4504 else 0):=by
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  by_cases hA:i∈Az
  ·interval_cases hki:f.k i
   ·have nr:=notreg (by decide);simp[hA,hki,nr,three,ucC]
   ·have nr:=notreg (by decide);simp[hA,hki,nr,three,ucC]
   ·by_cases hr:i∈regular f<;>simp[hA,hki,hr,three,ucC]
   ·have nr:=notreg (by decide);simp[hA,hki,nr,three,ucC]
  ·have nt:i ∉ three f:=fun ht=>hA (forced ht)
   by_cases hr:i∈regular f<;>simp[hA,hr,nt,ufg]
 have hsum:((∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ) =
   18032*(Az.card:ℤ)+1232*((regular f).card:ℤ)+4504*((three f).card:ℤ):=by
  simp only[hsite,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,
   Finset.sum_const,smul_eq_mul];push_cast;ring
 have hW:(ufJ f de:ℤ) =
   18032*A6430-1+1232*((regular f).card:ℤ)+4504*((three f).card:ℤ)+0*de:=by
  unfold ufJ A6430;omega
 apply Int.ofNat_lt.mp;rw[Nat.cast_add,hsum,hW]
 have hA:(1476501:ℤ)<=(Az.card:ℤ):=by exact_mod_cast many
 have hA6430:(A6430:ℤ)=1476501:=rfl
 rw[hA6430];omega
theorem shortPaid9{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (hE:K[X][X])(gate:uiU.Gate f.F hE (mixed q f.F))
  (deg:hE.natDegree<=432678)(safe:∀z∈S,uiU.Clear BinaryIRSProfile.domain f.F hE z)
  (wfLo:5242874<=f.WF)(evCap:exceptionalCount f+3*(three f).card<=296264)
  (aw:0<=19730447-((f.WF:ℤ)-5242874)-1232*count f.k 0-1232*count f.k 1+6968*count f.k 3+0*hE.natDegree)
  (row:3204031884844<=10000000*((f.WF:ℤ)-5242874)+24880840*count f.k 0+12439614*count f.k 1-11617203*count f.k 3+0*hE.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let T:=439605062*q
 let W:=ufJ f hE.natDegree
 have height:H<=42*q:=window.height
 let exc2:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 obtain⟨part,h3eq⟩:=une.ugn f kcap
 have hpart:count f.k 0+count f.k 1+count f.k 3+(regular f).card+exc2.card=2097152:=by
  have hp: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
   intro i;have hk:=kcap i
   have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   ·simp[notreg (by decide)]
   ·simp[notreg (by decide)]
   ·by_cases hr:i∈regular f<;>simp[hr]
   ·simp[notreg (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=>hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at hs
  have hreg:(Finset.univ.filter fun i:I=>i∈regular f)=regular f:=by ext i;simp
  rw[hreg] at hs;exact hs
 have ee:exc2.card=exceptionalCount f:=by clear*-hpart part;omega
 have hEvCap:exc2.card+3*count f.k 3<=296264:=by rw[ee,<- h3eq];exact evCap
 have hpass:=ok9 q hq ((f.WF:ℤ)-5242874) _ _ _ _ hE.natDegree hEvCap row
 have hWint:(W:ℤ)=18032*A6430-1+1232*((regular f).card:ℤ)+0*(hE.natDegree:ℤ)+4504*(count f.k 3:ℤ):=by
  dsimp only[W,ufJ,A6430];rw[h3eq];omega
 have hs9:1048575*27488<=W/\1048575*27483<=W-f.WF/\f.WF<=W:=by
  clear*-hWint hpart hEvCap aw wfLo
  unfold A6430 at hWint
  omega
 obtain⟨hsr,hcr,hWle⟩:=hs9
 have hp0:0<ueB q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hE.natDegree:=by
  have he:=unk q hq false ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hE.natDegree hpart
  rw[ite_eq_right Bool.false_ne_true,<- hWint,zero_mul,show (f.WF:ℤ)-5242874+5242874=(f.WF:ℤ) by ring] at he
  exact he.symm ▸ hpass.1
 have hp1:0<ueB q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hE.natDegree:=by
  have he:=unk q hq true ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hE.natDegree hpart
  rw[ite_eq_left rfl,<- hWint,show (f.WF:ℤ)-5242874+5242874=(f.WF:ℤ) by ring] at he
  exact he.symm ▸ hpass.2
 have hpos:0<ueB q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hE.natDegree:=
  usC q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hE.natDegree
   (by rcases hq with rfl | rfl<;>decide) height hp0 hp1
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have hrt:q*27488<=T+1:=by rcases hq with rfl | rfl<;>decide
 have hrc:q*27483<=T-H+1:=by rcases hq with rfl | rfl<;>omega
 have hloc (i:I):
   uc6 q T H (ucC f i) (f.k i) =
    (Fintype.card (Seeds (ucC f i) 4949 q T):ℤ) -
     Fintype.card (Seeds (ucC f i-f.k i) 4948 q (T-H)):=by
  have hd:ucC f i<=11268:=by unfold ucC;split_ifs<;>omega
  have hr1:q*(4949+2*ucC f i)<=T+1:=by rcases hq with rfl | rfl<;>omega
  have hr2:q*(4948+2*(ucC f i-f.k i))<=T-H+1:=by
   have:=Nat.sub_le (ucC f i) (f.k i)
   rcases hq with rfl | rfl<;>omega
  have a:=udb (ucC f i) 4949 q T hr1
  have b:=udb (ucC f i-f.k i) 4948 q (T-H) hr2
  unfold uc6;zify [hT] at a b;linarith only[a,b]
 have hlow:=(uki wY W 4949 q T 27488 (by decide) hsr).1
 have hhigh:=(uki wY (W-f.WF) 4948 q (T-H) 27483 (by decide) hcr).2
 have hse:=un8 W q T hsr hrt
 have hce:=un5 W f.WF q T H hWle hT hcr hrc
 let R:= ↥(regular f)
 have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
 have hRdepth (r:R):ucC f r.val=9632:=by
  have hr:=(Finset.mem_filter.mp r.property).2.1
  simp[ucC,hr,r.property]
 have rr:(Fintype.card (ubo.TightTests 9632 4949 616 27488 q (T+4949*H)):ℤ) =
   (feeRows 9632 4949 616 27488:ℤ)*((T:ℤ)+4949*H+1)-343034671980*q:=by
  have hc:q*(27488+4*4949)<=T+4949*H+1:=by
   dsimp only[T]
   clear*-hq
   omega
  have ct:=ubo.uvV 9632 4949 616 27488 q (T+4949*H) (by decide) (by decide) hc
  have tm:ubo.usd 9632 4949 616 27488=2058208031880:=by decide
  rw[tm] at ct
  generalize Fintype.card (ubo.TightTests 9632 4949 616 27488 q (T+4949*H))=nn at ct ⊢
  clear*-ct
  zify at ct
  norm_num [feeRows] at ct ⊢
  linarith only[ct]
 have nr:Module.finrank K (uiU.Batch hE 4949 0 20711402905 (440759390*q+1) H)<=
   4950*5*(0*hE.natDegree*(440759390*q+1)+20711402905*(0*(42*q))):=by
  exact(uiU.batch_rank78 gate.ht gate.hn ..).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 0 height)) _))
 have hsurp:
   (∑ i:I,Fintype.card (Seeds (ucC f i) 4949 q T))+
   (regular f).card*Fintype.card (ubo.TightTests 9632 4949 616 27488 q (T+4949*H))+
   Module.finrank K (uiU.Batch hE 4949 0 20711402905 (440759390*q+1) H)+
   Fintype.card (TotalSlots wY (W-wdeg wY f.F) 4948 q (T-mixed q f.F) (27488-5)) <
   Fintype.card (TotalSlots wY W 4949 q T 27488)+
   (∑ i:I,Fintype.card (Seeds (ucC f i-f.k i) 4948 q (T-H))):=by
  rw[f.fw]
  have hlin:
    (linearDimension wY (W-f.WF) 4948 q (T-H) 27483 2:ℤ) +
    2*((∑ i:I,uc6 q T H (ucC f i) (f.k i)) +
    ((regular f).card:ℤ)*Fintype.card (ubo.TightTests 9632 4949 616 27488 q (T+4949*H)) +
    4950*5*(0*(hE.natDegree:ℤ)*(440759390*q+1)+20711402905*(0*(42*(q:ℤ))))) <
    (linearDimension wY W 4949 q T 27488 1:ℤ):=by
   rw[un7 f T H kcap,rr]
   change (linearDimension 1048575 (W-f.WF) 4948 q (T-H) 27483 2:ℤ)+_ <
    (linearDimension 1048575 W 4949 q T 27488 1:ℤ)
   rw[hse,hce]
   unfold ueB at hpos
   dsimp only[T,H,W,exc2] at hpos ⊢
   linarith only[hpos]
  simp only[hloc,Finset.sum_sub_distrib,<- Nat.cast_sum] at hlin
  have h1:2*(Fintype.card (TotalSlots wY (W-f.WF) 4948 q (T-H) 27483):ℤ)<=
    (linearDimension wY (W-f.WF) 4948 q (T-H) 27483 2:ℤ):=by exact_mod_cast hhigh
  have h2:(linearDimension wY W 4949 q T 27488 1:ℤ)<=
    2*(Fintype.card (TotalSlots wY W 4949 q T 27488):ℤ):=by exact_mod_cast hlow
  change _+Fintype.card (TotalSlots wY (W-f.WF) 4948 q (T-H) 27483) < _
  zify at nr ⊢
  simp only[Nat.cast_sum] at hlin
  linarith only[hlin,nr,h1,h2]
 have hdepth (i:I):ucC f i<=11268:=by unfold ucC;split_ifs<;>omega
 have full (i:I):Fintype.card (Pick (pad 27488) (ucC f i) 4949 4949 (uia.uo0 27488 4949 4949) q T)=
   Fintype.card (Seeds (ucC f i) 4949 q T):=by
  have u:=hdepth i
  rw[uia.uo0,if_neg (by decide),all_pick _ _ _ _ _ _ (by unfold pad;omega) (by omega)]
 have full' (i:I):Fintype.card (Pick (pad 27488-f.k i) (ucC f i-f.k i) 4948 4949 (uia.uo0 27488 4949 4949-5) q (T-H))=
   Fintype.card (Seeds (ucC f i-f.k i) 4948 q (T-H)):=by
  have lim:=hdepth i
  rw[uia.uo0,if_neg (by decide)]
  refine uia.same (uia.picked _ _ _ _ _ _ _) (uia.seeds _ _ _ _) ?_
  rintro⟨⟨k,j,a,b⟩,i'⟩
  simp only[uia.Cell,uia.depth,uia.chosen,uia.within,ukq.localWeight,pad]
  omega
 have reg2 (r:R):f.k r.val=2:=(Finset.mem_filter.mp r.property).2.1
 have tt:(∑ r:R,Fintype.card (uom.Sites (f.k r.val) (ucC f r.val) 4949 616 27488 q (T+4949*H)))=
   (regular f).card*Fintype.card (ubo.TightTests 9632 4949 616 27488 q (T+4949*H)):=by
  simp only[reg2,hRdepth,uom.sites_two,Finset.sum_const,Finset.card_univ,hRcard,smul_eq_mul]
 have lm:W+(27488-4)*432678<2*20711402905:=by
  clear*-deg n3 hpart h3eq
  unfold W ufJ A6430
  omega
 have ln:T+(27488-4)*H<440759390*q+1:=by unfold T;clear*-height;omega
 have hwcap:wdeg wY f.F<=432678+5*wY:=by rw[f.fw];exact hi.trans (by decide)
 obtain⟨Q,E,qn,qd,exc,zcap,wt,ord,capQ⟩:=udj.uBdm
  (W:=W) (J:=27488) (JB:=27488) (bd:=0) (s:=4949) (by decide:1<wY) (by decide) hT le_rfl (by decide)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) (Subtype.val:R->I) (Empty.elim:Empty->I)
  (regular f) 616 f.k (ucC f) (ufg f) (fun _=>616) (fun _=>0) (fun _=>0)
  (fun i hi=>⟨⟨i,hi⟩,rfl,rfl⟩)
  (fun i hi=>by
   left
   by_cases hr:i∈regular f
   ·exact⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
   ·exact(hi (by simp[ufg,hr])).elim)
  f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  (urD f.F f.slope (f.degree 0) f.quartic)
  (fun r=>Or.inl (reg2 r)) (fun r=>(Finset.mem_filter.mp r.property).2.2)
  (fun _=>0) (fun _=>0) (fun r=>nomatch r) (fun r=>nomatch r) (fun r=>nomatch r)
  (fun r=>nomatch r) (fun r=>nomatch r) (fun r=>nomatch r)
  0 (by decide) (fun _=>4949) (fun _=>by decide) (fun r=>nomatch r)
  (fun _ h=>(lt_irrefl _ h).elim) (fun i=>(hdepth i).trans (by decide)) (fun _=>by decide)
  gate hwcap lm ln (by
   have v2:Fintype.card (ud2 Empty 0 27488 T H (fun _=>0))=0:=by simp [ud2]
   have v7:Fintype.card (ud7 Empty 0 27488 T H (fun _=>0) (fun _=>0))=0:=by simp [ud7]
   simp only[full,full',tt,v2,v7,add_zero]
   rw[<- tt] at hsurp
   exact hsurp)
 have hEcard:E.card<=2097152*(42*q):=by
  have hRle:Fintype.card R<=2097152:=by
   rw[hRcard];exact(Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
  exact exc.trans (Nat.mul_le_mul hRle height)
 have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree<=439812920*q:=by
  intro j a
  have:T+4949*H<=439812920*q:=by dsimp only[T,H];omega
  exact(zcap j a).trans this
 have hWmax:ubm Q wY<=49967972673:=by
  have h1:ubm Q wY+1232*(regular f).card <=
    W+4949*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
  clear*-h1 deg n3 hi
  unfold W ufJ A6430 at h1
  omega
 have forced (z:K)(hz:z∈S):three f⊆Az z:=by
  obtain⟨dz⟩:=native z hz;intro i hi';rw[<- dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact(Finset.mem_filter.mp hi').2
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain⟨dz⟩:=native z hzS
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (ubu f.F z) (P z)=0:=by
   rw[<- dz.message,<- dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,<- dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (safe z hzS) (P z) (Az z) pd root fit
   (un6 f kcap wfLo hi (Az z) many (forced z hzS) hE.natDegree)
 have hDef: ∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(9016:ℤ)*((Az z).card-(A6430:ℤ))<=425613999:=by
  intro z hz
  have hsite (i:I):
    (18032:ℤ)+4949*ucU.charge (f.k i) +
     (if i∈three f then (4504:ℤ) else 0) <=
     lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
   have o:=ord i;have hk:=kcap i
   have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
   unfold resultantOrder ucC at o;unfold ucU.charge
   rw[min_eq_left hk]
   interval_cases h:f.k i
   ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
   ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
   ·by_cases hr:i∈regular f<;>simp[h,hr,three] at o ⊢<;>omega
   ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
  have hsumL:=Finset.sum_le_sum (fun i (_:i∈Az z)=>hsite i)
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (forced z hz),
   Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at hsumL
  simp only[nsmul_eq_mul] at hsumL
  have hcg:=urQ f kcap (Az z)
  have hgg:=gap z hz
  rw[<- hcg] at hgg
  have hfl:wY-1<=f.WF:=f.lower
  have hintW:(ubm Q wY:ℤ)+1232*((regular f).card:ℤ) <=
    (18032*A6430-1+1232*((regular f).card:ℤ) +
     0*hE.natDegree+4504*((three f).card:ℤ)) +
    4949*((f.WF:ℤ)-1048574):=by
   have:=Int.ofNat_le.mpr wt
   push_cast [Nat.cast_sub hfl] at this
   rw[hWint,<- h3eq,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
   linarith only[this]
  have hce:(∑ i∈Az z,ucU.charge (f.k i)) = ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
   Finset.sum_congr rfl fun i _=>by unfold ucU.charge;rw[min_eq_left (kcap i)]
  rw[hce] at hsumL
  push_cast at hsumL hgg ⊢
  change _<=(425613999:ℤ)
  dsimp only[A6430] at hintW ⊢
  have di:(hE.natDegree:ℤ)<=432678:=by omega
  have gi:G_val f.WF f.k (Az z)<=86000:=by have:=gap z hz;omega
  rw[<- hcg] at gi
  linarith only[hintW,hsumL,gi,di]
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 9016 47284 (439812920*q) 49967972673 425613999
   (priceWitness q) (priced q hq) qn (qd.trans (by decide)) hSeed hWmax roots
   (fun z hz=>hDef z (Finset.mem_sdiff.mp hz).1)
 refine⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset, ?_,fun _=>ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left hEcard cost
end ProximityPrize.SubmissionBinaryLower.ueX.Short84
