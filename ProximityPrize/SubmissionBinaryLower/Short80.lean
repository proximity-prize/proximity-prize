import ProximityPrize.SubmissionBinaryLower.TopBand70
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ueX.Short80
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz LA Sf
open KW MX LG
open BE (jS)
open udj (regular three interpolate uxF)
open ucg (count)
open ubx (linePow udz)
open Og (aax)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD tH
private lemma uow:
  oN 1048575 1264 6794 1265 =
   ![800745,674761120,0,707537304023440,670922248540226980,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma u2C:
  oN 1048575 1264 6794 6793 =
   ![7790901,28834605948,0,30235242178511796,138288853687085203228,0,0,0]:=by
 apply Iq 1048575 1264 6794 1265 2764 0 1264 0 1265 0 0 (by decide) _ _ uow
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma uox:
  oN 1048575 1264 6794 6794 =
   ![7792165,28843192300,0,30244245611761980,138350014009153703140,0,0,0]:=by
 rw[show (6794:ℕ)=6793+1 by decide,Xp,u2C]
 decide+kernel
private lemma uoy:
  ae3 1048575 1264 6794 =
   (7792165,28843192300,30244245611761980,138350014009153703140):=by
 rw[uj1,uox];rfl
private lemma uot:
  oN 1048575 1263 6789 1264 =
   ![799480,673162160,0,705860675340920,668802989885521700,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma u2B:
  oN 1048575 1263 6789 6788 =
   ![7779054,28769438678,0,30166909419345992,137874608563900400558,0,0,0]:=by
 apply Iq 1048575 1263 6789 1264 2762 0 1263 0 1264 0 0 (by decide) _ _ uot
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma uou:
  oN 1048575 1263 6789 6789 =
   ![7780317,28778011922,0,30175899107876339,137935630569644395994,0,0,0]:=by
 rw[show (6789:ℕ)=6788+1 by decide,Xp,u2B]
 decide+kernel
private lemma uov:
  ae3 1048575 1263 6789 =
   (7780317,28778011922,30175899107876339,137935630569644395994):=by
 rw[uj1,uou];rfl
private lemma uym:
  rankKerD 2253 1264=4956814939/\tH 2253 1264=9748747957412:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uyn:
  rankKerD 2253 1263=4953786253/\tH 2253 1263=9740785162740:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uyo:
  rankKerD 2252 1263=4948891138/\tH 2252 1263=9727962983112:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uyp:
  rankKerD 2251 1263=4943998550/\tH 2251 1263=9715152185092:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uyq:
  rankKerD 2386 1264=5630832339/\tH 2386 1264=11558977647030:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uyr:
  rankKerD 2384 1263=5616894760/\tH 2384 1263=11520833305300:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uyk:
  rankKerD 2763 1264=7784518354/\tH 2763 1264=17889973107092:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uyl:
  rankKerD 2760 1263=7761031564/\tH 2760 1263=17817757483196:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
def agV(q:ℕ):aax:=
 ⟨true,359,10348315885,78,314,427532,3691257661,(if q=1 then 14037476394 else 26230396588),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 2253 11849 12612226849 115223999 q (1608095140*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
noncomputable def ufJ {a b:I->K}{q:ℕ}(f:Model a b q)(c:ℕ):ℕ:=
 4506*GJ+266*(regular f).card+652*c+1020*(three f).card -
  1
noncomputable def tY {a b:I->K}{q:ℕ}(f:Model a b q)(i:I):ℕ:=
 if f.k i=0 then 2253
 else if f.k i=1 then 2253
 else if f.k i=2 then (if i∈regular f then 2386 else 2253)
 else 2763
noncomputable def ufg {a b:I->K}{q:ℕ}(f:Model a b q)(i:I):ℕ:=
 if i∈regular f then 133 else 0
def Ka(q T H m k:ℕ):ℤ:=
 (rankKerD m 1264:ℤ)*(T+1)-q*tH m 1264 -
  ((rankKerD (m-k) 1263:ℤ)*((T:ℤ)-H+1)-q*tH (m-k) 1263)
def uhE(q T H:ℕ)(n₀ n₁ n₃ a b:ℕ):ℤ:=
 (n₀:ℤ)*Ka q T H 2253 0 +
 (n₁:ℤ)*Ka q T H 2253 1 +
 (b:ℤ)*Ka q T H 2253 2 +
 (a:ℤ)*Ka q T H 2386 2 +
 (n₃:ℤ)*Ka q T H 2763 3
def RF(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ a b c:ℕ):ℤ:=
 let T:=1608042052*q
 ((W+1)*(((T:ℤ)+1)*7792165-q*28843192300) -
  (((T:ℤ)+1)*30244245611761980-q*138350014009153703140)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*7780317-q*28778011922) -
  (((T:ℤ)-H+1)*30175899107876339-q*137935630569644395994)) -
 2*(uhE q T H n₀ n₁ n₃ a b +
  (a:ℤ)*((MY 2386 1264 133 6793:ℤ)*((T:ℤ)+1264*H+1)-4609418373*q) +
  1591*5*(326*(c:ℤ)*(1608327191*q+1)+5122000000*(652*(42*(q:ℤ)))))
def ug6(q:ℕ)(b:Bool)(t n₀ n₁ n₃ a c:ℤ):ℤ:=
 if q=1 then
  if b then
   -4005167398149215299212+12511047816885565*t+31478040854983812*n₀+15734965361990538*n₁-14883658847641288*n₃+16890557642*a+4080281867987040*c
  else
   -4005163827656722039296+12511048143658879*t+31478023808598204*n₀+15734947904415270*n₁-14883773394201052*n₃-977995018*a+4080068811786312*c
 else
  if b then
   -8010334793809126847316+25022095625990813*t+62956081690392218*n₀+31469930714195900*n₁-29767317686026734*n₃+33781115284*a+8160563733435844*c
  else
   -8010327652824140327484+25022096279537441*t+62956047597621002*n₀+31469895799045364*n₁-29767546779146262*n₃-1955990036*a+8160137621034388*c
lemma unk(q:ℕ)(g:q=1\/q=2)(a:Bool)
  (t:ℤ)(n₀ n₁ n₃ b c f:ℕ)(d:n₀+n₁+n₃+b+c=2097152):
  RF q (4506*GJ-1+266*(b:ℤ)+652*(f:ℤ)+1020*(n₃:ℤ))
   (t+5242874) ((if a then 42 else 0)*q) n₀ n₁ n₃ b c f =
  ug6 q a t n₀ n₁ n₃ c f:=by
 have e:(b:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-c:=by omega
 rcases g with rfl | rfl<;>cases a<;>
  norm_num[RF,ug6,uhE,Ka,MY,GJ,
   uym.1,uym.2,uyn.1,uyn.2,
   uyo.1,uyo.2,uyp.1,uyp.2,
   uyq.1,uyq.2,uyr.1,uyr.2,
   uyk.1,uyk.2,uyl.1,uyl.2,e]<;>
  ring
private lemma usC(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ b c d:ℕ)
  (l:0<q)(k:H<=42*q)
  (p0:0<RF q W WF 0 n₀ n₁ n₃ b c d)
  (p1:0<RF q W WF (42*q) n₀ n₁ n₃ b c d):
  0<RF q W WF H n₀ n₁ n₃ b c d:=by
 have h:(42*(q:ℤ))*RF q W WF H n₀ n₁ n₃ b c d =
   ((42*(q:ℤ))-H)*RF q W WF 0 n₀ n₁ n₃ b c d +
   (H:ℤ)*RF q W WF (42*q) n₀ n₁ n₃ b c d:=by
  unfold RF uhE Ka
  push_cast;ring
 by_contra! e
 have j:42*(q:ℤ)*RF q W WF H n₀ n₁ n₃ b c d<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) e
 have f:0<=(H:ℤ):=Int.natCast_nonneg H
 have g:0<=42*(q:ℤ)-H:=by omega
 rcases(show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with a | a
 ·have:=mul_pos a p1;have:=mul_nonneg g p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg f p1.le;omega
lemma ok9(q:ℕ)(d:q=1\/q=2)(t:ℤ)(n₀ n₁ n₃ a b:ℕ)
  (e:a+3*n₃<=299639)
  (c:3201348519360<=10000000*t+25160181*n₀+12576842*n₁-11896505*n₃+3261143*b):
  0<ug6 q false t n₀ n₁ n₃ a b/\0<ug6 q true t n₀ n₁ n₃ a b:=by
 rcases d with rfl | rfl<;>norm_num[ug6]<;>constructor<;>
  linarith only[c,show (a:ℤ)+3*n₃<=299639 by omega,Int.natCast_nonneg n₀,
   Int.natCast_nonneg n₁,Int.natCast_nonneg n₃,Int.natCast_nonneg a,Int.natCast_nonneg b]
open Sc ucb LG BE sY lY Og
open uia (aod pad bmv)
open Ef (tM)
open ubx (A)
private lemma un8(W q T:ℕ)(h:1048575*6793<=W)(r:q*6793<=T+1):
  (aay 1048575 W 1264 q T 6793 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*7792165-q*28843192300) -
    (((T:ℤ)+1)*30244245611761980-q*138350014009153703140):=by
 have a:=ulF 1048575 W 1264 q T 6793 1 (by decide) (by decide) h r
 dsimp only at a;rw[uoy] at a;dsimp only at a;zify at a;linear_combination a
private lemma un5(W WF q T H:ℕ)(c:WF<=W)(b:H<=T)
  (h:1048575*6788<=W-WF)(r:q*6788<=T-H+1):
  (aay 1048575 (W-WF) 1263 q (T-H) 6788 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*7780317-q*28778011922) -
    (((T:ℤ)-H+1)*30175899107876339-q*137935630569644395994):=by
 have a:=ulF 1048575 (W-WF) 1263 q (T-H) 6788 2 (by decide) (by decide) h r
 dsimp only at a;rw[uov] at a;dsimp only at a;zify [c,b] at a;linear_combination a
private lemma un7{n o:I->K}{q:ℕ}
  (f:Model n o q)(T H:ℕ)(e: ∀ i,f.k i<=3):
  (∑ i:I,Ka q T H (tY f i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card
    (Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card:=by
 let j:=Finset.univ.filter fun i:I=>f.k i=0
 let l:=Finset.univ.filter fun i:I=>f.k i=1
 let b:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 let c:=regular f
 let m:=Finset.univ.filter fun i:I=>f.k i=3
 have d: ∀ i:I,
   Ka q T H (tY f i) (f.k i) =
    (if i∈j then Ka q T H 2253 0 else 0) +
    (if i∈l then Ka q T H 2253 1 else 0) +
    (if i∈b then Ka q T H 2253 2 else 0) +
    (if i∈c then Ka q T H 2386 2 else 0) +
    (if i∈m then Ka q T H 2763 3 else 0):=by
  intro i;have p:=e i
  have a (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  ·have g:=a (by decide);simp[j,l,b,c,m,hki,g,tY]
  ·have g:=a (by decide);simp[j,l,b,c,m,hki,g,tY]
  ·by_cases hr:i∈regular f<;>simp[j,l,b,c,m,hki,hr,tY]
  ·have g:=a (by decide);simp[j,l,b,c,m,hki,g,tY]
 simp only[d,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private lemma urQ{d e:I->K}{q:ℕ}(f:Model d e q)
  (b: ∀ i,f.k i<=3)(Az:Finset I):
  (f.WF:ℤ)-1048574 - ∑ i∈Az,(2*(f.k i:ℤ)-1)=G_val f.WF f.k Az:=by
 have a:(∑ i∈Az,(2*(f.k i:ℤ)-1)) =
   (((Az.filter fun i=>f.k i=1).card+3*(Az.filter fun i=>f.k i=2).card +
    5*(Az.filter fun i=>3<=f.k i).card:ℕ):ℤ) -
   ((Az.filter fun i=>f.k i=0).card:ℤ):=by
  have c (i:I):(2*(f.k i:ℤ)-1)=(if f.k i=1 then (1:ℤ) else 0) +
    (if f.k i=2 then 3 else 0)+(if 3<=f.k i then 5 else 0) -
    (if f.k i=0 then 1 else 0):=by
   have g:=b i;interval_cases f.k i<;>norm_num
  simp only[c,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold G_val;rw[a,show ((wY-1:ℕ):ℤ)=1048574 by decide];ring
private lemma un6{n o:I->K}{q:ℕ}(f:Model n o q)
  (j: ∀ i,f.k i<=3)(s:5242874<=f.WF)(r:f.WF<=5677590)
  (Az:Finset I)(l:GJ<=Az.card)(b:three f⊆Az)
  (p:ℕ):
  ufJ f p < 2*326*p + ∑ i:I,if i∈Az then 2*tY f i else 2*ufg f i:=by
 have e (i:I):
   (if i∈Az then 2*tY f i else 2*ufg f i) =
    (if i∈Az then 4506 else 0)+(if i∈regular f then 266 else 0) +
    (if i∈three f then 1020 else 0):=by
  have w:=j i
  have a (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  by_cases d:i∈Az
  ·interval_cases hki:f.k i
   ·have m:=a (by decide);simp[d,hki,m,three,tY]
   ·have m:=a (by decide);simp[d,hki,m,three,tY]
   ·by_cases hr:i∈regular f<;>simp[d,hki,hr,three,tY]
   ·have m:=a (by decide);simp[d,hki,m,three,tY]
  ·have v:i ∉ three f:=fun u=>d (b u)
   by_cases hr:i∈regular f<;>simp[d,hr,v,ufg]
 have g:((∑ i:I,if i∈Az then 2*tY f i else 2*ufg f i:ℕ):ℤ) =
   4506*(Az.card:ℤ)+266*((regular f).card:ℤ)+1020*((three f).card:ℤ):=by
  simp only[e,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,
   Finset.sum_const,smul_eq_mul];push_cast;ring
 have t:(ufJ f p:ℤ) =
   4506*GJ-1+266*((regular f).card:ℤ)+1020*((three f).card:ℤ)+652*p:=by
  unfold ufJ GJ;omega
 apply Int.ofNat_lt.mp;rw[Nat.cast_add,g,t]
 have d:(1476421:ℤ)<=(Az.card:ℤ):=by exact_mod_cast l
 have c:(GJ:ℤ)=1476421:=rfl
 rw[c];omega
lemma byR{e g:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model e g q)(wd:Xo f)
  (p: ∀ i,f.k i<=3)(hi:f.WF<=5677590)(n3:(three f).card<=99880)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (B: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (wr: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (t:K[X][X])(L:uiU.Gate f.F t (mixed q f.F))
  (deg:t.natDegree<=10000)(wC:∀z∈S,uiU.a5V BinaryIRSProfile.domain f.F t z)
  (wf:5242874<=f.WF)(wg:tM f+3*(three f).card<=299639)
  (aw:0<=7921509-((f.WF:ℤ)-5242874)-266*count f.k 0-266*count f.k 1+1552*count f.k 3+652*t.natDegree)
  (wO:3201348519360<=10000000*((f.WF:ℤ)-5242874)+25160181*count f.k 0+12576842*count f.k 1-11896505*count f.k 3+3261143*t.natDegree):
  PC e g q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let T:=1608042052*q
 let W:=ufJ f t.natDegree
 have height:H<=42*q:=wd.height
 let d:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 obtain⟨part,h3eq⟩:=une.ugn f p
 have m:count f.k 0+count f.k 1+count f.k 3+(regular f).card+d.card=2097152:=by
  have hp: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
   intro i;have hk:=p i
   have c (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   ·simp[c (by decide)]
   ·simp[c (by decide)]
   ·by_cases hr:i∈regular f<;>simp[hr]
   ·simp[c (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=>hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,ahk.ahW] at hs
  have wz:(Finset.univ.filter fun i:I=>i∈regular f)=regular f:=by ext i;simp
  rw[wz] at hs;exact hs
 have ee:d.card=tM f:=by clear*-m part;omega
 have x:d.card+3*count f.k 3<=299639:=by rw[ee,<- h3eq];exact wg
 have U:=ok9 q hq ((f.WF:ℤ)-5242874) _ _ _ _ t.natDegree x wO
 have l:(W:ℤ)=4506*GJ-1+266*((regular f).card:ℤ)+652*(t.natDegree:ℤ)+1020*(count f.k 3:ℤ):=by
  dsimp only[W,ufJ,GJ];rw[h3eq];omega
 have wM:1048575*6793<=W/\1048575*6788<=W-f.WF/\f.WF<=W:=by
  clear*-l m x aw wf
  unfold GJ at l
  omega
 obtain⟨hsr,hcr,hWle⟩:=wM
 have wG:0<RF q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card t.natDegree:=by
  have he:=unk q hq false ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card t.natDegree m
  rw[ite_eq_right Bool.false_ne_true,<- l,zero_mul,show (f.WF:ℤ)-5242874+5242874=(f.WF:ℤ) by ring] at he
  exact he.symm ▸ U.1
 have wH:0<RF q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card t.natDegree:=by
  have he:=unk q hq true ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card t.natDegree m
  rw[ite_eq_left rfl,<- l,show (f.WF:ℤ)-5242874+5242874=(f.WF:ℤ) by ring] at he
  exact he.symm ▸ U.2
 have V:0<RF q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card t.natDegree:=
  usC q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card t.natDegree
   (by rcases hq with rfl | rfl<;>decide) height wG wH
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have wL:q*6793<=T+1:=by rcases hq with rfl | rfl<;>decide
 have wK:q*6788<=T-H+1:=by rcases hq with rfl | rfl<;>omega
 have wx (i:I):
   Ka q T H (tY f i) (f.k i) =
    (Fintype.card (FC (tY f i) 1264 q T):ℤ) -
     Fintype.card (FC (tY f i-f.k i) 1263 q (T-H)):=by
  have hd:tY f i<=2763:=by unfold tY;split_ifs<;>omega
  have wI:q*(1264+2*tY f i)<=T+1:=by rcases hq with rfl | rfl<;>omega
  have wJ:q*(1263+2*(tY f i-f.k i))<=T-H+1:=by
   have:=Nat.sub_le (tY f i) (f.k i)
   rcases hq with rfl | rfl<;>omega
  have a:=TB (tY f i) 1264 q T wI
  have b:=TB (tY f i-f.k i) 1263 q (T-H) wJ
  unfold Ka;zify [hT] at a b;linarith only[a,b]
 have wy:=(uki wY W 1264 q T 6793 (by decide) hsr).1
 have wl:=(uki wY (W-f.WF) 1263 q (T-H) 6788 (by decide) hcr).2
 have wN:=un8 W q T hsr wL
 have wk:=un5 W f.WF q T H hWle hT hcr wK
 let R:= ↥(regular f)
 have y:Fintype.card R=(regular f).card:=Fintype.card_coe _
 have M (r:R):tY f r.val=2386:=by
  have hr:=(Finset.mem_filter.mp r.property).2.1
  simp[tY,hr,r.property]
 have rr:(Fintype.card (DG.aap 2386 1264 133 6793 q (T+1264*H)):ℤ) =
   (MY 2386 1264 133 6793:ℤ)*((T:ℤ)+1264*H+1)-4609418373*q:=by
  have hc:q*(6793+4*1264)<=T+1264*H+1:=by
   dsimp only[T]
   clear*-hq
   omega
  have ct:=DG.uvV 2386 1264 133 6793 q (T+1264*H) (by decide) (by decide) hc
  have tm:DG.usd 2386 1264 133 6793=27656510238:=by decide
  rw[tm] at ct
  generalize Fintype.card (DG.aap 2386 1264 133 6793 q (T+1264*H))=nn at ct ⊢
  clear*-ct
  zify at ct
  norm_num[MY] at ct ⊢
  linarith only[ct]
 have nr:Module.finrank K (uiU.Batch t 1264 326 5122000000 (1608327191*q+1) H)<=
   1591*5*(326*t.natDegree*(1608327191*q+1)+5122000000*(652*(42*q))):=by
  exact(uiU.bOc L.ht L.hn ..).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 652 height)) _))
 have wa:
   (∑ i:I,Fintype.card (FC (tY f i) 1264 q T))+
   (regular f).card*Fintype.card (DG.aap 2386 1264 133 6793 q (T+1264*H))+
   Module.finrank K (uiU.Batch t 1264 326 5122000000 (1608327191*q+1) H)+
   Fintype.card (Tg wY (W-wdeg wY f.F) 1263 q (T-mixed q f.F) (6793-5)) <
   Fintype.card (Tg wY W 1264 q T 6793)+
   (∑ i:I,Fintype.card (FC (tY f i-f.k i) 1263 q (T-H))):=by
  rw[f.fw]
  have O:
    (aay wY (W-f.WF) 1263 q (T-H) 6788 2:ℤ) +
    2*((∑ i:I,Ka q T H (tY f i) (f.k i)) +
    ((regular f).card:ℤ)*Fintype.card (DG.aap 2386 1264 133 6793 q (T+1264*H)) +
    1591*5*(326*(t.natDegree:ℤ)*(1608327191*q+1)+5122000000*(652*(42*(q:ℤ))))) <
    (aay wY W 1264 q T 6793 1:ℤ):=by
   rw[un7 f T H p,rr]
   change (aay 1048575 (W-f.WF) 1263 q (T-H) 6788 2:ℤ)+_ <
    (aay 1048575 W 1264 q T 6793 1:ℤ)
   rw[wN,wk]
   unfold RF at V
   dsimp only[T,H,W,d] at V ⊢
   linarith only[V]
  simp only[wx,Finset.sum_sub_distrib,<- Nat.cast_sum] at O
  have h1:2*(Fintype.card (Tg wY (W-f.WF) 1263 q (T-H) 6788):ℤ)<=
    (aay wY (W-f.WF) 1263 q (T-H) 6788 2:ℤ):=by exact_mod_cast wl
  have h2:(aay wY W 1264 q T 6793 1:ℤ)<=
    2*(Fintype.card (Tg wY W 1264 q T 6793):ℤ):=by exact_mod_cast wy
  change _+Fintype.card (Tg wY (W-f.WF) 1263 q (T-H) 6788) < _
  zify at nr ⊢
  simp only[Nat.cast_sum] at O
  linarith only[O,nr,h1,h2]
 have v (i:I):tY f i<=2763:=by unfold tY;split_ifs<;>omega
 have wq (i:I):Fintype.card (aod (pad 6793) (tY f i) 1264 1264 (uia.uo0 6793 1264 1264) q T)=
   Fintype.card (FC (tY f i) 1264 q T):=by
  have u:=v i
  rw[uia.uo0,if_neg (by decide),bmv _ _ _ _ _ _ (by unfold pad;omega) (by omega)]
 have wh (i:I):Fintype.card (aod (pad 6793-f.k i) (tY f i-f.k i) 1263 1264 (uia.uo0 6793 1264 1264-5) q (T-H))=
   Fintype.card (FC (tY f i-f.k i) 1263 q (T-H)):=by
  have wP:=v i
  rw[uia.uo0,if_neg (by decide)]
  refine uia.abl (uia.b2k _ _ _ _ _ _ _) (uia.bJT _ _ _ _) ?_
  rintro⟨⟨k,j,a,b⟩,i'⟩
  simp only[uia.Cell,uia.depth,uia.aW8,uia.bgV,ukq.akE,pad]
  omega
 have we (r:R):f.k r.val=2:=(Finset.mem_filter.mp r.property).2.1
 have tt:(∑ r:R,Fintype.card (uom.aWw (f.k r.val) (tY f r.val) 1264 133 6793 q (T+1264*H)))=
   (regular f).card*Fintype.card (DG.aap 2386 1264 133 6793 q (T+1264*H)):=by
  simp only[we,M,uom.b0b,Finset.sum_const,Finset.card_univ,y,smul_eq_mul]
 have lm:W+(6793-4)*434716<2*5122000000:=by
  clear*-deg n3 m h3eq
  unfold W ufJ GJ
  omega
 have ln:T+(6793-4)*H<1608327191*q+1:=by unfold T;clear*-height;omega
 have wn:wdeg wY f.F<=434716+5*wY:=by rw[f.fw];exact hi.trans (by decide)
 obtain⟨Q,E,qn,qd,exc,zcap,wt,ord,capQ⟩:=udj.caf
  (W:=W) (J:=6793) (JB:=6793) (bd:=326) (s:=1264) (by decide:1<wY) (by decide) hT le_rfl (by decide)
  BinaryIRSProfile.domain (linePow e g q) (Subtype.val:R->I) (Empty.elim:Empty->I)
  (regular f) 133 f.k (tY f) (ufg f) (fun _=>133) (fun _=>0) (fun _=>0)
  (fun i hi=>⟨⟨i,hi⟩,rfl,rfl⟩)
  (fun i hi=>by
   left
   by_cases hr:i∈regular f
   ·exact⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
   ·exact(hi (by simp[ufg,hr])).elim)
  f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF e g q)
  (urD f.F f.slope (f.degree 0) f.quartic)
  (fun r=>Or.inl (we r)) (fun r=>(Finset.mem_filter.mp r.property).2.2)
  (fun _=>0) (fun _=>0) (fun r=>nomatch r) (fun r=>nomatch r) (fun r=>nomatch r)
  (fun r=>nomatch r) (fun r=>nomatch r) (fun r=>nomatch r)
  0 (by decide) (fun _=>1264) (fun _=>by decide) (fun r=>nomatch r)
  (fun _ h=>(lt_irrefl _ h).elim) (fun i=>(v i).trans (by decide)) (fun _=>by decide)
  L wn lm ln (by
   have v2:Fintype.card (ud2 Empty 0 6793 T H (fun _=>0))=0:=by simp[ud2]
   have v7:Fintype.card (ud7 Empty 0 6793 T H (fun _=>0) (fun _=>0))=0:=by simp[ud7]
   simp only[wq,wh,tt,v2,v7,add_zero]
   rw[<- tt] at wa
   exact wa)
 have wb:E.card<=2097152*(42*q):=by
  have wu:Fintype.card R<=2097152:=by
   rw[y];exact(Finset.card_le_univ _).trans (le_of_eq ahk.ahW)
  exact exc.trans (Nat.mul_le_mul wu height)
 have wi: ∀ j a,((Q.coeff j).coeff a).natDegree<=1608095140*q:=by
  intro j a
  have:T+1264*H<=1608095140*q:=by dsimp only[T,H];omega
  exact(zcap j a).trans this
 have wj:tG Q wY<=12612226849:=by
  have h1:tG Q wY+266*(regular f).card <=
    W+1264*(f.WF-1048574):=by simpa only[show wY-1=1048574 by decide] using wt
  clear*-h1 deg n3 hi
  unfold W ufJ GJ at h1
  omega
 have w (z:K)(C:z∈S):three f⊆Az z:=by
  obtain⟨dz⟩:=B z C;intro i wF;rw[<- dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact(Finset.mem_filter.mp wF).2
 have wp: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z C;have wo:=(Finset.mem_sdiff.mp C).1;obtain⟨dz⟩:=B z wo
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
  have wB:evalContact (ubu f.F z) (P z)=0:=by
   rw[<- dz.message,<- dz.aed];unfold lY.kA.F;exact dz.D.hFvan
  have wD (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow e g q i).eval z:=by
   rw[ubx.udz,<- dz.fitSet,dz.fullFits,dz.message,dz.received]
  have wA:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp C).2 (wC z wo) (P z) (Az z) pd wB wD
   (un6 f p wf hi (Az z) wA (w z wo) t.natDegree)
 have ws: ∀ z∈S,(tG Q wY:ℤ) -
   (∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow e g q i):ℤ)) +
   2*(2253:ℤ)*((Az z).card-(GJ:ℤ))<=115223999:=by
  intro z C
  have wm (i:I):
    (4506:ℤ)+1264*ucU.charge (f.k i) +
     (if i∈three f then (1020:ℤ) else 0) <=
     Da Q (BinaryIRSProfile.domain i) (linePow e g q i):=by
   have o:=ord i;have hk:=p i
   have c (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
   unfold UL tY at o;unfold ucU.charge
   rw[min_eq_left hk]
   interval_cases h:f.k i
   ·have nr:=c (by decide);simp[h,nr,three] at o ⊢;omega
   ·have nr:=c (by decide);simp[h,nr,three] at o ⊢;omega
   ·by_cases hr:i∈regular f<;>simp[h,hr,three] at o ⊢<;>omega
   ·have nr:=c (by decide);simp[h,nr,three] at o ⊢;omega
  have n:=Finset.sum_le_sum (fun i (_:i∈Az z)=>wm i)
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (w z C),
   Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at n
  simp only[nsmul_eq_mul] at n
  have wv:=urQ f p (Az z)
  have ww:=wr z C
  rw[<- wv] at ww
  have wE:wY-1<=f.WF:=f.lower
  have N:(tG Q wY:ℤ)+266*((regular f).card:ℤ) <=
    (4506*GJ-1+266*((regular f).card:ℤ) +
     652*t.natDegree+1020*((three f).card:ℤ)) +
    1264*((f.WF:ℤ)-1048574):=by
   have:=Int.ofNat_le.mpr wt
   push_cast [Nat.cast_sub wE] at this
   rw[l,<- h3eq,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
   linarith only[this]
  have wk:(∑ i∈Az z,ucU.charge (f.k i)) = ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
   Finset.sum_congr rfl fun i _=>by unfold ucU.charge;rw[min_eq_left (p i)]
  rw[wk] at n
  push_cast at n ww ⊢
  change _<=(115223999:ℤ)
  dsimp only[GJ] at N ⊢
  have di:(t.natDegree:ℤ)<=10000:=by omega
  have gi:G_val f.WF f.k (Az z)<=86000:=by have:=wr z C;omega
  rw[<- wv] at gi
  linarith only[N,n,gi,di]
 let G:=5936200000000000000*q
 have wc:adN e g q (S \ E) P Az G:=
  adN.lineOrder Q 2253 11849 (1608095140*q) 12612226849 115223999
   (agV q) (aqQ q hq) qn (qd.trans (by decide)) wi wj wp
   (fun z C=>ws z (Finset.mem_sdiff.mp C).1)
 refine⟨E,1,fun _=>S \ E,fun _=>G,fun _=>Finset.sdiff_subset, ?_,fun _=>wc, ?_⟩
 ·intro z C
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨C,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left wb G
end ProximityPrize.SubmissionBinaryLower.ueX.Short80
namespace ProximityPrize.SubmissionBinaryLower.ueX.f0f
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz LA Sf
open KW MX LG
open BE (jS)
open udj (regular three interpolate uxF)
open ucg (count)
open ubx (linePow udz)
open Og (aax)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD tH
private lemma uow:
  oN 1048575 5272 27586 5273 =
   ![13904901,48871092048,0,51244980908685576,202635465758169938898,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma u2C:
  oN 1048575 5272 27586 27585 =
   ![131544921,1981520166196,0,2077772173763739172,38612849092264026597418,0,0,0]:=by
 apply Iq 1048575 5272 27586 5273 11156 0 5272 0 5273 0 0 (by decide) _ _ uow
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma uox:
  oN 1048575 5272 27586 27586 =
   ![131550193,1981665594316,0,2077924666040773816,38617055591726027252158,0,0,0]:=by
 rw[show (27586:ℕ)=27585+1 by decide,Xp,u2C]
 decide+kernel
private lemma uoy:
  ae3 1048575 5272 27586 =
   (131550193,1981665594316,2077924666040773816,38617055591726027252158):=by
 rw[uj1,uox];rfl
private lemma uot:
  oN 1048575 5271 27581 5272 =
   ![13899628,48843292792,0,51215831317725004,202481789114625803314,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma u2B:
  oN 1048575 5271 27581 27580 =
   ![131496250,1980426613030,0,2076625501439784940,38584538111240711198140,0,0,0]:=by
 apply Iq 1048575 5271 27581 5272 11154 0 5271 0 5272 0 0 (by decide) _ _ uot
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma uou:
  oN 1048575 5271 27581 27581 =
   ![131501521,1980571987210,0,2076777937156689355,38588742288312934963840,0,0,0]:=by
 rw[show (27581:ℕ)=27580+1 by decide,Xp,u2B]
 decide+kernel
private lemma uov:
  ae3 1048575 5271 27581 =
   (131501521,1980571987210,2076777937156689355,38588742288312934963840):=by
 rw[uj1,uou];rfl
private lemma uym:
  rankKerD 9226 5272=345022650763/\tH 9226 5272=2792663436708908:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uyn:
  rankKerD 9226 5271=344972267577/\tH 9226 5271=2792115441260096:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uyo:
  rankKerD 9225 5271=344888892215/\tH 9225 5271=2791218114217190:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uyp:
  rankKerD 9224 5271=344805527396/\tH 9224 5271=2790320981692634:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uyq:
  rankKerD 9698 5272=385559159847/\tH 9698 5272=3238371929648484:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uyr:
  rankKerD 9696 5271=385325639672/\tH 9696 5271=3235756615877506:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uyk:
  rankKerD 11155 5272=525508507606/\tH 11155 5272=4911366874562870:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uyl:
  rankKerD 11152 5271=525117870432/\tH 11152 5271=4906482326563538:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
def agV(q:ℕ):aax:=
 ⟨true,1394,10811935226,308,117,427729,14328322342,(if q=1 then 25138160416 else 43113307481),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 9226 48673 52032429683 453391999 q (414157116*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
noncomputable def ufJ {a b:I->K}{q:ℕ}(f:Model a b q)(c:ℕ):ℕ:=
 18452*GJ+944*(regular f).card+0*c+3858*(three f).card -
  1
noncomputable def tY {a b:I->K}{q:ℕ}(f:Model a b q)(i:I):ℕ:=
 if f.k i=0 then 9226
 else if f.k i=1 then 9226
 else if f.k i=2 then (if i∈regular f then 9698 else 9226)
 else 11155
noncomputable def ufg {a b:I->K}{q:ℕ}(f:Model a b q)(i:I):ℕ:=
 if i∈regular f then 472 else 0
def Ka(q T H m k:ℕ):ℤ:=
 (rankKerD m 5272:ℤ)*(T+1)-q*tH m 5272 -
  ((rankKerD (m-k) 5271:ℤ)*((T:ℤ)-H+1)-q*tH (m-k) 5271)
def uhE(q T H:ℕ)(n₀ n₁ n₃ a b:ℕ):ℤ:=
 (n₀:ℤ)*Ka q T H 9226 0 +
 (n₁:ℤ)*Ka q T H 9226 1 +
 (b:ℤ)*Ka q T H 9226 2 +
 (a:ℤ)*Ka q T H 9698 2 +
 (n₃:ℤ)*Ka q T H 11155 3
def RF(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ a b c:ℕ):ℤ:=
 let T:=413935692*q
 ((W+1)*(((T:ℤ)+1)*131550193-q*1981665594316) -
  (((T:ℤ)+1)*2077924666040773816-q*38617055591726027252158)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*131501521-q*1980571987210) -
  (((T:ℤ)-H+1)*2076777937156689355-q*38588742288312934963840)) -
 2*(uhE q T H n₀ n₁ n₃ a b +
  (a:ℤ)*((MY 9698 5272 472 27585:ℤ)*((T:ℤ)+5272*H+1)-274263388236*q) +
  5273*5*(0*(c:ℤ)*(415094095*q+1)+20752000000*(0*(42*(q:ℤ)))))
def ug6(q:ℕ)(b:Bool)(t n₀ n₁ n₃ a c:ℤ):ℤ:=
 if q=1 then
  if b then
   -17385849802364391095160+54431187130637961*t+138036862193958346*n₀+69014587354382834*n₁-65911621609198826*n₃+1040372907608*a+0*c
  else
   -17386007764704080510232+54431192653701843*t+138035773948048126*n₀+69013492104942206*n₁-65918885604925982*n₃-61879177816*a+0*c
 else
  if b then
   -34771699562731681766348+108862374129774401*t+276073724054436330*n₀+138029174542036030*n₁-131823243059146614*n₃+2080745815216*a+0*c
  else
   -34772015487411060596492+108862385175902165*t+276071547562615890*n₀+138026984043154774*n₁-131837771050600926*n₃-123758355632*a+0*c
lemma unk(q:ℕ)(g:q=1\/q=2)(a:Bool)
  (t:ℤ)(n₀ n₁ n₃ b c f:ℕ)(d:n₀+n₁+n₃+b+c=2097152):
  RF q (18452*GJ-1+944*(b:ℤ)+0*(f:ℤ)+3858*(n₃:ℤ))
   (t+5242874) ((if a then 42 else 0)*q) n₀ n₁ n₃ b c f =
  ug6 q a t n₀ n₁ n₃ c f:=by
 have e:(b:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-c:=by omega
 rcases g with rfl | rfl<;>cases a<;>
  norm_num[RF,ug6,uhE,Ka,MY,GJ,
   uym.1,uym.2,uyn.1,uyn.2,
   uyo.1,uyo.2,uyp.1,uyp.2,
   uyq.1,uyq.2,uyr.1,uyr.2,
   uyk.1,uyk.2,uyl.1,uyl.2,e]<;>
  ring
private lemma usC(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ b c d:ℕ)
  (l:0<q)(k:H<=42*q)
  (p0:0<RF q W WF 0 n₀ n₁ n₃ b c d)
  (p1:0<RF q W WF (42*q) n₀ n₁ n₃ b c d):
  0<RF q W WF H n₀ n₁ n₃ b c d:=by
 have h:(42*(q:ℤ))*RF q W WF H n₀ n₁ n₃ b c d =
   ((42*(q:ℤ))-H)*RF q W WF 0 n₀ n₁ n₃ b c d +
   (H:ℤ)*RF q W WF (42*q) n₀ n₁ n₃ b c d:=by
  unfold RF uhE Ka
  push_cast;ring
 by_contra! e
 have j:42*(q:ℤ)*RF q W WF H n₀ n₁ n₃ b c d<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) e
 have f:0<=(H:ℤ):=Int.natCast_nonneg H
 have g:0<=42*(q:ℤ)-H:=by omega
 rcases(show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with a | a
 ·have:=mul_pos a p1;have:=mul_nonneg g p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg f p1.le;omega
lemma ok9(q:ℕ)(d:q=1\/q=2)(t:ℤ)(n₀ n₁ n₃ a b:ℕ)
  (e:a+3*n₃<=299639)
  (c:3194130621111<=10000000*t+25359682*n₀+12679033*n₁-12110500*n₃+0*b):
  0<ug6 q false t n₀ n₁ n₃ a b/\0<ug6 q true t n₀ n₁ n₃ a b:=by
 rcases d with rfl | rfl<;>norm_num[ug6]<;>constructor<;>
  linarith only[c,show (a:ℤ)+3*n₃<=299639 by omega,Int.natCast_nonneg n₀,
   Int.natCast_nonneg n₁,Int.natCast_nonneg n₃,Int.natCast_nonneg a,Int.natCast_nonneg b]
open Sc ucb LG BE sY lY Og
open uia (aod pad bmv)
open Ef (tM)
open ubx (A)
private lemma un8(W q T:ℕ)(h:1048575*27585<=W)(r:q*27585<=T+1):
  (aay 1048575 W 5272 q T 27585 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*131550193-q*1981665594316) -
    (((T:ℤ)+1)*2077924666040773816-q*38617055591726027252158):=by
 have a:=ulF 1048575 W 5272 q T 27585 1 (by decide) (by decide) h r
 dsimp only at a;rw[uoy] at a;dsimp only at a;zify at a;linear_combination a
private lemma un5(W WF q T H:ℕ)(c:WF<=W)(b:H<=T)
  (h:1048575*27580<=W-WF)(r:q*27580<=T-H+1):
  (aay 1048575 (W-WF) 5271 q (T-H) 27580 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*131501521-q*1980571987210) -
    (((T:ℤ)-H+1)*2076777937156689355-q*38588742288312934963840):=by
 have a:=ulF 1048575 (W-WF) 5271 q (T-H) 27580 2 (by decide) (by decide) h r
 dsimp only at a;rw[uov] at a;dsimp only at a;zify [c,b] at a;linear_combination a
private lemma un7{n o:I->K}{q:ℕ}
  (f:Model n o q)(T H:ℕ)(e: ∀ i,f.k i<=3):
  (∑ i:I,Ka q T H (tY f i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card
    (Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card:=by
 let j:=Finset.univ.filter fun i:I=>f.k i=0
 let l:=Finset.univ.filter fun i:I=>f.k i=1
 let b:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 let c:=regular f
 let m:=Finset.univ.filter fun i:I=>f.k i=3
 have d: ∀ i:I,
   Ka q T H (tY f i) (f.k i) =
    (if i∈j then Ka q T H 9226 0 else 0) +
    (if i∈l then Ka q T H 9226 1 else 0) +
    (if i∈b then Ka q T H 9226 2 else 0) +
    (if i∈c then Ka q T H 9698 2 else 0) +
    (if i∈m then Ka q T H 11155 3 else 0):=by
  intro i;have p:=e i
  have a (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  ·have g:=a (by decide);simp[j,l,b,c,m,hki,g,tY]
  ·have g:=a (by decide);simp[j,l,b,c,m,hki,g,tY]
  ·by_cases hr:i∈regular f<;>simp[j,l,b,c,m,hki,hr,tY]
  ·have g:=a (by decide);simp[j,l,b,c,m,hki,g,tY]
 simp only[d,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private lemma urQ{d e:I->K}{q:ℕ}(f:Model d e q)
  (b: ∀ i,f.k i<=3)(Az:Finset I):
  (f.WF:ℤ)-1048574 - ∑ i∈Az,(2*(f.k i:ℤ)-1)=G_val f.WF f.k Az:=by
 have a:(∑ i∈Az,(2*(f.k i:ℤ)-1)) =
   (((Az.filter fun i=>f.k i=1).card+3*(Az.filter fun i=>f.k i=2).card +
    5*(Az.filter fun i=>3<=f.k i).card:ℕ):ℤ) -
   ((Az.filter fun i=>f.k i=0).card:ℤ):=by
  have c (i:I):(2*(f.k i:ℤ)-1)=(if f.k i=1 then (1:ℤ) else 0) +
    (if f.k i=2 then 3 else 0)+(if 3<=f.k i then 5 else 0) -
    (if f.k i=0 then 1 else 0):=by
   have g:=b i;interval_cases f.k i<;>norm_num
  simp only[c,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold G_val;rw[a,show ((wY-1:ℕ):ℤ)=1048574 by decide];ring
private lemma un6{n o:I->K}{q:ℕ}(f:Model n o q)
  (j: ∀ i,f.k i<=3)(s:5242874<=f.WF)(r:f.WF<=5677590)
  (Az:Finset I)(l:GJ<=Az.card)(b:three f⊆Az)
  (p:ℕ):
  ufJ f p < 2*0*p + ∑ i:I,if i∈Az then 2*tY f i else 2*ufg f i:=by
 have e (i:I):
   (if i∈Az then 2*tY f i else 2*ufg f i) =
    (if i∈Az then 18452 else 0)+(if i∈regular f then 944 else 0) +
    (if i∈three f then 3858 else 0):=by
  have w:=j i
  have a (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  by_cases d:i∈Az
  ·interval_cases hki:f.k i
   ·have m:=a (by decide);simp[d,hki,m,three,tY]
   ·have m:=a (by decide);simp[d,hki,m,three,tY]
   ·by_cases hr:i∈regular f<;>simp[d,hki,hr,three,tY]
   ·have m:=a (by decide);simp[d,hki,m,three,tY]
  ·have v:i ∉ three f:=fun u=>d (b u)
   by_cases hr:i∈regular f<;>simp[d,hr,v,ufg]
 have g:((∑ i:I,if i∈Az then 2*tY f i else 2*ufg f i:ℕ):ℤ) =
   18452*(Az.card:ℤ)+944*((regular f).card:ℤ)+3858*((three f).card:ℤ):=by
  simp only[e,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,
   Finset.sum_const,smul_eq_mul];push_cast;ring
 have t:(ufJ f p:ℤ) =
   18452*GJ-1+944*((regular f).card:ℤ)+3858*((three f).card:ℤ)+0*p:=by
  unfold ufJ GJ;omega
 apply Int.ofNat_lt.mp;rw[Nat.cast_add,g,t]
 have d:(1476421:ℤ)<=(Az.card:ℤ):=by exact_mod_cast l
 have c:(GJ:ℤ)=1476421:=rfl
 rw[c];omega
lemma byR{e g:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model e g q)(wd:Xo f)
  (p: ∀ i,f.k i<=3)(hi:f.WF<=5677590)(n3:(three f).card<=99880)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (B: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (wr: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (t:K[X][X])(L:uiU.Gate f.F t (mixed q f.F))
  (deg:t.natDegree<=434716)(wC:∀z∈S,uiU.a5V BinaryIRSProfile.domain f.F t z)
  (wf:5242874<=f.WF)(wg:tM f+3*(three f).card<=299639)
  (aw:0<=14831189-((f.WF:ℤ)-5242874)-944*count f.k 0-944*count f.k 1+5746*count f.k 3+0*t.natDegree)
  (wO:3194130621111<=10000000*((f.WF:ℤ)-5242874)+25359682*count f.k 0+12679033*count f.k 1-12110500*count f.k 3+0*t.natDegree):
  PC e g q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let T:=413935692*q
 let W:=ufJ f t.natDegree
 have height:H<=42*q:=wd.height
 let d:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 obtain⟨part,h3eq⟩:=une.ugn f p
 have m:count f.k 0+count f.k 1+count f.k 3+(regular f).card+d.card=2097152:=by
  have hp: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
   intro i;have hk:=p i
   have c (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   ·simp[c (by decide)]
   ·simp[c (by decide)]
   ·by_cases hr:i∈regular f<;>simp[hr]
   ·simp[c (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=>hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,ahk.ahW] at hs
  have wz:(Finset.univ.filter fun i:I=>i∈regular f)=regular f:=by ext i;simp
  rw[wz] at hs;exact hs
 have ee:d.card=tM f:=by clear*-m part;omega
 have x:d.card+3*count f.k 3<=299639:=by rw[ee,<- h3eq];exact wg
 have U:=ok9 q hq ((f.WF:ℤ)-5242874) _ _ _ _ t.natDegree x wO
 have l:(W:ℤ)=18452*GJ-1+944*((regular f).card:ℤ)+0*(t.natDegree:ℤ)+3858*(count f.k 3:ℤ):=by
  dsimp only[W,ufJ,GJ];rw[h3eq];omega
 have wM:1048575*27585<=W/\1048575*27580<=W-f.WF/\f.WF<=W:=by
  clear*-l m x aw wf
  unfold GJ at l
  omega
 obtain⟨hsr,hcr,hWle⟩:=wM
 have wG:0<RF q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card t.natDegree:=by
  have he:=unk q hq false ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card t.natDegree m
  rw[ite_eq_right Bool.false_ne_true,<- l,zero_mul,show (f.WF:ℤ)-5242874+5242874=(f.WF:ℤ) by ring] at he
  exact he.symm ▸ U.1
 have wH:0<RF q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card t.natDegree:=by
  have he:=unk q hq true ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card t.natDegree m
  rw[ite_eq_left rfl,<- l,show (f.WF:ℤ)-5242874+5242874=(f.WF:ℤ) by ring] at he
  exact he.symm ▸ U.2
 have V:0<RF q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card t.natDegree:=
  usC q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card t.natDegree
   (by rcases hq with rfl | rfl<;>decide) height wG wH
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have wL:q*27585<=T+1:=by rcases hq with rfl | rfl<;>decide
 have wK:q*27580<=T-H+1:=by rcases hq with rfl | rfl<;>omega
 have wx (i:I):
   Ka q T H (tY f i) (f.k i) =
    (Fintype.card (FC (tY f i) 5272 q T):ℤ) -
     Fintype.card (FC (tY f i-f.k i) 5271 q (T-H)):=by
  have hd:tY f i<=11155:=by unfold tY;split_ifs<;>omega
  have wI:q*(5272+2*tY f i)<=T+1:=by rcases hq with rfl | rfl<;>omega
  have wJ:q*(5271+2*(tY f i-f.k i))<=T-H+1:=by
   have:=Nat.sub_le (tY f i) (f.k i)
   rcases hq with rfl | rfl<;>omega
  have a:=TB (tY f i) 5272 q T wI
  have b:=TB (tY f i-f.k i) 5271 q (T-H) wJ
  unfold Ka;zify [hT] at a b;linarith only[a,b]
 have wy:=(uki wY W 5272 q T 27585 (by decide) hsr).1
 have wl:=(uki wY (W-f.WF) 5271 q (T-H) 27580 (by decide) hcr).2
 have wN:=un8 W q T hsr wL
 have wk:=un5 W f.WF q T H hWle hT hcr wK
 let R:= ↥(regular f)
 have y:Fintype.card R=(regular f).card:=Fintype.card_coe _
 have M (r:R):tY f r.val=9698:=by
  have hr:=(Finset.mem_filter.mp r.property).2.1
  simp[tY,hr,r.property]
 have rr:(Fintype.card (DG.aap 9698 5272 472 27585 q (T+5272*H)):ℤ) =
   (MY 9698 5272 472 27585:ℤ)*((T:ℤ)+5272*H+1)-274263388236*q:=by
  have hc:q*(27585+4*5272)<=T+5272*H+1:=by
   dsimp only[T]
   clear*-hq
   omega
  have ct:=DG.uvV 9698 5272 472 27585 q (T+5272*H) (by decide) (by decide) hc
  have tm:DG.usd 9698 5272 472 27585=1645580329416:=by decide
  rw[tm] at ct
  generalize Fintype.card (DG.aap 9698 5272 472 27585 q (T+5272*H))=nn at ct ⊢
  clear*-ct
  zify at ct
  norm_num[MY] at ct ⊢
  linarith only[ct]
 have nr:Module.finrank K (uiU.Batch t 5272 0 20752000000 (415094095*q+1) H)<=
   5273*5*(0*t.natDegree*(415094095*q+1)+20752000000*(0*(42*q))):=by
  exact(uiU.bOc L.ht L.hn ..).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 0 height)) _))
 have wa:
   (∑ i:I,Fintype.card (FC (tY f i) 5272 q T))+
   (regular f).card*Fintype.card (DG.aap 9698 5272 472 27585 q (T+5272*H))+
   Module.finrank K (uiU.Batch t 5272 0 20752000000 (415094095*q+1) H)+
   Fintype.card (Tg wY (W-wdeg wY f.F) 5271 q (T-mixed q f.F) (27585-5)) <
   Fintype.card (Tg wY W 5272 q T 27585)+
   (∑ i:I,Fintype.card (FC (tY f i-f.k i) 5271 q (T-H))):=by
  rw[f.fw]
  have O:
    (aay wY (W-f.WF) 5271 q (T-H) 27580 2:ℤ) +
    2*((∑ i:I,Ka q T H (tY f i) (f.k i)) +
    ((regular f).card:ℤ)*Fintype.card (DG.aap 9698 5272 472 27585 q (T+5272*H)) +
    5273*5*(0*(t.natDegree:ℤ)*(415094095*q+1)+20752000000*(0*(42*(q:ℤ))))) <
    (aay wY W 5272 q T 27585 1:ℤ):=by
   rw[un7 f T H p,rr]
   change (aay 1048575 (W-f.WF) 5271 q (T-H) 27580 2:ℤ)+_ <
    (aay 1048575 W 5272 q T 27585 1:ℤ)
   rw[wN,wk]
   unfold RF at V
   dsimp only[T,H,W,d] at V ⊢
   linarith only[V]
  simp only[wx,Finset.sum_sub_distrib,<- Nat.cast_sum] at O
  have h1:2*(Fintype.card (Tg wY (W-f.WF) 5271 q (T-H) 27580):ℤ)<=
    (aay wY (W-f.WF) 5271 q (T-H) 27580 2:ℤ):=by exact_mod_cast wl
  have h2:(aay wY W 5272 q T 27585 1:ℤ)<=
    2*(Fintype.card (Tg wY W 5272 q T 27585):ℤ):=by exact_mod_cast wy
  change _+Fintype.card (Tg wY (W-f.WF) 5271 q (T-H) 27580) < _
  zify at nr ⊢
  simp only[Nat.cast_sum] at O
  linarith only[O,nr,h1,h2]
 have v (i:I):tY f i<=11155:=by unfold tY;split_ifs<;>omega
 have wq (i:I):Fintype.card (aod (pad 27585) (tY f i) 5272 5272 (uia.uo0 27585 5272 5272) q T)=
   Fintype.card (FC (tY f i) 5272 q T):=by
  have u:=v i
  rw[uia.uo0,if_neg (by decide),bmv _ _ _ _ _ _ (by unfold pad;omega) (by omega)]
 have wh (i:I):Fintype.card (aod (pad 27585-f.k i) (tY f i-f.k i) 5271 5272 (uia.uo0 27585 5272 5272-5) q (T-H))=
   Fintype.card (FC (tY f i-f.k i) 5271 q (T-H)):=by
  have wP:=v i
  rw[uia.uo0,if_neg (by decide)]
  refine uia.abl (uia.b2k _ _ _ _ _ _ _) (uia.bJT _ _ _ _) ?_
  rintro⟨⟨k,j,a,b⟩,i'⟩
  simp only[uia.Cell,uia.depth,uia.aW8,uia.bgV,ukq.akE,pad]
  omega
 have we (r:R):f.k r.val=2:=(Finset.mem_filter.mp r.property).2.1
 have tt:(∑ r:R,Fintype.card (uom.aWw (f.k r.val) (tY f r.val) 5272 472 27585 q (T+5272*H)))=
   (regular f).card*Fintype.card (DG.aap 9698 5272 472 27585 q (T+5272*H)):=by
  simp only[we,M,uom.b0b,Finset.sum_const,Finset.card_univ,y,smul_eq_mul]
 have lm:W+(27585-4)*434716<2*20752000000:=by
  clear*-deg n3 m h3eq
  unfold W ufJ GJ
  omega
 have ln:T+(27585-4)*H<415094095*q+1:=by unfold T;clear*-height;omega
 have wn:wdeg wY f.F<=434716+5*wY:=by rw[f.fw];exact hi.trans (by decide)
 obtain⟨Q,E,qn,qd,exc,zcap,wt,ord,capQ⟩:=udj.caf
  (W:=W) (J:=27585) (JB:=27585) (bd:=0) (s:=5272) (by decide:1<wY) (by decide) hT le_rfl (by decide)
  BinaryIRSProfile.domain (linePow e g q) (Subtype.val:R->I) (Empty.elim:Empty->I)
  (regular f) 472 f.k (tY f) (ufg f) (fun _=>472) (fun _=>0) (fun _=>0)
  (fun i hi=>⟨⟨i,hi⟩,rfl,rfl⟩)
  (fun i hi=>by
   left
   by_cases hr:i∈regular f
   ·exact⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
   ·exact(hi (by simp[ufg,hr])).elim)
  f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF e g q)
  (urD f.F f.slope (f.degree 0) f.quartic)
  (fun r=>Or.inl (we r)) (fun r=>(Finset.mem_filter.mp r.property).2.2)
  (fun _=>0) (fun _=>0) (fun r=>nomatch r) (fun r=>nomatch r) (fun r=>nomatch r)
  (fun r=>nomatch r) (fun r=>nomatch r) (fun r=>nomatch r)
  0 (by decide) (fun _=>5272) (fun _=>by decide) (fun r=>nomatch r)
  (fun _ h=>(lt_irrefl _ h).elim) (fun i=>(v i).trans (by decide)) (fun _=>by decide)
  L wn lm ln (by
   have v2:Fintype.card (ud2 Empty 0 27585 T H (fun _=>0))=0:=by simp[ud2]
   have v7:Fintype.card (ud7 Empty 0 27585 T H (fun _=>0) (fun _=>0))=0:=by simp[ud7]
   simp only[wq,wh,tt,v2,v7,add_zero]
   rw[<- tt] at wa
   exact wa)
 have wb:E.card<=2097152*(42*q):=by
  have wu:Fintype.card R<=2097152:=by
   rw[y];exact(Finset.card_le_univ _).trans (le_of_eq ahk.ahW)
  exact exc.trans (Nat.mul_le_mul wu height)
 have wi: ∀ j a,((Q.coeff j).coeff a).natDegree<=414157116*q:=by
  intro j a
  have:T+5272*H<=414157116*q:=by dsimp only[T,H];omega
  exact(zcap j a).trans this
 have wj:tG Q wY<=52032429683:=by
  have h1:tG Q wY+944*(regular f).card <=
    W+5272*(f.WF-1048574):=by simpa only[show wY-1=1048574 by decide] using wt
  clear*-h1 deg n3 hi
  unfold W ufJ GJ at h1
  omega
 have w (z:K)(C:z∈S):three f⊆Az z:=by
  obtain⟨dz⟩:=B z C;intro i wF;rw[<- dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact(Finset.mem_filter.mp wF).2
 have wp: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z C;have wo:=(Finset.mem_sdiff.mp C).1;obtain⟨dz⟩:=B z wo
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
  have wB:evalContact (ubu f.F z) (P z)=0:=by
   rw[<- dz.message,<- dz.aed];unfold lY.kA.F;exact dz.D.hFvan
  have wD (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow e g q i).eval z:=by
   rw[ubx.udz,<- dz.fitSet,dz.fullFits,dz.message,dz.received]
  have wA:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp C).2 (wC z wo) (P z) (Az z) pd wB wD
   (un6 f p wf hi (Az z) wA (w z wo) t.natDegree)
 have ws: ∀ z∈S,(tG Q wY:ℤ) -
   (∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow e g q i):ℤ)) +
   2*(9226:ℤ)*((Az z).card-(GJ:ℤ))<=453391999:=by
  intro z C
  have wm (i:I):
    (18452:ℤ)+5272*ucU.charge (f.k i) +
     (if i∈three f then (3858:ℤ) else 0) <=
     Da Q (BinaryIRSProfile.domain i) (linePow e g q i):=by
   have o:=ord i;have hk:=p i
   have c (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
   unfold UL tY at o;unfold ucU.charge
   rw[min_eq_left hk]
   interval_cases h:f.k i
   ·have nr:=c (by decide);simp[h,nr,three] at o ⊢;omega
   ·have nr:=c (by decide);simp[h,nr,three] at o ⊢;omega
   ·by_cases hr:i∈regular f<;>simp[h,hr,three] at o ⊢<;>omega
   ·have nr:=c (by decide);simp[h,nr,three] at o ⊢;omega
  have n:=Finset.sum_le_sum (fun i (_:i∈Az z)=>wm i)
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (w z C),
   Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at n
  simp only[nsmul_eq_mul] at n
  have wv:=urQ f p (Az z)
  have ww:=wr z C
  rw[<- wv] at ww
  have wE:wY-1<=f.WF:=f.lower
  have N:(tG Q wY:ℤ)+944*((regular f).card:ℤ) <=
    (18452*GJ-1+944*((regular f).card:ℤ) +
     0*t.natDegree+3858*((three f).card:ℤ)) +
    5272*((f.WF:ℤ)-1048574):=by
   have:=Int.ofNat_le.mpr wt
   push_cast [Nat.cast_sub wE] at this
   rw[l,<- h3eq,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
   linarith only[this]
  have wk:(∑ i∈Az z,ucU.charge (f.k i)) = ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
   Finset.sum_congr rfl fun i _=>by unfold ucU.charge;rw[min_eq_left (p i)]
  rw[wk] at n
  push_cast at n ww ⊢
  change _<=(453391999:ℤ)
  dsimp only[GJ] at N ⊢
  have di:(t.natDegree:ℤ)<=434716:=by omega
  have gi:G_val f.WF f.k (Az z)<=86000:=by have:=wr z C;omega
  rw[<- wv] at gi
  linarith only[N,n,gi,di]
 let G:=5936200000000000000*q
 have wc:adN e g q (S \ E) P Az G:=
  adN.lineOrder Q 9226 48673 (414157116*q) 52032429683 453391999
   (agV q) (aqQ q hq) qn (qd.trans (by decide)) wi wj wp
   (fun z C=>ws z (Finset.mem_sdiff.mp C).1)
 refine⟨E,1,fun _=>S \ E,fun _=>G,fun _=>Finset.sdiff_subset, ?_,fun _=>wc, ?_⟩
 ·intro z C
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨C,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left wb G
end ProximityPrize.SubmissionBinaryLower.ueX.f0f
namespace ProximityPrize.SubmissionBinaryLower.ueX.iUF
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz LA Sf
open KW MX LG
open BE (jS)
open udj (regular three interpolate uxF)
open ucg (count)
open ubx (linePow udz)
open Og (aax)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD tH
private lemma uow:
  oN 1048575 4949 27489 4950 =
   ![12253725,40429123350,0,42392947802164575,157362622241634902400,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma u2C:
  oN 1048575 4949 27489 27488 =
   ![123805556,1849632500058,0,1939478102526635006,35876611987868085339633,0,0,0]:=by
 apply Iq 1048575 4949 27489 4950 11269 0 4949 0 4950 0 0 (by decide) _ _ uow
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma uox:
  oN 1048575 4949 27489 27489 =
   ![123810505,1849768538170,0,1939620748677681580,35880533045268053565745,0,0,0]:=by
 rw[show (27489:ℕ)=27488+1 by decide,Xp,u2C]
 decide+kernel
private lemma uoy:
  ae3 1048575 4949 27489 =
   (123810505,1849768538170,1939620748677681580,35880533045268053565745):=by
 rw[uj1,uox];rfl
private lemma uot:
  oN 1048575 4948 27484 4949 =
   ![12248775,40404625800,0,42367260295922100,157235494773240893625,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma u2B:
  oN 1048575 4948 27484 27483 =
   ![123758274,1848586912468,0,1938381725692194232,35849796183681064550863,0,0,0]:=by
 apply Iq 1048575 4948 27484 4949 11267 0 4948 0 4949 0 0 (by decide) _ _ uot
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma uou:
  oN 1048575 4948 27484 27484 =
   ![123763222,1848722898352,0,1938524317078270654,35853715022744602856689,0,0,0]:=by
 rw[show (27484:ℕ)=27483+1 by decide,Xp,u2B]
 decide+kernel
private lemma uov:
  ae3 1048575 4948 27484 =
   (123763222,1848722898352,1938524317078270654,35853715022744602856689):=by
 rw[uj1,uou];rfl
private lemma uym:
  rankKerD 9016 4949=312148205264/\tH 9016 4949=2443404540496115:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uyn:
  rankKerD 9016 4948=312099284350/\tH 9016 4948=2442895709202137:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uyo:
  rankKerD 9015 4948=312022296824/\tH 9015 4948=2442091276320031:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uyp:
  rankKerD 9014 4948=311945319195/\tH 9014 4948=2441287021880835:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uyq:
  rankKerD 9632 4949=361461746772/\tH 9632 4949=2973727805030563:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uyr:
  rankKerD 9630 4948=361238228399/\tH 9630 4948=2971275785438011:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uyk:
  rankKerD 11268 4949=510666132054/\tH 11268 4949=4745868656093787:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uyl:
  rankKerD 11265 4948=510284877449/\tH 11265 4948=4741125793174531:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
def agV(q:ℕ):aax:=
 ⟨true,1309,10698421033,299,121,427725,13451554070,(if q=1 then 24147877951 else 41571122776),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 9016 47284 49981683175 425613999 q (441162198*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
noncomputable def ufJ {a b:I->K}{q:ℕ}(f:Model a b q)(c:ℕ):ℕ:=
 18032*GJ+1232*(regular f).card+0*c+4504*(three f).card -
  1
noncomputable def tY {a b:I->K}{q:ℕ}(f:Model a b q)(i:I):ℕ:=
 if f.k i=0 then 9016
 else if f.k i=1 then 9016
 else if f.k i=2 then (if i∈regular f then 9632 else 9016)
 else 11268
noncomputable def ufg {a b:I->K}{q:ℕ}(f:Model a b q)(i:I):ℕ:=
 if i∈regular f then 616 else 0
def Ka(q T H m k:ℕ):ℤ:=
 (rankKerD m 4949:ℤ)*(T+1)-q*tH m 4949 -
  ((rankKerD (m-k) 4948:ℤ)*((T:ℤ)-H+1)-q*tH (m-k) 4948)
def uhE(q T H:ℕ)(n₀ n₁ n₃ a b:ℕ):ℤ:=
 (n₀:ℤ)*Ka q T H 9016 0 +
 (n₁:ℤ)*Ka q T H 9016 1 +
 (b:ℤ)*Ka q T H 9016 2 +
 (a:ℤ)*Ka q T H 9632 2 +
 (n₃:ℤ)*Ka q T H 11268 3
def RF(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ a b c:ℕ):ℤ:=
 let T:=440954340*q
 ((W+1)*(((T:ℤ)+1)*123810505-q*1849768538170) -
  (((T:ℤ)+1)*1939620748677681580-q*35880533045268053565745)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*123763222-q*1848722898352) -
  (((T:ℤ)-H+1)*1938524317078270654-q*35853715022744602856689)) -
 2*(uhE q T H n₀ n₁ n₃ a b +
  (a:ℤ)*((MY 9632 4949 616 27488:ℤ)*((T:ℤ)+4949*H+1)-343034671980*q) +
  4950*5*(0*(c:ℤ)*(442108669*q+1)+20741000000*(0*(42*(q:ℤ)))))
def ug6(q:ℕ)(b:Bool)(t n₀ n₁ n₃ a c:ℤ):ℤ:=
 if q=1 then
  if b then
   -17515140980640590221136+54572076076093026*t+135781177471112510*n₀+67886825218728174*n₁-63389469938837976*n₃+1200858852424*a+0*c
  else
   -17514471525299715763880+54572081274148350*t+135779922702290378*n₀+67885563982953858*n₁-63397489159019088*n₃-66843042728*a+0*c
 else
  if b then
   -35030281921565547523752+109144152028422830*t+271562354634294710*n₀+135773650283501090*n₁-126778939733901512*n₃+2401717704848*a+0*c
  else
   -35028943010883798609240+109144162424533478*t+271559845096650446*n₀+135771127811952458*n₁-126794978174263736*n₃-133686085456*a+0*c
lemma unk(q:ℕ)(g:q=1\/q=2)(a:Bool)
  (t:ℤ)(n₀ n₁ n₃ b c f:ℕ)(d:n₀+n₁+n₃+b+c=2097152):
  RF q (18032*GJ-1+1232*(b:ℤ)+0*(f:ℤ)+4504*(n₃:ℤ))
   (t+5242874) ((if a then 42 else 0)*q) n₀ n₁ n₃ b c f =
  ug6 q a t n₀ n₁ n₃ c f:=by
 have e:(b:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-c:=by omega
 rcases g with rfl | rfl<;>cases a<;>
  norm_num[RF,ug6,uhE,Ka,MY,GJ,
   uym.1,uym.2,uyn.1,uyn.2,
   uyo.1,uyo.2,uyp.1,uyp.2,
   uyq.1,uyq.2,uyr.1,uyr.2,
   uyk.1,uyk.2,uyl.1,uyl.2,e]<;>
  ring
private lemma usC(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ b c d:ℕ)
  (l:0<q)(k:H<=42*q)
  (p0:0<RF q W WF 0 n₀ n₁ n₃ b c d)
  (p1:0<RF q W WF (42*q) n₀ n₁ n₃ b c d):
  0<RF q W WF H n₀ n₁ n₃ b c d:=by
 have h:(42*(q:ℤ))*RF q W WF H n₀ n₁ n₃ b c d =
   ((42*(q:ℤ))-H)*RF q W WF 0 n₀ n₁ n₃ b c d +
   (H:ℤ)*RF q W WF (42*q) n₀ n₁ n₃ b c d:=by
  unfold RF uhE Ka
  push_cast;ring
 by_contra! e
 have j:42*(q:ℤ)*RF q W WF H n₀ n₁ n₃ b c d<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) e
 have f:0<=(H:ℤ):=Int.natCast_nonneg H
 have g:0<=42*(q:ℤ)-H:=by omega
 rcases(show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with a | a
 ·have:=mul_pos a p1;have:=mul_nonneg g p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg f p1.le;omega
lemma ok9(q:ℕ)(d:q=1\/q=2)(t:ℤ)(n₀ n₁ n₃ a b:ℕ)
  (e:a+3*n₃<=299639)
  (c:3209544388013<=10000000*t+24880840*n₀+12439614*n₁-11617203*n₃+0*b):
  0<ug6 q false t n₀ n₁ n₃ a b/\0<ug6 q true t n₀ n₁ n₃ a b:=by
 rcases d with rfl | rfl<;>norm_num[ug6]<;>constructor<;>
  linarith only[c,show (a:ℤ)+3*n₃<=299639 by omega,Int.natCast_nonneg n₀,
   Int.natCast_nonneg n₁,Int.natCast_nonneg n₃,Int.natCast_nonneg a,Int.natCast_nonneg b]
open Sc ucb LG BE sY lY Og
open uia (aod pad bmv)
open Ef (tM)
open ubx (A)
private lemma un8(W q T:ℕ)(h:1048575*27488<=W)(r:q*27488<=T+1):
  (aay 1048575 W 4949 q T 27488 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*123810505-q*1849768538170) -
    (((T:ℤ)+1)*1939620748677681580-q*35880533045268053565745):=by
 have a:=ulF 1048575 W 4949 q T 27488 1 (by decide) (by decide) h r
 dsimp only at a;rw[uoy] at a;dsimp only at a;zify at a;linear_combination a
private lemma un5(W WF q T H:ℕ)(c:WF<=W)(b:H<=T)
  (h:1048575*27483<=W-WF)(r:q*27483<=T-H+1):
  (aay 1048575 (W-WF) 4948 q (T-H) 27483 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*123763222-q*1848722898352) -
    (((T:ℤ)-H+1)*1938524317078270654-q*35853715022744602856689):=by
 have a:=ulF 1048575 (W-WF) 4948 q (T-H) 27483 2 (by decide) (by decide) h r
 dsimp only at a;rw[uov] at a;dsimp only at a;zify [c,b] at a;linear_combination a
private lemma un7{n o:I->K}{q:ℕ}
  (f:Model n o q)(T H:ℕ)(e: ∀ i,f.k i<=3):
  (∑ i:I,Ka q T H (tY f i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card
    (Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card:=by
 let j:=Finset.univ.filter fun i:I=>f.k i=0
 let l:=Finset.univ.filter fun i:I=>f.k i=1
 let b:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 let c:=regular f
 let m:=Finset.univ.filter fun i:I=>f.k i=3
 have d: ∀ i:I,
   Ka q T H (tY f i) (f.k i) =
    (if i∈j then Ka q T H 9016 0 else 0) +
    (if i∈l then Ka q T H 9016 1 else 0) +
    (if i∈b then Ka q T H 9016 2 else 0) +
    (if i∈c then Ka q T H 9632 2 else 0) +
    (if i∈m then Ka q T H 11268 3 else 0):=by
  intro i;have p:=e i
  have a (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  ·have g:=a (by decide);simp[j,l,b,c,m,hki,g,tY]
  ·have g:=a (by decide);simp[j,l,b,c,m,hki,g,tY]
  ·by_cases hr:i∈regular f<;>simp[j,l,b,c,m,hki,hr,tY]
  ·have g:=a (by decide);simp[j,l,b,c,m,hki,g,tY]
 simp only[d,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private lemma urQ{d e:I->K}{q:ℕ}(f:Model d e q)
  (b: ∀ i,f.k i<=3)(Az:Finset I):
  (f.WF:ℤ)-1048574 - ∑ i∈Az,(2*(f.k i:ℤ)-1)=G_val f.WF f.k Az:=by
 have a:(∑ i∈Az,(2*(f.k i:ℤ)-1)) =
   (((Az.filter fun i=>f.k i=1).card+3*(Az.filter fun i=>f.k i=2).card +
    5*(Az.filter fun i=>3<=f.k i).card:ℕ):ℤ) -
   ((Az.filter fun i=>f.k i=0).card:ℤ):=by
  have c (i:I):(2*(f.k i:ℤ)-1)=(if f.k i=1 then (1:ℤ) else 0) +
    (if f.k i=2 then 3 else 0)+(if 3<=f.k i then 5 else 0) -
    (if f.k i=0 then 1 else 0):=by
   have g:=b i;interval_cases f.k i<;>norm_num
  simp only[c,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold G_val;rw[a,show ((wY-1:ℕ):ℤ)=1048574 by decide];ring
private lemma un6{n o:I->K}{q:ℕ}(f:Model n o q)
  (j: ∀ i,f.k i<=3)(s:5242874<=f.WF)(r:f.WF<=5677590)
  (Az:Finset I)(l:GJ<=Az.card)(b:three f⊆Az)
  (p:ℕ):
  ufJ f p < 2*0*p + ∑ i:I,if i∈Az then 2*tY f i else 2*ufg f i:=by
 have e (i:I):
   (if i∈Az then 2*tY f i else 2*ufg f i) =
    (if i∈Az then 18032 else 0)+(if i∈regular f then 1232 else 0) +
    (if i∈three f then 4504 else 0):=by
  have w:=j i
  have a (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  by_cases d:i∈Az
  ·interval_cases hki:f.k i
   ·have m:=a (by decide);simp[d,hki,m,three,tY]
   ·have m:=a (by decide);simp[d,hki,m,three,tY]
   ·by_cases hr:i∈regular f<;>simp[d,hki,hr,three,tY]
   ·have m:=a (by decide);simp[d,hki,m,three,tY]
  ·have v:i ∉ three f:=fun u=>d (b u)
   by_cases hr:i∈regular f<;>simp[d,hr,v,ufg]
 have g:((∑ i:I,if i∈Az then 2*tY f i else 2*ufg f i:ℕ):ℤ) =
   18032*(Az.card:ℤ)+1232*((regular f).card:ℤ)+4504*((three f).card:ℤ):=by
  simp only[e,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,
   Finset.sum_const,smul_eq_mul];push_cast;ring
 have t:(ufJ f p:ℤ) =
   18032*GJ-1+1232*((regular f).card:ℤ)+4504*((three f).card:ℤ)+0*p:=by
  unfold ufJ GJ;omega
 apply Int.ofNat_lt.mp;rw[Nat.cast_add,g,t]
 have d:(1476421:ℤ)<=(Az.card:ℤ):=by exact_mod_cast l
 have c:(GJ:ℤ)=1476421:=rfl
 rw[c];omega
lemma byR{e g:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model e g q)(wd:Xo f)
  (p: ∀ i,f.k i<=3)(hi:f.WF<=5677590)(n3:(three f).card<=99880)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (B: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (wr: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (t:K[X][X])(L:uiU.Gate f.F t (mixed q f.F))
  (deg:t.natDegree<=434716)(wC:∀z∈S,uiU.a5V BinaryIRSProfile.domain f.F t z)
  (wf:5242874<=f.WF)(wg:tM f+3*(three f).card<=299639)
  (aw:0<=14129887-((f.WF:ℤ)-5242874)-1232*count f.k 0-1232*count f.k 1+6968*count f.k 3+0*t.natDegree)
  (wO:3209544388013<=10000000*((f.WF:ℤ)-5242874)+24880840*count f.k 0+12439614*count f.k 1-11617203*count f.k 3+0*t.natDegree):
  PC e g q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let T:=440954340*q
 let W:=ufJ f t.natDegree
 have height:H<=42*q:=wd.height
 let d:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 obtain⟨part,h3eq⟩:=une.ugn f p
 have m:count f.k 0+count f.k 1+count f.k 3+(regular f).card+d.card=2097152:=by
  have hp: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
   intro i;have hk:=p i
   have c (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   ·simp[c (by decide)]
   ·simp[c (by decide)]
   ·by_cases hr:i∈regular f<;>simp[hr]
   ·simp[c (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=>hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,ahk.ahW] at hs
  have wz:(Finset.univ.filter fun i:I=>i∈regular f)=regular f:=by ext i;simp
  rw[wz] at hs;exact hs
 have ee:d.card=tM f:=by clear*-m part;omega
 have x:d.card+3*count f.k 3<=299639:=by rw[ee,<- h3eq];exact wg
 have U:=ok9 q hq ((f.WF:ℤ)-5242874) _ _ _ _ t.natDegree x wO
 have l:(W:ℤ)=18032*GJ-1+1232*((regular f).card:ℤ)+0*(t.natDegree:ℤ)+4504*(count f.k 3:ℤ):=by
  dsimp only[W,ufJ,GJ];rw[h3eq];omega
 have wM:1048575*27488<=W/\1048575*27483<=W-f.WF/\f.WF<=W:=by
  clear*-l m x aw wf
  unfold GJ at l
  omega
 obtain⟨hsr,hcr,hWle⟩:=wM
 have wG:0<RF q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card t.natDegree:=by
  have he:=unk q hq false ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card t.natDegree m
  rw[ite_eq_right Bool.false_ne_true,<- l,zero_mul,show (f.WF:ℤ)-5242874+5242874=(f.WF:ℤ) by ring] at he
  exact he.symm ▸ U.1
 have wH:0<RF q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card t.natDegree:=by
  have he:=unk q hq true ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card t.natDegree m
  rw[ite_eq_left rfl,<- l,show (f.WF:ℤ)-5242874+5242874=(f.WF:ℤ) by ring] at he
  exact he.symm ▸ U.2
 have V:0<RF q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card t.natDegree:=
  usC q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card t.natDegree
   (by rcases hq with rfl | rfl<;>decide) height wG wH
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have wL:q*27488<=T+1:=by rcases hq with rfl | rfl<;>decide
 have wK:q*27483<=T-H+1:=by rcases hq with rfl | rfl<;>omega
 have wx (i:I):
   Ka q T H (tY f i) (f.k i) =
    (Fintype.card (FC (tY f i) 4949 q T):ℤ) -
     Fintype.card (FC (tY f i-f.k i) 4948 q (T-H)):=by
  have hd:tY f i<=11268:=by unfold tY;split_ifs<;>omega
  have wI:q*(4949+2*tY f i)<=T+1:=by rcases hq with rfl | rfl<;>omega
  have wJ:q*(4948+2*(tY f i-f.k i))<=T-H+1:=by
   have:=Nat.sub_le (tY f i) (f.k i)
   rcases hq with rfl | rfl<;>omega
  have a:=TB (tY f i) 4949 q T wI
  have b:=TB (tY f i-f.k i) 4948 q (T-H) wJ
  unfold Ka;zify [hT] at a b;linarith only[a,b]
 have wy:=(uki wY W 4949 q T 27488 (by decide) hsr).1
 have wl:=(uki wY (W-f.WF) 4948 q (T-H) 27483 (by decide) hcr).2
 have wN:=un8 W q T hsr wL
 have wk:=un5 W f.WF q T H hWle hT hcr wK
 let R:= ↥(regular f)
 have y:Fintype.card R=(regular f).card:=Fintype.card_coe _
 have M (r:R):tY f r.val=9632:=by
  have hr:=(Finset.mem_filter.mp r.property).2.1
  simp[tY,hr,r.property]
 have rr:(Fintype.card (DG.aap 9632 4949 616 27488 q (T+4949*H)):ℤ) =
   (MY 9632 4949 616 27488:ℤ)*((T:ℤ)+4949*H+1)-343034671980*q:=by
  have hc:q*(27488+4*4949)<=T+4949*H+1:=by
   dsimp only[T]
   clear*-hq
   omega
  have ct:=DG.uvV 9632 4949 616 27488 q (T+4949*H) (by decide) (by decide) hc
  have tm:DG.usd 9632 4949 616 27488=2058208031880:=by decide
  rw[tm] at ct
  generalize Fintype.card (DG.aap 9632 4949 616 27488 q (T+4949*H))=nn at ct ⊢
  clear*-ct
  zify at ct
  norm_num[MY] at ct ⊢
  linarith only[ct]
 have nr:Module.finrank K (uiU.Batch t 4949 0 20741000000 (442108669*q+1) H)<=
   4950*5*(0*t.natDegree*(442108669*q+1)+20741000000*(0*(42*q))):=by
  exact(uiU.bOc L.ht L.hn ..).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 0 height)) _))
 have wa:
   (∑ i:I,Fintype.card (FC (tY f i) 4949 q T))+
   (regular f).card*Fintype.card (DG.aap 9632 4949 616 27488 q (T+4949*H))+
   Module.finrank K (uiU.Batch t 4949 0 20741000000 (442108669*q+1) H)+
   Fintype.card (Tg wY (W-wdeg wY f.F) 4948 q (T-mixed q f.F) (27488-5)) <
   Fintype.card (Tg wY W 4949 q T 27488)+
   (∑ i:I,Fintype.card (FC (tY f i-f.k i) 4948 q (T-H))):=by
  rw[f.fw]
  have O:
    (aay wY (W-f.WF) 4948 q (T-H) 27483 2:ℤ) +
    2*((∑ i:I,Ka q T H (tY f i) (f.k i)) +
    ((regular f).card:ℤ)*Fintype.card (DG.aap 9632 4949 616 27488 q (T+4949*H)) +
    4950*5*(0*(t.natDegree:ℤ)*(442108669*q+1)+20741000000*(0*(42*(q:ℤ))))) <
    (aay wY W 4949 q T 27488 1:ℤ):=by
   rw[un7 f T H p,rr]
   change (aay 1048575 (W-f.WF) 4948 q (T-H) 27483 2:ℤ)+_ <
    (aay 1048575 W 4949 q T 27488 1:ℤ)
   rw[wN,wk]
   unfold RF at V
   dsimp only[T,H,W,d] at V ⊢
   linarith only[V]
  simp only[wx,Finset.sum_sub_distrib,<- Nat.cast_sum] at O
  have h1:2*(Fintype.card (Tg wY (W-f.WF) 4948 q (T-H) 27483):ℤ)<=
    (aay wY (W-f.WF) 4948 q (T-H) 27483 2:ℤ):=by exact_mod_cast wl
  have h2:(aay wY W 4949 q T 27488 1:ℤ)<=
    2*(Fintype.card (Tg wY W 4949 q T 27488):ℤ):=by exact_mod_cast wy
  change _+Fintype.card (Tg wY (W-f.WF) 4948 q (T-H) 27483) < _
  zify at nr ⊢
  simp only[Nat.cast_sum] at O
  linarith only[O,nr,h1,h2]
 have v (i:I):tY f i<=11268:=by unfold tY;split_ifs<;>omega
 have wq (i:I):Fintype.card (aod (pad 27488) (tY f i) 4949 4949 (uia.uo0 27488 4949 4949) q T)=
   Fintype.card (FC (tY f i) 4949 q T):=by
  have u:=v i
  rw[uia.uo0,if_neg (by decide),bmv _ _ _ _ _ _ (by unfold pad;omega) (by omega)]
 have wh (i:I):Fintype.card (aod (pad 27488-f.k i) (tY f i-f.k i) 4948 4949 (uia.uo0 27488 4949 4949-5) q (T-H))=
   Fintype.card (FC (tY f i-f.k i) 4948 q (T-H)):=by
  have wP:=v i
  rw[uia.uo0,if_neg (by decide)]
  refine uia.abl (uia.b2k _ _ _ _ _ _ _) (uia.bJT _ _ _ _) ?_
  rintro⟨⟨k,j,a,b⟩,i'⟩
  simp only[uia.Cell,uia.depth,uia.aW8,uia.bgV,ukq.akE,pad]
  omega
 have we (r:R):f.k r.val=2:=(Finset.mem_filter.mp r.property).2.1
 have tt:(∑ r:R,Fintype.card (uom.aWw (f.k r.val) (tY f r.val) 4949 616 27488 q (T+4949*H)))=
   (regular f).card*Fintype.card (DG.aap 9632 4949 616 27488 q (T+4949*H)):=by
  simp only[we,M,uom.b0b,Finset.sum_const,Finset.card_univ,y,smul_eq_mul]
 have lm:W+(27488-4)*434716<2*20741000000:=by
  clear*-deg n3 m h3eq
  unfold W ufJ GJ
  omega
 have ln:T+(27488-4)*H<442108669*q+1:=by unfold T;clear*-height;omega
 have wn:wdeg wY f.F<=434716+5*wY:=by rw[f.fw];exact hi.trans (by decide)
 obtain⟨Q,E,qn,qd,exc,zcap,wt,ord,capQ⟩:=udj.caf
  (W:=W) (J:=27488) (JB:=27488) (bd:=0) (s:=4949) (by decide:1<wY) (by decide) hT le_rfl (by decide)
  BinaryIRSProfile.domain (linePow e g q) (Subtype.val:R->I) (Empty.elim:Empty->I)
  (regular f) 616 f.k (tY f) (ufg f) (fun _=>616) (fun _=>0) (fun _=>0)
  (fun i hi=>⟨⟨i,hi⟩,rfl,rfl⟩)
  (fun i hi=>by
   left
   by_cases hr:i∈regular f
   ·exact⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
   ·exact(hi (by simp[ufg,hr])).elim)
  f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF e g q)
  (urD f.F f.slope (f.degree 0) f.quartic)
  (fun r=>Or.inl (we r)) (fun r=>(Finset.mem_filter.mp r.property).2.2)
  (fun _=>0) (fun _=>0) (fun r=>nomatch r) (fun r=>nomatch r) (fun r=>nomatch r)
  (fun r=>nomatch r) (fun r=>nomatch r) (fun r=>nomatch r)
  0 (by decide) (fun _=>4949) (fun _=>by decide) (fun r=>nomatch r)
  (fun _ h=>(lt_irrefl _ h).elim) (fun i=>(v i).trans (by decide)) (fun _=>by decide)
  L wn lm ln (by
   have v2:Fintype.card (ud2 Empty 0 27488 T H (fun _=>0))=0:=by simp[ud2]
   have v7:Fintype.card (ud7 Empty 0 27488 T H (fun _=>0) (fun _=>0))=0:=by simp[ud7]
   simp only[wq,wh,tt,v2,v7,add_zero]
   rw[<- tt] at wa
   exact wa)
 have wb:E.card<=2097152*(42*q):=by
  have wu:Fintype.card R<=2097152:=by
   rw[y];exact(Finset.card_le_univ _).trans (le_of_eq ahk.ahW)
  exact exc.trans (Nat.mul_le_mul wu height)
 have wi: ∀ j a,((Q.coeff j).coeff a).natDegree<=441162198*q:=by
  intro j a
  have:T+4949*H<=441162198*q:=by dsimp only[T,H];omega
  exact(zcap j a).trans this
 have wj:tG Q wY<=49981683175:=by
  have h1:tG Q wY+1232*(regular f).card <=
    W+4949*(f.WF-1048574):=by simpa only[show wY-1=1048574 by decide] using wt
  clear*-h1 deg n3 hi
  unfold W ufJ GJ at h1
  omega
 have w (z:K)(C:z∈S):three f⊆Az z:=by
  obtain⟨dz⟩:=B z C;intro i wF;rw[<- dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact(Finset.mem_filter.mp wF).2
 have wp: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z C;have wo:=(Finset.mem_sdiff.mp C).1;obtain⟨dz⟩:=B z wo
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
  have wB:evalContact (ubu f.F z) (P z)=0:=by
   rw[<- dz.message,<- dz.aed];unfold lY.kA.F;exact dz.D.hFvan
  have wD (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow e g q i).eval z:=by
   rw[ubx.udz,<- dz.fitSet,dz.fullFits,dz.message,dz.received]
  have wA:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp C).2 (wC z wo) (P z) (Az z) pd wB wD
   (un6 f p wf hi (Az z) wA (w z wo) t.natDegree)
 have ws: ∀ z∈S,(tG Q wY:ℤ) -
   (∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow e g q i):ℤ)) +
   2*(9016:ℤ)*((Az z).card-(GJ:ℤ))<=425613999:=by
  intro z C
  have wm (i:I):
    (18032:ℤ)+4949*ucU.charge (f.k i) +
     (if i∈three f then (4504:ℤ) else 0) <=
     Da Q (BinaryIRSProfile.domain i) (linePow e g q i):=by
   have o:=ord i;have hk:=p i
   have c (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
   unfold UL tY at o;unfold ucU.charge
   rw[min_eq_left hk]
   interval_cases h:f.k i
   ·have nr:=c (by decide);simp[h,nr,three] at o ⊢;omega
   ·have nr:=c (by decide);simp[h,nr,three] at o ⊢;omega
   ·by_cases hr:i∈regular f<;>simp[h,hr,three] at o ⊢<;>omega
   ·have nr:=c (by decide);simp[h,nr,three] at o ⊢;omega
  have n:=Finset.sum_le_sum (fun i (_:i∈Az z)=>wm i)
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (w z C),
   Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at n
  simp only[nsmul_eq_mul] at n
  have wv:=urQ f p (Az z)
  have ww:=wr z C
  rw[<- wv] at ww
  have wE:wY-1<=f.WF:=f.lower
  have N:(tG Q wY:ℤ)+1232*((regular f).card:ℤ) <=
    (18032*GJ-1+1232*((regular f).card:ℤ) +
     0*t.natDegree+4504*((three f).card:ℤ)) +
    4949*((f.WF:ℤ)-1048574):=by
   have:=Int.ofNat_le.mpr wt
   push_cast [Nat.cast_sub wE] at this
   rw[l,<- h3eq,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
   linarith only[this]
  have wk:(∑ i∈Az z,ucU.charge (f.k i)) = ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
   Finset.sum_congr rfl fun i _=>by unfold ucU.charge;rw[min_eq_left (p i)]
  rw[wk] at n
  push_cast at n ww ⊢
  change _<=(425613999:ℤ)
  dsimp only[GJ] at N ⊢
  have di:(t.natDegree:ℤ)<=434716:=by omega
  have gi:G_val f.WF f.k (Az z)<=86000:=by have:=wr z C;omega
  rw[<- wv] at gi
  linarith only[N,n,gi,di]
 let G:=5936200000000000000*q
 have wc:adN e g q (S \ E) P Az G:=
  adN.lineOrder Q 9016 47284 (441162198*q) 49981683175 425613999
   (agV q) (aqQ q hq) qn (qd.trans (by decide)) wi wj wp
   (fun z C=>ws z (Finset.mem_sdiff.mp C).1)
 refine⟨E,1,fun _=>S \ E,fun _=>G,fun _=>Finset.sdiff_subset, ?_,fun _=>wc, ?_⟩
 ·intro z C
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨C,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left wb G
