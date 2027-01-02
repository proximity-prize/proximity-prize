import ProximityPrize.SubmissionBinaryLower.TopBand70
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ueX.Short85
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
  oN 1048575 1068 5928 1069 =
   ![571915,407203480,0,426983185439260,342120277333207075,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma u2C:
  oN 1048575 1068 5928 5927 =
   ![5762688,18561933262,0,19463576196024214,77627081822492744629,0,0,0]:=by
 apply Iq 1048575 1068 5928 1069 2429 0 1068 0 1069 0 0 (by decide) _ _ uow
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma uox:
  oN 1048575 1068 5928 5928 =
   ![5763756,18568263298,0,19470213712953136,77666422385330465323,0,0,0]:=by
 rw[show (5928:ℕ)=5927+1 by decide,Xp,u2C]
 decide+kernel
private lemma uoy:
  ae3 1048575 1068 5928 =
   (5763756,18568263298,19470213712953136,77666422385330465323):=by
 rw[uj1,uox];rfl
private lemma uot:
  oN 1048575 1067 5923 1068 =
   ![570846,406061788,0,425786036321206,340841722075125403,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma u2B:
  oN 1048575 1067 5923 5922 =
   ![5752491,18513321454,0,19412603077484353,77358337943062975315,0,0,0]:=by
 apply Iq 1048575 1067 5923 1068 2427 0 1067 0 1068 0 0 (by decide) _ _ uot
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma uou:
  oN 1048575 1067 5923 5923 =
   ![5753558,18519640228,0,19419228785362692,77397575385118498873,0,0,0]:=by
 rw[show (5923:ℕ)=5922+1 by decide,Xp,u2B]
 decide+kernel
private lemma uov:
  ae3 1048575 1067 5923 =
   (5753558,18519640228,19419228785362692,77397575385118498873):=by
 rw[uj1,uou];rfl
private lemma uym:
  rankKerD 1965 1068=3209137019/\tH 1965 1068=5459919821281:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uyn:
  rankKerD 1965 1067=3206802671/\tH 1965 1067=5454657058105:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uyo:
  rankKerD 1964 1067=3203177174/\tH 1964 1067=5446416968227:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uyp:
  rankKerD 1963 1067=3199553812/\tH 1963 1067=5438185264629:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uyq:
  rankKerD 2087 1068=3667830728/\tH 2087 1068=6530459248517:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uyr:
  rankKerD 2085 1067=3657362411/\tH 2085 1067=6505612911065:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uyk:
  rankKerD 2428 1068=5118615228/\tH 2428 1068=10251479994135:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uyl:
  rankKerD 2425 1067=5100905341/\tH 2425 1067=10204018877785:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
def agV(q:ℕ):aax:=
 ⟨true,312,10846732288,64,358,427488,3208766289,(if q=1 then 14053401425 else 26503488970),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 1965 10199 10846852497 100087999 q (1849909901*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
noncomputable def ufJ {a b:I->K}{q:ℕ}(f:Model a b q)(c:ℕ):ℕ:=
 3930*GJ+244*(regular f).card+824*c+926*(three f).card -
  1
noncomputable def tY {a b:I->K}{q:ℕ}(f:Model a b q)(i:I):ℕ:=
 if f.k i=0 then 1965
 else if f.k i=1 then 1965
 else if f.k i=2 then (if i∈regular f then 2087 else 1965)
 else 2428
noncomputable def ufg {a b:I->K}{q:ℕ}(f:Model a b q)(i:I):ℕ:=
 if i∈regular f then 122 else 0
def Ka(q T H m k:ℕ):ℤ:=
 (rankKerD m 1068:ℤ)*(T+1)-q*tH m 1068 -
  ((rankKerD (m-k) 1067:ℤ)*((T:ℤ)-H+1)-q*tH (m-k) 1067)
def uhE(q T H:ℕ)(n₀ n₁ n₃ a b:ℕ):ℤ:=
 (n₀:ℤ)*Ka q T H 1965 0 +
 (n₁:ℤ)*Ka q T H 1965 1 +
 (b:ℤ)*Ka q T H 1965 2 +
 (a:ℤ)*Ka q T H 2087 2 +
 (n₃:ℤ)*Ka q T H 2428 3
def RF(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ a b c:ℕ):ℤ:=
 let T:=1814000000*q
 ((W+1)*(((T:ℤ)+1)*5763756-q*18568263298) -
  (((T:ℤ)+1)*19470213712953136-q*77666422385330465323)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*5753558-q*18519640228) -
  (((T:ℤ)-H+1)*19419228785362692-q*77397575385118498873)) -
 2*(uhE q T H n₀ n₁ n₃ a b +
  (a:ℤ)*((MY 2087 1068 122 5927:ℤ)*((T:ℤ)+1068*H+1)-3133450867*q) +
  1481*5*(412*(c:ℤ)*(1814248766*q+1)+4483000000*(824*(42*(q:ℤ)))))
def ug6(q:ℕ)(b:Bool)(t n₀ n₁ n₃ a c:ℤ):ℤ:=
 if q=1 then
  if b then
   -3344485885468314060372+10436935456463894*t+26298837991767040*n₀+13145551653237550*n₁-12353280215043706*n₃+11077760430*a+4173438803549496*c
  else
   -3344482960456613995176+10436935698113330*t+26298826896476512*n₀+13145540253405274*n₁-12353355973087690*n₃-626434254*a+4173239684414232*c
 else
  if b then
   -6688971769094198506446+20873870907174230*t+52597675969036362*n₀+26291103299228376*n₁-24706560423277400*n₃+22155520860*a+8346877604797560*c
  else
   -6688965919070798376054+20873871390473102*t+52597653778455306*n₀+26291080499563824*n₁-24706711939365368*n₃-1252868508*a+8346479366527032*c
lemma unk(q:ℕ)(g:q=1\/q=2)(a:Bool)
  (t:ℤ)(n₀ n₁ n₃ b c f:ℕ)(d:n₀+n₁+n₃+b+c=2097152):
  RF q (3930*GJ-1+244*(b:ℤ)+824*(f:ℤ)+926*(n₃:ℤ))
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
  (c:3204471178790<=10000000*t+25197843*n₀+12595210*n₁-11836191*n₃+3998529*b):
  0<ug6 q false t n₀ n₁ n₃ a b/\0<ug6 q true t n₀ n₁ n₃ a b:=by
 rcases d with rfl | rfl<;>norm_num[ug6]<;>constructor<;>
  linarith only[c,show (a:ℤ)+3*n₃<=299639 by omega,Int.natCast_nonneg n₀,
   Int.natCast_nonneg n₁,Int.natCast_nonneg n₃,Int.natCast_nonneg a,Int.natCast_nonneg b]
open Sc ucb LG BE sY lY Og
open uia (aod pad bmv)
open Ef (tM)
open ubx (A)
private lemma un8(W q T:ℕ)(h:1048575*5927<=W)(r:q*5927<=T+1):
  (aay 1048575 W 1068 q T 5927 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*5763756-q*18568263298) -
    (((T:ℤ)+1)*19470213712953136-q*77666422385330465323):=by
 have a:=ulF 1048575 W 1068 q T 5927 1 (by decide) (by decide) h r
 dsimp only at a;rw[uoy] at a;dsimp only at a;zify at a;linear_combination a
private lemma un5(W WF q T H:ℕ)(c:WF<=W)(b:H<=T)
  (h:1048575*5922<=W-WF)(r:q*5922<=T-H+1):
  (aay 1048575 (W-WF) 1067 q (T-H) 5922 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*5753558-q*18519640228) -
    (((T:ℤ)-H+1)*19419228785362692-q*77397575385118498873):=by
 have a:=ulF 1048575 (W-WF) 1067 q (T-H) 5922 2 (by decide) (by decide) h r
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
    (if i∈j then Ka q T H 1965 0 else 0) +
    (if i∈l then Ka q T H 1965 1 else 0) +
    (if i∈b then Ka q T H 1965 2 else 0) +
    (if i∈c then Ka q T H 2087 2 else 0) +
    (if i∈m then Ka q T H 2428 3 else 0):=by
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
  ufJ f p < 2*412*p + ∑ i:I,if i∈Az then 2*tY f i else 2*ufg f i:=by
 have e (i:I):
   (if i∈Az then 2*tY f i else 2*ufg f i) =
    (if i∈Az then 3930 else 0)+(if i∈regular f then 244 else 0) +
    (if i∈three f then 926 else 0):=by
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
   3930*(Az.card:ℤ)+244*((regular f).card:ℤ)+926*((three f).card:ℤ):=by
  simp only[e,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,
   Finset.sum_const,smul_eq_mul];push_cast;ring
 have t:(ufJ f p:ℤ) =
   3930*GJ-1+244*((regular f).card:ℤ)+926*((three f).card:ℤ)+824*p:=by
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
  (aw:0<=26023677-((f.WF:ℤ)-5242874)-244*count f.k 0-244*count f.k 1+1414*count f.k 3+824*t.natDegree)
  (wO:3204471178790<=10000000*((f.WF:ℤ)-5242874)+25197843*count f.k 0+12595210*count f.k 1-11836191*count f.k 3+3998529*t.natDegree):
  PC e g q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let T:=1814000000*q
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
 have l:(W:ℤ)=3930*GJ-1+244*((regular f).card:ℤ)+824*(t.natDegree:ℤ)+926*(count f.k 3:ℤ):=by
  dsimp only[W,ufJ,GJ];rw[h3eq];omega
 have wM:1048575*5927<=W/\1048575*5922<=W-f.WF/\f.WF<=W:=by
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
 have wL:q*5927<=T+1:=by rcases hq with rfl | rfl<;>decide
 have wK:q*5922<=T-H+1:=by rcases hq with rfl | rfl<;>omega
 have wx (i:I):
   Ka q T H (tY f i) (f.k i) =
    (Fintype.card (FC (tY f i) 1068 q T):ℤ) -
     Fintype.card (FC (tY f i-f.k i) 1067 q (T-H)):=by
  have hd:tY f i<=2428:=by unfold tY;split_ifs<;>omega
  have wI:q*(1068+2*tY f i)<=T+1:=by rcases hq with rfl | rfl<;>omega
  have wJ:q*(1067+2*(tY f i-f.k i))<=T-H+1:=by
   have:=Nat.sub_le (tY f i) (f.k i)
   rcases hq with rfl | rfl<;>omega
  have a:=TB (tY f i) 1068 q T wI
  have b:=TB (tY f i-f.k i) 1067 q (T-H) wJ
  unfold Ka;zify [hT] at a b;linarith only[a,b]
 have wy:=(uki wY W 1068 q T 5927 (by decide) hsr).1
 have wl:=(uki wY (W-f.WF) 1067 q (T-H) 5922 (by decide) hcr).2
 have wN:=un8 W q T hsr wL
 have wk:=un5 W f.WF q T H hWle hT hcr wK
 let R:= ↥(regular f)
 have y:Fintype.card R=(regular f).card:=Fintype.card_coe _
 have M (r:R):tY f r.val=2087:=by
  have hr:=(Finset.mem_filter.mp r.property).2.1
  simp[tY,hr,r.property]
 have rr:(Fintype.card (DG.aap 2087 1068 122 5927 q (T+1068*H)):ℤ) =
   (MY 2087 1068 122 5927:ℤ)*((T:ℤ)+1068*H+1)-3133450867*q:=by
  have hc:q*(5927+4*1068)<=T+1068*H+1:=by
   dsimp only[T]
   clear*-hq
   omega
  have ct:=DG.uvV 2087 1068 122 5927 q (T+1068*H) (by decide) (by decide) hc
  have tm:DG.usd 2087 1068 122 5927=18800705202:=by decide
  rw[tm] at ct
  generalize Fintype.card (DG.aap 2087 1068 122 5927 q (T+1068*H))=nn at ct ⊢
  clear*-ct
  zify at ct
  norm_num[MY] at ct ⊢
  linarith only[ct]
 have nr:Module.finrank K (uiU.Batch t 1068 412 4483000000 (1814248766*q+1) H)<=
   1481*5*(412*t.natDegree*(1814248766*q+1)+4483000000*(824*(42*q))):=by
  exact(uiU.bOc L.ht L.hn ..).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 824 height)) _))
 have wa:
   (∑ i:I,Fintype.card (FC (tY f i) 1068 q T))+
   (regular f).card*Fintype.card (DG.aap 2087 1068 122 5927 q (T+1068*H))+
   Module.finrank K (uiU.Batch t 1068 412 4483000000 (1814248766*q+1) H)+
   Fintype.card (Tg wY (W-wdeg wY f.F) 1067 q (T-mixed q f.F) (5927-5)) <
   Fintype.card (Tg wY W 1068 q T 5927)+
   (∑ i:I,Fintype.card (FC (tY f i-f.k i) 1067 q (T-H))):=by
  rw[f.fw]
  have O:
    (aay wY (W-f.WF) 1067 q (T-H) 5922 2:ℤ) +
    2*((∑ i:I,Ka q T H (tY f i) (f.k i)) +
    ((regular f).card:ℤ)*Fintype.card (DG.aap 2087 1068 122 5927 q (T+1068*H)) +
    1481*5*(412*(t.natDegree:ℤ)*(1814248766*q+1)+4483000000*(824*(42*(q:ℤ))))) <
    (aay wY W 1068 q T 5927 1:ℤ):=by
   rw[un7 f T H p,rr]
   change (aay 1048575 (W-f.WF) 1067 q (T-H) 5922 2:ℤ)+_ <
    (aay 1048575 W 1068 q T 5927 1:ℤ)
   rw[wN,wk]
   unfold RF at V
   dsimp only[T,H,W,d] at V ⊢
   linarith only[V]
  simp only[wx,Finset.sum_sub_distrib,<- Nat.cast_sum] at O
  have h1:2*(Fintype.card (Tg wY (W-f.WF) 1067 q (T-H) 5922):ℤ)<=
    (aay wY (W-f.WF) 1067 q (T-H) 5922 2:ℤ):=by exact_mod_cast wl
  have h2:(aay wY W 1068 q T 5927 1:ℤ)<=
    2*(Fintype.card (Tg wY W 1068 q T 5927):ℤ):=by exact_mod_cast wy
  change _+Fintype.card (Tg wY (W-f.WF) 1067 q (T-H) 5922) < _
  zify at nr ⊢
  simp only[Nat.cast_sum] at O
  linarith only[O,nr,h1,h2]
 have v (i:I):tY f i<=2428:=by unfold tY;split_ifs<;>omega
 have wq (i:I):Fintype.card (aod (pad 5927) (tY f i) 1068 1068 (uia.uo0 5927 1068 1068) q T)=
   Fintype.card (FC (tY f i) 1068 q T):=by
  have u:=v i
  rw[uia.uo0,if_neg (by decide),bmv _ _ _ _ _ _ (by unfold pad;omega) (by omega)]
 have wh (i:I):Fintype.card (aod (pad 5927-f.k i) (tY f i-f.k i) 1067 1068 (uia.uo0 5927 1068 1068-5) q (T-H))=
   Fintype.card (FC (tY f i-f.k i) 1067 q (T-H)):=by
  have wP:=v i
  rw[uia.uo0,if_neg (by decide)]
  refine uia.abl (uia.b2k _ _ _ _ _ _ _) (uia.bJT _ _ _ _) ?_
  rintro⟨⟨k,j,a,b⟩,i'⟩
  simp only[uia.Cell,uia.depth,uia.aW8,uia.bgV,ukq.akE,pad]
  omega
 have we (r:R):f.k r.val=2:=(Finset.mem_filter.mp r.property).2.1
 have tt:(∑ r:R,Fintype.card (uom.aWw (f.k r.val) (tY f r.val) 1068 122 5927 q (T+1068*H)))=
   (regular f).card*Fintype.card (DG.aap 2087 1068 122 5927 q (T+1068*H)):=by
  simp only[we,M,uom.b0b,Finset.sum_const,Finset.card_univ,y,smul_eq_mul]
 have lm:W+(5927-4)*434716<2*4483000000:=by
  clear*-deg n3 m h3eq
  unfold W ufJ GJ
  omega
 have ln:T+(5927-4)*H<1814248766*q+1:=by unfold T;clear*-height;omega
 have wn:wdeg wY f.F<=434716+5*wY:=by rw[f.fw];exact hi.trans (by decide)
 obtain⟨Q,E,qn,qd,exc,zcap,wt,ord,capQ⟩:=udj.caf
  (W:=W) (J:=5927) (JB:=5927) (bd:=412) (s:=1068) (by decide:1<wY) (by decide) hT le_rfl (by decide)
  BinaryIRSProfile.domain (linePow e g q) (Subtype.val:R->I) (Empty.elim:Empty->I)
  (regular f) 122 f.k (tY f) (ufg f) (fun _=>122) (fun _=>0) (fun _=>0)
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
  0 (by decide) (fun _=>1068) (fun _=>by decide) (fun r=>nomatch r)
  (fun _ h=>(lt_irrefl _ h).elim) (fun i=>(v i).trans (by decide)) (fun _=>by decide)
  L wn lm ln (by
   have v2:Fintype.card (ud2 Empty 0 5927 T H (fun _=>0))=0:=by simp[ud2]
   have v7:Fintype.card (ud7 Empty 0 5927 T H (fun _=>0) (fun _=>0))=0:=by simp[ud7]
   simp only[wq,wh,tt,v2,v7,add_zero]
   rw[<- tt] at wa
   exact wa)
 have wb:E.card<=2097152*(42*q):=by
  have wu:Fintype.card R<=2097152:=by
   rw[y];exact(Finset.card_le_univ _).trans (le_of_eq ahk.ahW)
  exact exc.trans (Nat.mul_le_mul wu height)
 have wi: ∀ j a,((Q.coeff j).coeff a).natDegree<=1849909901*q:=by
  intro j a
  have:T+1068*H<=1849909901*q:=by dsimp only[T,H];omega
  exact(zcap j a).trans this
 have wj:tG Q wY<=10846852497:=by
  have h1:tG Q wY+244*(regular f).card <=
    W+1068*(f.WF-1048574):=by simpa only[show wY-1=1048574 by decide] using wt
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
   2*(1965:ℤ)*((Az z).card-(GJ:ℤ))<=100087999:=by
  intro z C
  have wm (i:I):
    (3930:ℤ)+1068*ucU.charge (f.k i) +
     (if i∈three f then (926:ℤ) else 0) <=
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
  have N:(tG Q wY:ℤ)+244*((regular f).card:ℤ) <=
    (3930*GJ-1+244*((regular f).card:ℤ) +
     824*t.natDegree+926*((three f).card:ℤ)) +
    1068*((f.WF:ℤ)-1048574):=by
   have:=Int.ofNat_le.mpr wt
   push_cast [Nat.cast_sub wE] at this
   rw[l,<- h3eq,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
   linarith only[this]
  have wk:(∑ i∈Az z,ucU.charge (f.k i)) = ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
   Finset.sum_congr rfl fun i _=>by unfold ucU.charge;rw[min_eq_left (p i)]
  rw[wk] at n
  push_cast at n ww ⊢
  change _<=(100087999:ℤ)
  dsimp only[GJ] at N ⊢
  have di:(t.natDegree:ℤ)<=10000:=by omega
  have gi:G_val f.WF f.k (Az z)<=86000:=by have:=wr z C;omega
  rw[<- wv] at gi
  linarith only[N,n,gi,di]
 let G:=5936200000000000000*q
 have wc:adN e g q (S \ E) P Az G:=
  adN.lineOrder Q 1965 10199 (1849909901*q) 10846852497 100087999
   (agV q) (aqQ q hq) qn (qd.trans (by decide)) wi wj wp
   (fun z C=>ws z (Finset.mem_sdiff.mp C).1)
 refine⟨E,1,fun _=>S \ E,fun _=>G,fun _=>Finset.sdiff_subset, ?_,fun _=>wc, ?_⟩
 ·intro z C
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨C,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left wb G
