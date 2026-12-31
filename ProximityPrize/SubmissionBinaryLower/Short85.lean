import ProximityPrize.SubmissionBinaryLower.TopBand70
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ueX.Short85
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
  affineMoments 1048575 1068 5928 1069 =
   ![571915,407203480,0,426983185439260,342120277333207075,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem u2C:
  affineMoments 1048575 1068 5928 5927 =
   ![5762688,18561933262,0,19463576196024214,77627081822492744629,0,0,0]:=by
 apply udB 1048575 1068 5928 1069 2429 0 1068 0 1069 0 0 (by decide) _ _ uow
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uox:
  affineMoments 1048575 1068 5928 5928 =
   ![5763756,18568263298,0,19470213712953136,77666422385330465323,0,0,0]:=by
 rw[show (5928:ℕ)=5927+1 by decide,momentsNext,u2C]
 decide+kernel
private theorem uoy:
  moments 1048575 1068 5928 =
   (5763756,18568263298,19470213712953136,77666422385330465323):=by
 rw[uj1,uox];rfl
private theorem uot:
  affineMoments 1048575 1067 5923 1068 =
   ![570846,406061788,0,425786036321206,340841722075125403,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem u2B:
  affineMoments 1048575 1067 5923 5922 =
   ![5752491,18513321454,0,19412603077484353,77358337943062975315,0,0,0]:=by
 apply udB 1048575 1067 5923 1068 2427 0 1067 0 1068 0 0 (by decide) _ _ uot
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uou:
  affineMoments 1048575 1067 5923 5923 =
   ![5753558,18519640228,0,19419228785362692,77397575385118498873,0,0,0]:=by
 rw[show (5923:ℕ)=5922+1 by decide,momentsNext,u2B]
 decide+kernel
private theorem uov:
  moments 1048575 1067 5923 =
   (5753558,18519640228,19419228785362692,77397575385118498873):=by
 rw[uj1,uou];rfl
private theorem uym:
  rankKerD 1965 1068=3209137019/\localMoment 1965 1068=5459919821281:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uyn:
  rankKerD 1965 1067=3206802671/\localMoment 1965 1067=5454657058105:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uyo:
  rankKerD 1964 1067=3203177174/\localMoment 1964 1067=5446416968227:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uyp:
  rankKerD 1963 1067=3199553812/\localMoment 1963 1067=5438185264629:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uyq:
  rankKerD 2087 1068=3667830728/\localMoment 2087 1068=6530459248517:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uyr:
  rankKerD 2085 1067=3657362411/\localMoment 2085 1067=6505612911065:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uyk:
  rankKerD 2428 1068=5118615228/\localMoment 2428 1068=10251479994135:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uyl:
  rankKerD 2425 1067=5100905341/\localMoment 2425 1067=10204018877785:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
def priceWitness(q:ℕ):CapWitness:=
 ⟨true,318,11377152739,61,351,427575,3268862003,(if q=1 then 14643917590 else 27654473437),0,0⟩
theorem priced(q:ℕ)(hq:q=1\/q=2):
  uhe.allowance 1965 10199 10843948563 100087999 q (1814044856*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
noncomputable def ufJ {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(de:ℕ):ℕ:=
 3930*A6430+244*(regular f).card+824*de+926*(three f).card -
  1
noncomputable def ucC {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ:=
 if f.k i=0 then 1965
 else if f.k i=1 then 1965
 else if f.k i=2 then (if i∈regular f then 2087 else 1965)
 else 2428
noncomputable def ufg {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ:=
 if i∈regular f then 122 else 0
def uc6(q T H m k:ℕ):ℤ:=
 (rankKerD m 1068:ℤ)*(T+1)-q*localMoment m 1068 -
  ((rankKerD (m-k) 1067:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 1067)
def uhE(q T H:ℕ)(n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 1965 0 +
 (n₁:ℤ)*uc6 q T H 1965 1 +
 (nₑ:ℤ)*uc6 q T H 1965 2 +
 (nᵣ:ℤ)*uc6 q T H 2087 2 +
 (n₃:ℤ)*uc6 q T H 2428 3
def ueB(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ nᵣ nₑ de:ℕ):ℤ:=
 let T:=1814000000*q
 ((W+1)*(((T:ℤ)+1)*5763756-q*18568263298) -
  (((T:ℤ)+1)*19470213712953136-q*77666422385330465323)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*5753558-q*18519640228) -
  (((T:ℤ)-H+1)*19419228785362692-q*77397575385118498873)) -
 2*(uhE q T H n₀ n₁ n₃ nᵣ nₑ +
  (nᵣ:ℤ)*((feeRows 2087 1068 122 5927:ℤ)*((T:ℤ)+1068*H+1)-3133450867*q) +
  1481*5*(412*(de:ℤ)*(1814248766*q+1)+4477000000*(824*(42*(q:ℤ)))))
def ug6(q:ℕ)(upper:Bool)(t n₀ n₁ n₃ nₑ de:ℤ):ℤ:=
 if q=1 then
  if upper then
   -3338666609833938338772+10436935456463894*t+26298837991767040*n₀+13145551653237550*n₁-12353280215043706*n₃+11077760430*nₑ+4173438803549496*de
  else
   -3338663760796820951976+10436935698113330*t+26298826896476512*n₀+13145540253405274*n₁-12353355973087690*n₃-626434254*nₑ+4173239684414232*de
 else
  if upper then
   -6677333217828653314446+20873870907174230*t+52597675969036362*n₀+26291103299228376*n₁-24706560423277400*n₃+22155520860*nₑ+8346877604797560*de
  else
   -6677327519754418540854+20873871390473102*t+52597653778455306*n₀+26291080499563824*n₁-24706711939365368*n₃-1252868508*nₑ+8346479366527032*de
theorem unk(q:ℕ)(hq:q=1\/q=2)(upper:Bool)
  (t:ℤ)(n₀ n₁ n₃ nᵣ nₑ de:ℕ)(partition:n₀+n₁+n₃+nᵣ+nₑ=2097152):
  ueB q (3930*A6430-1+244*(nᵣ:ℤ)+824*(de:ℤ)+926*(n₃:ℤ))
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
  (row:3198895522313<=10000000*t+25197843*n₀+12595210*n₁-11836191*n₃+3998529*de):
  0<ug6 q false t n₀ n₁ n₃ nₑ de/\0<ug6 q true t n₀ n₁ n₃ nₑ de:=by
 rcases hq with rfl | rfl<;>norm_num[ug6]<;>constructor<;>
  linarith only[row,show (nₑ:ℤ)+3*n₃<=296264 by omega,Int.natCast_nonneg n₀,
   Int.natCast_nonneg n₁,Int.natCast_nonneg n₃,Int.natCast_nonneg nₑ,Int.natCast_nonneg de]
open ueF ucb udR ucF uby ubY udo
open uia (Pick pad all_pick)
open ucu (exceptionalCount)
open ubx (A)
private theorem un8(W q T:ℕ)(h:1048575*5927<=W)(r:q*5927<=T+1):
  (linearDimension 1048575 W 1068 q T 5927 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*5763756-q*18568263298) -
    (((T:ℤ)+1)*19470213712953136-q*77666422385330465323):=by
 have ss:=ulF 1048575 W 1068 q T 5927 1 (by decide) (by decide) h r
 dsimp only at ss;rw[uoy] at ss;dsimp only at ss;zify at ss;linear_combination ss
private theorem un5(W WF q T H:ℕ)(hW:WF<=W)(hT:H<=T)
  (h:1048575*5922<=W-WF)(r:q*5922<=T-H+1):
  (linearDimension 1048575 (W-WF) 1067 q (T-H) 5922 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*5753558-q*18519640228) -
    (((T:ℤ)-H+1)*19419228785362692-q*77397575385118498873):=by
 have cs:=ulF 1048575 (W-WF) 1067 q (T-H) 5922 2 (by decide) (by decide) h r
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
    (if i∈s0 then uc6 q T H 1965 0 else 0) +
    (if i∈s1 then uc6 q T H 1965 1 else 0) +
    (if i∈s2e then uc6 q T H 1965 2 else 0) +
    (if i∈s2r then uc6 q T H 2087 2 else 0) +
    (if i∈s3 then uc6 q T H 2428 3 else 0):=by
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
  ufJ f de < 2*412*de + ∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:=by
 have hsite (i:I):
   (if i∈Az then 2*ucC f i else 2*ufg f i) =
    (if i∈Az then 3930 else 0)+(if i∈regular f then 244 else 0) +
    (if i∈three f then 926 else 0):=by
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
   3930*(Az.card:ℤ)+244*((regular f).card:ℤ)+926*((three f).card:ℤ):=by
  simp only[hsite,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,
   Finset.sum_const,smul_eq_mul];push_cast;ring
 have hW:(ufJ f de:ℤ) =
   3930*A6430-1+244*((regular f).card:ℤ)+926*((three f).card:ℤ)+824*de:=by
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
  (aw:0<=27161576-((f.WF:ℤ)-5242874)-244*count f.k 0-244*count f.k 1+1414*count f.k 3+824*hE.natDegree)
  (row:3198895522313<=10000000*((f.WF:ℤ)-5242874)+25197843*count f.k 0+12595210*count f.k 1-11836191*count f.k 3+3998529*hE.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let T:=1814000000*q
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
 have hWint:(W:ℤ)=3930*A6430-1+244*((regular f).card:ℤ)+824*(hE.natDegree:ℤ)+926*(count f.k 3:ℤ):=by
  dsimp only[W,ufJ,A6430];rw[h3eq];omega
 have hs9:1048575*5927<=W/\1048575*5922<=W-f.WF/\f.WF<=W:=by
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
 have hrt:q*5927<=T+1:=by rcases hq with rfl | rfl<;>decide
 have hrc:q*5922<=T-H+1:=by rcases hq with rfl | rfl<;>omega
 have hloc (i:I):
   uc6 q T H (ucC f i) (f.k i) =
    (Fintype.card (Seeds (ucC f i) 1068 q T):ℤ) -
     Fintype.card (Seeds (ucC f i-f.k i) 1067 q (T-H)):=by
  have hd:ucC f i<=2428:=by unfold ucC;split_ifs<;>omega
  have hr1:q*(1068+2*ucC f i)<=T+1:=by rcases hq with rfl | rfl<;>omega
  have hr2:q*(1067+2*(ucC f i-f.k i))<=T-H+1:=by
   have:=Nat.sub_le (ucC f i) (f.k i)
   rcases hq with rfl | rfl<;>omega
  have a:=udb (ucC f i) 1068 q T hr1
  have b:=udb (ucC f i-f.k i) 1067 q (T-H) hr2
  unfold uc6;zify [hT] at a b;linarith only[a,b]
 have hlow:=(uki wY W 1068 q T 5927 (by decide) hsr).1
 have hhigh:=(uki wY (W-f.WF) 1067 q (T-H) 5922 (by decide) hcr).2
 have hse:=un8 W q T hsr hrt
 have hce:=un5 W f.WF q T H hWle hT hcr hrc
 let R:= ↥(regular f)
 have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
 have hRdepth (r:R):ucC f r.val=2087:=by
  have hr:=(Finset.mem_filter.mp r.property).2.1
  simp[ucC,hr,r.property]
 have rr:(Fintype.card (ubo.TightTests 2087 1068 122 5927 q (T+1068*H)):ℤ) =
   (feeRows 2087 1068 122 5927:ℤ)*((T:ℤ)+1068*H+1)-3133450867*q:=by
  have hc:q*(5927+4*1068)<=T+1068*H+1:=by
   dsimp only[T]
   clear*-hq
   omega
  have ct:=ubo.uvV 2087 1068 122 5927 q (T+1068*H) (by decide) (by decide) hc
  have tm:ubo.usd 2087 1068 122 5927=18800705202:=by decide
  rw[tm] at ct
  generalize Fintype.card (ubo.TightTests 2087 1068 122 5927 q (T+1068*H))=nn at ct ⊢
  clear*-ct
  zify at ct
  norm_num [feeRows] at ct ⊢
  linarith only[ct]
 have nr:Module.finrank K (uiU.Batch hE 1068 412 4477000000 (1814248766*q+1) H)<=
   1481*5*(412*hE.natDegree*(1814248766*q+1)+4477000000*(824*(42*q))):=by
  exact(uiU.batch_rank78 gate.ht gate.hn ..).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 824 height)) _))
 have hsurp:
   (∑ i:I,Fintype.card (Seeds (ucC f i) 1068 q T))+
   (regular f).card*Fintype.card (ubo.TightTests 2087 1068 122 5927 q (T+1068*H))+
   Module.finrank K (uiU.Batch hE 1068 412 4477000000 (1814248766*q+1) H)+
   Fintype.card (TotalSlots wY (W-wdeg wY f.F) 1067 q (T-mixed q f.F) (5927-5)) <
   Fintype.card (TotalSlots wY W 1068 q T 5927)+
   (∑ i:I,Fintype.card (Seeds (ucC f i-f.k i) 1067 q (T-H))):=by
  rw[f.fw]
  have hlin:
    (linearDimension wY (W-f.WF) 1067 q (T-H) 5922 2:ℤ) +
    2*((∑ i:I,uc6 q T H (ucC f i) (f.k i)) +
    ((regular f).card:ℤ)*Fintype.card (ubo.TightTests 2087 1068 122 5927 q (T+1068*H)) +
    1481*5*(412*(hE.natDegree:ℤ)*(1814248766*q+1)+4477000000*(824*(42*(q:ℤ))))) <
    (linearDimension wY W 1068 q T 5927 1:ℤ):=by
   rw[un7 f T H kcap,rr]
   change (linearDimension 1048575 (W-f.WF) 1067 q (T-H) 5922 2:ℤ)+_ <
    (linearDimension 1048575 W 1068 q T 5927 1:ℤ)
   rw[hse,hce]
   unfold ueB at hpos
   dsimp only[T,H,W,exc2] at hpos ⊢
   linarith only[hpos]
  simp only[hloc,Finset.sum_sub_distrib,<- Nat.cast_sum] at hlin
  have h1:2*(Fintype.card (TotalSlots wY (W-f.WF) 1067 q (T-H) 5922):ℤ)<=
    (linearDimension wY (W-f.WF) 1067 q (T-H) 5922 2:ℤ):=by exact_mod_cast hhigh
  have h2:(linearDimension wY W 1068 q T 5927 1:ℤ)<=
    2*(Fintype.card (TotalSlots wY W 1068 q T 5927):ℤ):=by exact_mod_cast hlow
  change _+Fintype.card (TotalSlots wY (W-f.WF) 1067 q (T-H) 5922) < _
  zify at nr ⊢
  simp only[Nat.cast_sum] at hlin
  linarith only[hlin,nr,h1,h2]
 have hdepth (i:I):ucC f i<=2428:=by unfold ucC;split_ifs<;>omega
 have full (i:I):Fintype.card (Pick (pad 5927) (ucC f i) 1068 1068 (uia.uo0 5927 1068 1068) q T)=
   Fintype.card (Seeds (ucC f i) 1068 q T):=by
  have u:=hdepth i
  rw[uia.uo0,if_neg (by decide),all_pick _ _ _ _ _ _ (by unfold pad;omega) (by omega)]
 have full' (i:I):Fintype.card (Pick (pad 5927-f.k i) (ucC f i-f.k i) 1067 1068 (uia.uo0 5927 1068 1068-5) q (T-H))=
   Fintype.card (Seeds (ucC f i-f.k i) 1067 q (T-H)):=by
  have lim:=hdepth i
  rw[uia.uo0,if_neg (by decide)]
  refine uia.same (uia.picked _ _ _ _ _ _ _) (uia.seeds _ _ _ _) ?_
  rintro⟨⟨k,j,a,b⟩,i'⟩
  simp only[uia.Cell,uia.depth,uia.chosen,uia.within,ukq.localWeight,pad]
  omega
 have reg2 (r:R):f.k r.val=2:=(Finset.mem_filter.mp r.property).2.1
 have tt:(∑ r:R,Fintype.card (uom.Sites (f.k r.val) (ucC f r.val) 1068 122 5927 q (T+1068*H)))=
   (regular f).card*Fintype.card (ubo.TightTests 2087 1068 122 5927 q (T+1068*H)):=by
  simp only[reg2,hRdepth,uom.sites_two,Finset.sum_const,Finset.card_univ,hRcard,smul_eq_mul]
 have lm:W+(5927-4)*432678<2*4477000000:=by
  clear*-deg n3 hpart h3eq
  unfold W ufJ A6430
  omega
 have ln:T+(5927-4)*H<1814248766*q+1:=by unfold T;clear*-height;omega
 have hwcap:wdeg wY f.F<=432678+5*wY:=by rw[f.fw];exact hi.trans (by decide)
 obtain⟨Q,E,qn,qd,exc,zcap,wt,ord,capQ⟩:=udj.uBdm
  (W:=W) (J:=5927) (JB:=5927) (bd:=412) (s:=1068) (by decide:1<wY) (by decide) hT le_rfl (by decide)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) (Subtype.val:R->I) (Empty.elim:Empty->I)
  (regular f) 122 f.k (ucC f) (ufg f) (fun _=>122) (fun _=>0) (fun _=>0)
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
  0 (by decide) (fun _=>1068) (fun _=>by decide) (fun r=>nomatch r)
  (fun _ h=>(lt_irrefl _ h).elim) (fun i=>(hdepth i).trans (by decide)) (fun _=>by decide)
  gate hwcap lm ln (by
   have v2:Fintype.card (ud2 Empty 0 5927 T H (fun _=>0))=0:=by simp [ud2]
   have v7:Fintype.card (ud7 Empty 0 5927 T H (fun _=>0) (fun _=>0))=0:=by simp [ud7]
   simp only[full,full',tt,v2,v7,add_zero]
   rw[<- tt] at hsurp
   exact hsurp)
 have hEcard:E.card<=2097152*(42*q):=by
  have hRle:Fintype.card R<=2097152:=by
   rw[hRcard];exact(Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
  exact exc.trans (Nat.mul_le_mul hRle height)
 have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree<=1814044856*q:=by
  intro j a
  have:T+1068*H<=1814044856*q:=by dsimp only[T,H];omega
  exact(zcap j a).trans this
 have hWmax:ubm Q wY<=10843948563:=by
  have h1:ubm Q wY+244*(regular f).card <=
    W+1068*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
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
   2*(1965:ℤ)*((Az z).card-(A6430:ℤ))<=100087999:=by
  intro z hz
  have hsite (i:I):
    (3930:ℤ)+1068*ucU.charge (f.k i) +
     (if i∈three f then (926:ℤ) else 0) <=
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
  have hintW:(ubm Q wY:ℤ)+244*((regular f).card:ℤ) <=
    (3930*A6430-1+244*((regular f).card:ℤ) +
     824*hE.natDegree+926*((three f).card:ℤ)) +
    1068*((f.WF:ℤ)-1048574):=by
   have:=Int.ofNat_le.mpr wt
   push_cast [Nat.cast_sub hfl] at this
   rw[hWint,<- h3eq,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
   linarith only[this]
  have hce:(∑ i∈Az z,ucU.charge (f.k i)) = ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
   Finset.sum_congr rfl fun i _=>by unfold ucU.charge;rw[min_eq_left (kcap i)]
  rw[hce] at hsumL
  push_cast at hsumL hgg ⊢
  change _<=(100087999:ℤ)
  dsimp only[A6430] at hintW ⊢
  have di:(hE.natDegree:ℤ)<=10000:=by omega
  have gi:G_val f.WF f.k (Az z)<=86000:=by have:=gap z hz;omega
  rw[<- hcg] at gi
  linarith only[hintW,hsumL,gi,di]
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 1965 10199 (1814044856*q) 10843948563 100087999
   (priceWitness q) (priced q hq) qn (qd.trans (by decide)) hSeed hWmax roots
   (fun z hz=>hDef z (Finset.mem_sdiff.mp hz).1)
 refine⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset, ?_,fun _=>ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left hEcard cost
end ProximityPrize.SubmissionBinaryLower.ueX.Short85
