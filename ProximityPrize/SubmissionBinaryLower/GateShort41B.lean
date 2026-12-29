import ProximityPrize.SubmissionBinaryLower.GateShort41
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ueX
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
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
private theorem uAE9 {R:Type} [Fintype R] (m s b J T:ℕ)
  (lo:2*m<=J+s) (hi:b<=m) (n:ℕ) (g:R->ℕ)
  (cnt:Fintype.card R=n) (eq: ∀j,g j=m):
  (∑j,Fintype.card (ubo.Tests (g j) s b J T)) =
  n*(feeRows m s b J*(T+1)):=by
 simp only[eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,cnt,
  ubo.card_tests m s b J T lo hi]
 rfl
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
namespace uAZF
private theorem uow:
  affineMoments 1048575 4263 23744 4264 =
   ![9092980,25842249160,0,27097523491822420,86644331365102187950,0,0,0]:=
 uel' (by decide +kernel)
private theorem uox:
  affineMoments 1048575 4263 23744 23744 =
   ![92145960,1188874659460,0,1246624056115478860,19918204562599109836930,0,0,0]:=udB_m uow (by decide +kernel)
private theorem uoy:
  moments 1048575 4263 23744 =
   (92145960,1188874659460,1246624056115478860,19918204562599109836930):=by
 rw[uj1,uox];rfl
private theorem uot:
  affineMoments 1048575 4262 23739 4263 =
   ![9088716,25824071728,0,27078463100151736,86563076915410062058,0,0,0]:=
 uel' (by decide +kernel)
private theorem uou:
  affineMoments 1048575 4262 23739 23739 =
   ![92105166,1188095884822,0,1245807452627889514,19900957082884930050544,0,0,0]:=udB_m uot (by decide +kernel)
private theorem uov:
  moments 1048575 4262 23739 =
   (92105166,1188095884822,1245807452627889514,19900957082884930050544):=by
 rw[uj1,uou];rfl
private theorem uym:
  rankKerD 7971 4263=211389186590/\localMoment 7971 4263=1453332824704122:=
 ubt.ubs' (by decide +kernel)
private theorem uyn:
  rankKerD 7971 4262=211350537698/\localMoment 7971 4262=1452982253004578:=
 ubt.ubs' (by decide +kernel)
private theorem uyo:
  rankKerD 7970 4262=211291669376/\localMoment 7970 4262=1452440660303375:=
 ubt.ubs' (by decide +kernel)
private theorem uyp:
  rankKerD 7969 4262=211232809579/\localMoment 7969 4262=1451899203490672:=
 ubt.ubs' (by decide +kernel)
private theorem uyq:
  rankKerD 8404 4263=237685432470/\localMoment 8404 4263=1700901046577130:=
 ubt.ubs' (by decide +kernel)
private theorem uyr:
  rankKerD 8402 4262=237516427880/\localMoment 8402 4262=1699288481413871:=
 ubt.ubs' (by decide +kernel)
private theorem uyk:
  rankKerD 9763 4263=330601012638/\localMoment 9763 4263=2658838378260090:=
 ubt.ubs' (by decide +kernel)
private theorem uyl:
  rankKerD 9760 4262=330315812131/\localMoment 9760 4262=2655768063245995:=
 ubt.ubs' (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1278,10811159957,258,118,428047,13125090667,(if q=1 then 23934153472 else 41306893314),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 7971 40797 43582673424 350120190 q (436344758*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
noncomputable def ufJ {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 15942*A6430+866*(regular f).card+0*235920+3584*(three f).card -
  0*(f.WF-5242874)-1
noncomputable def ucC {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if f.k i=0 then 7971
 else if f.k i=1 then 7971
 else if f.k i=2 then (if i∈regular f then 8404 else 7971)
 else 9763
noncomputable def ufg {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 433 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (rankKerD m 4263:ℤ)*(T+1)-q*localMoment m 4263 -
  ((rankKerD (m-k) 4262:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 4262)
def uhE (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 7971 0 +
 (n₁:ℤ)*uc6 q T H 7971 1 +
 (nₑ:ℤ)*uc6 q T H 7971 2 +
 (nᵣ:ℤ)*uc6 q T H 8404 2 +
 (n₃:ℤ)*uc6 q T H 9763 3
def ueB (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 let T:=436165712*q
 ((W+1)*(((T:ℤ)+1)*92145960-q*1188874659460) -
  (((T:ℤ)+1)*1246624056115478860-q*19918204562599109836930)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*92105166-q*1188095884822) -
  (((T:ℤ)-H+1)*1245807452627889514-q*19900957082884930050544)) -
 2*(uhE q T H n₀ n₁ n₃ nᵣ nₑ +
  (nᵣ:ℤ)*(feeRows 8404 4263 433 23743:ℤ)*((T:ℤ)+4263*H+1))
def ug6 (q:ℕ) (upper:Bool) (t n₀ n₁ n₃ nₑ:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -12746929602592989847416+40171927303488536*t+102696088359476772*n₀+51344484268392006*n₁-48606073537248460*n₃+316530936890*nₑ
  else
   -12746800376887381353768+40171923435071564*t+102696739676320824*n₀+51345140530175106*n₁-48601550897029132*n₃+977736942938*nₑ
 else
  if upper=false then
   -25493859175965518671580+80343854514871906*t+205392176483497306*n₀+102688968419064418*n₁-97212146963055624*n₃+633061873780*nₑ
  else
   -25493600724554301684284+80343846778037962*t+205393479117185410*n₀+102690280942630618*n₁-97203101682616968*n₃+1955473885876*nₑ
theorem unk (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
  (t:ℤ) (n₀ n₁ n₃ nᵣ nₑ:ℕ) (partition:n₀+n₁+n₃+nᵣ+nₑ=2097152):
  ueB q (15942*A6430-1+866*(nᵣ:ℤ)+0*(235920-t)+3584*(n₃:ℤ))
   (t+5242874) ((if upper then 42 else 0)*q) n₀ n₁ n₃ nᵣ nₑ =
  ug6 q upper t n₀ n₁ n₃ nₑ:=by
 have part:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases hq with rfl | rfl<;>cases upper <;>
  norm_num[ueB,ug6,uhE,uc6,feeRows,A6430,
   uym.1,uym.2,uyn.1,uyn.2,
   uyo.1,uyo.2,uyp.1,uyp.2,
   uyq.1,uyq.2,uyr.1,uyr.2,
   uyk.1,uyk.2,uyl.1,uyl.2,part] <;>
  ring
private theorem usC (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ)
  (hp:0<q) (hi:H<=42*q)
  (p0:0<ueB q W WF 0 n₀ n₁ n₃ nᵣ nₑ)
  (p1:0<ueB q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ):
  0<ueB q W WF H n₀ n₁ n₃ nᵣ nₑ:=by
 have eq:(42*(q:ℤ))*ueB q W WF H n₀ n₁ n₃ nᵣ nₑ =
   ((42*(q:ℤ))-H)*ueB q W WF 0 n₀ n₁ n₃ nᵣ nₑ +
   (H:ℤ)*ueB q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ:=by
  unfold ueB uhE uc6
  push_cast;ring
 by_contra! hle
 have hL:42*(q:ℤ)*ueB q W WF H n₀ n₁ n₃ nᵣ nₑ<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0<=(H:ℤ):=Int.natCast_nonneg H
 have h2:0<=42*(q:ℤ)-H:=by omega
 rcases (show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with a | a
 .have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 .have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
def ulO (q:ℕ) (t n₀ n₁ n₃ nₑ:ℤ):Prop:=
 0<ug6 q false t n₀ n₁ n₃ nₑ /\
 0<ug6 q true t n₀ n₁ n₃ nₑ
theorem usD (q:ℕ) (hq:q=1\/q=2)
  (t n₀ n₁ n₃ nₑ:ℕ) (h3:n₃<=t) (hv:n₃<=95315) (hfail: ¬ulO q t n₀ n₁ n₃ nₑ):
  1000*t+1278*(2*n₀+n₁)<=317310000+1210*n₃:=by
 unfold ulO at hfail
 push Not at hfail
 by_cases h0:0<ug6 q false t n₀ n₁ n₃ nₑ
 .have h1:=hfail h0
  rcases hq with rfl | rfl<;>unfold ug6 at h1<;>omega
 .have h1:ug6 q false t n₀ n₁ n₃ nₑ<=0:=le_of_not_gt h0
  rcases hq with rfl | rfl<;>unfold ug6 at h1<;>omega
def uj2 (u₀ u₁:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=40797 /\
  E.card<=2097152*(42*q) /\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=436344758*q) /\
  ubm Q wY<=43582673424 /\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0) /\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(7971:ℤ)*((Az z).card-(A6430:ℤ))<=350120190)
private theorem un8 (W q T:ℕ) (h:1048575*23743<=W) (r:q*23743<=T+1):
  (linearDimension 1048575 W 4263 q T 23743 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*92145960-q*1188874659460) -
    (((T:ℤ)+1)*1246624056115478860-q*19918204562599109836930):=by
 have ss:=ulF 1048575 W 4263 q T 23743 1 (by decide) (by decide) h r
 dsimp only at ss;rw[uoy] at ss;dsimp only at ss;zify at ss;linear_combination ss
private theorem un5 (W WF q T H:ℕ) (hW:WF<=W) (hT:H<=T)
  (h:1048575*23738<=W-WF) (r:q*23738<=T-H+1):
  (linearDimension 1048575 (W-WF) 4262 q (T-H) 23738 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*92105166-q*1188095884822) -
    (((T:ℤ)-H+1)*1245807452627889514-q*19900957082884930050544):=by
 have cs:=ulF 1048575 (W-WF) 4262 q (T-H) 23738 2 (by decide) (by decide) h r
 dsimp only at cs;rw[uov] at cs;dsimp only at cs;zify [hW,hT] at cs;linear_combination cs
private theorem usG
  {K':Type} [Field K'] [CharP K' 2]
  {I' R':Type*} [Fintype I'] [DecidableEq I'] [Fintype R']
  {w W WF s q T H J:ℕ} (hw:1<w) (hs:1<=s) (hH:H<=T)
  (x:I' ↪ K') (y:I'->K'[X]) (hy: ∀ i,(y i).natDegree<=q)
  (k m b:I'->ℕ) (reg:R'->I') (br:R'->ℕ)
  (R₀:Finset I') (extra:ℕ)
  (cover: ∀ i∈R₀,∃ r,reg r=i/\br r=extra)
  (marks: ∀ i,b i≠0 -> ∃ r,reg r=i/\br r=b i)
  (fc:KerDIdx w WF 1->K'[X]) (F:ContactPoly (Polynomial K'))
  (heq:F = ∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (fweight:wdeg w F<=WF) (hwf:w-1<=WF)
  (hirrK:Irreducible (liftCRat F)) (total:totalDegree F=5)
  (quartic:(F.coeff 1).natDegree=4) (fdeg: ∀ j,(F.coeff j).natDegree<=5)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (exactOrd: ∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) fc) a b≠0)
  (kreg: ∀ r,k (reg r)=2) (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (surplus:(∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:BiPoly (Polynomial K')) (E:Finset K'),Q≠0/\Q.natDegree<=J+4*s /\
   E.card<=Fintype.card R'*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H) /\
   ubm Q w+2*extra*R₀.card<=W+s*(WF-(w-1)) /\
   (∀ i,resultantOrder (m i) (k i) s<=lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0)) /\
   ∀ z ∉ E,∀ (P:K'[X]) (Az:Finset I'),P.natDegree<=w->evalContact (ubu F z) P=0 ->
    (∀ i,i∈Az↔P.eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈Az then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 let JB:=W/(w-1)
 have exRows:Fintype.card (ExceptionalRows Empty s JB T H Empty.elim)=0:=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
 have exCols:Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
 have hae:
   (∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (ExceptionalRows Empty s JB T H Empty.elim) +
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H))) +
    Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim):=by
  rw[exRows,exCols,add_zero,add_zero];exact surplus
 obtain ⟨u,v,n,td,pr,re,_⟩:=interpolate hw hs hH (le_refl JB) x y hy k m reg
  (Empty.elim:Empty->I') br Empty.elim fc F heq height hirr slope inv hirrK total fdeg ord exactOrd
  Empty.elim Empty.elim Empty.elim (fun x=> x.elim) (fun x=> x.elim)
  (fun x=> x.elim) (fun x=> x.elim) hae
 have deg:=udj.uq4 F (source q T u) s J (fdeg 0) quartic.le td
 exact urR hw hs x y reg (Empty.elim:Empty->I')
  R₀ extra k m b br Empty.elim Empty.elim cover (fun i hi=> Or.inl (marks i hi))
  fc F heq height hirr slope inv fweight hwf quartic ord kreg regF
  u v n deg pr re Empty.elim (fun x=> x.elim) (fun x=> x.elim)
private theorem un7 {u₀ u₁:I->K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
  (∑ i:I,uc6 q T H (ucC f i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card
    (Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f).card:=by
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   uc6 q T H (ucC f i) (f.k i) =
    (if i∈s0 then uc6 q T H 7971 0 else 0) +
    (if i∈s1 then uc6 q T H 7971 1 else 0) +
    (if i∈s2e then uc6 q T H 7971 2 else 0) +
    (if i∈s2r then uc6 q T H 8404 2 else 0) +
    (if i∈s3 then uc6 q T H 9763 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  .have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC]
  .have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC]
  .by_cases hr:i∈regular f<;>simp[s0,s1,s2e,s2r,s3,hki,hr,ucC]
  .have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC]
 simp only[hpart,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private theorem urQ {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i<=3) (Az:Finset I):
  (f.WF:ℤ)-1048574 - ∑ i∈Az,(2*(f.k i:ℤ)-1)=G_val f.WF f.k Az:=by
 have hsum:(∑ i∈Az,(2*(f.k i:ℤ)-1)) =
   (((Az.filter fun i=> f.k i=1).card+3*(Az.filter fun i=> f.k i=2).card +
    5*(Az.filter fun i=> 3<=f.k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> f.k i=0).card:ℤ):=by
  have term (i:I):(2*(f.k i:ℤ)-1)=(if f.k i=1 then (1:ℤ) else 0) +
    (if f.k i=2 then 3 else 0)+(if 3<=f.k i then 5 else 0) -
    (if f.k i=0 then 1 else 0):=by
   have hk:=kcap i;interval_cases f.k i<;>norm_num
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold G_val;rw[hsum,show ((wY-1:ℕ):ℤ)=1048574 by decide];ring
private theorem un6 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i<=3) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5669469)
  (Az:Finset I) (many:A6430<=Az.card) (forced:three f ⊆ Az)
  (gapLo:0<=G_val f.WF f.k Az):
  ufJ f < ∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:=by
 have hsite (i:I):
   (if i∈Az then 2*ucC f i else 2*ufg f i) =
    (if i∈Az then 15942 else 0)+(if i∈regular f then 866 else 0) +
    (if i∈three f then 3584 else 0):=by
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  by_cases hA:i∈Az
  .interval_cases hki:f.k i
   .have nr:=notreg (by decide);simp[hA,hki,nr,three,ucC]
   .have nr:=notreg (by decide);simp[hA,hki,nr,three,ucC]
   .by_cases hr:i∈regular f<;>simp[hA,hki,hr,three,ucC]
   .have nr:=notreg (by decide);simp[hA,hki,nr,three,ucC]
  .have nt:i ∉ three f:=fun ht=> hA (forced ht)
   by_cases hr:i∈regular f<;>simp[hA,hr,nt,ufg]
 have hsum:((∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ) =
   15942*(Az.card:ℤ)+866*((regular f).card:ℤ)+3584*((three f).card:ℤ):=by
  simp only[hsite,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,
   Finset.sum_const,smul_eq_mul];push_cast;ring
 have hW:(ufJ f:ℤ) =
   15942*A6430-1+866*((regular f).card:ℤ)+3584*((three f).card:ℤ):=by
  unfold ufJ A6430;omega
 apply Int.ofNat_lt.mp;rw[hsum,hW]
 have hA:(1476740:ℤ)<=(Az.card:ℤ):=by exact_mod_cast many
 have hA6430:(A6430:ℤ)=1476740:=rfl
 rw[hA6430];omega
private theorem usE (wf nr n₃:ℕ) (hwfLo:5242874<=wf) (hwfHi:wf<=5669469)
  (hnr:2097152-244500-285944<=nr):
  let W:=15942*1476740+866*nr+0*235920+3584*n₃-0*(wf-5242874)-1
  1048575*23743<=W/\1048575*23738<=W-wf/\wf<=W:=by
 dsimp only;omega
private theorem usF (wf nr n₃ Wq:ℕ) (hwfLo:5242874<=wf) (hwfHi:wf<=5669469)
  (hn₃:n₃<=95315)
  (hwt:Wq+866*nr <=
   (15942*1476740+866*nr+0*235920+3584*n₃-0*(wf-5242874)-1) +
    4263*(wf-1048574)):
  Wq<=43582673424:=by
 omega
theorem usB {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5669469)
  (height:mixed q f.F<=42*q) (kcap: ∀ i,f.k i<=3)
  (h3:count f.k 3<=f.WF-5242874)
  (pCap:count f.k 0+count f.k 1<=244500+2*count f.k 3)
  (evCap:(Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f).card +
   3*(three f).card<=285944)
  (vCap:(three f).card<=95315)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<=wY)
  (van: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (many: ∀ z∈S,A6430<=(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced: ∀ z∈S,three f ⊆ Az z)
  (gapLo: ∀ z∈S,0<=G_val f.WF f.k (Az z))
  (gapHi: ∀ z∈S,G_val f.WF f.k (Az z)<=82130):
  uj2 u₀ u₁ q S P Az \/
   (1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=317310000+1210*count f.k 3):=by
 let exc2:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
 have h3eq:(three f).card=count f.k 3:=rfl
 have hpart:count f.k 0+count f.k 1+count f.k 3+(regular f).card+exc2.card=2097152:=by
  have hp: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
   intro i;have hk:=kcap i
   have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   .simp[notreg (by decide)]
   .simp[notreg (by decide)]
   .by_cases hr:i∈regular f<;>simp[hr]
   .simp[notreg (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=> hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at hs
  have hreg:(Finset.univ.filter fun i:I=> i∈regular f)=regular f:=by ext i;simp
  rw[hreg] at hs;exact hs
 by_cases hpass:ulO q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card
 .left
  let H:=mixed q f.F
  let T:=436165712*q
  let W:=ufJ f
  have hWint:(W:ℤ) =
    15942*A6430-1+866*((regular f).card:ℤ) +
    0*(235920-((f.WF-5242874:ℕ):ℤ))+3584*(count f.k 3:ℤ):=by
   dsimp only[W,ufJ,A6430];rw[h3eq];omega
  have hWFint:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have hp0:0<ueB q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=by
   have he:=unk q hq false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hpart
   rw[ite_eq_right Bool.false_ne_true,<- hWint,zero_mul,hWFint] at he
   exact he.symm ▸ hpass.1
  have hp1:0<ueB q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=by
   have he:=unk q hq true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hpart
   rw[ite_eq_left rfl,<- hWint,hWFint] at he
   exact he.symm ▸ hpass.2
  have hpos:0<ueB q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=
   usC q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card
    (by rcases hq with rfl | rfl<;>decide) height hp0 hp1
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have hEvCap':exc2.card+3*count f.k 3<=285944:=by rw[<- h3eq];exact evCap
  have hRegLo:2097152-244500-285944<=(regular f).card:=by omega
  obtain ⟨hsr,hcr,hWle⟩:=usE f.WF (regular f).card (three f).card wfLo wfHi hRegLo
  have hrt:q*23743<=T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*23738<=T-H+1:=by rcases hq with rfl | rfl<;>omega
  have hloc (i:I):
    uc6 q T H (ucC f i) (f.k i) =
     (Fintype.card (Seeds (ucC f i) 4263 q T):ℤ) -
      Fintype.card (Seeds (ucC f i-f.k i) 4262 q (T-H)):=by
   have hd:ucC f i<=9763:=by unfold ucC;split_ifs<;>omega
   have hr1:q*(4263+2*ucC f i)<=T+1:=by rcases hq with rfl | rfl<;>omega
   have hr2:q*(4262+2*(ucC f i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (ucC f i) (f.k i)
    rcases hq with rfl | rfl<;>omega
   have a:=udb (ucC f i) 4263 q T hr1
   have b:=udb (ucC f i-f.k i) 4262 q (T-H) hr2
   unfold uc6;zify [hT] at a b;linarith only[a,b]
  have hlow:=(uki wY W 4263 q T 23743 (by decide) hsr).1
  have hhigh:=(uki wY (W-f.WF) 4262 q (T-H) 23738 (by decide) hcr).2
  have hse:=un8 W q T hsr hrt
  have hce:=un5 W f.WF q T H hWle hT hcr hrc
  let R:= ↥(regular f)
  have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):ucC f r.val=8404:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[ucC,hr,r.property]
  have hTestsSum:
    (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 4263 433 23743 (T+4263*H))) =
     (regular f).card*(feeRows 8404 4263 433 23743*(T+4263*H+1)):=by
   exact uAE9 8404 4263 433 23743 (T+4263*H) (by decide)
    (by decide) _ (fun r:R=> ucC f r.val) hRcard hRdepth
  have hsurp:
    (∑ i:I,Fintype.card (Seeds (ucC f i) 4263 q T)) +
     (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 4263 433 23743 (T+4263*H))) +
     Fintype.card (TotalSlots wY (W-wdeg wY f.F) 4262 q (T-mixed q f.F) (23743-5)) <
    Fintype.card (TotalSlots wY W 4263 q T 23743) +
     (∑ i:I,Fintype.card (Seeds (ucC f i-f.k i) 4262 q (T-H))):=by
   rw[hTestsSum,f.fw]
   have hlin:
     (linearDimension wY (W-f.WF) 4262 q (T-H) 23738 2:ℤ) +
      2*((∑ i:I,uc6 q T H (ucC f i) (f.k i)) +
      ((regular f).card:ℤ)*(feeRows 8404 4263 433 23743:ℤ)*((T:ℤ)+4263*H+1)) <
     (linearDimension wY W 4263 q T 23743 1:ℤ):=by
    rw[un7 f T H kcap]
    change (linearDimension 1048575 (W-f.WF) 4262 q (T-H) 23738 2:ℤ)+_ <
     (linearDimension 1048575 W 4263 q T 23743 1:ℤ)
    rw[hse,hce]
    unfold ueB at hpos
    dsimp only[T,H,W,exc2] at hpos ⊢
    linarith only[hpos]
   simp only[hloc,Finset.sum_sub_distrib,<- Nat.cast_sum] at hlin
   have hcast:(((regular f).card*(feeRows 8404 4263 433 23743*(T+4263*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(feeRows 8404 4263 433 23743:ℤ)*((T:ℤ)+4263*H+1):=by
    push_cast;ring
   have h1:2*(Fintype.card (TotalSlots wY (W-f.WF) 4262 q (T-H) 23738):ℤ)<=
     (linearDimension wY (W-f.WF) 4262 q (T-H) 23738 2:ℤ):=by exact_mod_cast hhigh
   have h2:(linearDimension wY W 4263 q T 23743 1:ℤ)<=
     2*(Fintype.card (TotalSlots wY W 4263 q T 23743):ℤ):=by exact_mod_cast hlow
   zify at *; linarith only[hlin,hcast,h1,h2]
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=usG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=4263) (q:=q) (T:=T) (H:=H) (J:=23743)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (ucC f) (ufg f)
   (Subtype.val:R->I) (fun _=> 433) (regular f) 433
   (fun i hi=> ⟨⟨i,hi⟩,rfl,rfl⟩)
   (fun i hi=> by
    by_cases hr:i∈regular f
    .exact ⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
    .exact (hi (by simp[ufg,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=> (Finset.mem_filter.mp r.property).2.1)
   (fun r=> (Finset.mem_filter.mp r.property).2.2) hsurp
  have hEcard:E.card<=2097152*(42*q):=by
   have hRle:Fintype.card R<=2097152:=by
    rw[hRcard];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
   exact exc.trans (Nat.mul_le_mul hRle height)
  have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree<=436344758*q:=by
   intro j a
   have:T+4263*H<=436344758*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have hWmax:ubm Q wY<=43582673424:=by
   have h1:ubm Q wY+866*(regular f).card <=
     W+4263*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   exact usF f.WF (regular f).card (three f).card (ubm Q wY) wfLo wfHi vCap h1
  have hRoot: ∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (van z hz)
    (fun i=> by rw[udz];exact agree z hz i)
    (un6 f kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (gapLo z hz))
  have hDef: ∀ z∈S,(ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(7971:ℤ)*((Az z).card-(A6430:ℤ))<=350120190:=by
   intro z hz
   have hsite (i:I):
     (15942:ℤ)+4263*ucU.charge (f.k i) +
      (if i∈three f then (3584:ℤ) else 0) <=
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have o:=ord i;have hk:=kcap i
    have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
    unfold resultantOrder ucC at o;unfold ucU.charge
    rw[min_eq_left hk]
    interval_cases h:f.k i
    .have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
    .have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
    .by_cases hr:i∈regular f<;>simp[h,hr,three] at o ⊢<;>omega
    .have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
   have hsumL:=Finset.sum_le_sum (fun i (_:i∈Az z)=> hsite i)
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (forced z hz),
    Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at hsumL
   simp only[nsmul_eq_mul] at hsumL
   have hcg:=urQ f kcap (Az z)
   have hgg:=gapHi z hz
   rw[<- hcg] at hgg
   have hfl:wY-1<=f.WF:=f.lower
   have hintW:(ubm Q wY:ℤ)+866*((regular f).card:ℤ) <=
     (15942*A6430-1+866*((regular f).card:ℤ) +
      0*(235920-((f.WF-5242874:ℕ):ℤ))+3584*((three f).card:ℤ)) +
     4263*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub hfl] at this
    rw[hWint,<- h3eq,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   have hce:(∑ i∈Az z,ucU.charge (f.k i)) = ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
    Finset.sum_congr rfl fun i _=>by unfold ucU.charge;rw[min_eq_left (kcap i)]
   rw[hce] at hsumL
   push_cast at hsumL hgg ⊢
   change _<=(350120190:ℤ)
   dsimp only[A6430] at hintW ⊢
   linarith only[hintW,hsumL,hgg]
  exact ⟨Q,E,qn,qd.trans (by decide),hEcard,hSeed,hWmax,hRoot,hDef⟩
 .right
  exact usD q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card h3 vCap hpass
end uAZF
end ProximityPrize.SubmissionBinaryLower.ueX
namespace ProximityPrize.SubmissionBinaryLower.ueX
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
set_option maxHeartbeats 1950000
set_option maxRecDepth 16500
private theorem kSize9 {R:Type} [Fintype R] (m s b J T:ℕ)
  (lo:2*m<=J+s) (hi:b<=m) (n:ℕ) (g:R->ℕ)
  (cnt:Fintype.card R=n) (eq: ∀j,g j=m):
  (∑j,Fintype.card (ubo.Tests (g j) s b J T)) =
  n*(feeRows m s b J*(T+1)):=by
 simp only[eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,cnt,
  ubo.card_tests m s b J T lo hi]
 rfl
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
namespace uAZK9
private theorem uow:
  affineMoments 1048575 4286 22825 4287 =
   ![9191328,26262687872,0,27538384804038464,88529022548782652144,0,0,0]:=
 uel' (by decide +kernel)
private theorem uox:
  affineMoments 1048575 4286 22825 22825 =
   ![88654465,1103425246110,0,1157023944038810190,17785486366427127926145,0,0,0]:=udB_m uow (by decide +kernel)
private theorem uoy:
  moments 1048575 4286 22825 =
   (88654465,1103425246110,1157023944038810190,17785486366427127926145):=by
 rw[uj1,uox];rfl
private theorem uot:
  affineMoments 1048575 4285 22820 4286 =
   ![9187041,26244313790,0,27519118210192355,88446445927558228970,0,0,0]:=
 uel' (by decide +kernel)
private theorem uou:
  affineMoments 1048575 4285 22820 22820 =
   ![88614498,1102684929416,0,1156247666586753230,17769655312496956358735,0,0,0]:=udB_m uot (by decide +kernel)
private theorem uov:
  moments 1048575 4285 22820 =
   (88614498,1102684929416,1156247666586753230,17769655312496956358735):=by
 rw[uj1,uou];rfl
private theorem uym:
  rankKerD 7644 4286=193392531361/\localMoment 7644 4286=1290485264838889:=
 ubt.ubs' (by decide +kernel)
private theorem uyn:
  rankKerD 7644 4285=193357672410/\localMoment 7644 4285=1290174356077005:=
 ubt.ubs' (by decide +kernel)
private theorem uyo:
  rankKerD 7643 4285=193301338441/\localMoment 7643 4285=1289673602572718:=
 ubt.ubs' (by decide +kernel)
private theorem uyp:
  rankKerD 7642 4285=193245013043/\localMoment 7642 4285=1289172980084737:=
 ubt.ubs' (by decide +kernel)
private theorem uyq:
  rankKerD 8077 4286=218595431457/\localMoment 8077 4286=1519909027171798:=
 ubt.ubs' (by decide +kernel)
private theorem uyr:
  rankKerD 8075 4285=218435538865/\localMoment 8075 4285=1518426545033630:=
 ubt.ubs' (by decide +kernel)
private theorem uyk:
  rankKerD 9372 4286=303563468737/\localMoment 9372 4286=2366524943876713:=
 ubt.ubs' (by decide +kernel)
private theorem uyl:
  rankKerD 9369 4285=303293202360/\localMoment 9369 4285=2363705211323280:=
 ubt.ubs' (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1285,10761791440,254,117,428048,13195771128,(if q=1 then 23955465416 else 41314175308),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 7644 39968 42710965729 352009180 q (449736799*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
noncomputable def ufJ {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 15288*A6430+866*(regular f).card+0*235920+3456*(three f).card -
  0*(f.WF-5242874)-1
noncomputable def ucC {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if f.k i=0 then 7644
 else if f.k i=1 then 7644
 else if f.k i=2 then (if i∈regular f then 8077 else 7644)
 else 9372
noncomputable def ufg {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 433 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (rankKerD m 4286:ℤ)*(T+1)-q*localMoment m 4286 -
  ((rankKerD (m-k) 4285:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 4285)
def uhE (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 7644 0 +
 (n₁:ℤ)*uc6 q T H 7644 1 +
 (nₑ:ℤ)*uc6 q T H 7644 2 +
 (nᵣ:ℤ)*uc6 q T H 8077 2 +
 (n₃:ℤ)*uc6 q T H 9372 3
def ueB (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 let T:=449556787*q
 ((W+1)*(((T:ℤ)+1)*88654465-q*1103425246110) -
  (((T:ℤ)+1)*1157023944038810190-q*17785486366427127926145)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*88614498-q*1102684929416) -
  (((T:ℤ)-H+1)*1156247666586753230-q*17769655312496956358735)) -
 2*(uhE q T H n₀ n₁ n₃ nᵣ nₑ +
  (nᵣ:ℤ)*(feeRows 8077 4286 433 22824:ℤ)*((T:ℤ)+4286*H+1))
def ug6 (q:ℕ) (upper:Bool) (t n₀ n₁ n₃ nₑ:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -12638175712287704655918+39836146406183008*t+101291864300770828*n₀+50642229489916258*n₁-48268229873393738*n₃+300719488972*nₑ
  else
   -12638176404692567804910+39836142684374092*t+101292523190706280*n₀+50642893111905106*n₁-48263942996360390*n₃+969072811252*nₑ
 else
  if upper=false then
   -25276351396466868529998+79672292723751518*t+202583728376222922*n₀+101284458867181720*n₁-96536459639417310*n₃+601438977944*nₑ
  else
   -25276352781276594827982+79672285280133686*t+202585046156093826*n₀+101285786111159416*n₁-96527885885350614*n₃+1938145622504*nₑ
theorem unk (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
  (t:ℤ) (n₀ n₁ n₃ nᵣ nₑ:ℕ) (partition:n₀+n₁+n₃+nᵣ+nₑ=2097152):
  ueB q (15288*A6430-1+866*(nᵣ:ℤ)+0*(235920-t)+3456*(n₃:ℤ))
   (t+5242874) ((if upper then 42 else 0)*q) n₀ n₁ n₃ nᵣ nₑ =
  ug6 q upper t n₀ n₁ n₃ nₑ:=by
 have part:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases hq with rfl | rfl<;>cases upper <;>
  norm_num[ueB,ug6,uhE,uc6,feeRows,A6430,
   uym.1,uym.2,uyn.1,uyn.2,
   uyo.1,uyo.2,uyp.1,uyp.2,
   uyq.1,uyq.2,uyr.1,uyr.2,
   uyk.1,uyk.2,uyl.1,uyl.2,part] <;>
  ring
private theorem usC (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ)
  (hp:0<q) (hi:H<=42*q)
  (p0:0<ueB q W WF 0 n₀ n₁ n₃ nᵣ nₑ)
  (p1:0<ueB q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ):
  0<ueB q W WF H n₀ n₁ n₃ nᵣ nₑ:=by
 have eq:(42*(q:ℤ))*ueB q W WF H n₀ n₁ n₃ nᵣ nₑ =
   ((42*(q:ℤ))-H)*ueB q W WF 0 n₀ n₁ n₃ nᵣ nₑ +
   (H:ℤ)*ueB q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ:=by
  unfold ueB uhE uc6
  push_cast;ring
 by_contra! hle
 have hL:42*(q:ℤ)*ueB q W WF H n₀ n₁ n₃ nᵣ nₑ<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0<=(H:ℤ):=Int.natCast_nonneg H
 have h2:0<=42*(q:ℤ)-H:=by omega
 rcases (show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with a | a
 .have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 .have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
def ulO (q:ℕ) (t n₀ n₁ n₃ nₑ:ℤ):Prop:=
 0<ug6 q false t n₀ n₁ n₃ nₑ /\
 0<ug6 q true t n₀ n₁ n₃ nₑ
theorem usD (q:ℕ) (hq:q=1\/q=2)
  (t n₀ n₁ n₃ nₑ:ℕ) (h3:n₃<=t) (hv:n₃<=95315) (hfail: ¬ulO q t n₀ n₁ n₃ nₑ):
  10000*t+12712*(2*n₀+n₁)<=3172541000+12117*n₃:=by
 unfold ulO at hfail
 push Not at hfail
 by_cases h0:0<ug6 q false t n₀ n₁ n₃ nₑ
 .have h1:=hfail h0
  rcases hq with rfl | rfl<;>unfold ug6 at h1<;>omega
 .have h1:ug6 q false t n₀ n₁ n₃ nₑ<=0:=le_of_not_gt h0
  rcases hq with rfl | rfl<;>unfold ug6 at h1<;>omega
def uj2 (u₀ u₁:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=39968 /\
  E.card<=2097152*(42*q) /\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=449736799*q) /\
  ubm Q wY<=42710965729 /\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0) /\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(7644:ℤ)*((Az z).card-(A6430:ℤ))<=352009180)
private theorem un8 (W q T:ℕ) (h:1048575*22824<=W) (r:q*22824<=T+1):
  (linearDimension 1048575 W 4286 q T 22824 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*88654465-q*1103425246110) -
    (((T:ℤ)+1)*1157023944038810190-q*17785486366427127926145):=by
 have ss:=ulF 1048575 W 4286 q T 22824 1 (by decide) (by decide) h r
 dsimp only at ss;rw[uoy] at ss;dsimp only at ss;zify at ss;linear_combination ss
private theorem un5 (W WF q T H:ℕ) (hW:WF<=W) (hT:H<=T)
  (h:1048575*22819<=W-WF) (r:q*22819<=T-H+1):
  (linearDimension 1048575 (W-WF) 4285 q (T-H) 22819 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*88614498-q*1102684929416) -
    (((T:ℤ)-H+1)*1156247666586753230-q*17769655312496956358735):=by
 have cs:=ulF 1048575 (W-WF) 4285 q (T-H) 22819 2 (by decide) (by decide) h r
 dsimp only at cs;rw[uov] at cs;dsimp only at cs;zify [hW,hT] at cs;linear_combination cs
private theorem usG
  {K':Type} [Field K'] [CharP K' 2]
  {I' R':Type*} [Fintype I'] [DecidableEq I'] [Fintype R']
  {w W WF s q T H J:ℕ} (hw:1<w) (hs:1<=s) (hH:H<=T)
  (x:I' ↪ K') (y:I'->K'[X]) (hy: ∀ i,(y i).natDegree<=q)
  (k m b:I'->ℕ) (reg:R'->I') (br:R'->ℕ)
  (R₀:Finset I') (extra:ℕ)
  (cover: ∀ i∈R₀,∃ r,reg r=i/\br r=extra)
  (marks: ∀ i,b i≠0 -> ∃ r,reg r=i/\br r=b i)
  (fc:KerDIdx w WF 1->K'[X]) (F:ContactPoly (Polynomial K'))
  (heq:F = ∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (fweight:wdeg w F<=WF) (hwf:w-1<=WF)
  (hirrK:Irreducible (liftCRat F)) (total:totalDegree F=5)
  (quartic:(F.coeff 1).natDegree=4) (fdeg: ∀ j,(F.coeff j).natDegree<=5)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (exactOrd: ∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) fc) a b≠0)
  (kreg: ∀ r,k (reg r)=2) (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (surplus:(∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:BiPoly (Polynomial K')) (E:Finset K'),Q≠0/\Q.natDegree<=J+4*s /\
   E.card<=Fintype.card R'*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H) /\
   ubm Q w+2*extra*R₀.card<=W+s*(WF-(w-1)) /\
   (∀ i,resultantOrder (m i) (k i) s<=lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0)) /\
   ∀ z ∉ E,∀ (P:K'[X]) (Az:Finset I'),P.natDegree<=w->evalContact (ubu F z) P=0 ->
    (∀ i,i∈Az↔P.eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈Az then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 let JB:=W/(w-1)
 have exRows:Fintype.card (ExceptionalRows Empty s JB T H Empty.elim)=0:=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
 have exCols:Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
 have hae:
   (∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (ExceptionalRows Empty s JB T H Empty.elim) +
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H))) +
    Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim):=by
  rw[exRows,exCols,add_zero,add_zero];exact surplus
 obtain ⟨u,v,n,td,pr,re,_⟩:=interpolate hw hs hH (le_refl JB) x y hy k m reg
  (Empty.elim:Empty->I') br Empty.elim fc F heq height hirr slope inv hirrK total fdeg ord exactOrd
  Empty.elim Empty.elim Empty.elim (fun x=> x.elim) (fun x=> x.elim)
  (fun x=> x.elim) (fun x=> x.elim) hae
 have deg:=udj.uq4 F (source q T u) s J (fdeg 0) quartic.le td
 exact urR hw hs x y reg (Empty.elim:Empty->I')
  R₀ extra k m b br Empty.elim Empty.elim cover (fun i hi=> Or.inl (marks i hi))
  fc F heq height hirr slope inv fweight hwf quartic ord kreg regF
  u v n deg pr re Empty.elim (fun x=> x.elim) (fun x=> x.elim)
private theorem un7 {u₀ u₁:I->K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
  (∑ i:I,uc6 q T H (ucC f i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card
    (Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f).card:=by
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   uc6 q T H (ucC f i) (f.k i) =
    (if i∈s0 then uc6 q T H 7644 0 else 0) +
    (if i∈s1 then uc6 q T H 7644 1 else 0) +
    (if i∈s2e then uc6 q T H 7644 2 else 0) +
    (if i∈s2r then uc6 q T H 8077 2 else 0) +
    (if i∈s3 then uc6 q T H 9372 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  .have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC]
  .have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC]
  .by_cases hr:i∈regular f<;>simp[s0,s1,s2e,s2r,s3,hki,hr,ucC]
  .have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC]
 simp only[hpart,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private theorem urQ {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i<=3) (Az:Finset I):
  (f.WF:ℤ)-1048574 - ∑ i∈Az,(2*(f.k i:ℤ)-1)=G_val f.WF f.k Az:=by
 have hsum:(∑ i∈Az,(2*(f.k i:ℤ)-1)) =
   (((Az.filter fun i=> f.k i=1).card+3*(Az.filter fun i=> f.k i=2).card +
    5*(Az.filter fun i=> 3<=f.k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> f.k i=0).card:ℤ):=by
  have term (i:I):(2*(f.k i:ℤ)-1)=(if f.k i=1 then (1:ℤ) else 0) +
    (if f.k i=2 then 3 else 0)+(if 3<=f.k i then 5 else 0) -
    (if f.k i=0 then 1 else 0):=by
   have hk:=kcap i;interval_cases f.k i<;>norm_num
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold G_val;rw[hsum,show ((wY-1:ℕ):ℤ)=1048574 by decide];ring
private theorem un6 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i<=3) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5669469)
  (Az:Finset I) (many:A6430<=Az.card) (forced:three f ⊆ Az)
  (gapLo:0<=G_val f.WF f.k Az):
  ufJ f < ∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:=by
 have hsite (i:I):
   (if i∈Az then 2*ucC f i else 2*ufg f i) =
    (if i∈Az then 15288 else 0)+(if i∈regular f then 866 else 0) +
    (if i∈three f then 3456 else 0):=by
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  by_cases hA:i∈Az
  .interval_cases hki:f.k i
   .have nr:=notreg (by decide);simp[hA,hki,nr,three,ucC]
   .have nr:=notreg (by decide);simp[hA,hki,nr,three,ucC]
   .by_cases hr:i∈regular f<;>simp[hA,hki,hr,three,ucC]
   .have nr:=notreg (by decide);simp[hA,hki,nr,three,ucC]
  .have nt:i ∉ three f:=fun ht=> hA (forced ht)
   by_cases hr:i∈regular f<;>simp[hA,hr,nt,ufg]
 have hsum:((∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ) =
   15288*(Az.card:ℤ)+866*((regular f).card:ℤ)+3456*((three f).card:ℤ):=by
  simp only[hsite,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,
   Finset.sum_const,smul_eq_mul];push_cast;ring
 have hW:(ufJ f:ℤ) =
   15288*A6430-1+866*((regular f).card:ℤ)+3456*((three f).card:ℤ):=by
  unfold ufJ A6430;omega
 apply Int.ofNat_lt.mp;rw[hsum,hW]
 have hA:(1476740:ℤ)<=(Az.card:ℤ):=by exact_mod_cast many
 have hA6430:(A6430:ℤ)=1476740:=rfl
 rw[hA6430];omega
private theorem usE (wf nr n₃:ℕ) (hwfLo:5242874<=wf) (hwfHi:wf<=5669469)
  (hnr:2097152-244500-285944<=nr):
  let W:=15288*1476740+866*nr+0*235920+3456*n₃-0*(wf-5242874)-1
  1048575*22824<=W/\1048575*22819<=W-wf/\wf<=W:=by
 dsimp only;omega
private theorem usF (wf nr n₃ Wq:ℕ) (hwfLo:5242874<=wf) (hwfHi:wf<=5669469)
  (hn₃:n₃<=95315)
  (hwt:Wq+866*nr <=
   (15288*1476740+866*nr+0*235920+3456*n₃-0*(wf-5242874)-1) +
    4286*(wf-1048574)):
  Wq<=42710965729:=by
 omega
theorem usB {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5669469)
  (height:mixed q f.F<=42*q) (kcap: ∀ i,f.k i<=3)
  (h3:count f.k 3<=f.WF-5242874)
  (pCap:count f.k 0+count f.k 1<=244500+2*count f.k 3)
  (evCap:(Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f).card +
   3*(three f).card<=285944)
  (vCap:(three f).card<=95315)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<=wY)
  (van: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (many: ∀ z∈S,A6430<=(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced: ∀ z∈S,three f ⊆ Az z)
  (gapLo: ∀ z∈S,0<=G_val f.WF f.k (Az z))
  (gapHi: ∀ z∈S,G_val f.WF f.k (Az z)<=82130):
  uj2 u₀ u₁ q S P Az \/
   (10000*(f.WF-5242874)+12712*(2*count f.k 0+count f.k 1)<=3172541000+12117*count f.k 3):=by
 let exc2:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
 have h3eq:(three f).card=count f.k 3:=rfl
 have hpart:count f.k 0+count f.k 1+count f.k 3+(regular f).card+exc2.card=2097152:=by
  have hp: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
   intro i;have hk:=kcap i
   have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   .simp[notreg (by decide)]
   .simp[notreg (by decide)]
   .by_cases hr:i∈regular f<;>simp[hr]
   .simp[notreg (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=> hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at hs
  have hreg:(Finset.univ.filter fun i:I=> i∈regular f)=regular f:=by ext i;simp
  rw[hreg] at hs;exact hs
 by_cases hpass:ulO q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card
 .left
  let H:=mixed q f.F
  let T:=449556787*q
  let W:=ufJ f
  have hWint:(W:ℤ) =
    15288*A6430-1+866*((regular f).card:ℤ) +
    0*(235920-((f.WF-5242874:ℕ):ℤ))+3456*(count f.k 3:ℤ):=by
   dsimp only[W,ufJ,A6430];rw[h3eq];omega
  have hWFint:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have hp0:0<ueB q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=by
   have he:=unk q hq false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hpart
   rw[ite_eq_right Bool.false_ne_true,<- hWint,zero_mul,hWFint] at he
   exact he.symm ▸ hpass.1
  have hp1:0<ueB q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=by
   have he:=unk q hq true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hpart
   rw[ite_eq_left rfl,<- hWint,hWFint] at he
   exact he.symm ▸ hpass.2
  have hpos:0<ueB q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=
   usC q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card
    (by rcases hq with rfl | rfl<;>decide) height hp0 hp1
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have hEvCap':exc2.card+3*count f.k 3<=285944:=by rw[<- h3eq];exact evCap
  have hRegLo:2097152-244500-285944<=(regular f).card:=by omega
  obtain ⟨hsr,hcr,hWle⟩:=usE f.WF (regular f).card (three f).card wfLo wfHi hRegLo
  have hrt:q*22824<=T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*22819<=T-H+1:=by rcases hq with rfl | rfl<;>omega
  have hloc (i:I):
    uc6 q T H (ucC f i) (f.k i) =
     (Fintype.card (Seeds (ucC f i) 4286 q T):ℤ) -
      Fintype.card (Seeds (ucC f i-f.k i) 4285 q (T-H)):=by
   have hd:ucC f i<=9372:=by unfold ucC;split_ifs<;>omega
   have hr1:q*(4286+2*ucC f i)<=T+1:=by rcases hq with rfl | rfl<;>omega
   have hr2:q*(4285+2*(ucC f i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (ucC f i) (f.k i)
    rcases hq with rfl | rfl<;>omega
   have a:=udb (ucC f i) 4286 q T hr1
   have b:=udb (ucC f i-f.k i) 4285 q (T-H) hr2
   unfold uc6;zify [hT] at a b;linarith only[a,b]
  have hlow:=(uki wY W 4286 q T 22824 (by decide) hsr).1
  have hhigh:=(uki wY (W-f.WF) 4285 q (T-H) 22819 (by decide) hcr).2
  have hse:=un8 W q T hsr hrt
  have hce:=un5 W f.WF q T H hWle hT hcr hrc
  let R:= ↥(regular f)
  have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):ucC f r.val=8077:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[ucC,hr,r.property]
  have hTestsSum:
    (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 4286 433 22824 (T+4286*H))) =
     (regular f).card*(feeRows 8077 4286 433 22824*(T+4286*H+1)):=by
   exact kSize9 8077 4286 433 22824 (T+4286*H) (by decide)
    (by decide) _ (fun r:R=> ucC f r.val) hRcard hRdepth
  have hsurp:
    (∑ i:I,Fintype.card (Seeds (ucC f i) 4286 q T)) +
     (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 4286 433 22824 (T+4286*H))) +
     Fintype.card (TotalSlots wY (W-wdeg wY f.F) 4285 q (T-mixed q f.F) (22824-5)) <
    Fintype.card (TotalSlots wY W 4286 q T 22824) +
     (∑ i:I,Fintype.card (Seeds (ucC f i-f.k i) 4285 q (T-H))):=by
   rw[hTestsSum,f.fw]
   have hlin:
     (linearDimension wY (W-f.WF) 4285 q (T-H) 22819 2:ℤ) +
      2*((∑ i:I,uc6 q T H (ucC f i) (f.k i)) +
      ((regular f).card:ℤ)*(feeRows 8077 4286 433 22824:ℤ)*((T:ℤ)+4286*H+1)) <
     (linearDimension wY W 4286 q T 22824 1:ℤ):=by
    rw[un7 f T H kcap]
    change (linearDimension 1048575 (W-f.WF) 4285 q (T-H) 22819 2:ℤ)+_ <
     (linearDimension 1048575 W 4286 q T 22824 1:ℤ)
    rw[hse,hce]
    unfold ueB at hpos
    dsimp only[T,H,W,exc2] at hpos ⊢
    linarith only[hpos]
   simp only[hloc,Finset.sum_sub_distrib,<- Nat.cast_sum] at hlin
   have hcast:(((regular f).card*(feeRows 8077 4286 433 22824*(T+4286*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(feeRows 8077 4286 433 22824:ℤ)*((T:ℤ)+4286*H+1):=by
    push_cast;ring
   have h1:2*(Fintype.card (TotalSlots wY (W-f.WF) 4285 q (T-H) 22819):ℤ)<=
     (linearDimension wY (W-f.WF) 4285 q (T-H) 22819 2:ℤ):=by exact_mod_cast hhigh
   have h2:(linearDimension wY W 4286 q T 22824 1:ℤ)<=
     2*(Fintype.card (TotalSlots wY W 4286 q T 22824):ℤ):=by exact_mod_cast hlow
   zify at *; linarith only[hlin,hcast,h1,h2]
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=usG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=4286) (q:=q) (T:=T) (H:=H) (J:=22824)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (ucC f) (ufg f)
   (Subtype.val:R->I) (fun _=> 433) (regular f) 433
   (fun i hi=> ⟨⟨i,hi⟩,rfl,rfl⟩)
   (fun i hi=> by
    by_cases hr:i∈regular f
    .exact ⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
    .exact (hi (by simp[ufg,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=> (Finset.mem_filter.mp r.property).2.1)
   (fun r=> (Finset.mem_filter.mp r.property).2.2) hsurp
  have hEcard:E.card<=2097152*(42*q):=by
   have hRle:Fintype.card R<=2097152:=by
    rw[hRcard];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
   exact exc.trans (Nat.mul_le_mul hRle height)
  have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree<=449736799*q:=by
   intro j a
   have:T+4286*H<=449736799*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have hWmax:ubm Q wY<=42710965729:=by
   have h1:ubm Q wY+866*(regular f).card <=
     W+4286*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   exact usF f.WF (regular f).card (three f).card (ubm Q wY) wfLo wfHi vCap h1
  have hRoot: ∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (van z hz)
    (fun i=> by rw[udz];exact agree z hz i)
    (un6 f kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (gapLo z hz))
  have hDef: ∀ z∈S,(ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(7644:ℤ)*((Az z).card-(A6430:ℤ))<=352009180:=by
   intro z hz
   have hsite (i:I):
     (15288:ℤ)+4286*ucU.charge (f.k i) +
      (if i∈three f then (3456:ℤ) else 0) <=
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have o:=ord i;have hk:=kcap i
    have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
    unfold resultantOrder ucC at o;unfold ucU.charge
    rw[min_eq_left hk]
    interval_cases h:f.k i
    .have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
    .have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
    .by_cases hr:i∈regular f<;>simp[h,hr,three] at o ⊢<;>omega
    .have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
   have hsumL:=Finset.sum_le_sum (fun i (_:i∈Az z)=> hsite i)
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (forced z hz),
    Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at hsumL
   simp only[nsmul_eq_mul] at hsumL
   have hcg:=urQ f kcap (Az z)
   have hgg:=gapHi z hz
   rw[<- hcg] at hgg
   have hfl:wY-1<=f.WF:=f.lower
   have hintW:(ubm Q wY:ℤ)+866*((regular f).card:ℤ) <=
     (15288*A6430-1+866*((regular f).card:ℤ) +
      0*(235920-((f.WF-5242874:ℕ):ℤ))+3456*((three f).card:ℤ)) +
     4286*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub hfl] at this
    rw[hWint,<- h3eq,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   have hce:(∑ i∈Az z,ucU.charge (f.k i)) = ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
    Finset.sum_congr rfl fun i _=>by unfold ucU.charge;rw[min_eq_left (kcap i)]
   rw[hce] at hsumL
   push_cast at hsumL hgg ⊢
   change _<=(352009180:ℤ)
   dsimp only[A6430] at hintW ⊢
   linarith only[hintW,hsumL,hgg]
  exact ⟨Q,E,qn,qd.trans (by decide),hEcard,hSeed,hWmax,hRoot,hDef⟩
 .right
  exact usD q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card h3 vCap hpass
end uAZK9
end ProximityPrize.SubmissionBinaryLower.ueX
