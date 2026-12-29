import ProximityPrize.SubmissionBinaryLower.GateShort41
set_option Elab.async false
set_option linter.all false
noncomputable section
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
private theorem VxS {R:Type} [Fintype R] (m s b J T:ℕ)
 (lo:2*m<=J+s) (hi:b<=m) (n:ℕ) (g:R->ℕ)
 (cnt:Fintype.card R=n) (eq: ∀j,g j=m):
 (∑j,Fintype.card (ubo.Tests (g j) s b J T))=
 n*(feeRows m s b J*(T+1)):=by
 simp only[eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,cnt,
  ubo.card_tests m s b J T lo hi]
 rfl
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
namespace uAYt
private theorem uox0:affineMoments 1048575 3847 22609 3848=![7405476,18992577448,0,0x46c0b5186e6684,0x31d7d1936e06080d6,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uox1:affineMoments 1048575 3847 22609 22608=![79584576,973741627388,0,0xe2b775c3ffa7ecc,0x34951338702580a3372,0,0,0]:=by
 apply udB 1048575 3847 22609 3848 9380 0 3847 0 3848 0 0 (by decide) _ _ uox0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uox:affineMoments 1048575 3847 22609 22609=![79588423,973828600364,0,0xe2bca4ddd5a8307,0x3496dd0809c877fcde2,0,0,0]:=by
 rw[show (22609:ℕ)=22608+1 by decide,momentsNext,uox1]
 decide +kernel
private theorem uoy:moments 1048575 3847 22609=
 (79588423,973828600364,0xe2bca4ddd5a8307,0x3496dd0809c877fcde2):=by
 rw[uj1,uox];rfl
private theorem uou0:affineMoments 1048575 3846 22604 3847=![7401628,18977774192,0,0x46b29706413858,0x31ca8f353bb6fa9a2,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uou1:affineMoments 1048575 3846 22604 22603=![79546582,973058723054,0,0xe28ec17be503712,0x3488a6b9eec1b760190,0,0,0]:=by
 apply udB 1048575 3846 22604 3847 9378 0 3846 0 3847 0 0 (by decide) _ _ uou0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uou:affineMoments 1048575 3846 22604 22604=![79550428,973145654192,0,0xe293eff24d0edc1,0x348a70373f361f7aed5,0,0,0]:=by
 rw[show (22604:ℕ)=22603+1 by decide,momentsNext,uou1]
 decide +kernel
private theorem uov:moments 1048575 3846 22604=
 (79550428,973145654192,0xe293eff24d0edc1,0x348a70373f361f7aed5):=by
 rw[uj1,uou];rfl
private theorem loc0:rankKerD 7483 3847=169573170042/\localMoment 7483 3847=1083944257470114:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc1:rankKerD 7483 3846=169538556590/\localMoment 7483 3846=1083655405366962:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc2:rankKerD 7482 3846=169488387652/\localMoment 7482 3846=1083224683777623:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc3:rankKerD 7481 3846=169438226407/\localMoment 7481 3846=1082794077306336:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc4:rankKerD 7995 3847=196275928186/\localMoment 7995 3847=1319999486909090:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc5:rankKerD 7993 3846=196127151335/\localMoment 7993 3846=1318666038641632:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc6:rankKerD 9385 3847=278941687791/\localMoment 9385 3847=2129455906195410:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc7:rankKerD 9382 3846=278687926502/\localMoment 9382 3846=2126863182693423:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1209,14308075839,180,114,428051,12428307092,(if q=1 then 26734285779 else 47255543342),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 7483 37996 40241629219 316608099 q (477508359*q)
  (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
noncomputable def ufJ {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 14966*A6430+1024*(regular f).card+0*235920+3804*(three f).card -
  0*(f.WF-5242874)-1
noncomputable def ucC {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if f.k i=0 then 7483
 else if f.k i=1 then 7483
 else if f.k i=2 then (if i∈regular f then 7995 else 7483)
 else 9385
noncomputable def ufg {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 512 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (rankKerD m 3847:ℤ)*(T+1)-q*localMoment m 3847 -
  ((rankKerD (m-k) 3846:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 3846)
def uhE (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 7483 0 +
 (n₁:ℤ)*uc6 q T H 7483 1 +
 (nₑ:ℤ)*uc6 q T H 7483 2 +
 (nᵣ:ℤ)*uc6 q T H 7995 2 +
 (n₃:ℤ)*uc6 q T H 9385 3
def ueB (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 let T:=477346785*q
 ((W+1)*(((T:ℤ)+1)*79588423-q*973828600364) -
  (((T:ℤ)+1)*1021132176304538375-q*15521624731944799423970)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*79550428-q*973145654192) -
  (((T:ℤ)-H+1)*1020416056131382721-q*15507299612034445323989)) -
 2*(uhE q T H n₀ n₁ n₃ nᵣ nₑ +
  (nᵣ:ℤ)*(feeRows 7995 3847 512 22608:ℤ)*((T:ℤ)+3847*H+1))
def ug6 (q:ℕ) (upper:Bool) (t n₀ n₁ n₃ nₑ:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -12087526645825232040839+37972167985070216*t+95783190932235192*n₀+47888089752747334*n₁-44441477079806910*n₃+332800672768*nₑ
  else
   -12087743639223499336265+37972164643952240*t+95783819233531500*n₀+47888722268234434*n₁-44437307712802506*n₃+969529704448*nₑ
 else
  if upper=false then
   -24175053266331801436428+75944335890590004*t+191566381663810018*n₀+95776179405172178*n₁-88882954066511492*n₃+665601345536*nₑ
  else
   -24175487253128336027280+75944329208354052*t+191567638266402634*n₀+95777444436146378*n₁-88874615332502684*n₃+1939059408896*nₑ
theorem unk (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
 (t:ℤ) (n₀ n₁ n₃ nᵣ nₑ:ℕ) (partition:n₀+n₁+n₃+nᵣ+nₑ=2097152):
 ueB q (14966*A6430-1+1024*(nᵣ:ℤ)+0*(235920-t)+3804*(n₃:ℤ))
  (t+5242874) ((if upper then 42 else 0)*q) n₀ n₁ n₃ nᵣ nₑ=
 ug6 q upper t n₀ n₁ n₃ nₑ:=by
 have part:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases hq with rfl | rfl<;>cases upper <;>
  norm_num[ueB,ug6,uhE,uc6,feeRows,A6430,
   loc0.1,loc0.2,loc1.1,loc1.2,loc2.1,loc2.2,loc3.1,loc3.2,loc4.1,loc4.2,loc5.1,loc5.2,loc6.1,loc6.2,loc7.1,loc7.2,part] <;>ring
private theorem usC (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ)
 (hp:0<q) (hi:H<=42*q)
 (p0:0<ueB q W WF 0 n₀ n₁ n₃ nᵣ nₑ)
 (p1:0<ueB q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ):
 0<ueB q W WF H n₀ n₁ n₃ nᵣ nₑ:=by
 have eq:(42*(q:ℤ))*ueB q W WF H n₀ n₁ n₃ nᵣ nₑ=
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
 ·have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
def ulO (q:ℕ) (t n₀ n₁ n₃ nₑ:ℤ):Prop:=
 0<ug6 q false t n₀ n₁ n₃ nₑ/\
 0<ug6 q true t n₀ n₁ n₃ nₑ
theorem usD (q:ℕ) (hq:q=1\/q=2)
 (t n₀ n₁ n₃ nₑ:ℕ) (h3:n₃<=t) (hv:n₃<=95320) (ht:t<=426756)
 (hfail:¬ulO q t n₀ n₁ n₃ nₑ):
 1000*t+1240*(2*n₀+n₁)<=318374000+1170*n₃:=by
 unfold ulO at hfail
 by_cases h0:0<ug6 q false t n₀ n₁ n₃ nₑ
 ·have h1:ug6 q true t n₀ n₁ n₃ nₑ<=0:=le_of_not_gt (fun h=>hfail ⟨h0,h⟩)
  rcases hq with rfl|rfl<;>unfold ug6 at h1<;>omega
 ·have h1:ug6 q false t n₀ n₁ n₃ nₑ<=0:=le_of_not_gt h0
  rcases hq with rfl|rfl<;>unfold ug6 at h1<;>omega
def uj2 (u₀ u₁:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=37996/\
  E.card<=2097152*(42*q)/\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=477508359*q)/\
  ubm Q wY<=40241629219/\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(7483:ℤ)*((Az z).card-(A6430:ℤ))<=316608099)
private theorem un8 (W q T:ℕ) (h:1048575*22608<=W) (r:q*22608<=T+1):
 (linearDimension 1048575 W 3847 q T 22608 1:ℤ)=
  ((W:ℤ)+1)*(((T:ℤ)+1)*79588423-q*973828600364) -
   (((T:ℤ)+1)*1021132176304538375-q*15521624731944799423970):=by
 have ss:=ulF 1048575 W 3847 q T 22608 1 (by decide) (by decide) h r
 dsimp only at ss;rw[uoy] at ss;dsimp only at ss;zify at ss;linear_combination ss
private theorem un5 (W WF q T H:ℕ) (hW:WF<=W) (hT:H<=T)
 (h:1048575*22603<=W-WF) (r:q*22603<=T-H+1):
 (linearDimension 1048575 (W-WF) 3846 q (T-H) 22603 2:ℤ)=
  ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*79550428-q*973145654192) -
   (((T:ℤ)-H+1)*1020416056131382721-q*15507299612034445323989):=by
 have cs:=ulF 1048575 (W-WF) 3846 q (T-H) 22603 2 (by decide) (by decide) h r
 dsimp only at cs;rw[uov] at cs;dsimp only at cs;zify [hW,hT] at cs;linear_combination cs
private theorem usG
 {K':Type} [Field K'] [CharP K' 2]
 {I' R':Type*} [Fintype I'] [DecidableEq I'] [Fintype R']
 {w W WF s q T H J:ℕ} (hw:1<w) (hs:1<=s) (hH:H<=T)
 (x:I' ↪ K') (y:I'->K'[X]) (hy: ∀ i,(y i).natDegree<=q)
 (k m b:I'->ℕ) (reg:R'->I') (br:R'->ℕ)
 (R₀:Finset I') (extra:ℕ)
 (cover: ∀ i∈R₀,∃ r,reg r=i/\br r=extra)
 (marks: ∀ i,b i≠0->∃ r,reg r=i/\br r=b i)
 (fc:KerDIdx w WF 1->K'[X]) (F:ContactPoly (Polynomial K'))
 (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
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
 ∃ (Q:BiPoly (Polynomial K')) (E:Finset K'),Q≠0/\Q.natDegree<=J+4*s/\
  E.card<=Fintype.card R'*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H)/\
  ubm Q w+2*extra*R₀.card<=W+s*(WF-(w-1))/\
  (∀ i,resultantOrder (m i) (k i) s<=lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0))/\
  ∀ z ∉ E,∀ (P:K'[X]) (Az:Finset I'),P.natDegree<=w->evalContact (ubu F z) P=0->
   (∀ i,i∈Az↔P.eval (x i)=(y i).eval z)->
   W<(∑ i,if i∈Az then 2*m i else 2*b i)->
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
  Empty.elim Empty.elim Empty.elim (fun x=>x.elim) (fun x=>x.elim)
  (fun x=>x.elim) (fun x=>x.elim) hae
 have deg:=udj.uq4 F (source q T u) s J (fdeg 0) quartic.le td
 exact urR hw hs x y reg (Empty.elim:Empty->I')
  R₀ extra k m b br Empty.elim Empty.elim cover (fun i hi=>Or.inl (marks i hi))
  fc F heq height hirr slope inv fweight hwf quartic ord kreg regF
  u v n deg pr re Empty.elim (fun x=>x.elim) (fun x=>x.elim)
private theorem un7 {u₀ u₁:I->K} {q:ℕ}
 (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
 (∑ i:I,uc6 q T H (ucC f i) (f.k i))=
  uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card
   (Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card:=by
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have hpart: ∀ i:I,
  uc6 q T H (ucC f i) (f.k i)=
   (if i∈s0 then uc6 q T H 7483 0 else 0) +
   (if i∈s1 then uc6 q T H 7483 1 else 0) +
   (if i∈s2e then uc6 q T H 7483 2 else 0) +
   (if i∈s2r then uc6 q T H 7995 2 else 0) +
   (if i∈s3 then uc6 q T H 9385 3 else 0):=by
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
private theorem urQ {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (kcap: ∀ i,f.k i<=3) (Az:Finset I):
 (f.WF:ℤ)-1048574 - ∑ i∈Az,(2*(f.k i:ℤ)-1)=G_val f.WF f.k Az:=by
 have hsum:(∑ i∈Az,(2*(f.k i:ℤ)-1))=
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
private theorem un6 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (kcap: ∀ i,f.k i<=3) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5669630)
 (Az:Finset I) (many:A6430<=Az.card) (forced:three f ⊆ Az)
 (gapLo:0<=G_val f.WF f.k Az):
 ufJ f < ∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:=by
 have hsite (i:I):
  (if i∈Az then 2*ucC f i else 2*ufg f i)=
   (if i∈Az then 14966 else 0)+(if i∈regular f then 1024 else 0) +
   (if i∈three f then 3804 else 0):=by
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
 have hsum:((∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ)=
  14966*(Az.card:ℤ)+1024*((regular f).card:ℤ)+3804*((three f).card:ℤ):=by
  simp only[hsite,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,
   Finset.sum_const,smul_eq_mul];push_cast;ring
 have hW:(ufJ f:ℤ)=
  14966*A6430-1+1024*((regular f).card:ℤ)+3804*((three f).card:ℤ):=by
  unfold ufJ A6430;omega
 apply Int.ofNat_lt.mp;rw[hsum,hW]
 have hA:(1476740:ℤ)<=(Az.card:ℤ):=by exact_mod_cast many
 have hA6430:(A6430:ℤ)=1476740:=rfl
 rw[hA6430];omega
private theorem usE (wf nr n₃:ℕ) (hwfLo:5242874<=wf) (hwfHi:wf<=5669630)
 (hnr:2097152-50000-285962<=nr):
 let W:=14966*1476740+1024*nr+0*235920+3804*n₃-0*(wf-5242874)-1
 1048575*22608<=W/\1048575*22603<=W-wf/\wf<=W:=by
 dsimp only;omega
private theorem usF (wf nr n₃ Wq:ℕ) (hwfLo:5242874<=wf) (hwfHi:wf<=5669630)
 (hn₃:n₃<=95320)
 (hwt:Wq+1024*nr<=
  (14966*1476740+1024*nr+0*235920+3804*n₃-0*(wf-5242874)-1) +
   3847*(wf-1048574)):
 Wq<=40241629219:=by
 omega
theorem usB {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5669630)
 (height:mixed q f.F<=42*q) (kcap: ∀ i,f.k i<=3)
 (h3:count f.k 3<=f.WF-5242874)
 (pCap:count f.k 0+count f.k 1<=244600+2*count f.k 3)
 (evCap:(Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card +
  3*(three f).card<=285962)
 (vCap:(three f).card<=95320)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (deg: ∀ z∈S,(P z).natDegree<=wY)
 (van: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
 (many: ∀ z∈S,A6430<=(Az z).card)
 (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
 (forced: ∀ z∈S,three f ⊆ Az z)
 (gapLo: ∀ z∈S,0<=G_val f.WF f.k (Az z))
 (gapHi: ∀ z∈S,G_val f.WF f.k (Az z)<=82300)
 (short:1000*(f.WF-5242874)+1300*(2*count f.k 0+count f.k 1)<=318339000+1197*count f.k 3):
 uj2 u₀ u₁ q S P Az\/
  (1000*(f.WF-5242874)+1240*(2*count f.k 0+count f.k 1)<=318374000+1170*count f.k 3):=by
 by_cases satisfied:1000*(f.WF-5242874)+1240*(2*count f.k 0+count f.k 1)<=318374000+1170*count f.k 3
 ·exact Or.inr satisfied
 let exc2:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 have h3eq:(three f).card=count f.k 3:=rfl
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
 by_cases hpass:ulO q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card
 ·left
  let H:=mixed q f.F
  let T:=477346785*q
  let W:=ufJ f
  have hWint:(W:ℤ)=
   14966*A6430-1+1024*((regular f).card:ℤ) +
   0*(235920-((f.WF-5242874:ℕ):ℤ))+3804*(count f.k 3:ℤ):=by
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
  have hEvCap':exc2.card+3*count f.k 3<=285962:=by rw[<- h3eq];exact evCap
  have hRegLo:2097152-50000-285962<=(regular f).card:=by
   clear * - hpart hEvCap' short satisfied
   omega
  obtain ⟨hsr,hcr,hWle⟩:=usE f.WF (regular f).card (three f).card wfLo wfHi hRegLo
  have hrt:q*22608<=T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*22603<=T-H+1:=by rcases hq with rfl | rfl<;>omega
  have hloc (i:I):
   uc6 q T H (ucC f i) (f.k i)=
    (Fintype.card (Seeds (ucC f i) 3847 q T):ℤ) -
     Fintype.card (Seeds (ucC f i-f.k i) 3846 q (T-H)):=by
   have hd:ucC f i<=9385:=by unfold ucC;split_ifs<;>omega
   have hr1:q*(3847+2*ucC f i)<=T+1:=by rcases hq with rfl | rfl<;>omega
   have hr2:q*(3846+2*(ucC f i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (ucC f i) (f.k i)
    rcases hq with rfl | rfl<;>omega
   have a:=udb (ucC f i) 3847 q T hr1
   have b:=udb (ucC f i-f.k i) 3846 q (T-H) hr2
   unfold uc6;zify [hT] at a b;linarith only[a,b]
  have hlow:=(uki wY W 3847 q T 22608 (by decide) hsr).1
  have hhigh:=(uki wY (W-f.WF) 3846 q (T-H) 22603 (by decide) hcr).2
  have hse:=un8 W q T hsr hrt
  have hce:=un5 W f.WF q T H hWle hT hcr hrc
  let R:=↥(regular f)
  have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):ucC f r.val=7995:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[ucC,hr,r.property]
  have hTestsSum:
   (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 3847 512 22608 (T+3847*H)))=
    (regular f).card*(feeRows 7995 3847 512 22608*(T+3847*H+1)):=by
   exact VxS 7995 3847 512 22608 (T+3847*H) (by decide)
    (by decide) _ (fun r:R=>ucC f r.val) hRcard hRdepth
  have hsurp:
   (∑ i:I,Fintype.card (Seeds (ucC f i) 3847 q T)) +
    (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 3847 512 22608 (T+3847*H))) +
    Fintype.card (TotalSlots wY (W-wdeg wY f.F) 3846 q (T-mixed q f.F) (22608-5)) <
   Fintype.card (TotalSlots wY W 3847 q T 22608) +
    (∑ i:I,Fintype.card (Seeds (ucC f i-f.k i) 3846 q (T-H))):=by
   rw[hTestsSum,f.fw]
   have hlin:
    (linearDimension wY (W-f.WF) 3846 q (T-H) 22603 2:ℤ) +
     2*((∑ i:I,uc6 q T H (ucC f i) (f.k i)) +
     ((regular f).card:ℤ)*(feeRows 7995 3847 512 22608:ℤ)*((T:ℤ)+3847*H+1)) <
    (linearDimension wY W 3847 q T 22608 1:ℤ):=by
    rw[un7 f T H kcap]
    change (linearDimension 1048575 (W-f.WF) 3846 q (T-H) 22603 2:ℤ)+_ <
     (linearDimension 1048575 W 3847 q T 22608 1:ℤ)
    rw[hse,hce]
    unfold ueB at hpos
    dsimp only[T,H,W,exc2] at hpos ⊢
    linarith only[hpos]
   simp only[hloc,Finset.sum_sub_distrib,<- Nat.cast_sum] at hlin
   have hcast:(((regular f).card*(feeRows 7995 3847 512 22608*(T+3847*H+1)):ℕ):ℤ)=
    ((regular f).card:ℤ)*(feeRows 7995 3847 512 22608:ℤ)*((T:ℤ)+3847*H+1):=by
    push_cast;ring
   have h1:2*(Fintype.card (TotalSlots wY (W-f.WF) 3846 q (T-H) 22603):ℤ)<=
    (linearDimension wY (W-f.WF) 3846 q (T-H) 22603 2:ℤ):=by exact_mod_cast hhigh
   have h2:(linearDimension wY W 3847 q T 22608 1:ℤ)<=
    2*(Fintype.card (TotalSlots wY W 3847 q T 22608):ℤ):=by exact_mod_cast hlow
   zify at *;linarith only[hlin,hcast,h1,h2]
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=usG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=3847) (q:=q) (T:=T) (H:=H) (J:=22608)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (ucC f) (ufg f)
   (Subtype.val:R->I) (fun _=>512) (regular f) 512
   (fun i hi=>⟨⟨i,hi⟩,rfl,rfl⟩)
   (fun i hi=>by
    by_cases hr:i∈regular f
    ·exact ⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
    ·exact (hi (by simp[ufg,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=>(Finset.mem_filter.mp r.property).2.1)
   (fun r=>(Finset.mem_filter.mp r.property).2.2) hsurp
  have hEcard:E.card<=2097152*(42*q):=by
   have hRle:Fintype.card R<=2097152:=by
    rw[hRcard];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
   exact exc.trans (Nat.mul_le_mul hRle height)
  have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree<=477508359*q:=by
   intro j a
   have:T+3847*H<=477508359*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have hWmax:ubm Q wY<=40241629219:=by
   have h1:ubm Q wY+1024*(regular f).card<=
    W+3847*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   exact usF f.WF (regular f).card (three f).card (ubm Q wY) wfLo wfHi vCap h1
  have hRoot: ∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (van z hz)
    (fun i=>by rw[udz];exact agree z hz i)
    (un6 f kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (gapLo z hz))
  have hDef: ∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(7483:ℤ)*((Az z).card-(A6430:ℤ))<=316608099:=by
   intro z hz
   have hsite (i:I):
    (14966:ℤ)+3847*ucU.charge (f.k i) +
     (if i∈three f then (3804:ℤ) else 0)<=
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
   have hgg:=gapHi z hz
   rw[<- hcg] at hgg
   have hfl:wY-1<=f.WF:=f.lower
   have hintW:(ubm Q wY:ℤ)+1024*((regular f).card:ℤ)<=
    (14966*A6430-1+1024*((regular f).card:ℤ) +
     0*(235920-((f.WF-5242874:ℕ):ℤ))+3804*((three f).card:ℤ)) +
    3847*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub hfl] at this
    rw[hWint,<- h3eq,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   have hce:(∑ i∈Az z,ucU.charge (f.k i))=∑ i∈Az z,(2*(f.k i:ℤ)-1):=
    Finset.sum_congr rfl fun i _=>by unfold ucU.charge;rw[min_eq_left (kcap i)]
   rw[hce] at hsumL
   push_cast at hsumL hgg ⊢
   change _<=(316608099:ℤ)
   simp only [show (A6430:ℤ)=1476740 from rfl] at hintW ⊢
   linarith only[hintW,hsumL,hgg]
  exact ⟨Q,E,qn,qd.trans (by decide),hEcard,hSeed,hWmax,hRoot,hDef⟩
 ·right
  exact usD q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card h3 vCap (by clear * - wfHi;omega) hpass
def rawFail (t n m v E:ℤ):Prop:=
 0<=318323512477769966-999974285851*t-2522393148958*n-1261104253610*m+1170339767783*v-8764107*E
private theorem rawPass (q:ℕ) (hq:q=1\/q=2) (t n m v E:ℕ)
 (hit:¬rawFail t n m v E):ulO q t n m v E:=by
 unfold rawFail at hit
 rcases hq with rfl|rfl <;> constructor <;> unfold ug6 <;> omega
private theorem rawWidth (t n m v R E:ℕ) (part:n+m+v+R+E=2097152)
 (ev:E+3*v<=285962) (short:1000*t+1300*(2*n+m)<=318339000+1197*v)
 (hit:¬rawFail t n m v E):2097152-50000-285962<=R:=by
 unfold rawFail at hit
 omega
theorem usB_raw {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5669630)
 (height:mixed q f.F<=42*q) (kcap: ∀ i,f.k i<=3)
 (h3:count f.k 3<=f.WF-5242874)
 (pCap:count f.k 0+count f.k 1<=244600+2*count f.k 3)
 (evCap:(Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card +
  3*(three f).card<=285962)
 (vCap:(three f).card<=95320)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (deg: ∀ z∈S,(P z).natDegree<=wY)
 (van: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
 (many: ∀ z∈S,A6430<=(Az z).card)
 (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
 (forced: ∀ z∈S,three f ⊆ Az z)
 (gapLo: ∀ z∈S,0<=G_val f.WF f.k (Az z))
 (gapHi: ∀ z∈S,G_val f.WF f.k (Az z)<=82300)
 (short:1000*(f.WF-5242874)+1300*(2*count f.k 0+count f.k 1)<=318339000+1197*count f.k 3):
 uj2 u₀ u₁ q S P Az\/
  rawFail ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (ucu.exceptionalCount f):=by
 let exc2:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 have h3eq:(three f).card=count f.k 3:=rfl
 have hpart:count f.k 0+count f.k 1+count f.k 3+(regular f).card+exc2.card=2097152:=
  uAZE.rawPartition f kcap
 have ex:exc2.card=ucu.exceptionalCount f:=uAZE.exc2_card f
 have wtEq:(f.WF:ℤ)-5242874=((f.WF-5242874:ℕ):ℤ):=by omega
 rw[<- ex,wtEq]
 apply or_iff_not_imp_right.mpr
 intro hit
 have hpass:=rawPass q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card hit
 let H:=mixed q f.F
 let T:=477346785*q
 let W:=ufJ f
 have hWint:(W:ℤ)=
  14966*A6430-1+1024*((regular f).card:ℤ) +
  0*(235920-((f.WF-5242874:ℕ):ℤ))+3804*(count f.k 3:ℤ):=by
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
 have hEvCap':exc2.card+3*count f.k 3<=285962:=by rw[<- h3eq];exact evCap
 have hRegLo:2097152-50000-285962<=(regular f).card:=by
  exact rawWidth _ _ _ _ _ _ hpart hEvCap' short hit
 obtain ⟨hsr,hcr,hWle⟩:=usE f.WF (regular f).card (three f).card wfLo wfHi hRegLo
 have hrt:q*22608<=T+1:=by rcases hq with rfl | rfl<;>decide
 have hrc:q*22603<=T-H+1:=by rcases hq with rfl | rfl<;>omega
 have hloc (i:I):
  uc6 q T H (ucC f i) (f.k i)=
   (Fintype.card (Seeds (ucC f i) 3847 q T):ℤ) -
    Fintype.card (Seeds (ucC f i-f.k i) 3846 q (T-H)):=by
  have hd:ucC f i<=9385:=by unfold ucC;split_ifs<;>omega
  have hr1:q*(3847+2*ucC f i)<=T+1:=by rcases hq with rfl | rfl<;>omega
  have hr2:q*(3846+2*(ucC f i-f.k i))<=T-H+1:=by
   have:=Nat.sub_le (ucC f i) (f.k i)
   rcases hq with rfl | rfl<;>omega
  have a:=udb (ucC f i) 3847 q T hr1
  have b:=udb (ucC f i-f.k i) 3846 q (T-H) hr2
  unfold uc6;zify [hT] at a b;linarith only[a,b]
 have hlow:=(uki wY W 3847 q T 22608 (by decide) hsr).1
 have hhigh:=(uki wY (W-f.WF) 3846 q (T-H) 22603 (by decide) hcr).2
 have hse:=un8 W q T hsr hrt
 have hce:=un5 W f.WF q T H hWle hT hcr hrc
 let R:=↥(regular f)
 have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
 have hRdepth (r:R):ucC f r.val=7995:=by
  have hr:=(Finset.mem_filter.mp r.property).2.1
  simp[ucC,hr,r.property]
 have hTestsSum:
  (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 3847 512 22608 (T+3847*H)))=
   (regular f).card*(feeRows 7995 3847 512 22608*(T+3847*H+1)):=by
  exact VxS 7995 3847 512 22608 (T+3847*H) (by decide)
   (by decide) _ (fun r:R=>ucC f r.val) hRcard hRdepth
 have hsurp:
  (∑ i:I,Fintype.card (Seeds (ucC f i) 3847 q T)) +
   (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 3847 512 22608 (T+3847*H))) +
   Fintype.card (TotalSlots wY (W-wdeg wY f.F) 3846 q (T-mixed q f.F) (22608-5)) <
  Fintype.card (TotalSlots wY W 3847 q T 22608) +
   (∑ i:I,Fintype.card (Seeds (ucC f i-f.k i) 3846 q (T-H))):=by
  rw[hTestsSum,f.fw]
  have hlin:
   (linearDimension wY (W-f.WF) 3846 q (T-H) 22603 2:ℤ) +
    2*((∑ i:I,uc6 q T H (ucC f i) (f.k i)) +
    ((regular f).card:ℤ)*(feeRows 7995 3847 512 22608:ℤ)*((T:ℤ)+3847*H+1)) <
   (linearDimension wY W 3847 q T 22608 1:ℤ):=by
   rw[un7 f T H kcap]
   change (linearDimension 1048575 (W-f.WF) 3846 q (T-H) 22603 2:ℤ)+_ <
    (linearDimension 1048575 W 3847 q T 22608 1:ℤ)
   rw[hse,hce]
   unfold ueB at hpos
   dsimp only[T,H,W,exc2] at hpos ⊢
   linarith only[hpos]
  simp only[hloc,Finset.sum_sub_distrib,<- Nat.cast_sum] at hlin
  have hcast:(((regular f).card*(feeRows 7995 3847 512 22608*(T+3847*H+1)):ℕ):ℤ)=
   ((regular f).card:ℤ)*(feeRows 7995 3847 512 22608:ℤ)*((T:ℤ)+3847*H+1):=by
   push_cast;ring
  have h1:2*(Fintype.card (TotalSlots wY (W-f.WF) 3846 q (T-H) 22603):ℤ)<=
   (linearDimension wY (W-f.WF) 3846 q (T-H) 22603 2:ℤ):=by exact_mod_cast hhigh
  have h2:(linearDimension wY W 3847 q T 22608 1:ℤ)<=
   2*(Fintype.card (TotalSlots wY W 3847 q T 22608):ℤ):=by exact_mod_cast hlow
  zify at *;linarith only[hlin,hcast,h1,h2]
 obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=usG
  (w:=wY) (W:=W) (WF:=f.WF) (s:=3847) (q:=q) (T:=T) (H:=H) (J:=22608)
  (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
  (ubx.ugF u₀ u₁ q) f.k (ucC f) (ufg f)
  (Subtype.val:R->I) (fun _=>512) (regular f) 512
  (fun i hi=>⟨⟨i,hi⟩,rfl,rfl⟩)
  (fun i hi=>by
   by_cases hr:i∈regular f
   ·exact ⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
   ·exact (hi (by simp[ufg,hr])).elim)
  f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
  (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
  (fun r=>(Finset.mem_filter.mp r.property).2.1)
  (fun r=>(Finset.mem_filter.mp r.property).2.2) hsurp
 have hEcard:E.card<=2097152*(42*q):=by
  have hRle:Fintype.card R<=2097152:=by
   rw[hRcard];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
  exact exc.trans (Nat.mul_le_mul hRle height)
 have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree<=477508359*q:=by
  intro j a
  have:T+3847*H<=477508359*q:=by dsimp only[T,H];omega
  exact (zcap j a).trans this
 have hWmax:ubm Q wY<=40241629219:=by
  have h1:ubm Q wY+1024*(regular f).card<=
   W+3847*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
  exact usF f.WF (regular f).card (three f).card (ubm Q wY) wfLo wfHi vCap h1
 have hRoot: ∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz he
  exact roots z he (P z) (Az z) (deg z hz) (van z hz)
   (fun i=>by rw[udz];exact agree z hz i)
   (un6 f kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (gapLo z hz))
 have hDef: ∀ z∈S,(ubm Q wY:ℤ) -
  (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
  2*(7483:ℤ)*((Az z).card-(A6430:ℤ))<=316608099:=by
  intro z hz
  have hsite (i:I):
   (14966:ℤ)+3847*ucU.charge (f.k i) +
    (if i∈three f then (3804:ℤ) else 0)<=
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
  have hgg:=gapHi z hz
  rw[<- hcg] at hgg
  have hfl:wY-1<=f.WF:=f.lower
  have hintW:(ubm Q wY:ℤ)+1024*((regular f).card:ℤ)<=
   (14966*A6430-1+1024*((regular f).card:ℤ) +
    0*(235920-((f.WF-5242874:ℕ):ℤ))+3804*((three f).card:ℤ)) +
   3847*((f.WF:ℤ)-1048574):=by
   have:=Int.ofNat_le.mpr wt
   push_cast [Nat.cast_sub hfl] at this
   rw[hWint,<- h3eq,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
   linarith only[this]
  have hce:(∑ i∈Az z,ucU.charge (f.k i))=∑ i∈Az z,(2*(f.k i:ℤ)-1):=
   Finset.sum_congr rfl fun i _=>by unfold ucU.charge;rw[min_eq_left (kcap i)]
  rw[hce] at hsumL
  push_cast at hsumL hgg ⊢
  change _<=(316608099:ℤ)
  simp only [show (A6430:ℤ)=1476740 from rfl] at hintW ⊢
  linarith only[hintW,hsumL,hgg]
 exact ⟨Q,E,qn,qd.trans (by decide),hEcard,hSeed,hWmax,hRoot,hDef⟩
end uAYt
end ProximityPrize.SubmissionBinaryLower.ueX
