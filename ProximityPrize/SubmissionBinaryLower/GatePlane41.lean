import ProximityPrize.SubmissionBinaryLower.GateFourth41
set_option Elab.async false
set_option linter.all false
noncomputable section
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
private theorem uvr {R:Type} [Fintype R] (m s b J T:ℕ)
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
namespace plane52
private theorem uox0:affineMoments 1048575 4756 23892 4757=![11316903,35882127112,0,0x85abd068634974,0x746a667d2998549a9,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uox1:affineMoments 1048575 4756 23892 23891=![102327774,1339476342664,0,0x137deec1099b6084,0x4ca7def2de2f169f86f,0,0,0]:=by
 apply udB 1048575 4756 23892 4757 9567 0 4756 0 4757 0 0 (by decide) _ _ uox0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uox:affineMoments 1048575 4756 23892 23892=![102332530,1339589968260,0,0x137e5b1da1e90d0a,0x4caa56ff33c8a4595e1,0,0,0]:=by
 rw[show (23892:ℕ)=23891+1 by decide,momentsNext,uox1]
 decide +kernel
private theorem uoy:moments 1048575 4756 23892=
 (102332530,1339589968260,0x137e5b1da1e90d0a,0x4caa56ff33c8a4595e1):=by
 rw[uj1,uox];rfl
private theorem uou0:affineMoments 1048575 4755 23887 4756=![11312146,35859502820,0,0x85963ce8291daa,0x745158f8860cfc4e1,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uou1:affineMoments 1048575 4755 23887 23886=![102284861,1338634272760,0,0x137acbb1cb976171,0x4c976de9d120001649f,0,0,0]:=by
 apply udB 1048575 4755 23887 4756 9565 0 4755 0 4756 0 0 (by decide) _ _ uou0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uou:affineMoments 1048575 4755 23887 23887=![102289616,1338747850690,0,0x137b3802c0c5dabc,0x4c99e5906ce963a9879,0,0,0]:=by
 rw[show (23887:ℕ)=23886+1 by decide,momentsNext,uou1]
 decide +kernel
private theorem uov:moments 1048575 4755 23887=
 (102289616,1338747850690,0x137b3802c0c5dabc,0x4c99e5906ce963a9879):=by
 rw[uj1,uou];rfl
private theorem loc0:rankKerD 11175 4756=485564366560/\localMoment 11175 4756=4446696348799535:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc1:rankKerD 11175 4755=485481315670/\localMoment 11175 4755=4445748016558415:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc2:rankKerD 9715 4756=357002759130/\localMoment 9715 4756=2928952404617535:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc3:rankKerD 9714 4755=356862173365/\localMoment 9714 4755=2927425585502535:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc4:rankKerD 8255 4756=248719062500/\localMoment 8255 4756=1805208267279535:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc5:rankKerD 8253 4755=248544460291/\localMoment 8253 4755=1803519321546523:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc6:rankKerD 8556 4756=269383956232/\localMoment 8556 4756=2007540377547221:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc7:rankKerD 8554 4755=269199999545/\localMoment 8554 4755=2005712651094495:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc8:rankKerD 9568 4756=345182165730/\localMoment 9568 4756=2798954003951457:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc9:rankKerD 9565 4755=344885754515/\localMoment 9565 4755=2795740779799835:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1036,16572254345,180,129,428036,10651342868,(if q=1 then 27221500061 else 49118466164),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 10445 42915 46609548119 271260799 q (557155259*q)
  (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
noncomputable def ufJ {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 16510*A6430+602*(regular f).card+1460*235920+5546*(three f).card -
  1460*(f.WF-5242874)-1
noncomputable def ucC {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if f.k i=0 then 11175
 else if f.k i=1 then 9715
 else if f.k i=2 then (if i∈regular f then 8556 else 8255)
 else 9568
noncomputable def ufg {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 301 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (rankKerD m 4756:ℤ)*(T+1)-q*localMoment m 4756 -
  ((rankKerD (m-k) 4755:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 4755)
def uhE (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 11175 0 +
 (n₁:ℤ)*uc6 q T H 9715 1 +
 (nₑ:ℤ)*uc6 q T H 8255 2 +
 (nᵣ:ℤ)*uc6 q T H 8556 2 +
 (n₃:ℤ)*uc6 q T H 9568 3
def ueB (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 let T:=556955507*q
 ((W+1)*(((T:ℤ)+1)*102332530-q*1339589968260) -
  (((T:ℤ)+1)*1404660316614757642-q*22627629248547926676961)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*102289616-q*1338747850690) -
  (((T:ℤ)-H+1)*1403777293331323580-q*22608671648909474044025)) -
 2*(uhE q T H n₀ n₁ n₃ nᵣ nₑ +
  (nᵣ:ℤ)*(feeRows 8556 4756 301 23891:ℤ)*((T:ℤ)+4756*H+1))
def ug6 (q:ℕ) (upper:Bool) (t n₀ n₁ n₃ nₑ:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -10027402132100773170450+22074920327550918*t+101978770929784032*n₀+37891196836848792*n₁-3129793699728032*n₃+229393337712*nₑ
  else
   -10025142327890789935626+22068643632133926*t+101959440295911132*n₀+37882670210929512*n₁-3113487781629800*n₃+801455316648*nₑ
 else
  if upper=false then
   -20054804246201684824470+44149840615466660*t+203957541676465426*n₀+75782393605664696*n₁-6259587393839096*n₃+458786675424*nₑ
  else
   -20050284637781718354822+44137287224632676*t+203918880408719626*n₀+75765340353826136*n₁-6226975557642632*n₃+1602910633296*nₑ
theorem unk (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
 (t:ℤ) (n₀ n₁ n₃ nᵣ nₑ:ℕ) (partition:n₀+n₁+n₃+nᵣ+nₑ=2097152):
 ueB q (16510*A6430-1+602*(nᵣ:ℤ)+1460*(235920-t)+5546*(n₃:ℤ))
  (t+5242874) ((if upper then 42 else 0)*q) n₀ n₁ n₃ nᵣ nₑ=
 ug6 q upper t n₀ n₁ n₃ nₑ:=by
 have part:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases hq with rfl | rfl<;>cases upper <;>
  norm_num[ueB,ug6,uhE,uc6,feeRows,A6430,
   loc0.1,loc0.2,loc1.1,loc1.2,loc2.1,loc2.2,loc3.1,loc3.2,loc4.1,loc4.2,loc5.1,loc5.2,loc6.1,loc6.2,loc7.1,loc7.2,loc8.1,loc8.2,loc9.1,loc9.2,part] <;>ring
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
 387367865527*t+1789680028195*n₀+664949298411*n₁+4026509*nₑ<=176009610238532935+54936838272*n₃:=by
 unfold ulO at hfail
 by_cases h0:0<ug6 q false t n₀ n₁ n₃ nₑ
 ·have h1:ug6 q true t n₀ n₁ n₃ nₑ<=0:=le_of_not_gt (fun h=>hfail ⟨h0,h⟩)
  rcases hq with rfl|rfl<;>unfold ug6 at h1<;>omega
 ·have h1:ug6 q false t n₀ n₁ n₃ nₑ<=0:=le_of_not_gt h0
  rcases hq with rfl|rfl<;>unfold ug6 at h1<;>omega
def uj2 (u₀ u₁:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=42915/\
  E.card<=2097152*(42*q)/\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=557155259*q)/\
  ubm Q wY<=46609548119/\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(10445:ℤ)*((Az z).card-(A6430:ℤ))<=271260799)
private theorem un8 (W q T:ℕ) (h:1048575*23891<=W) (r:q*23891<=T+1):
 (linearDimension 1048575 W 4756 q T 23891 1:ℤ)=
  ((W:ℤ)+1)*(((T:ℤ)+1)*102332530-q*1339589968260) -
   (((T:ℤ)+1)*1404660316614757642-q*22627629248547926676961):=by
 have ss:=ulF 1048575 W 4756 q T 23891 1 (by decide) (by decide) h r
 dsimp only at ss
 rw[uoy] at ss
 dsimp only at ss
 zify at ss
 linear_combination ss
private theorem un5 (W WF q T H:ℕ) (hW:WF<=W) (hT:H<=T)
 (h:1048575*23886<=W-WF) (r:q*23886<=T-H+1):
 (linearDimension 1048575 (W-WF) 4755 q (T-H) 23886 2:ℤ)=
  ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*102289616-q*1338747850690) -
   (((T:ℤ)-H+1)*1403777293331323580-q*22608671648909474044025):=by
 have cs:=ulF 1048575 (W-WF) 4755 q (T-H) 23886 2 (by decide) (by decide) h r
 dsimp only at cs
 rw[uov] at cs
 dsimp only at cs
 zify [hW,hT] at cs
 linear_combination cs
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
  rw[exRows,exCols,add_zero,add_zero]
  exact surplus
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
 let exc2:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 (∑ i:I,uc6 q T H (ucC f i) (f.k i))=
  uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=by
 dsimp only
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have hpart: ∀ i:I,
  uc6 q T H (ucC f i) (f.k i)=
  (if i∈s0 then uc6 q T H 11175 0 else 0) +
  (if i∈s1 then uc6 q T H 9715 1 else 0) +
  (if i∈s2e then uc6 q T H 8255 2 else 0) +
  (if i∈s2r then uc6 q T H 8556 2 else 0) +
  (if i∈s3 then uc6 q T H 9568 3 else 0):=by
  intro i
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC]
  ·by_cases hr:i∈regular f<;>simp[s0,s1,s2e,s2r,s3,hki,hr,ucC]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC]
 simp only[hpart,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private theorem un6 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (kcap: ∀ i,f.k i<=3) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5669630)
 (Az:Finset I) (many:A6430<=Az.card) (forced:three f ⊆ Az)
 (gapLo:0<=G_val f.WF f.k Az):
 ufJ f < ∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:=by
 have hsplit (i:I):
  ((if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ)=
   (if i∈regular f then (602:ℤ) else 0) +
   (if i∈three f then (2626:ℤ) else 0) +
   (if i∈Az then (16510:ℤ)+(if f.k i=0 then 5840 else 0)+(if f.k i=1 then 2920 else 0) else 0):=by
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  by_cases hA:i∈Az
  ·interval_cases hki:f.k i
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,ucC]
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,ucC]
   ·by_cases hr:i∈regular f<;>simp[hA,hr,three,hki,ucC]
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,ucC]
  ·have n3:i ∉ three f:=fun h3=>hA (forced h3)
   by_cases hr:i∈regular f<;>simp[hA,hr,n3,ufg]
 have hsum:((∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ)=
  602*((regular f).card:ℤ)+2626*((three f).card:ℤ)+16510*(Az.card:ℤ) +
  5840*((Az.filter fun i=>f.k i=0).card:ℤ) +
  2920*((Az.filter fun i=>f.k i=1).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[hsplit,Finset.sum_add_distrib,<- Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 have ha3:(Az.filter fun i=>3<=f.k i).card=(three f).card:=by
  have heq:(Az.filter fun i=>3<=f.k i)=three f:=by
   ext i
   simp only[Finset.mem_filter,three,Finset.mem_univ,true_and]
   have hk:=kcap i
   constructor
   ·intro h;omega
   ·intro h;exact ⟨forced (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),by omega⟩
  rw[heq]
 have hapart:(Az.filter fun i=>f.k i=0).card+(Az.filter fun i=>f.k i=1).card +
  (Az.filter fun i=>f.k i=2).card+(Az.filter fun i=>3<=f.k i).card=Az.card:=by
  have hp: ∀ i∈Az,
   (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
   (if f.k i=2 then 1 else 0)+(if 3<=f.k i then 1 else 0)=1:=by
   intro i _;have:=kcap i;interval_cases f.k i<;>decide
  have hs:=Finset.sum_congr (s₁:=Az) rfl hp
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one] at hs
  exact hs
 have hG:G_val f.WF f.k Az=
  (f.WF:ℤ)-1048574+((Az.filter fun i=>f.k i=0).card:ℤ) -
   ((Az.filter fun i=>f.k i=1).card:ℤ)-3*((Az.filter fun i=>f.k i=2).card:ℤ) -
   5*((three f).card:ℤ):=by
  unfold G_val
  rw[ha3,show ((wY-1:ℕ):ℤ)=1048574 by decide]
  push_cast
  ring
 have hW:(ufJ f:ℤ)=
  16510*A6430-1+602*((regular f).card:ℤ) +
   1460*(235920-((f.WF-5242874:ℕ):ℤ))+5546*((three f).card:ℤ):=by
  unfold ufJ A6430
  omega
 apply Int.ofNat_lt.mp
 rw[hsum,hW]
 rw[hG] at gapLo
 change (A6430:ℕ)<=Az.card at many
 have hA:(1476740:ℤ)<=(Az.card:ℤ):=by exact_mod_cast many
 have hpartZ:((Az.filter fun i=>f.k i=0).card:ℤ) +
  ((Az.filter fun i=>f.k i=1).card:ℤ)+((Az.filter fun i=>f.k i=2).card:ℤ) +
  ((three f).card:ℤ)=(Az.card:ℤ):=by
  rw[<- ha3];exact_mod_cast hapart
 have hA6430:(A6430:ℤ)=1476740:=rfl
 rw[hA6430]
 have hwfZ:((f.WF-5242874:ℕ):ℤ)=(f.WF:ℤ)-5242874:=by omega
 rw[hwfZ]
 linarith only[gapLo,hA,hpartZ]
private theorem usE (wf nr n₃:ℕ) (hwfLo:5242874<=wf) (hwfHi:wf<=5669630)
 (hnr:1000*(wf-5242874)+1300*2097152<=318339000+1197*n₃+1300*(nr+285962)):
 let W:=16510*1476740+602*nr+1460*235920+5546*n₃-1460*(wf-5242874)-1
 1048575*23891<=W/\1048575*23886<=W-wf/\wf<=W:=by
 dsimp only;omega
private theorem usF (wf nr n₃ Wq:ℕ) (hwfLo:5242874<=wf) (hwfHi:wf<=5669630)
 (hn₃:n₃<=95320)
 (hwt:Wq+602*nr<=
  (16510*1476740+602*nr+1460*235920+5546*n₃-1460*(wf-5242874)-1) +
   4756*(wf-1048574)):
 Wq<=46609548119:=by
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
  (387367865527*(f.WF-5242874)+1789680028195*count f.k 0+664949298411*count f.k 1+4026509*(Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card<=176009610238532935+54936838272*count f.k 3):=by
 let exc2:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 have h3eq:(three f).card=count f.k 3:=rfl
 have hpart:count f.k 0+count f.k 1+count f.k 3+(regular f).card+exc2.card=2097152:=by
  have hp: ∀ i:I,
   (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
   (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
   (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
   intro i
   have hk:=kcap i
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
  rw[hreg] at hs
  exact hs
 by_cases hpass:ulO q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card
 ·left
  let H:=mixed q f.F
  let T:=556955507*q
  let W:=ufJ f
  have hWint:(W:ℤ)=
   16510*A6430-1+602*((regular f).card:ℤ) +
   1460*(235920-((f.WF-5242874:ℕ):ℤ))+5546*(count f.k 3:ℤ):=by
   dsimp only[W,ufJ,A6430]
   rw[h3eq]
   omega
  have hWFint:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have hp0:0<ueB q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=by
   have he:=unk q hq false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hpart
   rw[ite_eq_right Bool.false_ne_true,zero_mul,<- hWint,hWFint] at he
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
  have hRegLo:1000*(f.WF-5242874)+1300*2097152<=318339000+1197*(three f).card+1300*((regular f).card+285962):=by
   clear * - short hpart hEvCap' h3eq
   omega
  obtain ⟨hsr,hcr,hWle⟩:=usE f.WF (regular f).card (three f).card wfLo wfHi hRegLo
  have hrt:q*23891<=T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*23886<=T-H+1:=by rcases hq with rfl | rfl<;>omega
  have hloc (i:I):
   uc6 q T H (ucC f i) (f.k i)=
    (Fintype.card (Seeds (ucC f i) 4756 q T):ℤ) -
     Fintype.card (Seeds (ucC f i-f.k i) 4755 q (T-H)):=by
   have hd:ucC f i<=11175:=by unfold ucC;split_ifs<;>omega
   have hr1:q*(4756+2*ucC f i)<=T+1:=by rcases hq with rfl | rfl<;>omega
   have hr2:q*(4755+2*(ucC f i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (ucC f i) (f.k i)
    rcases hq with rfl | rfl<;>omega
   have a:=udb (ucC f i) 4756 q T hr1
   have b:=udb (ucC f i-f.k i) 4755 q (T-H) hr2
   unfold uc6
   zify [hT] at a b
   linarith only[a,b]
  have hlow:=(uki wY W 4756 q T 23891 (by decide) hsr).1
  have hhigh:=(uki wY (W-f.WF) 4755 q (T-H) 23886 (by decide) hcr).2
  have hse:=un8 W q T hsr hrt
  have hce:=un5 W f.WF q T H hWle hT hcr hrc
  let R:=↥(regular f)
  have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):ucC f r.val=8556:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[ucC,hr,r.property]
  have hTestsSum:
   (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 4756 301 23891 (T+4756*H)))=
    (regular f).card*(feeRows 8556 4756 301 23891*(T+4756*H+1)):=by
   exact uvr 8556 4756 301 23891 (T+4756*H) (by decide)
    (by decide) _ (fun r:R=>ucC f r.val) hRcard hRdepth
  have hsurp:
   (∑ i,Fintype.card (Seeds (ucC f i) 4756 q T)) +
    (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 4756 301 23891 (T+4756*H))) +
    Fintype.card (TotalSlots wY (W-wdeg wY f.F) 4755 q (T-H) 23886) <
   Fintype.card (TotalSlots wY W 4756 q T 23891) +
    ∑ i,Fintype.card (Seeds (ucC f i-f.k i) 4755 q (T-H)):=by
   rw[f.fw,hTestsSum]
   have hlin:(linearDimension wY (W-f.WF) 4755 q (T-H) 23886 2:ℤ) +
    2*((∑ i,uc6 q T H (ucC f i) (f.k i)) +
     ((regular f).card:ℤ)*(feeRows 8556 4756 301 23891:ℤ)*((T:ℤ)+4756*H+1)) <
    (linearDimension wY W 4756 q T 23891 1:ℤ):=by
    rw[un7 f T H kcap]
    change (linearDimension 1048575 (W-f.WF) 4755 q (T-H) 23886 2:ℤ)+_ <
     (linearDimension 1048575 W 4756 q T 23891 1:ℤ)
    rw[hse,hce]
    unfold ueB at hpos
    dsimp only[T,H,W,exc2] at hpos ⊢
    linarith only[hpos]
   simp only[hloc,Finset.sum_sub_distrib,<- Nat.cast_sum] at hlin
   have hcast:(((regular f).card*(feeRows 8556 4756 301 23891*(T+4756*H+1)):ℕ):ℤ)=
    ((regular f).card:ℤ)*(feeRows 8556 4756 301 23891:ℤ)*((T:ℤ)+4756*H+1):=by
    push_cast;ring
   omega
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=usG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=4756) (q:=q) (T:=T) (H:=H) (J:=23891)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (ucC f) (ufg f)
   (Subtype.val:R->I) (fun _=>301) (regular f) 301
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
  have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree<=557155259*q:=by
   intro j a
   have:T+4756*H<=557155259*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have hWmax:ubm Q wY<=46609548119:=by
   have h1:ubm Q wY+602*(regular f).card<=
    W+4756*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   exact usF f.WF (regular f).card (three f).card (ubm Q wY) wfLo wfHi vCap h1
  have hRoot: ∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (van z hz)
    (fun i=>by rw[udz];exact agree z hz i)
    (un6 f kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (gapLo z hz))
  have hDef: ∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(10445:ℤ)*((Az z).card-(A6430:ℤ))<=271260799:=by
   intro z hz
   have hsite (i:I):
    (20890:ℤ)+3296*ucU.charge (f.k i) +
     (if i∈three f then (5546:ℤ) else 0)<=
     lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have o:=ord i
    have hk:=kcap i
    have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
    unfold resultantOrder ucC at o
    unfold ucU.charge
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
   have hintW:(ubm Q wY:ℤ)+602*((regular f).card:ℤ)<=
    (16510*A6430-1+602*((regular f).card:ℤ) +
     1460*(235920-((f.WF-5242874:ℕ):ℤ))+5546*((three f).card:ℤ)) +
    4756*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub hfl] at this
    rw[hWint,<- h3eq,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   push_cast at hsumL ⊢
   change _<=(271260799:ℤ)
   simp only [show (A6430:ℤ)=1476740 from rfl] at hintW ⊢
   omega
  exact ⟨Q,E,qn,qd.trans (by decide),hEcard,hSeed,hWmax,hRoot,hDef⟩
 ·right
  exact usD q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card h3 vCap (by clear * - wfHi;omega) hpass
end plane52
namespace plAdd0
private theorem uox0:affineMoments 1048575 2183 5904 2184=![2386020,3472454440,0,3641127178195780,0x52be81dfa8d8db76,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uox:affineMoments 1048575 2183 5904 5904=![10508640,36316269340,0,0x8749d9c551fb4c,0x8679a066e1dd7d0f2,0,0,0]:=by
 apply udB 1048575 2183 5904 2184 1860 0 2183 0 2184 0 0 (by decide) _ _ uox0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uoy:moments 1048575 2183 5904=
 (10508640,36316269340,0x8749d9c551fb4c,0x8679a066e1dd7d0f2):=by
 rw[uj1,uox];rfl
private theorem uou0:affineMoments 1048575 2182 5899 2183=![2383836,3467686768,0,3636127918912216,0x5297bc35aae12282,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uou:affineMoments 1048575 2182 5899 5899=![10494006,36236829582,0,0x86fe17525fb172,0x8611fdb6ff9c644d0,0,0,0]:=by
 apply udB 1048575 2182 5899 2183 1858 0 2182 0 2183 0 0 (by decide) _ _ uou0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uov:moments 1048575 2182 5899=
 (10494006,36236829582,0x86fe17525fb172,0x8611fdb6ff9c644d0):=by
 rw[uj1,uou];rfl
private theorem loc0:rankKerD 4197 2183=30199983293/\localMoment 4197 2183=108571872348682:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc1:rankKerD 4197 2182=30189144685/\localMoment 4197 2182=108520845492116:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc2:rankKerD 3079 2183=15100841560/\localMoment 3079 2183=43443131495610:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc3:rankKerD 3078 2182=15084639862/\localMoment 3078 2182=43380563345999:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc4:rankKerD 1961 2183=5458294464/\localMoment 1961 2183=11923653234066:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc5:rankKerD 1959 2182=5443969580/\localMoment 1959 2182=11883301516030:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc6:rankKerD 2629 2183=10564047085/\localMoment 2629 2183=27402129780810:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc7:rankKerD 2627 2182=10542306770/\localMoment 2627 2182=27327981283306:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc8:rankKerD 2022 2183=5844651323/\localMoment 2022 2183=12982633379072:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc9:rankKerD 2019 2182=5823246910/\localMoment 2019 2182=12921867480485:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,336,5650193522,180,348,427817,3456200024,(if q=1 then 9104296394 else 16481571661),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 3638 14635 15891209299 87649499 q (1717460472*q)
  (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
noncomputable def ufJ {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 3922*A6430+1336*(regular f).card+1118*235920+2358*(three f).card -
  1118*(f.WF-5242874)-1
noncomputable def ucC {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if f.k i=0 then 4197
 else if f.k i=1 then 3079
 else if f.k i=2 then (if i∈regular f then 2629 else 1961)
 else 2022
noncomputable def ufg {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 668 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (rankKerD m 2183:ℤ)*(T+1)-q*localMoment m 2183 -
  ((rankKerD (m-k) 2182:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 2182)
def uhE (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 4197 0 +
 (n₁:ℤ)*uc6 q T H 3079 1 +
 (nₑ:ℤ)*uc6 q T H 1961 2 +
 (nᵣ:ℤ)*uc6 q T H 2629 2 +
 (n₃:ℤ)*uc6 q T H 2022 3
def ueB (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 let T:=1717368786*q
 ((W+1)*(((T:ℤ)+1)*10508640-q*36316269340) -
  (((T:ℤ)+1)*38080321523153740-q*155039238992013283570)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*10494006-q*36236829582) -
  (((T:ℤ)-H+1)*37997022998933874-q*154572506209611826384)) -
 2*(uhE q T H n₀ n₁ n₃ nᵣ nₑ +
  (nᵣ:ℤ)*(feeRows 2629 2183 668 5903:ℤ)*((T:ℤ)+2183*H+1))
def ug6 (q:ℕ) (upper:Bool) (t n₀ n₁ n₃ nₑ:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   614337083019747571016-10075416926964460*t+11889482999600014*n₀-6531300653557556*n₁+34859744372360586*n₃-84981521211470*nₑ
  else
   613887536905324164344-10075910124258448*t+11887672059316498*n₀-6531842815435940*n₁+34861019451868386*n₃-84713866786166*nₑ
 else
  if upper=false then
   1228674165681707715924-20150833848062114*t+23778965992276982*n₀-13062601303311978*n₁+69719488724422764*n₃-169963042373434*nₑ
  else
   1227775073452860902580-20151820242650090*t+23775344111709950*n₀-13063685627068746*n₁+69722038883438364*n₃-169427733522826*nₑ
theorem unk (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
 (t:ℤ) (n₀ n₁ n₃ nᵣ nₑ:ℕ) (partition:n₀+n₁+n₃+nᵣ+nₑ=2097152):
 ueB q (3922*A6430-1+1336*(nᵣ:ℤ)+1118*(235920-t)+2358*(n₃:ℤ))
  (t+5242874) ((if upper then 42 else 0)*q) n₀ n₁ n₃ nᵣ nₑ=
 ug6 q upper t n₀ n₁ n₃ nₑ:=by
 have part:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases hq with rfl | rfl<;>cases upper <;>
  norm_num[ueB,ug6,uhE,uc6,feeRows,A6430,
   loc0.1,loc0.2,loc1.1,loc1.2,loc2.1,loc2.2,loc3.1,loc3.2,loc4.1,loc4.2,loc5.1,loc5.2,loc6.1,loc6.2,loc7.1,loc7.2,loc8.1,loc8.2,loc9.1,loc9.2,part] <;>ring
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
 34063082236788148+659617155614*n₀+1934279925758*n₃<=559087022688*t+362435602076*n₁+4715411819*nₑ:=by
 unfold ulO at hfail
 by_cases h0:0<ug6 q false t n₀ n₁ n₃ nₑ
 ·have h1:ug6 q true t n₀ n₁ n₃ nₑ<=0:=le_of_not_gt (fun h=>hfail ⟨h0,h⟩)
  rcases hq with rfl|rfl<;>unfold ug6 at h1<;>omega
 ·have h1:ug6 q false t n₀ n₁ n₃ nₑ<=0:=le_of_not_gt h0
  rcases hq with rfl|rfl<;>unfold ug6 at h1<;>omega
def uj2 (u₀ u₁:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=14635/\
  E.card<=2097152*(42*q)/\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=1717460472*q)/\
  ubm Q wY<=15891209299/\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(3638:ℤ)*((Az z).card-(A6430:ℤ))<=87649499)
private theorem un8 (W q T:ℕ) (h:1048575*5903<=W) (r:q*5903<=T+1):
 (linearDimension 1048575 W 2183 q T 5903 1:ℤ)=
  ((W:ℤ)+1)*(((T:ℤ)+1)*10508640-q*36316269340) -
   (((T:ℤ)+1)*38080321523153740-q*155039238992013283570):=by
 have ss:=ulF 1048575 W 2183 q T 5903 1 (by decide) (by decide) h r
 dsimp only at ss
 rw[uoy] at ss
 dsimp only at ss
 zify at ss
 linear_combination ss
private theorem un5 (W WF q T H:ℕ) (hW:WF<=W) (hT:H<=T)
 (h:1048575*5898<=W-WF) (r:q*5898<=T-H+1):
 (linearDimension 1048575 (W-WF) 2182 q (T-H) 5898 2:ℤ)=
  ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*10494006-q*36236829582) -
   (((T:ℤ)-H+1)*37997022998933874-q*154572506209611826384):=by
 have cs:=ulF 1048575 (W-WF) 2182 q (T-H) 5898 2 (by decide) (by decide) h r
 dsimp only at cs
 rw[uov] at cs
 dsimp only at cs
 zify [hW,hT] at cs
 linear_combination cs
private theorem un7 {u₀ u₁:I->K} {q:ℕ}
 (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
 let exc2:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 (∑ i:I,uc6 q T H (ucC f i) (f.k i))=
  uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=by
 dsimp only
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have hpart: ∀ i:I,
  uc6 q T H (ucC f i) (f.k i)=
  (if i∈s0 then uc6 q T H 4197 0 else 0) +
  (if i∈s1 then uc6 q T H 3079 1 else 0) +
  (if i∈s2e then uc6 q T H 1961 2 else 0) +
  (if i∈s2r then uc6 q T H 2629 2 else 0) +
  (if i∈s3 then uc6 q T H 2022 3 else 0):=by
  intro i
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC]
  ·by_cases hr:i∈regular f<;>simp[s0,s1,s2e,s2r,s3,hki,hr,ucC]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC]
 simp only[hpart,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private theorem un6 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (kcap: ∀ i,f.k i<=3) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5669630)
 (Az:Finset I) (many:A6430<=Az.card) (forced:three f ⊆ Az)
 (gapLo:0<=G_val f.WF f.k Az):
 ufJ f < ∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:=by
 have hsplit (i:I):
  ((if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ)=
   (if i∈regular f then (1336:ℤ) else 0) +
   (if i∈three f then (122:ℤ) else 0) +
   (if i∈Az then (3922:ℤ)+(if f.k i=0 then 4472 else 0)+(if f.k i=1 then 2236 else 0) else 0):=by
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  by_cases hA:i∈Az
  ·interval_cases hki:f.k i
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,ucC]
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,ucC]
   ·by_cases hr:i∈regular f<;>simp[hA,hr,three,hki,ucC]
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,ucC]
  ·have n3:i ∉ three f:=fun h3=>hA (forced h3)
   by_cases hr:i∈regular f<;>simp[hA,hr,n3,ufg]
 have hsum:((∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ)=
  1336*((regular f).card:ℤ)+122*((three f).card:ℤ)+3922*(Az.card:ℤ) +
  4472*((Az.filter fun i=>f.k i=0).card:ℤ) +
  2236*((Az.filter fun i=>f.k i=1).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[hsplit,Finset.sum_add_distrib,<- Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 have ha3:(Az.filter fun i=>3<=f.k i).card=(three f).card:=by
  have heq:(Az.filter fun i=>3<=f.k i)=three f:=by
   ext i
   simp only[Finset.mem_filter,three,Finset.mem_univ,true_and]
   have hk:=kcap i
   constructor
   ·intro h;omega
   ·intro h;exact ⟨forced (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),by omega⟩
  rw[heq]
 have hapart:(Az.filter fun i=>f.k i=0).card+(Az.filter fun i=>f.k i=1).card +
  (Az.filter fun i=>f.k i=2).card+(Az.filter fun i=>3<=f.k i).card=Az.card:=by
  have hp: ∀ i∈Az,
   (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
   (if f.k i=2 then 1 else 0)+(if 3<=f.k i then 1 else 0)=1:=by
   intro i _;have:=kcap i;interval_cases f.k i<;>decide
  have hs:=Finset.sum_congr (s₁:=Az) rfl hp
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one] at hs
  exact hs
 have hG:G_val f.WF f.k Az=
  (f.WF:ℤ)-1048574+((Az.filter fun i=>f.k i=0).card:ℤ) -
   ((Az.filter fun i=>f.k i=1).card:ℤ)-3*((Az.filter fun i=>f.k i=2).card:ℤ) -
   5*((three f).card:ℤ):=by
  unfold G_val
  rw[ha3,show ((wY-1:ℕ):ℤ)=1048574 by decide]
  push_cast
  ring
 have hW:(ufJ f:ℤ)=
  3922*A6430-1+1336*((regular f).card:ℤ) +
   1118*(235920-((f.WF-5242874:ℕ):ℤ))+2358*((three f).card:ℤ):=by
  unfold ufJ A6430
  omega
 apply Int.ofNat_lt.mp
 rw[hsum,hW]
 rw[hG] at gapLo
 change (A6430:ℕ)<=Az.card at many
 have hA:(1476740:ℤ)<=(Az.card:ℤ):=by exact_mod_cast many
 have hpartZ:((Az.filter fun i=>f.k i=0).card:ℤ) +
  ((Az.filter fun i=>f.k i=1).card:ℤ)+((Az.filter fun i=>f.k i=2).card:ℤ) +
  ((three f).card:ℤ)=(Az.card:ℤ):=by
  rw[<- ha3];exact_mod_cast hapart
 have hA6430:(A6430:ℤ)=1476740:=rfl
 rw[hA6430]
 have hwfZ:((f.WF-5242874:ℕ):ℤ)=(f.WF:ℤ)-5242874:=by omega
 rw[hwfZ]
 linarith only[gapLo,hA,hpartZ]
private theorem usE (wf nr n₃:ℕ) (hwfLo:5242874<=wf) (hwfHi:wf<=5669630)
 (hnr:1000*(wf-5242874)+1300*2097152<=318339000+1197*n₃+1300*(nr+285962)):
 let W:=3922*1476740+1336*nr+1118*235920+2358*n₃-1118*(wf-5242874)-1
 1048575*5903<=W/\1048575*5898<=W-wf/\wf<=W:=by
 dsimp only;omega
private theorem usF (wf nr n₃ Wq:ℕ) (hwfLo:5242874<=wf) (hwfHi:wf<=5669630)
 (hn₃:n₃<=95320)
 (hwt:Wq+1336*nr<=
  (3922*1476740+1336*nr+1118*235920+2358*n₃-1118*(wf-5242874)-1) +
   2183*(wf-1048574)):
 Wq<=15891209299:=by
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
  (34063082236788148+659617155614*count f.k 0+1934279925758*count f.k 3<=559087022688*(f.WF-5242874)+362435602076*count f.k 1+4715411819*(Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card):=by
 let exc2:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 have h3eq:(three f).card=count f.k 3:=rfl
 have hpart:count f.k 0+count f.k 1+count f.k 3+(regular f).card+exc2.card=2097152:=by
  have hp: ∀ i:I,
   (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
   (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
   (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
   intro i
   have hk:=kcap i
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
  rw[hreg] at hs
  exact hs
 by_cases hpass:ulO q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card
 ·left
  let H:=mixed q f.F
  let T:=1717368786*q
  let W:=ufJ f
  have hWint:(W:ℤ)=
   3922*A6430-1+1336*((regular f).card:ℤ) +
   1118*(235920-((f.WF-5242874:ℕ):ℤ))+2358*(count f.k 3:ℤ):=by
   dsimp only[W,ufJ,A6430]
   rw[h3eq]
   omega
  have hWFint:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have hp0:0<ueB q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=by
   have he:=unk q hq false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card hpart
   rw[ite_eq_right Bool.false_ne_true,zero_mul,<- hWint,hWFint] at he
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
  have hRegLo:1000*(f.WF-5242874)+1300*2097152<=318339000+1197*(three f).card+1300*((regular f).card+285962):=by
   clear * - short hpart hEvCap' h3eq
   omega
  obtain ⟨hsr,hcr,hWle⟩:=usE f.WF (regular f).card (three f).card wfLo wfHi hRegLo
  have hrt:q*5903<=T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*5898<=T-H+1:=by rcases hq with rfl | rfl<;>omega
  have hloc (i:I):
   uc6 q T H (ucC f i) (f.k i)=
    (Fintype.card (Seeds (ucC f i) 2183 q T):ℤ) -
     Fintype.card (Seeds (ucC f i-f.k i) 2182 q (T-H)):=by
   have hd:ucC f i<=4197:=by unfold ucC;split_ifs<;>omega
   have hr1:q*(2183+2*ucC f i)<=T+1:=by rcases hq with rfl | rfl<;>omega
   have hr2:q*(2182+2*(ucC f i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (ucC f i) (f.k i)
    rcases hq with rfl | rfl<;>omega
   have a:=udb (ucC f i) 2183 q T hr1
   have b:=udb (ucC f i-f.k i) 2182 q (T-H) hr2
   unfold uc6
   zify [hT] at a b
   linarith only[a,b]
  have hlow:=(uki wY W 2183 q T 5903 (by decide) hsr).1
  have hhigh:=(uki wY (W-f.WF) 2182 q (T-H) 5898 (by decide) hcr).2
  have hse:=un8 W q T hsr hrt
  have hce:=un5 W f.WF q T H hWle hT hcr hrc
  let R:=↥(regular f)
  have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):ucC f r.val=2629:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[ucC,hr,r.property]
  have hTestsSum:
   (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 2183 668 5903 (T+2183*H)))=
    (regular f).card*(feeRows 2629 2183 668 5903*(T+2183*H+1)):=by
   exact uvr 2629 2183 668 5903 (T+2183*H) (by decide)
    (by decide) _ (fun r:R=>ucC f r.val) hRcard hRdepth
  have hsurp:
   (∑ i,Fintype.card (Seeds (ucC f i) 2183 q T)) +
    (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 2183 668 5903 (T+2183*H))) +
    Fintype.card (TotalSlots wY (W-wdeg wY f.F) 2182 q (T-H) 5898) <
   Fintype.card (TotalSlots wY W 2183 q T 5903) +
    ∑ i,Fintype.card (Seeds (ucC f i-f.k i) 2182 q (T-H)):=by
   rw[f.fw,hTestsSum]
   have hlin:(linearDimension wY (W-f.WF) 2182 q (T-H) 5898 2:ℤ) +
    2*((∑ i,uc6 q T H (ucC f i) (f.k i)) +
     ((regular f).card:ℤ)*(feeRows 2629 2183 668 5903:ℤ)*((T:ℤ)+2183*H+1)) <
    (linearDimension wY W 2183 q T 5903 1:ℤ):=by
    rw[un7 f T H kcap]
    change (linearDimension 1048575 (W-f.WF) 2182 q (T-H) 5898 2:ℤ)+_ <
     (linearDimension 1048575 W 2183 q T 5903 1:ℤ)
    rw[hse,hce]
    unfold ueB at hpos
    dsimp only[T,H,W,exc2] at hpos ⊢
    linarith only[hpos]
   simp only[hloc,Finset.sum_sub_distrib,<- Nat.cast_sum] at hlin
   have hcast:(((regular f).card*(feeRows 2629 2183 668 5903*(T+2183*H+1)):ℕ):ℤ)=
    ((regular f).card:ℤ)*(feeRows 2629 2183 668 5903:ℤ)*((T:ℤ)+2183*H+1):=by
    push_cast;ring
   omega
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=plane52.usG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=2183) (q:=q) (T:=T) (H:=H) (J:=5903)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (ucC f) (ufg f)
   (Subtype.val:R->I) (fun _=>668) (regular f) 668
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
  have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree<=1717460472*q:=by
   intro j a
   have:T+2183*H<=1717460472*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have hWmax:ubm Q wY<=15891209299:=by
   have h1:ubm Q wY+1336*(regular f).card<=
    W+2183*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   exact usF f.WF (regular f).card (three f).card (ubm Q wY) wfLo wfHi vCap h1
  have hRoot: ∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (van z hz)
    (fun i=>by rw[udz];exact agree z hz i)
    (un6 f kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (gapLo z hz))
  have hDef: ∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(3638:ℤ)*((Az z).card-(A6430:ℤ))<=87649499:=by
   intro z hz
   have hsite (i:I):
    (7276:ℤ)+1065*ucU.charge (f.k i) +
     (if i∈three f then (2358:ℤ) else 0)<=
     lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have o:=ord i
    have hk:=kcap i
    have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
    unfold resultantOrder ucC at o
    unfold ucU.charge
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
   have hintW:(ubm Q wY:ℤ)+1336*((regular f).card:ℤ)<=
    (3922*A6430-1+1336*((regular f).card:ℤ) +
     1118*(235920-((f.WF-5242874:ℕ):ℤ))+2358*((three f).card:ℤ)) +
    2183*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub hfl] at this
    rw[hWint,<- h3eq,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   push_cast at hsumL ⊢
   change _<=(87649499:ℤ)
   simp only [show (A6430:ℤ)=1476740 from rfl] at hintW ⊢
   omega
  exact ⟨Q,E,qn,qd.trans (by decide),hEcard,hSeed,hWmax,hRoot,hDef⟩
 ·right
  exact usD q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card h3 vCap (by clear * - wfHi;omega) hpass
end plAdd0
theorem planeFromReceipts (t n m v e:Nat) (vn:v<=t)
 (a:387367865527*t+1789680028195*n+664949298411*m+4026509*e<=
  176009610238532935+54936838272*v)
 (b:34063082236788148+659617155614*n+1934279925758*v<=
  559087022688*t+362435602076*m+4715411819*e) :
 t+2*(n+m)<=529397:=by
 have ab:=Nat.add_le_add (Nat.mul_le_mul_left 35000 a) b
 have vt:=Nat.mul_le_mul_left 1920855059594242 vn
 have estimate:11636431504391462*(t+2*(n+m))<=6160302295266415936852:=by
  clear a b vn
  omega
 clear a b vn ab vt
 omega
def uj2 (u₀ u₁:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 plane52.uj2 u₀ u₁ q S P Az\/plAdd0.uj2 u₀ u₁ q S P Az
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
  f.WF-5242874+2*(count f.k 0+count f.k 1)<=529397:=by
 rcases plane52.usB hq f wfLo wfHi height kcap h3 pCap evCap vCap S P Az deg van many agree forced gapLo gapHi short with paid|a
 ·exact Or.inl (Or.inl paid)
 rcases plAdd0.usB hq f wfLo wfHi height kcap h3 pCap evCap vCap S P Az deg van many agree forced gapLo gapHi short with paid|b
 ·exact Or.inl (Or.inr paid)
 exact Or.inr (planeFromReceipts _ _ _ _ _ h3 a b)
theorem uCrU (t n m:ℕ) (h:t+2*(n+m)<=529397):t+2*(n+m)<=529398:=by omega
open ucb
theorem planePayment {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 {S:Finset K} {P:K->K[X]} {Az:K->Finset I} (paid:uj2 u₀ u₁ q S P Az):
 FamilyPayment u₀ u₁ q S P Az (0x526f1e874dd20000*q-500000000*q):=by
 rcases paid with paid|paid
 ·obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
  have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5936200000000000000*q):=
   SliceTicket.lineOrder Q 10445 42915 (557155259*q) 46609548119 271260799
    (plane52.priceWitness q) (plane52.priced q hq) qn qd ht wt
    (fun z hz=>van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
    (fun z hz=>deficit z (Finset.mem_sdiff.mp hz).1)
  refine ⟨E,1,fun _=>S \ E,fun _=>5936200000000000000*q,fun _=>Finset.sdiff_subset,?_,fun _=>ticket,?_⟩
  ·intro z hz
   by_cases he:z∈E
   ·exact Finset.mem_union_left _ he
   ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
  ·rw[Fin.sum_univ_one];omega
 ·obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
  have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (5936200000000000000*q):=
   SliceTicket.lineOrder Q 3638 14635 (1717460472*q) 15891209299 87649499
    (plAdd0.priceWitness q) (plAdd0.priced q hq) qn qd ht wt
    (fun z hz=>van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
    (fun z hz=>deficit z (Finset.mem_sdiff.mp hz).1)
  refine ⟨E,1,fun _=>S \ E,fun _=>5936200000000000000*q,fun _=>Finset.sdiff_subset,?_,fun _=>ticket,?_⟩
  ·intro z hz
   by_cases he:z∈E
   ·exact Finset.mem_union_left _ he
   ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
  ·rw[Fin.sum_univ_one];omega
end ProximityPrize.SubmissionBinaryLower.ueX
