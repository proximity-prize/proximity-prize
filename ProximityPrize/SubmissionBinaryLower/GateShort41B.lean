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
namespace uAZF
private theorem uox0:affineMoments 1048575 4263 23741 4264=![9092980,25842249160,0,0x60450dd605db54,0x4b26e8050b226f5ae,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uox1:affineMoments 1048575 4263 23741 23740=![92128906,1188469771918,0,0x114b63d7fc24f324,0x43738bbfa6d22adc690,0,0,0]:=by
 apply udB 1048575 4263 23741 4264 9738 0 4263 0 4264 0 0 (by decide) _ _ uox0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uox:affineMoments 1048575 4263 23741 23741=![92133169,1188570975538,0,0x114bc45bdfd2165b,0x4375bb2411a8e7b66f4,0,0,0]:=by
 rw[show (23741:ℕ)=23740+1 by decide,momentsNext,uox1]
 decide +kernel
private theorem uoy:moments 1048575 4263 23741=
 (92133169,1188570975538,0x114bc45bdfd2165b,0x4375bb2411a8e7b66f4):=by
 rw[uj1,uox];rfl
private theorem uou0:affineMoments 1048575 4262 23736 4263=![9088716,25824071728,0,0x6033b7fe25e7b8,0x4b14dd3d2dfd54aea,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uou1:affineMoments 1048575 4262 23736 23735=![92088116,1187691177496,0,0x11487d51aad51cb0,0x4364978192f66e55482,0,0,0]:=by
 apply udB 1048575 4262 23736 4263 9736 0 4262 0 4263 0 0 (by decide) _ _ uou0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uou:affineMoments 1048575 4262 23736 23736=![92092378,1187792336066,0,0x1148ddca8ee30087,0x4366c68818f6ab47733,0,0,0]:=by
 rw[show (23736:ℕ)=23735+1 by decide,momentsNext,uou1]
 decide +kernel
private theorem uov:moments 1048575 4262 23736=
 (92092378,1187792336066,0x1148ddca8ee30087,0x4366c68818f6ab47733):=by
 rw[uj1,uou];rfl
private theorem loc0:rankKerD 7971 4263=211389186590/\localMoment 7971 4263=1453332824704122:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc1:rankKerD 7971 4262=211350537698/\localMoment 7971 4262=1452982253004578:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc2:rankKerD 7970 4262=211291669376/\localMoment 7970 4262=1452440660303375:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc3:rankKerD 7969 4262=211232809579/\localMoment 7969 4262=1451899203490672:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc4:rankKerD 8402 4263=237560296613/\localMoment 8402 4263=1699696838484612:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc5:rankKerD 8400 4262=237391351211/\localMoment 8400 4262=1698085128787915:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc6:rankKerD 9763 4263=330601012638/\localMoment 9763 4263=2658838378260090:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc7:rankKerD 9760 4262=330315812131/\localMoment 9760 4262=2655768063245995:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1340,15496648386,180,105,428060,13769922316,(if q=1 then 29264473550 else 51645117648),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 7971 40792 43584417859 350844899 q (430965052*q)
  (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
noncomputable def ufJ {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 15942*A6430+862*(regular f).card+0*235920+3584*(three f).card -
  0*(f.WF-5242874)-1
noncomputable def ucC {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if f.k i=0 then 7971
 else if f.k i=1 then 7971
 else if f.k i=2 then (if i∈regular f then 8402 else 7971)
 else 9763
noncomputable def ufg {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 431 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (rankKerD m 4263:ℤ)*(T+1)-q*localMoment m 4263 -
  ((rankKerD (m-k) 4262:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 4262)
def uhE (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 7971 0 +
 (n₁:ℤ)*uc6 q T H 7971 1 +
 (nₑ:ℤ)*uc6 q T H 7971 2 +
 (nᵣ:ℤ)*uc6 q T H 8402 2 +
 (n₃:ℤ)*uc6 q T H 9763 3
def ueB (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 let T:=430786006*q
 ((W+1)*(((T:ℤ)+1)*92133169-q*1188570975538) -
  (((T:ℤ)+1)*1246305620774229595-q*19910644270718227539700)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*92092378-q*1187792336066) -
  (((T:ℤ)-H+1)*1245489159018315911-q*19893401747465541285683)) -
 2*(uhE q T H n₀ n₁ n₃ nᵣ nₑ +
  (nᵣ:ℤ)*(feeRows 8402 4263 431 23740:ℤ)*((T:ℤ)+4263*H+1))
def ug6 (q:ℕ) (upper:Bool) (t n₀ n₁ n₃ nₑ:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -12587980439447948510079+39670920001418580*t+101429401502492224*n₀+50711185941554122*n₁-48011184975900324*n₃+315010258370*nₑ
  else
   -12587844082162832120553+39670916133538704*t+101430049765266964*n₀+50711839149267910*n₁-48006667314702372*n₃+973162195106*nₑ
 else
  if upper=false then
   -25175960849679495245404+79341839910744782*t+202858802769528210*n₀+101422371765388650*n₁-96022369840348600*n₃+630020516740*nₑ
  else
   -25175688135109262466352+79341832174985030*t+202860099295077690*n₀+101423678180816226*n₁-96013334517952696*n₃+1946324390212*nₑ
theorem unk (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
 (t:ℤ) (n₀ n₁ n₃ nᵣ nₑ:ℕ) (partition:n₀+n₁+n₃+nᵣ+nₑ=2097152):
 ueB q (15942*A6430-1+862*(nᵣ:ℤ)+0*(235920-t)+3584*(n₃:ℤ))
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
 1000*t+1278*(2*n₀+n₁)<=317345000+1210*n₃:=by
 unfold ulO at hfail
 by_cases h0:0<ug6 q false t n₀ n₁ n₃ nₑ
 ·have h1:ug6 q true t n₀ n₁ n₃ nₑ<=0:=le_of_not_gt (fun h=>hfail ⟨h0,h⟩)
  rcases hq with rfl|rfl<;>unfold ug6 at h1<;>omega
 ·have h1:ug6 q false t n₀ n₁ n₃ nₑ<=0:=le_of_not_gt h0
  rcases hq with rfl|rfl<;>unfold ug6 at h1<;>omega
def uj2 (u₀ u₁:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=40792/\
  E.card<=2097152*(42*q)/\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=430965052*q)/\
  ubm Q wY<=43584417859/\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(7971:ℤ)*((Az z).card-(A6430:ℤ))<=350844899)
private theorem un8 (W q T:ℕ) (h:1048575*23740<=W) (r:q*23740<=T+1):
 (linearDimension 1048575 W 4263 q T 23740 1:ℤ)=
  ((W:ℤ)+1)*(((T:ℤ)+1)*92133169-q*1188570975538) -
   (((T:ℤ)+1)*1246305620774229595-q*19910644270718227539700):=by
 have ss:=ulF 1048575 W 4263 q T 23740 1 (by decide) (by decide) h r
 dsimp only at ss;rw[uoy] at ss;dsimp only at ss;zify at ss;linear_combination ss
private theorem un5 (W WF q T H:ℕ) (hW:WF<=W) (hT:H<=T)
 (h:1048575*23735<=W-WF) (r:q*23735<=T-H+1):
 (linearDimension 1048575 (W-WF) 4262 q (T-H) 23735 2:ℤ)=
  ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*92092378-q*1187792336066) -
   (((T:ℤ)-H+1)*1245489159018315911-q*19893401747465541285683):=by
 have cs:=ulF 1048575 (W-WF) 4262 q (T-H) 23735 2 (by decide) (by decide) h r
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
   (if i∈s0 then uc6 q T H 7971 0 else 0) +
   (if i∈s1 then uc6 q T H 7971 1 else 0) +
   (if i∈s2e then uc6 q T H 7971 2 else 0) +
   (if i∈s2r then uc6 q T H 8402 2 else 0) +
   (if i∈s3 then uc6 q T H 9763 3 else 0):=by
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
   (if i∈Az then 15942 else 0)+(if i∈regular f then 862 else 0) +
   (if i∈three f then 3584 else 0):=by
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
  15942*(Az.card:ℤ)+862*((regular f).card:ℤ)+3584*((three f).card:ℤ):=by
  simp only[hsite,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,
   Finset.sum_const,smul_eq_mul];push_cast;ring
 have hW:(ufJ f:ℤ)=
  15942*A6430-1+862*((regular f).card:ℤ)+3584*((three f).card:ℤ):=by
  unfold ufJ A6430;omega
 apply Int.ofNat_lt.mp;rw[hsum,hW]
 have hA:(1476740:ℤ)<=(Az.card:ℤ):=by exact_mod_cast many
 have hA6430:(A6430:ℤ)=1476740:=rfl
 rw[hA6430];omega
private theorem usE (wf nr n₃:ℕ) (hwfLo:5242874<=wf) (hwfHi:wf<=5669630)
 (hnr:2097152-50000-285962<=nr):
 let W:=15942*1476740+862*nr+0*235920+3584*n₃-0*(wf-5242874)-1
 1048575*23740<=W/\1048575*23735<=W-wf/\wf<=W:=by
 dsimp only;omega
private theorem usF (wf nr n₃ Wq:ℕ) (hwfLo:5242874<=wf) (hwfHi:wf<=5669630)
 (hn₃:n₃<=95320)
 (hwt:Wq+862*nr<=
  (15942*1476740+862*nr+0*235920+3584*n₃-0*(wf-5242874)-1) +
   4263*(wf-1048574)):
 Wq<=43584417859:=by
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
  (1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=317345000+1210*count f.k 3):=by
 by_cases satisfied:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=317345000+1210*count f.k 3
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
  let T:=430786006*q
  let W:=ufJ f
  have hWint:(W:ℤ)=
   15942*A6430-1+862*((regular f).card:ℤ) +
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
  have hEvCap':exc2.card+3*count f.k 3<=285962:=by rw[<- h3eq];exact evCap
  have hRegLo:2097152-50000-285962<=(regular f).card:=by
   clear * - hpart hEvCap' short satisfied
   omega
  obtain ⟨hsr,hcr,hWle⟩:=usE f.WF (regular f).card (three f).card wfLo wfHi hRegLo
  have hrt:q*23740<=T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*23735<=T-H+1:=by rcases hq with rfl | rfl<;>omega
  have hloc (i:I):
   uc6 q T H (ucC f i) (f.k i)=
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
  have hlow:=(uki wY W 4263 q T 23740 (by decide) hsr).1
  have hhigh:=(uki wY (W-f.WF) 4262 q (T-H) 23735 (by decide) hcr).2
  have hse:=un8 W q T hsr hrt
  have hce:=un5 W f.WF q T H hWle hT hcr hrc
  let R:=↥(regular f)
  have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):ucC f r.val=8402:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[ucC,hr,r.property]
  have hTestsSum:
   (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 4263 431 23740 (T+4263*H)))=
    (regular f).card*(feeRows 8402 4263 431 23740*(T+4263*H+1)):=by
   exact VxS 8402 4263 431 23740 (T+4263*H) (by decide)
    (by decide) _ (fun r:R=>ucC f r.val) hRcard hRdepth
  have hsurp:
   (∑ i:I,Fintype.card (Seeds (ucC f i) 4263 q T)) +
    (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 4263 431 23740 (T+4263*H))) +
    Fintype.card (TotalSlots wY (W-wdeg wY f.F) 4262 q (T-mixed q f.F) (23740-5)) <
   Fintype.card (TotalSlots wY W 4263 q T 23740) +
    (∑ i:I,Fintype.card (Seeds (ucC f i-f.k i) 4262 q (T-H))):=by
   rw[hTestsSum,f.fw]
   have hlin:
    (linearDimension wY (W-f.WF) 4262 q (T-H) 23735 2:ℤ) +
     2*((∑ i:I,uc6 q T H (ucC f i) (f.k i)) +
     ((regular f).card:ℤ)*(feeRows 8402 4263 431 23740:ℤ)*((T:ℤ)+4263*H+1)) <
    (linearDimension wY W 4263 q T 23740 1:ℤ):=by
    rw[un7 f T H kcap]
    change (linearDimension 1048575 (W-f.WF) 4262 q (T-H) 23735 2:ℤ)+_ <
     (linearDimension 1048575 W 4263 q T 23740 1:ℤ)
    rw[hse,hce]
    unfold ueB at hpos
    dsimp only[T,H,W,exc2] at hpos ⊢
    linarith only[hpos]
   simp only[hloc,Finset.sum_sub_distrib,<- Nat.cast_sum] at hlin
   have hcast:(((regular f).card*(feeRows 8402 4263 431 23740*(T+4263*H+1)):ℕ):ℤ)=
    ((regular f).card:ℤ)*(feeRows 8402 4263 431 23740:ℤ)*((T:ℤ)+4263*H+1):=by
    push_cast;ring
   have h1:2*(Fintype.card (TotalSlots wY (W-f.WF) 4262 q (T-H) 23735):ℤ)<=
    (linearDimension wY (W-f.WF) 4262 q (T-H) 23735 2:ℤ):=by exact_mod_cast hhigh
   have h2:(linearDimension wY W 4263 q T 23740 1:ℤ)<=
    2*(Fintype.card (TotalSlots wY W 4263 q T 23740):ℤ):=by exact_mod_cast hlow
   zify at *;linarith only[hlin,hcast,h1,h2]
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=usG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=4263) (q:=q) (T:=T) (H:=H) (J:=23740)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (ucC f) (ufg f)
   (Subtype.val:R->I) (fun _=>431) (regular f) 431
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
  have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree<=430965052*q:=by
   intro j a
   have:T+4263*H<=430965052*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have hWmax:ubm Q wY<=43584417859:=by
   have h1:ubm Q wY+862*(regular f).card<=
    W+4263*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   exact usF f.WF (regular f).card (three f).card (ubm Q wY) wfLo wfHi vCap h1
  have hRoot: ∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (van z hz)
    (fun i=>by rw[udz];exact agree z hz i)
    (un6 f kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (gapLo z hz))
  have hDef: ∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(7971:ℤ)*((Az z).card-(A6430:ℤ))<=350844899:=by
   intro z hz
   have hsite (i:I):
    (15942:ℤ)+4263*ucU.charge (f.k i) +
     (if i∈three f then (3584:ℤ) else 0)<=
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
   have hintW:(ubm Q wY:ℤ)+862*((regular f).card:ℤ)<=
    (15942*A6430-1+862*((regular f).card:ℤ) +
     0*(235920-((f.WF-5242874:ℕ):ℤ))+3584*((three f).card:ℤ)) +
    4263*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub hfl] at this
    rw[hWint,<- h3eq,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   have hce:(∑ i∈Az z,ucU.charge (f.k i))=∑ i∈Az z,(2*(f.k i:ℤ)-1):=
    Finset.sum_congr rfl fun i _=>by unfold ucU.charge;rw[min_eq_left (kcap i)]
   rw[hce] at hsumL
   push_cast at hsumL hgg ⊢
   change _<=(350844899:ℤ)
   simp only [show (A6430:ℤ)=1476740 from rfl] at hintW ⊢
   linarith only[hintW,hsumL,hgg]
  exact ⟨Q,E,qn,qd.trans (by decide),hEcard,hSeed,hWmax,hRoot,hDef⟩
 ·right
  exact usD q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card h3 vCap (by clear * - wfHi;omega) hpass
end uAZF
end ProximityPrize.SubmissionBinaryLower.ueX
