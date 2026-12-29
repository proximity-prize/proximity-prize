import ProximityPrize.SubmissionBinaryLower.GateShort41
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
namespace uAn5
private theorem uox0:affineMoments 1048575 3143 25725 3144=![4943940,10359202280,0,0x26974a8050ad24,0x163623c94a6f27306,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uox1:affineMoments 1048575 3143 25725 25724=![75924170,1034852357630,0,0xf0f1f1141923d14,0x3f55c6c232326b960f8,0,0,0]:=by
 apply udB 1048575 3143 25725 3144 11290 0 3143 0 3144 0 0 (by decide) _ _ uox0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uox:affineMoments 1048575 3143 25725 25725=![75927313,1034933208162,0,0xf0f6c2c22b536fb,0x3f57aaffc19dd48a8dc,0,0,0]:=by
 rw[show (25725:ℕ)=25724+1 by decide,momentsNext,uox1]
 decide +kernel
private theorem uoy:moments 1048575 3143 25725=
 (75927313,1034933208162,0xf0f6c2c22b536fb,0x3f57aaffc19dd48a8dc):=by
 rw[uj1,uox];rfl
private theorem uou0:affineMoments 1048575 3142 25720 3143=![4940796,10349320688,0,0x268dde01b2d918,0x162ee898e233c13b2,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uou1:affineMoments 1048575 3142 25720 25719=![75885876,1034122303272,0,0xf0c66d585696080,0x3f472be554ae7abc0fa,0,0,0]:=by
 apply udB 1048575 3142 25720 3143 11288 0 3142 0 3143 0 0 (by decide) _ _ uou0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uou:affineMoments 1048575 3142 25720 25720=![75889018,1034203112370,0,0xf0cb3e648ed0887,0x3f490fcb4753781983b,0,0,0]:=by
 rw[show (25720:ℕ)=25719+1 by decide,momentsNext,uou1]
 decide +kernel
private theorem uov:moments 1048575 3142 25720=
 (75889018,1034203112370,0xf0cb3e648ed0887,0x3f490fcb4753781983b):=by
 rw[uj1,uou];rfl
private theorem loc0:rankKerD 8738 3143=202043989213/\localMoment 8738 3143=1402271235855660:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc1:rankKerD 8738 3142=201990153712/\localMoment 8738 3142=1401821259073079:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc2:rankKerD 8737 3142=201940173035/\localMoment 8737 3142=1401341432686216:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc3:rankKerD 8736 3142=201890198643/\localMoment 8736 3142=1400861716123443:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc4:rankKerD 9110 3143=221078312419/\localMoment 9110 3143=1588554007227496:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc5:rankKerD 9108 3142=220914375177/\localMoment 9108 3142=1587001778631339:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc6:rankKerD 11291 3143=350178007690/\localMoment 11291 3143=3020730980927282:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc7:rankKerD 11288 3142=349882999687/\localMoment 11288 3142=3017363003422979:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1106,14513410322,180,122,428043,11364870986,(if q=1 then 25876184156 else 46071059251),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 8738 38296 40818958059 289470299 q (522194445*q)
  (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
noncomputable def ufJ {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 17476*A6430+744*(regular f).card+0*235920+5106*(three f).card -
  0*(f.WF-5242874)-1
noncomputable def ucC {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if f.k i=0 then 8738
 else if f.k i=1 then 8738
 else if f.k i=2 then (if i∈regular f then 9110 else 8738)
 else 11291
noncomputable def ufg {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 372 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (rankKerD m 3143:ℤ)*(T+1)-q*localMoment m 3143 -
  ((rankKerD (m-k) 3142:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 3142)
def uhE (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 8738 0 +
 (n₁:ℤ)*uc6 q T H 8738 1 +
 (nₑ:ℤ)*uc6 q T H 8738 2 +
 (nᵣ:ℤ)*uc6 q T H 9110 2 +
 (n₃:ℤ)*uc6 q T H 11291 3
def ueB (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 let T:=522062439*q
 ((W+1)*(((T:ℤ)+1)*75927313-q*1034933208162) -
  (((T:ℤ)+1)*1085204972036241147-q*18695392308449344268508)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*75889018-q*1034203112370) -
  (((T:ℤ)-H+1)*1084439411936790663-q*18678552426245194356795)) -
 2*(uhE q T H n₀ n₁ n₃ nᵣ nₑ +
  (nᵣ:ℤ)*(feeRows 9110 3143 372 25724:ℤ)*((T:ℤ)+3143*H+1))
def ug6 (q:ℕ) (upper:Bool) (t n₀ n₁ n₃ nₑ:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -12755772500691965315345+39617771703171550*t+104363913112658816*n₀+52178804390488782*n₁-45367090365242652*n₃+257773541368*nₑ
  else
   -12755291241689027625179+39617768515832794*t+104364213570368228*n₀+52179109046575062*n₁-45362938354907004*n₃+566627476576*nₑ
 else
  if upper=false then
   -25511544976954439786440+79235543330454082*t+208727826025407494*n₀+104357608681028780*n₁-90734180643584708*n₃+515547082736*nₑ
  else
   -25510582458948564406108+79235536955776570*t+208728426940826318*n₀+104358217993201340*n₁-90725876622913412*n₃+1133254953152*nₑ
theorem unk (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
 (t:ℤ) (n₀ n₁ n₃ nᵣ nₑ:ℕ) (partition:n₀+n₁+n₃+nᵣ+nₑ=2097152):
 ueB q (17476*A6430-1+744*(nᵣ:ℤ)+0*(235920-t)+5106*(n₃:ℤ))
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
 1000*t+1317*(n₀+n₁)<=322017000+1145*n₃:=by
 unfold ulO at hfail
 by_cases h0:0<ug6 q false t n₀ n₁ n₃ nₑ
 ·have h1:ug6 q true t n₀ n₁ n₃ nₑ<=0:=le_of_not_gt (fun h=>hfail ⟨h0,h⟩)
  rcases hq with rfl|rfl<;>unfold ug6 at h1<;>omega
 ·have h1:ug6 q false t n₀ n₁ n₃ nₑ<=0:=le_of_not_gt h0
  rcases hq with rfl|rfl<;>unfold ug6 at h1<;>omega
def uj2 (u₀ u₁:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=38296/\
  E.card<=2097152*(42*q)/\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=522194445*q)/\
  ubm Q wY<=40818958059/\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(8738:ℤ)*((Az z).card-(A6430:ℤ))<=289470299)
private theorem un8 (W q T:ℕ) (h:1048575*25724<=W) (r:q*25724<=T+1):
 (linearDimension 1048575 W 3143 q T 25724 1:ℤ)=
  ((W:ℤ)+1)*(((T:ℤ)+1)*75927313-q*1034933208162) -
   (((T:ℤ)+1)*1085204972036241147-q*18695392308449344268508):=by
 have ss:=ulF 1048575 W 3143 q T 25724 1 (by decide) (by decide) h r
 dsimp only at ss;rw[uoy] at ss;dsimp only at ss;zify at ss;linear_combination ss
private theorem un5 (W WF q T H:ℕ) (hW:WF<=W) (hT:H<=T)
 (h:1048575*25719<=W-WF) (r:q*25719<=T-H+1):
 (linearDimension 1048575 (W-WF) 3142 q (T-H) 25719 2:ℤ)=
  ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*75889018-q*1034203112370) -
   (((T:ℤ)-H+1)*1084439411936790663-q*18678552426245194356795):=by
 have cs:=ulF 1048575 (W-WF) 3142 q (T-H) 25719 2 (by decide) (by decide) h r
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
   (if i∈s0 then uc6 q T H 8738 0 else 0) +
   (if i∈s1 then uc6 q T H 8738 1 else 0) +
   (if i∈s2e then uc6 q T H 8738 2 else 0) +
   (if i∈s2r then uc6 q T H 9110 2 else 0) +
   (if i∈s3 then uc6 q T H 11291 3 else 0):=by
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
   (if i∈Az then 17476 else 0)+(if i∈regular f then 744 else 0) +
   (if i∈three f then 5106 else 0):=by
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
  17476*(Az.card:ℤ)+744*((regular f).card:ℤ)+5106*((three f).card:ℤ):=by
  simp only[hsite,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,
   Finset.sum_const,smul_eq_mul];push_cast;ring
 have hW:(ufJ f:ℤ)=
  17476*A6430-1+744*((regular f).card:ℤ)+5106*((three f).card:ℤ):=by
  unfold ufJ A6430;omega
 apply Int.ofNat_lt.mp;rw[hsum,hW]
 have hA:(1476740:ℤ)<=(Az.card:ℤ):=by exact_mod_cast many
 have hA6430:(A6430:ℤ)=1476740:=rfl
 rw[hA6430];omega
private theorem usE (wf nr n₃:ℕ) (hwfLo:5242874<=wf) (hwfHi:wf<=5669630)
 (hnr:2097152-243000-285962<=nr):
 let W:=17476*1476740+744*nr+0*235920+5106*n₃-0*(wf-5242874)-1
 1048575*25724<=W/\1048575*25719<=W-wf/\wf<=W:=by
 dsimp only;omega
private theorem usF (wf nr n₃ Wq:ℕ) (hwfLo:5242874<=wf) (hwfHi:wf<=5669630)
 (hn₃:n₃<=95320)
 (hwt:Wq+744*nr<=
  (17476*1476740+744*nr+0*235920+5106*n₃-0*(wf-5242874)-1) +
   3143*(wf-1048574)):
 Wq<=40818958059:=by
 omega
theorem usB {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5669630)
 (height:mixed q f.F<=42*q) (kcap: ∀ i,f.k i<=3)
 (h3:count f.k 3<=f.WF-5242874)
 (pCap:count f.k 0+count f.k 1<=245616+2*count f.k 3)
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
 (gapHi: ∀ z∈S,G_val f.WF f.k (Az z)<=92100)
 (coarseP:count f.k 0+count f.k 1<=243000+2*count f.k 3):
 uj2 u₀ u₁ q S P Az\/
  (1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=322017000+1145*count f.k 3):=by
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
  let T:=522062439*q
  let W:=ufJ f
  have hWint:(W:ℤ)=
   17476*A6430-1+744*((regular f).card:ℤ) +
   0*(235920-((f.WF-5242874:ℕ):ℤ))+5106*(count f.k 3:ℤ):=by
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
  have hRegLo:2097152-243000-285962<=(regular f).card:=by
   clear * - hpart hEvCap' coarseP
   omega
  obtain ⟨hsr,hcr,hWle⟩:=usE f.WF (regular f).card (three f).card wfLo wfHi hRegLo
  have hrt:q*25724<=T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*25719<=T-H+1:=by rcases hq with rfl | rfl<;>omega
  have hloc (i:I):
   uc6 q T H (ucC f i) (f.k i)=
    (Fintype.card (Seeds (ucC f i) 3143 q T):ℤ) -
     Fintype.card (Seeds (ucC f i-f.k i) 3142 q (T-H)):=by
   have hd:ucC f i<=11291:=by unfold ucC;split_ifs<;>omega
   have hr1:q*(3143+2*ucC f i)<=T+1:=by rcases hq with rfl | rfl<;>omega
   have hr2:q*(3142+2*(ucC f i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (ucC f i) (f.k i)
    rcases hq with rfl | rfl<;>omega
   have a:=udb (ucC f i) 3143 q T hr1
   have b:=udb (ucC f i-f.k i) 3142 q (T-H) hr2
   unfold uc6;zify [hT] at a b;linarith only[a,b]
  have hlow:=(uki wY W 3143 q T 25724 (by decide) hsr).1
  have hhigh:=(uki wY (W-f.WF) 3142 q (T-H) 25719 (by decide) hcr).2
  have hse:=un8 W q T hsr hrt
  have hce:=un5 W f.WF q T H hWle hT hcr hrc
  let R:=↥(regular f)
  have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):ucC f r.val=9110:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[ucC,hr,r.property]
  have hTestsSum:
   (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 3143 372 25724 (T+3143*H)))=
    (regular f).card*(feeRows 9110 3143 372 25724*(T+3143*H+1)):=by
   exact VxS 9110 3143 372 25724 (T+3143*H) (by decide)
    (by decide) _ (fun r:R=>ucC f r.val) hRcard hRdepth
  have hsurp:
   (∑ i:I,Fintype.card (Seeds (ucC f i) 3143 q T)) +
    (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 3143 372 25724 (T+3143*H))) +
    Fintype.card (TotalSlots wY (W-wdeg wY f.F) 3142 q (T-mixed q f.F) (25724-5)) <
   Fintype.card (TotalSlots wY W 3143 q T 25724) +
    (∑ i:I,Fintype.card (Seeds (ucC f i-f.k i) 3142 q (T-H))):=by
   rw[hTestsSum,f.fw]
   have hlin:
    (linearDimension wY (W-f.WF) 3142 q (T-H) 25719 2:ℤ) +
     2*((∑ i:I,uc6 q T H (ucC f i) (f.k i)) +
     ((regular f).card:ℤ)*(feeRows 9110 3143 372 25724:ℤ)*((T:ℤ)+3143*H+1)) <
    (linearDimension wY W 3143 q T 25724 1:ℤ):=by
    rw[un7 f T H kcap]
    change (linearDimension 1048575 (W-f.WF) 3142 q (T-H) 25719 2:ℤ)+_ <
     (linearDimension 1048575 W 3143 q T 25724 1:ℤ)
    rw[hse,hce]
    unfold ueB at hpos
    dsimp only[T,H,W,exc2] at hpos ⊢
    linarith only[hpos]
   simp only[hloc,Finset.sum_sub_distrib,<- Nat.cast_sum] at hlin
   have hcast:(((regular f).card*(feeRows 9110 3143 372 25724*(T+3143*H+1)):ℕ):ℤ)=
    ((regular f).card:ℤ)*(feeRows 9110 3143 372 25724:ℤ)*((T:ℤ)+3143*H+1):=by
    push_cast;ring
   have h1:2*(Fintype.card (TotalSlots wY (W-f.WF) 3142 q (T-H) 25719):ℤ)<=
    (linearDimension wY (W-f.WF) 3142 q (T-H) 25719 2:ℤ):=by exact_mod_cast hhigh
   have h2:(linearDimension wY W 3143 q T 25724 1:ℤ)<=
    2*(Fintype.card (TotalSlots wY W 3143 q T 25724):ℤ):=by exact_mod_cast hlow
   zify at *;linarith only[hlin,hcast,h1,h2]
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=usG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=3143) (q:=q) (T:=T) (H:=H) (J:=25724)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (ucC f) (ufg f)
   (Subtype.val:R->I) (fun _=>372) (regular f) 372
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
  have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree<=522194445*q:=by
   intro j a
   have:T+3143*H<=522194445*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have hWmax:ubm Q wY<=40818958059:=by
   have h1:ubm Q wY+744*(regular f).card<=
    W+3143*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   exact usF f.WF (regular f).card (three f).card (ubm Q wY) wfLo wfHi vCap h1
  have hRoot: ∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (van z hz)
    (fun i=>by rw[udz];exact agree z hz i)
    (un6 f kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (gapLo z hz))
  have hDef: ∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(8738:ℤ)*((Az z).card-(A6430:ℤ))<=289470299:=by
   intro z hz
   have hsite (i:I):
    (17476:ℤ)+3143*ucU.charge (f.k i) +
     (if i∈three f then (5106:ℤ) else 0)<=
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
   have hintW:(ubm Q wY:ℤ)+744*((regular f).card:ℤ)<=
    (17476*A6430-1+744*((regular f).card:ℤ) +
     0*(235920-((f.WF-5242874:ℕ):ℤ))+5106*((three f).card:ℤ)) +
    3143*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub hfl] at this
    rw[hWint,<- h3eq,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   have hce:(∑ i∈Az z,ucU.charge (f.k i))=∑ i∈Az z,(2*(f.k i:ℤ)-1):=
    Finset.sum_congr rfl fun i _=>by unfold ucU.charge;rw[min_eq_left (kcap i)]
   rw[hce] at hsumL
   push_cast at hsumL hgg ⊢
   change _<=(289470299:ℤ)
   simp only [show (A6430:ℤ)=1476740 from rfl] at hintW ⊢
   linarith only[hintW,hsumL,hgg]
  exact ⟨Q,E,qn,qd.trans (by decide),hEcard,hSeed,hWmax,hRoot,hDef⟩
 ·right
  exact usD q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card h3 vCap (by clear * - wfHi;omega) hpass
theorem hpp (t p v:ℕ) (fourth:1000*t+1317*p<=322017000+1145*v):
 p<=244600+2*v:=by omega
end uAn5
end ProximityPrize.SubmissionBinaryLower.ueX
