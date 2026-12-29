import ProximityPrize.SubmissionBinaryLower.GatePlane41
import ProximityPrize.SubmissionBinaryLower.F3PayYes73
set_option Elab.async false
set_option linter.all false
section UnitGroupOfStrongFourthGates6430
set_option autoImplicit false
section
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
  (lo:2*m<= J+s) (hi:b<= m) (n:ℕ) (g:R->ℕ)
  (cnt:Fintype.card R=n) (eq: ∀j,g j=m):
  (∑j,Fintype.card (ubo.Tests (g j) s b J T)) =
  n*(feeRows m s b J*(T+1)):=by
 simp only[eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,cnt,
  ubo.card_tests m s b J T lo hi]
 rfl
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
namespace uAY8
private theorem uow:
  affineMoments 1048575 1328 43336 1329 =
   ![883785,782444320,0,820451161621840,817374469765758100,0,0,0]:=
 uel' (by decide +kernel)
private theorem u2C:
  affineMoments 1048575 1328 43336 43335 =
   ![56688756,1246991164708,0,1307563723101914188,37786620355224312118420,0,0,0]:=udB_m uow (by decide +kernel)
private theorem uox:
  affineMoments 1048575 1328 43336 43336 =
   ![56690084,1247048713588,0,1307624067417879060,37789235376156649846540,0,0,0]:=udB_s u2C (by decide +kernel)
private theorem uoy:
  moments 1048575 1328 43336 =
   (56690084,1247048713588,1307624067417879060,37789235376156649846540):=by
 rw[uj1,uox];rfl
private theorem uot:
  affineMoments 1048575 1327 43331 1328 =
   ![882456,780679408,0,818600519903896,814916817564328468,0,0,0]:=
 uel' (by decide +kernel)
private theorem u2B:
  affineMoments 1048575 1327 43331 43330 =
   ![56640111,1245765489576,0,1306278510860544567,37745109524956553011828,0,0,0]:=udB_m uot (by decide +kernel)
private theorem uou:
  affineMoments 1048575 1327 43331 43331 =
   ![56641438,1245822988486,0,1306338802779218016,37747721973792673556998,0,0,0]:=udB_s u2B (by decide +kernel)
private theorem uov:
  moments 1048575 1327 43331 =
   (56641438,1245822988486,1306338802779218016,37747721973792673556998):=by
 rw[uj1,uou];rfl
private theorem uuX:
  rankKerD 14816 1328=278959712360/\localMoment 14816 1328=2880611472573892:=
 ubt.ubs' (by decide +kernel)
private theorem uuW:
  rankKerD 14816 1327=278758978208/\localMoment 14816 1327=2878442851922548:=
 ubt.ubs' (by decide +kernel)
private theorem u4Y:
  rankKerD 14814 1328=278882747705/\localMoment 14814 1328=2879445131637330:=
 ubt.ubs' (by decide +kernel)
private theorem uuT:
  rankKerD 14813 1327=278643620117/\localMoment 14813 1327=2876694775423204:=
 ubt.ubs' (by decide +kernel)
private theorem uuS:
  rankKerD 15354 1328=300049160375/\localMoment 15354 1328=3205931742246990:=
 ubt.ubs' (by decide +kernel)
private theorem uuR:
  rankKerD 15352 1327=299753143860/\localMoment 15352 1327=3202266597017916:=
 ubt.ubs' (by decide +kernel)
private theorem u4X:
  rankKerD 14812 1328=278805793678/\localMoment 14812 1328=2878279105587152:=
 ubt.ubs' (by decide +kernel)
private theorem uuQ:
  rankKerD 14810 1327=278528285921/\localMoment 14810 1327=2874947406837130:=
 ubt.ubs' (by decide +kernel)
private theorem uuV:
  rankKerD 21004 1328=567974846950/\localMoment 21004 1328=8206994754923840:=
 ubt.ubs' (by decide +kernel)
private theorem uuU:
  rankKerD 21001 1327=567396024603/\localMoment 21001 1327=8197303404892428:=
 ubt.ubs' (by decide +kernel)
noncomputable def ufJ {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 29624*A6430+1084*(regular f).card+2*235920+12388*(three f).card -
  2*(f.WF-5242874)-1
noncomputable def ucC {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if f.k i=0 then 14816
 else if f.k i=1 then 14814
 else if f.k i=2 then (if i∈regular f then 15354 else 14812)
 else 21004
noncomputable def ufg {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 542 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (rankKerD m 1328:ℤ)*(T+1)-q*localMoment m 1328 -
  ((rankKerD (m-k) 1327:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 1327)
def uhE (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 14816 0 +
 (n₁:ℤ)*uc6 q T H 14814 1 +
 (nₑ:ℤ)*uc6 q T H 14812 2 +
 (nᵣ:ℤ)*uc6 q T H 15354 2 +
 (n₃:ℤ)*uc6 q T H 21004 3
def ueB (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 let T:=1255046855*q
 ((W+1)*(((T:ℤ)+1)*56690084-q*1247048713588) -
  (((T:ℤ)+1)*1307624067417879060-q*37789235376156649846540)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*56641438-q*1245822988486) -
  (((T:ℤ)-H+1)*1306338802779218016-q*37747721973792673556998)) -
 2*(uhE q T H n₀ n₁ n₃ nᵣ nₑ +
  (nᵣ:ℤ)*(feeRows 15354 1328 542 43335:ℤ)*((T:ℤ)+1328*H+1))
def ug6 (q:ℕ) (upper:Bool) (t n₀ n₁ n₃ nₑ:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -30272502416922020467264+70964309290966694*t+192707278794926868*n₀+96337319980378000*n₁ -4980965587724*n₃+661793052464*nₑ
  else
   -30272543454486918052492+70964302154145506*t+192707340039236820*n₀+96337390914767596*n₁ +305080450696*n₃+742415514524*nₑ
 else
  if upper=false then
   -60545004809728249598330+141928618525389242*t+385414557436306526*n₀+192674639883995662*n₁ -9961931172916*n₃+1323586104928*nₑ
  else
   -60545086884858044768786+141928604251746866*t+385414679924926430*n₀+192674781752774854*n₁ +610160903924*n₃+1484831029048*nₑ
theorem unk (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
  (t:ℤ) (n₀ n₁ n₃ nᵣ nₑ:ℕ) (partition:n₀+n₁+n₃+nᵣ+nₑ=2097152):
  ueB q (29624*A6430-1+1084*(nᵣ:ℤ)+2*(235920-t)+12388*(n₃:ℤ))
   (t+5242874) ((if upper then 42 else 0)*q) n₀ n₁ n₃ nᵣ nₑ =
  ug6 q upper t n₀ n₁ n₃ nₑ:=by
 have part:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases hq with rfl | rfl<;>cases upper <;>
  norm_num[ueB,ug6,uhE,uc6,feeRows,A6430,
   uuX.1,uuX.2,uuW.1,uuW.2,
   u4Y.1,u4Y.2,uuT.1,uuT.2,
   uuS.1,uuS.2,uuR.1,uuR.2,
   u4X.1,u4X.2,uuQ.1,uuQ.2,
   uuV.1,uuV.2,uuU.1,uuU.2,part] <;>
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
  (t n₀ n₁ n₃ nₑ:ℕ) (h3:n₃<= t) (hv:n₃<=95315) (hfail: ¬ulO q t n₀ n₁ n₃ nₑ):
  1000*t+1334*(n₀+n₁)<=426595000:=by
 have result:1000*t+1334*(n₀+n₁)<=426595000:=by
  unfold ulO at hfail
  push Not at hfail
  by_cases h0:0<ug6 q false t n₀ n₁ n₃ nₑ
  .have h1:=hfail h0
   rcases hq with rfl | rfl<;>unfold ug6 at h1<;>omega
  .have h1:ug6 q false t n₀ n₁ n₃ nₑ<=0:=le_of_not_gt h0
   rcases hq with rfl | rfl<;>unfold ug6 at h1<;>omega
 exact result
def uj2 (u₀ u₁:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=48647 /\
  E.card<=2097152*(42*q) /\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=1255102631*q) /\
  ubm Q wY<=51092040755 /\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0) /\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(14815:ℤ)*((Az z).card-(A6430:ℤ))<=121872660)
private theorem un8 (W q T:ℕ) (h:1048575*43335<= W) (r:q*43335<= T+1):
  (linearDimension 1048575 W 1328 q T 43335 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*56690084-q*1247048713588) -
    (((T:ℤ)+1)*1307624067417879060-q*37789235376156649846540):=by
 have ss:=ulF 1048575 W 1328 q T 43335 1 (by decide) (by decide) h r
 dsimp only at ss
 rw[uoy] at ss
 dsimp only at ss
 zify at ss
 linear_combination ss
private theorem un5 (W WF q T H:ℕ) (hW:WF<= W) (hT:H<= T)
  (h:1048575*43330<= W-WF) (r:q*43330<= T-H+1):
  (linearDimension 1048575 (W-WF) 1327 q (T-H) 43330 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*56641438-q*1245822988486) -
    (((T:ℤ)-H+1)*1306338802779218016-q*37747721973792673556998):=by
 have cs:=ulF 1048575 (W-WF) 1327 q (T-H) 43330 2 (by decide) (by decide) h r
 dsimp only at cs
 rw[uov] at cs
 dsimp only at cs
 zify [hW,hT] at cs
 linear_combination cs
private theorem usG
  {K':Type} [Field K'] [CharP K' 2]
  {I' R':Type*} [Fintype I'] [DecidableEq I'] [Fintype R']
  {w W WF s q T H J:ℕ} (hw:1<w) (hs:1<= s) (hH:H<= T)
  (x:I' ↪ K') (y:I'->K'[X]) (hy: ∀ i,(y i).natDegree<= q)
  (k m b:I'->ℕ) (reg:R'->I') (br:R'->ℕ)
  (R₀:Finset I') (extra:ℕ)
  (cover: ∀ i∈R₀,∃ r,reg r=i/\br r=extra)
  (marks: ∀ i,b i≠0 -> ∃ r,reg r=i/\br r=b i)
  (fc:KerDIdx w WF 1->K'[X]) (F:ContactPoly (Polynomial K'))
  (heq:F = ∑ e,cC (fc e)*ucS e.1) (height:mixed q F<= H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (fweight:wdeg w F<= WF) (hwf:w-1<= WF)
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
  ∃ (Q:BiPoly (Polynomial K')) (E:Finset K'),Q≠0/\Q.natDegree<= J+4*s /\
   E.card<= Fintype.card R'*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<= T+s*H) /\
   ubm Q w+2*extra*R₀.card<= W+s*(WF-(w-1)) /\
   (∀ i,resultantOrder (m i) (k i) s<= lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0)) /\
   ∀ z ∉ E,∀ (P:K'[X]) (Az:Finset I'),P.natDegree<= w->evalContact (ubu F z) P=0 ->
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
  rw[exRows,exCols,add_zero,add_zero]
  exact surplus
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
  let exc2:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
  (∑ i:I,uc6 q T H (ucC f i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=by
 dsimp only
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   uc6 q T H (ucC f i) (f.k i) =
   (if i∈s0 then uc6 q T H 14816 0 else 0) +
   (if i∈s1 then uc6 q T H 14814 1 else 0) +
   (if i∈s2e then uc6 q T H 14812 2 else 0) +
   (if i∈s2r then uc6 q T H 15354 2 else 0) +
   (if i∈s3 then uc6 q T H 21004 3 else 0):=by
  intro i
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  .have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC]
  .have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC]
  .by_cases hr:i∈regular f<;>simp[s0,s1,s2e,s2r,s3,hki,hr,ucC]
  .have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC]
 simp only[hpart,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private theorem un6 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i<=3) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5690710)
  (Az:Finset I) (many:A6430<= Az.card) (forced:three f ⊆ Az)
  (gapLo:0<= G_val f.WF f.k Az):
  ufJ f < ∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:=by
 have hsplit (i:I):
   ((if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ) =
    (if i∈regular f then (1084:ℤ) else 0) +
    (if i∈three f then (12384:ℤ) else 0) +
    (if i∈Az then (29624:ℤ)+(if f.k i=0 then 8 else 0)+(if f.k i=1 then 4 else 0) else 0):=by
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  by_cases hA:i∈Az
  .interval_cases hki:f.k i
   .have nr:=notreg (by decide);simp[hA,nr,three,hki,ucC]
   .have nr:=notreg (by decide);simp[hA,nr,three,hki,ucC]
   .by_cases hr:i∈regular f<;>simp[hA,hr,three,hki,ucC]
   .have nr:=notreg (by decide);simp[hA,nr,three,hki,ucC]
  .have n3:i ∉ three f:=fun h3=> hA (forced h3)
   by_cases hr:i∈regular f<;>simp[hA,hr,n3,ufg]
 have hsum:((∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ) =
   1084*((regular f).card:ℤ)+12384*((three f).card:ℤ)+29624*(Az.card:ℤ) +
   8*((Az.filter fun i=> f.k i=0).card:ℤ) +
   4*((Az.filter fun i=> f.k i=1).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[hsplit,Finset.sum_add_distrib,<- Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 have ha3:(Az.filter fun i=> 3<= f.k i).card=(three f).card:=by
  have heq:(Az.filter fun i=> 3<= f.k i)=three f:=by
   ext i
   simp only[Finset.mem_filter,three,Finset.mem_univ,true_and]
   have hk:=kcap i
   constructor
   .intro h;omega
   .intro h;exact ⟨forced (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),by omega⟩
  rw[heq]
 have hapart:(Az.filter fun i=> f.k i=0).card+(Az.filter fun i=> f.k i=1).card +
   (Az.filter fun i=> f.k i=2).card+(Az.filter fun i=> 3<= f.k i).card=Az.card:=by
  have hp: ∀ i∈Az,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=2 then 1 else 0)+(if 3<= f.k i then 1 else 0)=1:=by
   intro i _;have:=kcap i;interval_cases f.k i<;>decide
  have hs:=Finset.sum_congr (s₁:=Az) rfl hp
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one] at hs
  exact hs
 have hG:G_val f.WF f.k Az =
   (f.WF:ℤ)-1048574+((Az.filter fun i=> f.k i=0).card:ℤ) -
    ((Az.filter fun i=> f.k i=1).card:ℤ)-3*((Az.filter fun i=> f.k i=2).card:ℤ) -
    5*((three f).card:ℤ):=by
  unfold G_val
  rw[ha3,show ((wY-1:ℕ):ℤ)=1048574 by decide]
  push_cast
  ring
 have hW:(ufJ f:ℤ) =
   29624*A6430-1+1084*((regular f).card:ℤ) +
    2*(235920-((f.WF-5242874:ℕ):ℤ))+12388*((three f).card:ℤ):=by
  unfold ufJ A6430
  omega
 apply Int.ofNat_lt.mp
 rw[hsum,hW]
 rw[hG] at gapLo
 change (A6430:ℕ)<= Az.card at many
 have hA:(1476740:ℤ)<=(Az.card:ℤ):=by exact_mod_cast many
 have hpartZ:((Az.filter fun i=> f.k i=0).card:ℤ) +
   ((Az.filter fun i=> f.k i=1).card:ℤ)+((Az.filter fun i=> f.k i=2).card:ℤ) +
   ((three f).card:ℤ)=(Az.card:ℤ):=by
  rw[<- ha3];exact_mod_cast hapart
 have hA6430:(A6430:ℤ)=1476740:=rfl
 rw[hA6430]
 have hwfZ:((f.WF-5242874:ℕ):ℤ)=(f.WF:ℤ)-5242874:=by omega
 rw[hwfZ]
 linarith only[gapLo,hA,hpartZ]
private theorem usE (wf nr n₃:ℕ) (hwfLo:5242874<= wf) (hwfHi:wf<=5690710)
  (hnr:2097152-243000-285944<= nr):
  let W:=29624*1476740+1084*nr+2*235920+12388*n₃-2*(wf-5242874)-1
  1048575*43335<= W/\1048575*43330<= W-wf/\wf<= W:=by
 dsimp only;omega
private theorem usF (wf nr n₃ Wq:ℕ) (hwfLo:5242874<= wf) (hwfHi:wf<=5690710)
  (hn₃:n₃<=95315)
  (hwt:Wq+1084*nr <=
   (29624*1476740+1084*nr+2*235920+12388*n₃-2*(wf-5242874)-1) +
    1328*(wf-1048574)):
  Wq<=51092040755:=by
 omega
theorem usB {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5690710)
  (height:mixed q f.F<=42*q) (kcap: ∀ i,f.k i<=3)
  (h3:count f.k 3<= f.WF-5242874)
  (pCap:count f.k 0+count f.k 1<=243000+2*count f.k 3)
  (evCap:(Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f).card +
   3*(three f).card<=285944)
  (vCap:(three f).card<=95315)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<= wY)
  (van: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (many: ∀ z∈S,A6430<=(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced: ∀ z∈S,three f ⊆ Az z)
  (gapLo: ∀ z∈S,0<= G_val f.WF f.k (Az z))
  (gapHi: ∀ z∈S,G_val f.WF f.k (Az z)<=91910):
  uj2 u₀ u₁ q S P Az \/
   (1000*(f.WF-5242874)+1334*(count f.k 0+count f.k 1)<=426595000):=by
 let exc2:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
 have h3eq:(three f).card=count f.k 3:=rfl
 have hpart:count f.k 0+count f.k 1+count f.k 3+(regular f).card+exc2.card=2097152:=by
  have hp: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
   intro i
   have hk:=kcap i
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
  rw[hreg] at hs
  exact hs
 by_cases hpass:ulO q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card
 .left
  let H:=mixed q f.F
  let T:=1255046855*q
  let W:=ufJ f
  have hWint:(W:ℤ) =
    29624*A6430-1+1084*((regular f).card:ℤ) +
    2*(235920-((f.WF-5242874:ℕ):ℤ))+12388*(count f.k 3:ℤ):=by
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
  have hT:H<= T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have hEvCap':exc2.card+3*count f.k 3<=285944:=by rw[<- h3eq];exact evCap
  have hRegLo:2097152-243000-285944<=(regular f).card:=by omega
  obtain ⟨hsr,hcr,hWle⟩:=usE f.WF (regular f).card (three f).card wfLo wfHi hRegLo
  have hrt:q*43335<= T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*43330<= T-H+1:=by rcases hq with rfl | rfl<;>omega
  have hloc (i:I):
    uc6 q T H (ucC f i) (f.k i) =
     (Fintype.card (Seeds (ucC f i) 1328 q T):ℤ) -
      Fintype.card (Seeds (ucC f i-f.k i) 1327 q (T-H)):=by
   have hd:ucC f i<=21004:=by unfold ucC;split_ifs<;>omega
   have hr1:q*(1328+2*ucC f i)<= T+1:=by rcases hq with rfl | rfl<;>omega
   have hr2:q*(1327+2*(ucC f i-f.k i))<= T-H+1:=by
    have:=Nat.sub_le (ucC f i) (f.k i)
    rcases hq with rfl | rfl<;>omega
   have a:=udb (ucC f i) 1328 q T hr1
   have b:=udb (ucC f i-f.k i) 1327 q (T-H) hr2
   unfold uc6
   zify [hT] at a b
   linarith only[a,b]
  have hlow:=(uki wY W 1328 q T 43335 (by decide) hsr).1
  have hhigh:=(uki wY (W-f.WF) 1327 q (T-H) 43330 (by decide) hcr).2
  have hse:=un8 W q T hsr hrt
  have hce:=un5 W f.WF q T H hWle hT hcr hrc
  let R:= ↥(regular f)
  have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):ucC f r.val=15354:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[ucC,hr,r.property]
  have hTestsSum:
    (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 1328 542 43335 (T+1328*H))) =
     (regular f).card*(feeRows 15354 1328 542 43335*(T+1328*H+1)):=by
   exact uvr 15354 1328 542 43335 (T+1328*H) (by decide)
    (by decide) _ (fun r:R=> ucC f r.val) hRcard hRdepth
  have hsurp:
    (∑ i,Fintype.card (Seeds (ucC f i) 1328 q T)) +
     (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 1328 542 43335 (T+1328*H))) +
     Fintype.card (TotalSlots wY (W-wdeg wY f.F) 1327 q (T-H) 43330) <
    Fintype.card (TotalSlots wY W 1328 q T 43335) +
     ∑ i,Fintype.card (Seeds (ucC f i-f.k i) 1327 q (T-H)):=by
   rw[f.fw,hTestsSum]
   have hlin:(linearDimension wY (W-f.WF) 1327 q (T-H) 43330 2:ℤ) +
     2*((∑ i,uc6 q T H (ucC f i) (f.k i)) +
      ((regular f).card:ℤ)*(feeRows 15354 1328 542 43335:ℤ)*((T:ℤ)+1328*H+1)) <
     (linearDimension wY W 1328 q T 43335 1:ℤ):=by
    rw[un7 f T H kcap]
    change (linearDimension 1048575 (W-f.WF) 1327 q (T-H) 43330 2:ℤ)+_ <
     (linearDimension 1048575 W 1328 q T 43335 1:ℤ)
    rw[hse,hce]
    unfold ueB at hpos
    dsimp only[T,H,W,exc2] at hpos ⊢
    linarith only[hpos]
   simp only[hloc,Finset.sum_sub_distrib,<- Nat.cast_sum] at hlin
   have hcast:(((regular f).card*(feeRows 15354 1328 542 43335*(T+1328*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(feeRows 15354 1328 542 43335:ℤ)*((T:ℤ)+1328*H+1):=by
    push_cast;ring
   omega
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=usG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=1328) (q:=q) (T:=T) (H:=H) (J:=43335)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (ucC f) (ufg f)
   (Subtype.val:R->I) (fun _=> 542) (regular f) 542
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
  have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree<=1255102631*q:=by
   intro j a
   have:T+1328*H<=1255102631*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have hWmax:ubm Q wY<=51092040755:=by
   have h1:ubm Q wY+1084*(regular f).card <=
     W+1328*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   exact usF f.WF (regular f).card (three f).card (ubm Q wY) wfLo wfHi vCap h1
  have hRoot: ∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (van z hz)
    (fun i=> by rw[udz];exact agree z hz i)
    (un6 f kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (gapLo z hz))
  have hDef: ∀ z∈S,(ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(14815:ℤ)*((Az z).card-(A6430:ℤ))<=121872660:=by
   intro z hz
   have hsite (i:I):
     (29630:ℤ)+1326*ucU.charge (f.k i) +
      (if i∈three f then (12388:ℤ) else 0) <=
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have o:=ord i
    have hk:=kcap i
    have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
    unfold resultantOrder ucC at o
    unfold ucU.charge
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
   have hfl:wY-1<= f.WF:=f.lower
   have hintW:(ubm Q wY:ℤ)+1084*((regular f).card:ℤ) <=
     (29624*A6430-1+1084*((regular f).card:ℤ) +
      2*(235920-((f.WF-5242874:ℕ):ℤ))+12388*((three f).card:ℤ)) +
     1328*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub hfl] at this
    rw[hWint,<- h3eq,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   push_cast at hsumL ⊢
   change _<=(121872660:ℤ)
   dsimp only[A6430] at hintW ⊢
   omega
  exact ⟨Q,E,qn,qd.trans (by decide),hEcard,hSeed,hWmax,hRoot,hDef⟩
 .right
  exact usD q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card h3 vCap hpass
end uAY8
end ProximityPrize.SubmissionBinaryLower.ueX
end
section
end
end UnitGroupOfStrongFourthGates6430
section UnitZ45OuterExteriorJetCap1_6430
namespace ProximityPrize.SubmissionBinaryLower.uAQcMid
def Geo (t n₀ n₁ v E B:ℤ):Prop:=
 let h:=8*t+12*n₀+7*n₁-2097176
 12*t+20*n₀+21*(n₁+h)<8388608+160*v /\
 (424000<n₁+h \/ 41943040+1320*v<=160*n₀+350*n₁+110*h \/
  3*n₁+2*E+16*v+2*B<=1536+h \/ 93*n₁+32*(2*E+16*v+4*B)<=35*h)
end ProximityPrize.SubmissionBinaryLower.uAQcMid
namespace ProximityPrize.SubmissionBinaryLower.Z45Core
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N Ndom)
open ubi ubw ucq ucZ ueS uck ucz ucK ujb udC ueF udD ubY ubY.ubN ubY.ubh
open ucb ubQ ujV uoj udR uda ucF uby udH udj ucg ucB ubx udo uzs
open ueX (A6430)
open BetaKernel.Table.ZeroMiddle (tax exceptional finiteOnes u0L)
open ucV ucT.Weighted u9Q
open uAQcMid (Geo)
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def uiF (q : ℕ) (c : Fin 3) : ℕ := ![5 * q, 42 * q, 42 * q] c
def uiG (q : ℕ) (c : Fin 3) : ℕ := ![0, 0, 37 * q] c
private theorem uxM (n : ℕ) (a b c : ℤ) :
    6 * (∑ i ∈ Finset.range n, (a + b * (i : ℤ) + c * (i : ℤ) * (i : ℤ))) =
      6 * (n : ℤ) * a + 3 * (n : ℤ) * ((n : ℤ) - 1) * b +
      (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1) * c := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
private theorem u81 (s J T H depth d : ℕ) :
    usa s J T H depth d =
      (∑ i ∈ Finset.range depth, (((s : ℤ) + 2 * i + 1) * d)) * ((T : ℤ) + 1) +
      (∑ i ∈ Finset.range depth, (((s : ℤ) + 2 * i + 1) * (d * i + J + 5 * i + 1))) * (H : ℤ) := by
  unfold usa; rw [Finset.sum_mul, Finset.sum_mul, <- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; ring
private theorem uAEy (hs J s : ℕ) :
    (∑ i : Fin hs, (J + 3 * s + 2 * i.val + 1)) = hs * (J + 3 * s + hs) := by
  have total (a : ℕ) : (∑ i : Fin hs, (a + 2 * i.val + 1)) = hs * (a + 1) + 2 * (hs * (hs - 1) / 2) := by
    have eq (i : Fin hs) : a + 2 * i.val + 1 = (a + 1) + 2 * i.val := by omega
    simp only [eq, Finset.sum_add_distrib, <- Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    rw [Finset.sum_fin_eq_sum_range]
    have cutEq : (∑ i ∈ Finset.range hs, if h : i < hs then (⟨i, h⟩ : Fin hs).val else 0) =
        ∑ i ∈ Finset.range hs, i := by
      apply Finset.sum_congr rfl; intro i hi; simp [Finset.mem_range.mp hi]
    rw [cutEq, Finset.sum_range_id]; ring
  rw [total]
  have h2 : 2 * (hs * (hs - 1) / 2) = hs * (hs - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self hs).two_dvd
  rw [h2]
  cases hs with
  | zero => simp
  | succ k => simp only [Nat.add_sub_cancel]; ring
def sumWVal (s0 depth d : ℕ) : ℤ :=
  (depth : ℤ) * (d : ℤ) * ((s0 : ℤ) + depth)
def sumXVal (s0 J0 depth d : ℕ) : ℤ :=
  let n : ℤ := depth; let dd : ℤ := d; let sp1 : ℤ := (s0 : ℤ) + 1; let js1 : ℤ := (J0 : ℤ) + s0 + 1
  (6 * n * (sp1 * js1) + 3 * n * (n - 1) * (sp1 * (dd + 5) + 2 * js1) +
   n * (n - 1) * (2 * n - 1) * (2 * (dd + 5))) / 6
private theorem sum_ukw (s0 depth d : ℕ) :
    (∑ i ∈ Finset.range depth, ((((s0 : ℕ) : ℤ) + 2 * i + 1) * ((d : ℕ) : ℤ))) = sumWVal s0 depth d := by
  have h := uxM depth (((s0 : ℤ) + 1) * (d : ℤ)) (2 * (d : ℤ)) 0
  have eq : (∑ i ∈ Finset.range depth, ((((s0 : ℕ) : ℤ) + 2 * i + 1) * ((d : ℕ) : ℤ))) =
      ∑ i ∈ Finset.range depth, (((s0 : ℤ) + 1) * (d : ℤ) + 2 * (d : ℤ) * (i : ℤ) + 0 * (i : ℤ) * (i : ℤ)) := by
    apply Finset.sum_congr rfl; intro i _; push_cast; ring
  rw [eq]; unfold sumWVal; linarith only [h]
private theorem sum_ukx (s0 J0 depth d : ℕ) :
    (∑ i ∈ Finset.range depth, ((((s0 : ℕ) : ℤ) + 2 * i + 1) * (((d : ℕ) : ℤ) * i + ((J0 + s0 : ℕ) : ℤ) + 5 * i + 1))) = sumXVal s0 J0 depth d := by
  let sp1 : ℤ := (s0 : ℤ) + 1; let js1 : ℤ := (J0 : ℤ) + s0 + 1
  have h := uxM depth (sp1 * js1) (sp1 * ((d : ℤ) + 5) + 2 * js1) (2 * ((d : ℤ) + 5))
  have eq : (∑ i ∈ Finset.range depth, ((((s0 : ℕ) : ℤ) + 2 * i + 1) * (((d : ℕ) : ℤ) * i + ((J0 + s0 : ℕ) : ℤ) + 5 * i + 1))) =
      ∑ i ∈ Finset.range depth, (sp1 * js1 + (sp1 * ((d : ℤ) + 5) + 2 * js1) * (i : ℤ) + (2 * ((d : ℤ) + 5)) * (i : ℤ) * (i : ℤ)) := by
    apply Finset.sum_congr rfl; intro i _; dsimp only [sp1, js1]; push_cast; ring
  rw [eq]; unfold sumXVal; dsimp only [sp1, js1] at h ⊢
  exact (Int.ediv_eq_of_eq_mul_right (by decide : (6 : ℤ) ≠ 0) (by rw [mul_comm, h]; ring)).symm
structure Cfg where
  s0 : ℕ
  J0 : ℕ
  halfS : ℕ
  qDeg : ℕ
  m0 : ℕ
  b0 : ℕ
  seed0 : ℕ
  u0 : ℕ
  v0 : ℕ
  pWt : ℕ
  pGap : ℕ
  pSeed1 : ℕ
  ukY3 : ℤ
  reb3 : ℤ
  umw : Fin 8 -> ℕ
  umg : Fin 8 -> ℕ
  umj : ℕ
  rk0 : ℕ
  lm0 : ℕ
  rk1 : ℕ
  lm1 : ℕ
  rk2 : ℕ
  lm2 : ℕ
  rk3 : ℕ
  lm3 : ℕ
  rk4 : ℕ
  lm4 : ℕ
  rk5 : ℕ
  lm5 : ℕ
  rk6 : ℕ
  lm6 : ℕ
  rk7 : ℕ
  lm7 : ℕ
  rk8 : ℕ
  lm8 : ℕ
  rk9 : ℕ
  lm9 : ℕ
def Cfg.base (c : Cfg) : ℕ := c.m0 - c.b0
def Cfg.plan (c : Cfg) : Plan := ⟨c.m0, c.s0, c.b0, c.J0, 0, c.seed0, 0, c.u0, c.v0, 0⟩
def Cfg.ukW (c : Cfg) (ci : Fin 6) : ℤ × ℤ × ℤ :=
  ![((c.rk2 : ℤ) - c.rk1, (c.rk1 : ℤ), (c.lm1 : ℤ) - c.lm2),
    ((c.rk2 : ℤ) - c.rk0, (c.rk0 : ℤ), (c.lm0 : ℤ) - c.lm2),
    ((c.rk4 : ℤ) - c.rk3, (c.rk3 : ℤ), (c.lm3 : ℤ) - c.lm4),
    ((c.rk9 : ℤ) - c.rk8, (c.rk8 : ℤ), (c.lm8 : ℤ) - c.lm9),
    ((c.rk6 : ℤ) - c.rk5, (c.rk5 : ℤ), (c.lm5 : ℤ) - c.lm6),
    ((c.rk9 : ℤ) - c.rk7, (c.rk7 : ℤ), (c.lm7 : ℤ) - c.lm9)] ci
def Cfg.ukY (c : Cfg) : Fin 6 -> ℤ := ![0, 0, 0, c.ukY3, 0, 0]
def Cfg.rebate75 (c : Cfg) : Fin 6 -> ℤ := ![0, 0, 0, c.reb3, 0, 0]
def Cfg.ukw (c : Cfg) : Fin 6 -> ℤ := ![0, 0, sumWVal c.s0 c.u0 4, 0, sumWVal c.s0 c.v0 1, 0]
def Cfg.ukx (c : Cfg) : Fin 6 -> ℤ := ![0, 0, sumXVal c.s0 c.J0 c.u0 4, 0, sumXVal c.s0 c.J0 c.v0 1, 0]
def Cfg.uie (c : Cfg) (q H : ℕ) (n : Fin 6 -> ℤ) : ℤ :=
  let T : ℤ := q * c.seed0
  ∑ ci, n ci * ((c.ukW ci).1 * (T + 1) + (c.ukW ci).2.1 * H + (c.ukW ci).2.2 * q +
   c.ukY ci * (T + (c.s0 : ℤ) * H + 1) - c.rebate75 ci * q +
   c.ukw ci * (T + 1) + c.ukx ci * H)
def Cfg.unW (c : Cfg) (n : Fin 6 -> ℤ) : ℤ :=
  2 * ((c.plan.base : ℤ) * A6430 + (∑ ci, n ci * classMiss c.plan ci) + ((c.plan.b : ℤ) + c.plan.boost) * n 5) - 1
def Cfg.ukX (c : Cfg) (q H h : ℕ) (a : Profile) : ℤ :=
  let W := c.unW a.counts
  let T : ℤ := q * c.seed0
  momentFormula c.umw W T q h a.tau 1 -
   momentFormula c.umg (W - a.wf) (T - H) q h a.tau 2 -
   2 * c.uie q H a.counts
def Cfg.ukQ (c : Cfg) (q H h : ℕ) : ℤ :=
  let T : ℤ := q * c.seed0
  (c.s0 : ℤ) * (umU c.umw T q h - umU c.umg (T - H) q h) -
  2 * (c.umj : ℤ) * (T + (c.s0 : ℤ) * H + 1)
def Cfg.uf6 (c : Cfg) (q H h : ℕ) (a : Profile) (r : ℤ) : ℤ :=
  c.ukX q H h a + c.ukQ q H h * r
def Cfg.uxV (c : Cfg) (a : Profile) (r : ℤ) : Prop :=
  let W := c.unW a.counts + (c.s0 : ℤ) * r
  1048575 * ((c.J0 : ℤ) + c.s0) + a.tau * c.s0 <= W /\
  1048575 * ((c.J0 : ℤ) + c.s0 - 5) + a.tau * ((c.s0 : ℤ) - 1) <= W - a.wf /\
  ∀ q : ℕ, q = 1 \/ q = 2 -> ∀ ci : Fin 3, 0 < c.uf6 q (uiF q ci) (uiG q ci) a r
def Cfg.unWCoeffs (c : Cfg) : ℤ × ℤ × ℤ × ℤ :=
  let w0 : ℤ := 2 * ((c.base : ℤ) * 1476740 + 2097152 * (c.b0 : ℤ)) - 1
  (w0, -(2 * (c.b0 : ℤ)), 2 * (c.v0 : ℤ) - 2 * c.b0, 2 * (c.u0 : ℤ))
theorem unW_eq (c : Cfg) (a : Profile) :
    let v := c.unWCoeffs
    c.unW a.counts = v.1 + v.2.1 * (a.n0 + a.n1) + v.2.2.1 * a.e2 + v.2.2.2 * a.e1 := by
  unfold Cfg.unW Cfg.unWCoeffs Cfg.base Profile.counts Cfg.plan Plan.base classMiss A6430
  rw [Fin.sum_univ_six]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_ofNat]
  ring
def Cfg.checkUnW (c : Cfg) (w0 wR wE wF : ℤ) : Bool :=
  let v := c.unWCoeffs
  v.1 == w0 && v.2.1 == wR && v.2.2.1 == wE && v.2.2.2 == wF
theorem unW_of_check {c : Cfg} {w0 wR wE wF : ℤ}
    (hchk : c.checkUnW w0 wR wE wF = true) (a : Profile) :
    c.unW a.counts = w0 + wR * (a.n0 + a.n1) + wE * a.e2 + wF * a.e1 := by
  unfold Cfg.checkUnW at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hchk
  have heq := unW_eq c a; dsimp only at heq
  rw [h1, h2, h3, h4] at heq; exact heq
def Cfg.uf6Coeffs (c : Cfg) (q H h : ℕ) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
  let T : ℤ := q * c.seed0
  let sA : ℤ := umU c.umw T q h
  let cA : ℤ := umU c.umg (T - H) q h
  let sB : ℤ := -((T + 1) * c.umw 3) + q * c.umw 4 + h * c.umw 5
  let cB : ℤ := -((T - H + 1) * c.umg 3) + q * c.umg 4 + h * c.umg 5
  let sTau : ℤ := -((T + 1) * c.umw 2 - q * c.umw 6 - h * c.umw 7)
  let cTau : ℤ := -((T - H + 1) * c.umg 2 - q * c.umg 6 - h * c.umg 7)
  let dA : ℤ := sA - cA
  let uw := c.unWCoeffs
  let debt (ci : Fin 6) : ℤ :=
    (c.ukW ci).1 * (T + 1) + (c.ukW ci).2.1 * H + (c.ukW ci).2.2 * q +
    c.ukY ci * (T + (c.s0 : ℤ) * H + 1) - c.rebate75 ci * q +
    c.ukw ci * (T + 1) + c.ukx ci * H
  let d0 := debt 0; let d1 := debt 1; let d2 := debt 2
  let d3 := debt 3; let d4 := debt 4; let d5 := debt 5
  let kC := sA + sB - cA * (2 - 5242874) - cB + dA * uw.1 - 2 * (2097152 * d3)
  let kT := cA
  let kN0 := dA * uw.2.1 - 2 * (d0 - d3)
  let kN1 := dA * uw.2.1 - 2 * (d1 - d3)
  let kN3 := -2 * (d5 - d3)
  let kE := dA * uw.2.2.1 - 2 * (d4 - d3)
  let kZ := sTau - cTau
  let kR := c.ukQ q H h
  let kF := dA * uw.2.2.2 - 2 * (d2 - d1)
  (kC, kT, kN0, kN1, kN3, kE, kZ, kR, kF)
private theorem uf6_lin_aux
    (sA sB sTau cA cB cTau w0 wR wE wF d0 d1 d2 d3 d4 d5 ukQ
     wf n0 n1 n3 e2 e1 tau r : ℤ) :
    let W := w0 + wR * (n0 + n1) + wE * e2 + wF * e1
    ((W + 1) * sA + sB + tau * sTau) - ((W - wf + 2) * cA + cB + tau * cTau) -
     2 * (n0 * d0 + (n1 - e1) * d1 + e1 * d2 + (2097152 - n0 - n1 - n3 - e2) * d3 + e2 * d4 + n3 * d5) + ukQ * r =
    (sA + sB - cA * (2 - 5242874) - cB + (sA - cA) * w0 - 2 * (2097152 * d3)) +
     cA * (wf - 5242874) + ((sA - cA) * wR - 2 * (d0 - d3)) * n0 +
     ((sA - cA) * wR - 2 * (d1 - d3)) * n1 + (-2 * (d5 - d3)) * n3 +
     ((sA - cA) * wE - 2 * (d4 - d3)) * e2 + (sTau - cTau) * tau +
     ukQ * r + ((sA - cA) * wF - 2 * (d2 - d1)) * e1 := by ring
private theorem momentFormula_split (m : Fin 8 -> ℕ) (W T q h tau a : ℤ) :
    momentFormula m W T q h tau a =
      (W + a) * umU m T q h + (-((T + 1) * m 3) + q * m 4 + h * m 5) +
      tau * (-((T + 1) * m 2 - q * m 6 - h * m 7)) := by
  unfold momentFormula umU; ring
theorem uf6_eq_coeffs (c : Cfg) (q H h : ℕ) (a : Profile) (r : ℤ) :
    let v := c.uf6Coeffs q H h
    let t : ℤ := a.wf - 5242874
    c.uf6 q H h a r =
      v.1 + v.2.1 * t + v.2.2.1 * a.n0 + v.2.2.2.1 * a.n1 + v.2.2.2.2.1 * a.n3 +
      v.2.2.2.2.2.1 * a.e2 + v.2.2.2.2.2.2.1 * a.tau + v.2.2.2.2.2.2.2.1 * r + v.2.2.2.2.2.2.2.2 * a.e1 := by
  have hW := unW_eq c a
  dsimp only [Cfg.uf6, Cfg.ukX, Cfg.uie, Cfg.uf6Coeffs]
  rw [hW, momentFormula_split, momentFormula_split, Fin.sum_univ_six]
  simp only [Profile.counts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    show (0 : Fin 6) = 0 from rfl]
  exact uf6_lin_aux
    (umU c.umw (q * c.seed0) q h)
    (-(((q : ℤ) * c.seed0 + 1) * c.umw 3) + q * c.umw 4 + h * c.umw 5)
    (-(((q : ℤ) * c.seed0 + 1) * c.umw 2 - q * c.umw 6 - h * c.umw 7))
    (umU c.umg (q * c.seed0 - H) q h)
    (-(((q : ℤ) * c.seed0 - H + 1) * c.umg 3) + q * c.umg 4 + h * c.umg 5)
    (-(((q : ℤ) * c.seed0 - H + 1) * c.umg 2 - q * c.umg 6 - h * c.umg 7))
    c.unWCoeffs.1 c.unWCoeffs.2.1 c.unWCoeffs.2.2.1 c.unWCoeffs.2.2.2
    _ _ _ _ _ _ (c.ukQ q H h) a.wf a.n0 a.n1 a.n3 a.e2 a.e1 a.tau r
def Cfg.checkUF6 (c : Cfg) (q H h : ℕ) (kC kT k0 k1 k3 kE kZ kR kF : ℤ) : Bool :=
  let v := c.uf6Coeffs q H h
  v.1 == kC && v.2.1 == kT && v.2.2.1 == k0 && v.2.2.2.1 == k1 && v.2.2.2.2.1 == k3 &&
  v.2.2.2.2.2.1 == kE && v.2.2.2.2.2.2.1 == kZ && v.2.2.2.2.2.2.2.1 == kR && v.2.2.2.2.2.2.2.2 == kF
theorem uf6_of_check {c : Cfg} {q H h : ℕ} {kC kT k0 k1 k3 kE kZ kR kF : ℤ}
    (hchk : c.checkUF6 q H h kC kT k0 k1 k3 kE kZ kR kF = true) (a : Profile) (r : ℤ) :
    c.uf6 q H h a r =
      kC + kT * (a.wf - 5242874) + k0 * a.n0 + k1 * a.n1 + k3 * a.n3 +
      kE * a.e2 + kZ * a.tau + kR * r + kF * a.e1 := by
  unfold Cfg.checkUF6 at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hchk
  have heq := uf6_eq_coeffs c q H h a r
  dsimp only at heq
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9] at heq
  exact heq
def Cfg.checksOk (c : Cfg) : Bool :=
  decide (
    2 <= c.s0 /\ 2 * c.halfS = c.s0 /\ c.s0 + 4 <= c.J0 /\ c.J0 + 4 * c.s0 <= c.qDeg /\
    c.umj = c.halfS * (c.J0 + 3 * c.s0 + c.halfS) /\
    c.b0 < c.m0 /\ 1 <= c.base /\ c.m0 + c.u0 + c.v0 <= 5500 /\
    2 * c.m0 <= c.J0 + c.s0 /\ c.b0 <= c.m0 /\
    c.ukY3 = ((c.b0 * (c.J0 + c.s0 - 2 * c.m0 + 1) + c.b0 * (c.b0 - 1) : ℕ) : ℤ) /\ 0 <= c.reb3 /\
    42 <= c.seed0 /\ c.J0 + 4 * c.s0 <= c.seed0 /\
    c.J0 + 43 * c.s0 <= c.seed0 /\ c.s0 + 2 * 5500 + 42 <= c.seed0 /\
    c.seed0 + c.s0 * 42 <= c.pSeed1 /\
    (2 * ((c.base : ℤ) * 1476740) - 1 + (c.s0 : ℤ) * 4620895) * 9 + 2 * (c.u0 : ℤ) * 2137136 +
      2 * max ((9 * (c.v0 : ℤ) - c.u0) * 285945) ((9 * (c.b0 : ℤ) - 16 * c.u0) * 95315) <= 9 * (c.pWt : ℤ) /\
    0 <= 9 * (c.v0 : ℤ) - c.u0 /\ 0 <= 9 * (c.b0 : ℤ) - 16 * c.u0 /\
    ((c.s0 : ℤ) * 82130 - 1 : ℤ) * 9 + 2 * (c.u0 : ℤ) * 2137136 + 2 * (9 * (c.v0 : ℤ) - c.u0) * 285945 <= 9 * (c.pGap : ℤ)
  )
structure Cert (c : Cfg) where
  huAl8 : affineMoments 1048575 c.s0 c.J0 (c.J0 + c.s0 + 1) = c.umw
  huAau : affineMoments 1048575 (c.s0 - 1) (c.J0 - 4) (c.J0 + c.s0 - 4) = c.umg
  husd : ubo.usd c.m0 c.s0 c.b0 c.J0 = (6 * c.reb3).toNat
  hok : c.checksOk = true
  hrk0 : rankKerD (c.base - 1) (c.s0 - 1) = c.rk0 /\ localMoment (c.base - 1) (c.s0 - 1) = c.lm0
  hrk1 : rankKerD c.base (c.s0 - 1) = c.rk1 /\ localMoment c.base (c.s0 - 1) = c.lm1
  hrk2 : rankKerD c.base c.s0 = c.rk2 /\ localMoment c.base c.s0 = c.lm2
  hrk3 : rankKerD (c.base + c.u0 - 1) (c.s0 - 1) = c.rk3 /\ localMoment (c.base + c.u0 - 1) (c.s0 - 1) = c.lm3
  hrk4 : rankKerD (c.base + c.u0) c.s0 = c.rk4 /\ localMoment (c.base + c.u0) c.s0 = c.lm4
  hrk5 : rankKerD (c.base + c.v0 - 2) (c.s0 - 1) = c.rk5 /\ localMoment (c.base + c.v0 - 2) (c.s0 - 1) = c.lm5
  hrk6 : rankKerD (c.base + c.v0) c.s0 = c.rk6 /\ localMoment (c.base + c.v0) c.s0 = c.lm6
  hrk7 : rankKerD (c.m0 - 3) (c.s0 - 1) = c.rk7 /\ localMoment (c.m0 - 3) (c.s0 - 1) = c.lm7
  hrk8 : rankKerD (c.m0 - 2) (c.s0 - 1) = c.rk8 /\ localMoment (c.m0 - 2) (c.s0 - 1) = c.lm8
  hrk9 : rankKerD c.m0 c.s0 = c.rk9 /\ localMoment c.m0 c.s0 = c.lm9
private theorem hApos : 0 < 1476740 := by decide +kernel
private theorem hwY1 : 1 < wY := by decide +kernel
private theorem hwYsub : (wY - 1 : ℕ) = 1048574 := by decide +kernel
theorem uAEc {c : Cfg} (cert : Cert c) (q H : ℕ) (n : Fin 6 -> ℕ) :
    uxv c.plan q H n = c.uie q H (fun ci => n ci) := by
  have ok := of_decide_eq_true cert.hok
  obtain ⟨hs2, _, _, _, _, hbm, _, _, h2m, hble, hukY_eq, hreb_nn, _, hJs, _⟩ := ok
  have hbase_add : c.m0 - c.b0 + c.b0 = c.m0 := Nat.sub_add_cancel hbm.le
  unfold uxv Cfg.uie
  apply Finset.sum_congr rfl; intro ci _
  have hp : primaryDebt c.plan q H ci =
      (c.ukW ci).1 * (q * c.seed0 + 1) + (c.ukW ci).2.1 * H + (c.ukW ci).2.2 * q := by
    fin_cases ci
    . simp only [primaryDebt, Cfg.ukW, Cfg.plan, Plan.base, classOrder, classPrimary, classMiss,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.sub_zero, add_zero, zero_add]
      change (rankKerD c.base c.s0 : ℤ) * (↑(q * c.seed0) + 1) - ↑q * ↑(localMoment c.base c.s0) -
        ((rankKerD c.base (c.s0 - 1) : ℤ) * (↑(q * c.seed0) - ↑H + 1) - ↑q * ↑(localMoment c.base (c.s0 - 1))) = _
      rw [cert.hrk2.1, cert.hrk2.2, cert.hrk1.1, cert.hrk1.2]; push_cast; ring
    . simp only [primaryDebt, Cfg.ukW, Cfg.plan, Plan.base, classOrder, classPrimary, classMiss,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_zero, zero_add]
      change (rankKerD c.base c.s0 : ℤ) * (↑(q * c.seed0) + 1) - ↑q * ↑(localMoment c.base c.s0) -
        ((rankKerD (c.base - 1) (c.s0 - 1) : ℤ) * (↑(q * c.seed0) - ↑H + 1) - ↑q * ↑(localMoment (c.base - 1) (c.s0 - 1))) = _
      rw [cert.hrk2.1, cert.hrk2.2, cert.hrk0.1, cert.hrk0.2]; push_cast; ring
    . simp only [primaryDebt, Cfg.ukW, Cfg.plan, Plan.base, classOrder, classPrimary, classMiss,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_zero, zero_add]
      change (rankKerD (c.base + c.u0) c.s0 : ℤ) * (↑(q * c.seed0) + 1) - ↑q * ↑(localMoment (c.base + c.u0) c.s0) -
        ((rankKerD (c.base + c.u0 - 1) (c.s0 - 1) : ℤ) * (↑(q * c.seed0) - ↑H + 1) - ↑q * ↑(localMoment (c.base + c.u0 - 1) (c.s0 - 1))) = _
      rw [cert.hrk4.1, cert.hrk4.2, cert.hrk3.1, cert.hrk3.2]; push_cast; ring
    . simp only [primaryDebt, Cfg.ukW, Cfg.plan, Plan.base, classOrder, classPrimary, classMiss,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_zero, zero_add]
      have hmb : c.m0 - c.b0 + c.b0 = c.m0 := hbase_add
      change (rankKerD (c.m0 - c.b0 + c.b0) c.s0 : ℤ) * (↑(q * c.seed0) + 1) - ↑q * ↑(localMoment (c.m0 - c.b0 + c.b0) c.s0) -
        ((rankKerD (c.m0 - c.b0 + c.b0 - 2) (c.s0 - 1) : ℤ) * (↑(q * c.seed0) - ↑H + 1) - ↑q * ↑(localMoment (c.m0 - c.b0 + c.b0 - 2) (c.s0 - 1))) = _
      rw [hmb, cert.hrk9.1, cert.hrk9.2, cert.hrk8.1, cert.hrk8.2]; push_cast; ring
    . simp only [primaryDebt, Cfg.ukW, Cfg.plan, Plan.base, classOrder, classPrimary, classMiss,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_zero, zero_add]
      change (rankKerD (c.base + c.v0) c.s0 : ℤ) * (↑(q * c.seed0) + 1) - ↑q * ↑(localMoment (c.base + c.v0) c.s0) -
        ((rankKerD (c.base + c.v0 - 2) (c.s0 - 1) : ℤ) * (↑(q * c.seed0) - ↑H + 1) - ↑q * ↑(localMoment (c.base + c.v0 - 2) (c.s0 - 1))) = _
      rw [cert.hrk6.1, cert.hrk6.2, cert.hrk5.1, cert.hrk5.2]; push_cast; ring
    . simp only [primaryDebt, Cfg.ukW, Cfg.plan, Plan.base, classOrder, classPrimary, classMiss,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_zero, zero_add]
      have hmb : c.m0 - c.b0 + c.b0 = c.m0 := hbase_add
      change (rankKerD (c.m0 - c.b0 + c.b0) c.s0 : ℤ) * (↑(q * c.seed0) + 1) - ↑q * ↑(localMoment (c.m0 - c.b0 + c.b0) c.s0) -
        ((rankKerD (c.m0 - c.b0 + c.b0 - 3) (c.s0 - 1) : ℤ) * (↑(q * c.seed0) - ↑H + 1) - ↑q * ↑(localMoment (c.m0 - c.b0 + c.b0 - 3) (c.s0 - 1))) = _
      rw [hmb, cert.hrk9.1, cert.hrk9.2, cert.hrk7.1, cert.hrk7.2]; push_cast; ring
  have hr : regularDebt c.plan q H ci =
      c.ukY ci * (q * c.seed0 + (c.s0 : ℤ) * H + 1) - c.rebate75 ci * q := by
    fin_cases ci
    . simp [regularDebt, Cfg.rebate75, Cfg.ukY, ubo.TightTests, ubo.Slice]
    . simp [regularDebt, Cfg.rebate75, Cfg.ukY, ubo.TightTests, ubo.Slice, Cfg.plan, Plan.base, classPrimary, classMiss]
      exact Fintype.card_eq_zero_iff.mpr ⟨fun a => Fin.elim0 a.1.1⟩
    . simp [regularDebt, Cfg.rebate75, Cfg.ukY, ubo.TightTests, ubo.Slice]
    . change (Fintype.card (ubo.TightTests (c.m0 - c.b0 + c.b0) c.s0 c.b0 c.J0 q
        (q * c.seed0 + c.s0 * H)) : ℤ) = c.ukY3 * ((q : ℤ) * c.seed0 + (c.s0 : ℤ) * H + 1) - c.reb3 * q
      rw [hbase_add]
      have hc : q * (c.J0 + 4 * c.s0) <= q * c.seed0 + c.s0 * H + 1 := by
        have := Nat.mul_le_mul_left q hJs; omega
      have ct := ubo.uvV c.m0 c.s0 c.b0 c.J0 q (q * c.seed0 + c.s0 * H) h2m hble hc
      rw [cert.husd] at ct
      have hukY : ((c.b0 * (c.J0 + c.s0 - 2 * c.m0 + 1) + c.b0 * (c.b0 - 1) : ℕ) : ℤ) = c.ukY3 := hukY_eq.symm
      have h6reb : (((6 * c.reb3).toNat : ℕ) : ℤ) = 6 * c.reb3 := Int.toNat_of_nonneg (by omega)
      have hctZ : (6 * (Fintype.card (ubo.TightTests c.m0 c.s0 c.b0 c.J0 q (q * c.seed0 + c.s0 * H)) : ℤ)) +
          (q : ℤ) * (((6 * c.reb3).toNat : ℕ) : ℤ) =
          6 * (((c.b0 * (c.J0 + c.s0 - 2 * c.m0 + 1) + c.b0 * (c.b0 - 1) : ℕ) : ℤ) * ((q : ℤ) * c.seed0 + (c.s0 : ℤ) * H + 1)) := by
        have h0 := congrArg (Nat.cast (R := ℤ)) ct
        push_cast [Nat.cast_mul, Nat.cast_add] at h0 ⊢
        exact h0
      rw [h6reb, hukY] at hctZ
      linarith only [hctZ]
    . simp [regularDebt, Cfg.rebate75, Cfg.ukY, ubo.TightTests, ubo.Slice]
    . simp [regularDebt, Cfg.rebate75, Cfg.ukY, ubo.TightTests, ubo.Slice]
  have ht : unv c.plan q H ci = c.ukw ci * (q * c.seed0 + 1) + c.ukx ci * H := by
    fin_cases ci
    . simp [unv, Cfg.ukw, Cfg.ukx]
    . simp [unv, Cfg.ukw, Cfg.ukx]
    . change usa c.s0 (c.J0 + c.s0) (q * c.seed0) H c.u0 4 =
        sumWVal c.s0 c.u0 4 * ((q : ℤ) * c.seed0 + 1) + sumXVal c.s0 c.J0 c.u0 4 * H
      rw [u81, sum_ukw, sum_ukx]; push_cast; ring
    . simp [unv, Cfg.ukw, Cfg.ukx]
    . change usa c.s0 (c.J0 + c.s0) (q * c.seed0) H c.v0 1 =
        sumWVal c.s0 c.v0 1 * ((q : ℤ) * c.seed0 + 1) + sumXVal c.s0 c.J0 c.v0 1 * H
      rw [u81, sum_ukw, sum_ukx]; push_cast; ring
    . simp [unv, Cfg.ukw, Cfg.ukx]
  rw [hp, hr, ht]; ring
noncomputable def Cfg.ulZ (c : Cfg) {u₀ u₁ : I -> K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  2 * (c.plan.base * A6430 + (∑ i, missed c.plan f i) + (c.plan.b + c.plan.boost) * (three f).card) - 1
def Cfg.u3c (c : Cfg) {u₀ u₁ : I -> K} {q : ℕ} (f : Model u₀ u₁ q) (d : K[X][X]) (rho : K[X]) : Prop :=
  let S := c.s0; let J := c.J0; let T := q * c.seed0; let H := mixed q f.F
  let W := c.ulZ f + c.s0 * rho.natDegree
  let R := ↥(regularSites f); let E := ↥(exceptionalSites f)
  (∑ i, Fintype.card (Seeds (primary c.plan f i) S q T)) +
   (∑ i : R, Fintype.card (ubo.TightTests (primaryTest c.plan f i.val) S (missed c.plan f i.val) J q (T + S * H))) +
   Fintype.card (ud2 E S (J + S) T H (fun e => missed c.plan f e.val)) +
   Fintype.card (uwS c.halfS J S (T + S * H) rho.natDegree) +
   Fintype.card (GradedSlots wY (W - f.WF) (S - 1) q (T - H) (J - 4) d.natDegree (seedDegree d)) <
  Fintype.card (GradedSlots wY W S q T J d.natDegree (seedDegree d)) +
   (∑ i, Fintype.card (Seeds (primary c.plan f i - f.k i) (S - 1) q (T - H))) +
   Fintype.card (ud7 E S (J + S) T H (fun e => missed c.plan f e.val) (fun e => tailDegree f e.val))
def Cfg.u3b (c : Cfg) {u₀ u₁ : I -> K} {q : ℕ} (f : Model u₀ u₁ q) (d : K[X][X]) (rho : K[X]) : Prop :=
  ∀ u : Global K wY (c.ulZ f + 2 * c.halfS * rho.natDegree) c.plan.s q (q * c.plan.seed),
   (changedOrdinate (shearRatio d) (source q (q * c.plan.seed) u)).natDegree <= c.plan.J ->
   u0J f.F rho c.halfS c.plan.J (q * c.plan.seed + c.plan.s * mixed q f.F) u = 0 ->
   umZ (rho ^ (2 * c.halfS)) ∣ resultant f.F (source q (q * c.plan.seed) u) 1 c.plan.s
private theorem uAE1 (c : Cfg) (q H h : ℕ) (hq : q = 1 \/ q = 2) (hi : H <= 42 * q)
    (room : h + 5 * q <= H) (a : Profile) (r : ℤ)
    (positive : ∀ ci : Fin 3, 0 < c.uf6 q (uiF q ci) (uiG q ci) a r) :
    0 < c.uf6 q H h a r := by
  have p₀ : 0 < c.uf6 q (5 * q) 0 a r := positive 0
  have p₁ : 0 < c.uf6 q (42 * q) 0 a r := positive 1
  have p₂ : 0 < c.uf6 q (42 * q) (37 * q) a r := positive 2
  have debtLine : 37 * (q : ℤ) * c.uie q H a.counts =
      (42 * (q : ℤ) - H) * c.uie q (5 * q) a.counts +
      ((H : ℤ) - 5 * q - h) * c.uie q (42 * q) a.counts +
      h * c.uie q (42 * q) a.counts := by
    unfold Cfg.uie; push_cast
    simp only [Finset.mul_sum, <- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro ci _; ring
  have eq : 37 * (q : ℤ) * c.ukX q H h a =
      (42 * (q : ℤ) - H) * c.ukX q (5 * q) 0 a +
      ((H : ℤ) - 5 * q - h) * c.ukX q (42 * q) 0 a +
      h * c.ukX q (42 * q) (37 * q) a := by
    unfold Cfg.ukX; push_cast
    have lhs := uABE c.umw q H h (c.unW a.counts) (q * c.seed0) a.tau 1 0
    have rhs := uABE c.umg q H h (c.unW a.counts - a.wf) (q * c.seed0) a.tau 2 1
    simp only [zero_mul, sub_zero, one_mul] at lhs rhs
    linear_combination lhs - rhs - 2 * debtLine
  have delta : 37 * (q : ℤ) * c.ukQ q H h =
      (42 * (q : ℤ) - H) * c.ukQ q (5 * q) 0 +
      ((H : ℤ) - 5 * q - h) * c.ukQ q (42 * q) 0 +
      h * c.ukQ q (42 * q) (37 * q) := by
    unfold Cfg.ukQ umU; push_cast; ring
  have eq' : 37 * (q : ℤ) * c.uf6 q H h a r =
      (42 * (q : ℤ) - H) * c.uf6 q (5 * q) 0 a r +
      ((H : ℤ) - 5 * q - h) * c.uf6 q (42 * q) 0 a r +
      h * c.uf6 q (42 * q) (37 * q) a r := by
    unfold Cfg.uf6; linear_combination eq + r * delta
  have qp : 0 < q := by omega
  have z₀ : 0 <= 42 * (q : ℤ) - H := by omega
  have z₁ : 0 <= (H : ℤ) - 5 * q - h := by omega
  have z₂ : 0 <= (h : ℤ) := by omega
  by_contra! bad
  have left := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 <= 37 * (q : ℤ)) bad
  rcases (show 0 < 42 * (q : ℤ) - H \/ 0 < (H : ℤ) - 5 * q - h \/ 0 < (h : ℤ) by omega) with e | e | e
  . have := mul_pos e p₀; have := mul_nonneg z₁ p₁.le; have := mul_nonneg z₂ p₂.le; omega
  . have := mul_nonneg z₀ p₀.le; have := mul_pos e p₁; have := mul_nonneg z₂ p₂.le; omega
  . have := mul_nonneg z₀ p₀.le; have := mul_nonneg z₁ p₁.le; have := mul_pos e p₂; omega
private theorem uAPv {c : Cfg} (cert : Cert c) {u₀ u₁ : I -> K} {q : ℕ} (hq : q = 1 \/ q = 2)
    (f : Model u₀ u₁ q) (height : mixed q f.F <= 42 * q)
    {z : K} {P : K[X]} {Az : Finset I} (native : NativeAt f z P Az)
    (cap : ∀ i, f.k i <= 3) (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (rho : K[X]) (pass : c.uxV (nativeProfile native d.natDegree) rho.natDegree) :
    c.u3c f d rho := by
  have ok := of_decide_eq_true cert.hok
  obtain ⟨hs2, _, hsJ, _, humj, hbm, hbpos, h5500, _, _, _, _, haux42, _, hsr_ok, hdep_ok, _⟩ := ok
  let H := mixed q f.F; let h := seedDegree d
  let tau := d.natDegree; let r := rho.natDegree
  let W := c.ulZ f + c.s0 * r; let T := q * c.seed0
  let a := nativeProfile native tau
  have hAQE : (c.ulZ f : ℤ) = c.unW (fun ci => classCount f ci) :=
    uBQM c.plan (Nat.mul_pos hbpos hApos) (missed c.plan f) (pointClass f) (classCount f) (three f)
      (fun i => (uAAB c.plan f i (cap i)).2.1) (sum_class f (classMiss c.plan))
      (uASf f cap).2.2.2.2.2.symm
  have wEq : (W : ℤ) = c.unW a.counts + (c.s0 : ℤ) * (r : ℤ) := by
    dsimp only [W]; push_cast; rw [<- uAAQ native cap tau, hAQE]
  have aW : a.wf = (f.WF : ℤ) := by simp only [a, nativeProfile, native.weight]
  have aT : a.tau = (tau : ℤ) := rfl
  have hrooms : f.WF <= W /\ 1048575 * (c.J0 + c.s0) + tau * c.s0 <= W /\
      1048575 * (c.J0 - 4 + (c.s0 - 1)) + tau * (c.s0 - 1) <= W - f.WF := by
    have sr := pass.1; have cr := pass.2.1
    rw [<- wEq, aT] at sr; rw [<- wEq, aW, aT] at cr
    have hts0 : (tau : ℤ) * (c.s0 : ℤ) = ((tau * c.s0 : ℕ) : ℤ) := by push_cast; rfl
    have hts1 : (tau : ℤ) * ((c.s0 : ℤ) - 1) = ((tau * (c.s0 - 1) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 <= c.s0)]; push_cast; rfl
    rw [hts0] at sr; rw [hts1] at cr
    clear * - sr cr hs2 hsJ; omega
  obtain ⟨wle, sr, cr⟩ := hrooms
  have hshape := (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
  have hseedRooms : H <= T /\ q * (c.J0 + c.s0) + h * c.s0 <= T + 1 /\
      q * (c.J0 - 4 + (c.s0 - 1)) + h * (c.s0 - 1) <= T - H + 1 := by
    dsimp only [T, H, h] at *
    rcases hq with rfl | rfl
    . have hhs : seedDegree d * c.s0 <= 42 * c.s0 := Nat.mul_le_mul_right c.s0 (by omega)
      have hhs1 : seedDegree d * (c.s0 - 1) <= 42 * (c.s0 - 1) := Nat.mul_le_mul_right (c.s0 - 1) (by omega)
      clear * - height hshape haux42 hsr_ok hs2 hsJ hhs hhs1; omega
    . have hhs : seedDegree d * c.s0 <= 84 * c.s0 := Nat.mul_le_mul_right c.s0 (by omega)
      have hhs1 : seedDegree d * (c.s0 - 1) <= 84 * (c.s0 - 1) := Nat.mul_le_mul_right (c.s0 - 1) (by omega)
      clear * - height hshape haux42 hsr_ok hs2 hsJ hhs hhs1; omega
  obtain ⟨hT, ss, cs⟩ := hseedRooms
  have pos := uAE1 c q H h hq height hshape a r (pass.2.2 q hq)
  have src := (ufl 1048575 W c.s0 q T c.J0 tau h (by omega) sr ss).1
  have cof := (ufl 1048575 (W - f.WF) (c.s0 - 1) q (T - H) (c.J0 - 4) tau h (by omega) cr cs).2
  have hsrcEq : rectangleDimension 1048575 W c.s0 q T c.J0 tau h 1 =
      momentFormula c.umw W ((q : ℤ) * c.seed0) q h tau 1 := by
    have ht : ((q * c.seed0 : ℕ) : ℤ) = (q : ℤ) * c.seed0 := by push_cast; rfl
    rw [<- ht]
    have h1 := ufm 1048575 W c.s0 q (q * c.seed0) c.J0 tau h 1 (by omega) (by omega)
    have h2 : c.J0 + c.s0 + 1 = c.J0 + c.s0 + 1 := rfl
    exact h1.trans (congrArg (fun m => momentFormula m W (q * c.seed0 : ℕ) q h tau 1) cert.huAl8)
  have hcofEq : rectangleDimension 1048575 (W - f.WF) (c.s0 - 1) q (T - H) (c.J0 - 4) tau h 2 =
      momentFormula c.umg ((W : ℤ) - f.WF) ((q : ℤ) * c.seed0 - H) q h tau 2 := by
    have ht : ((q * c.seed0 - H : ℕ) : ℤ) = (q : ℤ) * c.seed0 - H := by
      rw [Nat.cast_sub hT, Nat.cast_mul]
    rw [<- Nat.cast_sub wle, <- ht]
    have hidx : c.J0 - 4 + (c.s0 - 1) + 1 = c.J0 + c.s0 - 4 := by omega
    have h1 := ufm 1048575 (W - f.WF) (c.s0 - 1) q (q * c.seed0 - H) (c.J0 - 4) tau h 2 (by omega) (by omega)
    rw [hidx] at h1
    exact h1.trans (congrArg (fun m => momentFormula m (W - f.WF : ℕ) (q * c.seed0 - H : ℕ) q h tau 2) cert.huAau)
  rw [hsrcEq] at src; rw [hcofEq] at cof
  have hprim : ∀ i : I, primary c.plan f i <= 5500 := by
    intro i; have hi0 := cap i; unfold uoj.primary missed; dsimp only [Cfg.plan, Plan.base]
    clear * - hi0 h5500 hbm; interval_cases e0 : f.k i <;> split_ifs <;> omega
  have hps : c.plan.s = c.s0 := rfl
  have hpJ : c.plan.J = c.J0 := rfl
  have hpsd : c.plan.seed = c.seed0 := rfl
  have debt := uAin c.plan f cap H hT (by rw [hps, hpJ]; omega)
    (fun i => by have h1 := hprim i; rw [hps, hpsd]; clear * - h1 hq hdep_ok; rcases hq with rfl | rfl <;> omega)
    (fun i => by have h1 := hprim i; have h2 := Nat.sub_le (primary c.plan f i) (f.k i); rw [hps, hpsd]; dsimp only [H]; clear * - h1 h2 hq hdep_ok height; rcases hq with rfl | rfl <;> omega)
  have de : uxv c.plan q H (classCount f) <= c.uie q H a.counts :=
    le_of_eq ((uAEc cert q H (classCount f)).trans (congrArg (c.uie q H) (uAAQ native cap tau)))
  have debt' := le_trans debt de
  simp only [hps, hpJ, hpsd] at debt'
  let extRows := Fintype.card (uwS c.halfS c.J0 c.s0 (T + c.s0 * H) r)
  have eRows : (extRows : ℤ) = (c.umj : ℤ) * ((q : ℤ) * c.seed0 + (c.s0 : ℤ) * H + 1) * r := by
    dsimp only [extRows, T]; rw [uAeG, uAEy, <- humj]; push_cast; rfl
  have hwfEq : momentFormula c.umw W ((q : ℤ) * c.seed0) q h tau 1 -
      momentFormula c.umg ((W : ℤ) - f.WF) ((q : ℤ) * c.seed0 - H) q h tau 2 -
      2 * c.uie q H a.counts - 2 * (extRows : ℤ) = c.uf6 q H h a r := by
    unfold Cfg.uf6 Cfg.ukX Cfg.ukQ umU momentFormula; rw [wEq, <- aW, <- aT, eRows]; ring
  have hpos' : 0 < momentFormula c.umw W ((q : ℤ) * c.seed0) q h tau 1 -
      momentFormula c.umg ((W : ℤ) - f.WF) ((q : ℤ) * c.seed0 - H) q h tau 2 -
      2 * c.uie q H a.counts - 2 * (extRows : ℤ) := hwfEq.symm ▸ pos
  dsimp only [Cfg.u3c]
  rw [uf2 wY (c.ulZ f + c.s0 * rho.natDegree - f.WF) (c.s0 - 1) q (q * c.seed0 - mixed q f.F) (c.J0 - 4) d.natDegree (seedDegree d) hwY1,
      uf2 wY (c.ulZ f + c.s0 * rho.natDegree) c.s0 q (q * c.seed0) c.J0 d.natDegree (seedDegree d) hwY1]
  dsimp only [T, H, h, tau, r, W, extRows] at src cof debt' hpos' ⊢
  dsimp only [wY]
  apply Int.ofNat_lt.mp; simp only [Nat.cast_add]; linarith only [src, cof, debt', hpos']
def Cfg.u3a (c : Cfg) (u₀ u₁ : I -> K) (q : ℕ) (S : Finset K) (P : K -> K[X]) (Az : K -> Finset I) : Prop :=
  ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q ≠ 0 /\ Q.natDegree <= c.qDeg /\
   E.card <= 2097152 * (42 * q) + 10000000000000000 * q /\
   (∀ j a, ((Q.coeff j).coeff a).natDegree <= c.pSeed1 * q) /\
   ubm Q wY <= c.pWt /\
   (∀ z ∈ S, z ∉ E -> BCHKSSubstitutionVanish.triEval Q z (P z) = 0) /\
   (∀ z ∈ S, (ubm Q wY : ℤ) -
    (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
    2 * (c.base : ℤ) * ((Az z).card - (A6430 : ℤ)) <= c.pGap)
private theorem hWmax_aux (s0 W base b0 u0 v0 pWt reg e1 e2 e3 wf : ℤ)
    (hs0 : 0 <= s0) (hu0 : 0 <= u0) (hcv : 0 <= 9 * v0 - u0) (he3 : 0 <= e3)
    (hwt : W + 2 * b0 * reg <= 2 * (base * 1476740 + b0 * reg + u0 * e1 + v0 * e2 + b0 * e3) - 1 + s0 * (wf - 1048574))
    (hwf : wf - 1048574 <= 4620895)
    (hev : e2 + 3 * e3 <= 285945) (hv : e3 <= 95315) (hu : e2 + 9 * e1 + 16 * e3 <= 2137136)
    (hpWt : (2 * (base * 1476740) - 1 + s0 * 4620895) * 9 + 2 * u0 * 2137136 +
      2 * max ((9 * v0 - u0) * 285945) ((9 * b0 - 16 * u0) * 95315) <= 9 * pWt) :
    W <= pWt := by
  have h1 : 0 <= u0 * (2137136 - e2 - 9 * e1 - 16 * e3) := mul_nonneg hu0 (by linarith only [hu])
  have hsw : s0 * ((wf - 1048574) - 4620895) <= 0 := mul_nonpos_of_nonneg_of_nonpos hs0 (by linarith only [hwf])
  by_cases hcmp : 3 * (9 * v0 - u0) <= 9 * b0 - 16 * u0
  . have h2 : 0 <= (9 * v0 - u0) * (285945 - e2 - 3 * e3) := mul_nonneg hcv (by linarith only [hev])
    have h3 : 0 <= ((9 * b0 - 16 * u0) - 3 * (9 * v0 - u0)) * (95315 - e3) :=
      mul_nonneg (by linarith only [hcmp]) (by linarith only [hv])
    have hm : (9 * b0 - 16 * u0) * 95315 <= max ((9 * v0 - u0) * 285945) ((9 * b0 - 16 * u0) * 95315) := le_max_right _ _
    have hid : 9 * W - 9 * pWt =
        9 * ((W + 2 * b0 * reg) - (2 * (base * 1476740 + b0 * reg + u0 * e1 + v0 * e2 + b0 * e3) - 1 + s0 * (wf - 1048574))) +
        9 * (s0 * ((wf - 1048574) - 4620895)) -
        2 * (u0 * (2137136 - e2 - 9 * e1 - 16 * e3)) - 2 * ((9 * v0 - u0) * (285945 - e2 - 3 * e3)) -
        2 * (((9 * b0 - 16 * u0) - 3 * (9 * v0 - u0)) * (95315 - e3)) +
        2 * ((9 * b0 - 16 * u0) * 95315 - max ((9 * v0 - u0) * 285945) ((9 * b0 - 16 * u0) * 95315)) +
        (((2 * (base * 1476740) - 1 + s0 * 4620895) * 9 + 2 * u0 * 2137136 +
          2 * max ((9 * v0 - u0) * 285945) ((9 * b0 - 16 * u0) * 95315)) - 9 * pWt) := by ring
    linarith only [hid, hwt, hsw, h1, h2, h3, hm, hpWt]
  . have h2 : 0 <= (3 * (9 * v0 - u0) - (9 * b0 - 16 * u0)) * e3 :=
      mul_nonneg (by linarith only [hcmp]) he3
    have h3 : 0 <= (9 * v0 - u0) * (285945 - e2 - 3 * e3) := mul_nonneg hcv (by linarith only [hev])
    have hm : (9 * v0 - u0) * 285945 <= max ((9 * v0 - u0) * 285945) ((9 * b0 - 16 * u0) * 95315) := le_max_left _ _
    have hid : 9 * W - 9 * pWt =
        9 * ((W + 2 * b0 * reg) - (2 * (base * 1476740 + b0 * reg + u0 * e1 + v0 * e2 + b0 * e3) - 1 + s0 * (wf - 1048574))) +
        9 * (s0 * ((wf - 1048574) - 4620895)) -
        2 * (u0 * (2137136 - e2 - 9 * e1 - 16 * e3)) - 2 * ((3 * (9 * v0 - u0) - (9 * b0 - 16 * u0)) * e3) -
        2 * ((9 * v0 - u0) * (285945 - e2 - 3 * e3)) +
        2 * ((9 * v0 - u0) * 285945 - max ((9 * v0 - u0) * 285945) ((9 * b0 - 16 * u0) * 95315)) +
        (((2 * (base * 1476740) - 1 + s0 * 4620895) * 9 + 2 * u0 * 2137136 +
          2 * max ((9 * v0 - u0) * 285945) ((9 * b0 - 16 * u0) * 95315)) - 9 * pWt) := by ring
    linarith only [hid, hwt, hsw, h1, h2, h3, hm, hpWt]
private theorem hDef_aux (s0 W base b0 u0 v0 pGap reg e1 e2 e3 wf cardA lineSum ordSum gap : ℤ)
    (hs0 : 0 <= s0) (hu0 : 0 <= u0) (hcv : 0 <= 9 * v0 - u0) (he3 : 0 <= e3)
    (hwt : W + 2 * b0 * reg <= 2 * (base * 1476740 + b0 * reg + u0 * e1 + v0 * e2 + b0 * e3) - 1 + s0 * (wf - 1048574))
    (hord : 2 * base * cardA + 2 * b0 * e3 + s0 * ordSum <= lineSum)
    (hcharge : gap = wf - 1048574 - ordSum) (hg : gap <= 82130)
    (he : e2 <= 285945) (hu : e2 + 9 * e1 + 16 * e3 <= 2137136)
    (hpGap : (s0 * 82130 - 1) * 9 + 2 * u0 * 2137136 + 2 * (9 * v0 - u0) * 285945 <= 9 * pGap) :
    W - lineSum + 2 * base * (cardA - 1476740) <= pGap := by
  have h1 : 0 <= u0 * (2137136 - e2 - 9 * e1 - 16 * e3) := mul_nonneg hu0 (by linarith only [hu])
  have h2 : 0 <= (9 * v0 - u0) * (285945 - e2) := mul_nonneg hcv (by linarith only [he])
  have h3 : 0 <= u0 * e3 := mul_nonneg hu0 he3
  have hsg : s0 * (gap - 82130) <= 0 := mul_nonpos_of_nonneg_of_nonpos hs0 (by linarith only [hg])
  have hsc : s0 * (wf - 1048574 - ordSum - gap) = 0 := by rw [hcharge]; ring
  have hid : 9 * (W - lineSum + 2 * base * (cardA - 1476740)) - 9 * pGap =
      9 * ((W + 2 * b0 * reg) - (2 * (base * 1476740 + b0 * reg + u0 * e1 + v0 * e2 + b0 * e3) - 1 + s0 * (wf - 1048574))) +
      9 * ((2 * base * cardA + 2 * b0 * e3 + s0 * ordSum) - lineSum) +
      9 * (s0 * (wf - 1048574 - ordSum - gap)) + 9 * (s0 * (gap - 82130)) -
      2 * (u0 * (2137136 - e2 - 9 * e1 - 16 * e3)) - 2 * ((9 * v0 - u0) * (285945 - e2)) - 32 * (u0 * e3) +
      (((s0 * 82130 - 1) * 9 + 2 * u0 * 2137136 + 2 * (9 * v0 - u0) * 285945) - 9 * pGap) := by ring
  linarith only [hid, hwt, hord, hsc, hsg, h1, h2, h3, hpGap]
theorem uAGi {c : Cfg} (cert : Cert c) {Side : ℤ -> Prop}
    (huxV : ∀ (a : Profile) (r B : ℤ), 0 <= B -> a.wf <= 5669469 -> 0 <= a.wf - 5242874 ->
      0 <= a.n0 -> 0 <= a.n1 -> 0 <= a.n3 -> 0 <= a.e2 -> 0 <= a.e1 -> 0 <= r -> a.e1 <= a.n1 ->
      2097176 + 16 * a.n3 + a.e2 + 4 * B <= 8 * (a.wf - 5242874) + 12 * a.n0 + 7 * a.n1 ->
      a.tau <= a.wf - 5242874 -> a.tau <= r + a.n0 + a.n3 + a.e2 + a.e1 + B ->
      (a.wf - 5242874) + 2 * (a.n0 + a.n1) <= 529289 ->
      1000 * (a.wf - 5242874) + 1360 * (a.n0 + a.n1) < 334026001 + 1053 * a.n3 ->
      20971520 + 690 * a.n3 <= 110 * a.n0 + 175 * a.n1 + 85 * (8 * (a.wf - 5242874) + 12 * a.n0 + 7 * a.n1 - 2097176) ->
      a.e2 + 3 * a.n3 <= 285945 -> Side a.n1 -> Geo (a.wf - 5242874) a.n0 a.n1 a.n3 a.e2 B ->
      c.uxV a r)
    {u₀ u₁ : I -> K} {q : ℕ} (hq : q = 1 \/ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 <= f.WF) (wfHi : f.WF <= 5669469)
    (height : mixed q f.F <= 42 * q)
    (plane : (f.WF - 5242874) + 2 * (count f.k 0 + count f.k 1) <= 529289)
    (deriv : ujF.DerivativeGate f)
    (evCap : ucu.exceptionalCount f + 3 * (three f).card <= 285945)
    (vCap : (three f).card <= 95315)
    (geom : ujF.Geometry f)
    (S : Finset K) (P : K -> K[X]) (Az : K -> Finset I)
    (native : ∀ t ∈ S, Nonempty (NativeAt f t (P t) (Az t)))
    (agreement : ∀ t ∈ S, A6430 <= (Az t).card)
    (gap : ∀ t ∈ S, G_val f.WF f.k (Az t) < 82131)
    {z : K} (hz : z ∈ S) (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d)
    (s : ubh d.D) (mid : d.D.gj 1 = 0) (clean : MiddleStable f z)
    (R T : FractionRing K[X])
    (normal : (d.D.f1.map planeMap).eval (planeValue s) / planeMap (d.D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (band : 20971520 + 690 * (d.D.n3 : ℤ) <= 110 * (d.D.n0 : ℤ) + 175 * (d.D.n1 : ℤ) +
      85 * (8 * ((d.D.W_F : ℤ) - 5242874) + 12 * (d.D.n0 : ℤ) + 7 * (d.D.n1 : ℤ) - 2097176))
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den) (stable : tax d.D = den.natDegree)
    (large : 1000000 < S.card)
    (side : Side (d.D.n1 : ℤ))
    (geo : ∀ B : Finset (AlgebraicClosure K),
      (∀ x ∈ B, (∀ i : I, ucP.ι (BinaryIRSProfile.domain i) ≠ x) /\
       ((d.D.gj 2).map ucP.ι).eval x = 0 /\ ((d.D.gj 0).map ucP.ι).eval x = 0) ->
      Geo ((d.D.W_F : ℤ) - 5242874) d.D.n0 d.D.n1 d.D.n3 (exceptional d.D) B.card) :
    c.u3a u₀ u₁ q S P Az := by
  have ok := of_decide_eq_true cert.hok
  obtain ⟨hs2, h2hs, hsJ, hqD, _, _, hbpos, _, _, _, _, _, haux42, _, _, _, hseed1, hpWt, hcv, _, hpGap⟩ := ok
  let use (t : K) (ht : t ∈ S) : NativeAt f t (P t) (Az t) :=
    if eq : t = z then eq ▸ d else (native t ht).some
  have anchor : use z hz = d := by simp [use]
  have low' : LowRepresentative (use z hz) := anchor.symm ▸ low
  have mid' : (use z hz).D.gj 1 = 0 := anchor.symm ▸ mid
  obtain ⟨z₁, h₁, sep⟩ := Finset.exists_mem_ne (s := S) (by omega) z
  have big : 2 * (f.WF - 5242874) < S.card := by omega
  have many : mixed q f.F + (f.WF - 5242874) / 3 < S.card := by rcases hq with rfl | rfl <;> omega
  obtain ⟨rho, mon, degree, simple, countSup, points⟩ :=
    uAip hq S P Az use hz h₁ sep.symm low' geom clean mid' big many den red
  rw [anchor] at degree countSup points
  have mzero := d.generic_middle_zero clean mid
  obtain ⟨bad, price, units⟩ := uAiq S P Az use z d mzero rho mon
    (fun x hx => ⟨(points x hx).2.1, (points x hx).2.2.2.1⟩)
  have dmax := d.D.uh3 2
  change (d.D.gj 2).natDegree <= d.D.W_F + 1 - 5242875 at dmax
  rw [d.weight] at dmax
  have dr : rho.natDegree <= 426595 := by omega
  have cm : rho.natDegree * mixed q f.F <= 426595 * (42 * q) := Nat.mul_le_mul dr height
  have reserve : 426595 * (42 * q) <= 10000000000000000 * q := by
    rw [<- Nat.mul_assoc]; exact Nat.mul_le_mul_right q (by decide +kernel)
  have badCard : bad.card <= 10000000000000000 * q := price.trans (cm.trans reserve)
  have away : ∀ i : I, rho.eval (BinaryIRSProfile.domain i) ≠ 0 := by
    intro i zeros
    have mapped : (rho.map (algebraMap K (AlgebraicClosure K))).eval
        (algebraMap K (AlgebraicClosure K) (BinaryIRSProfile.domain i)) = 0 := by
      rw [eval_map_apply, zeros, map_zero]
    exact (points _ mapped).1 i rfl
  have jfac : c.u3b f den rho := by
    intro u capU tests
    exact uAio f den red mzero
      (c.ulZ f + 2 * c.halfS * rho.natDegree) c.plan.s (q * c.plan.seed) c.plan.J c.halfS
      rho mon simple (fun x hx => (points x hx).2.2) u capU tests
  have kcap : ∀ i, f.k i <= 3 := fun i => d.orders ▸ low.orderCap i
  have dcap : ∀ i, d.D.k i <= 3 := fun i => d.orders.symm ▸ kcap i
  obtain ⟨c0, c1, _, c3⟩ := ueQ d kcap
  have hExEq : ucu.exceptionalCount f = exceptional d.D := ucu.uss d
  have h3eq : (three f).card = count f.k 3 := rfl
  have hPlaneD : (d.D.W_F - 5242874) + 2 * (d.D.n0 + d.D.n1) <= 529289 := by rw [d.weight, c0, c1]; exact plane
  have hEvD : exceptional d.D + 3 * d.D.n3 <= 285945 := by rw [<- hExEq, c3, <- h3eq]; exact evCap
  obtain ⟨B, _, countB, common⟩ := countSup
  have hZ := uqc.uAYB s mid dcap R T normal B common
  have hwD : 5242874 <= d.D.W_F := by rw [d.weight]; exact wfLo
  have taxB : tax d.D <= rho.natDegree + d.D.n0 + finiteOnes d.D + exceptional d.D + d.D.n3 + B.card := countB
  have hDegG2 : (d.D.gj 2).natDegree <= d.D.W_F - 5242874 := by
    have h := d.D.uh3 2
    have hw5 : (2 * ((2 : Fin 3) : ℕ) + 1) * wY = 5242875 := by decide +kernel
    rw [hw5] at h
    exact (Nat.succ_sub_succ d.D.W_F 5242874) ▸ h
  have hzt : tax d.D <= d.D.W_F - 5242874 := by
    have hden : (denominator (d.D.gj 2)).natDegree <= (d.D.gj 2).natDegree := by
      obtain ⟨g, gn, _, fact⟩ := udk.u6m (d.D.gj 2) d.D.ucc
      have hdn : denominator (d.D.gj 2) ≠ 0 := fun h => d.D.ucc (by simpa [h] using fact.symm)
      have hd := congrArg Polynomial.natDegree fact
      rw [Polynomial.natDegree_mul gn hdn] at hd; omega
    exact hden.trans hDegG2
  have hpass : c.uxV (nativeProfile d den.natDegree) rho.natDegree := by
    apply huxV (nativeProfile d den.natDegree) rho.natDegree B.card
    . exact Int.natCast_nonneg _
    . simp only [nativeProfile, d.weight]; omega
    . simp only [nativeProfile]; rw [d.weight]; omega
    . simp only [nativeProfile]; exact Int.natCast_nonneg _
    . simp only [nativeProfile]; exact Int.natCast_nonneg _
    . simp only [nativeProfile]; exact Int.natCast_nonneg _
    . simp only [nativeProfile]; exact Int.natCast_nonneg _
    . simp only [nativeProfile]; exact Int.natCast_nonneg _
    . exact Int.natCast_nonneg _
    . simp only [nativeProfile]; exact_mod_cast u0L d.D
    . simp only [nativeProfile]; omega
    . simp only [nativeProfile, <- stable]; rw [d.weight] at hzt ⊢; omega
    . simp only [nativeProfile, <- stable]; unfold exceptional finiteOnes at taxB; omega
    . simp only [nativeProfile]
      have h1 : ((d.D.W_F - 5242874 : ℕ) : ℤ) + 2 * ((d.D.n0 : ℤ) + d.D.n1) <= 529289 := by exact_mod_cast hPlaneD
      rwa [Nat.cast_sub hwD] at h1
    . unfold ujF.DerivativeGate at deriv; simp only [nativeProfile, d.weight, c0, c1]; omega
    . exact band
    . simp only [nativeProfile]; unfold exceptional at hEvD; exact_mod_cast hEvD
    . exact side
    . exact geo B common
  have hsurp := uAPv cert hq f height d kcap den red rho hpass
  have hH : mixed q f.F <= q * c.seed0 :=
    height.trans (by simpa only [Nat.mul_comm 42 q] using Nat.mul_le_mul_left q haux42)
  have hwf : wY - 1 <= f.WF := (by decide +kernel : wY - 1 <= 5242874).trans wfLo
  obtain ⟨Q, Eold, qn, qd, lossOld, seed, wt, ord, capture⟩ :=
    uAiX c.plan rfl (by change 1 <= c.s0; omega) (by change 4 <= c.J0 + c.s0; omega) (c.ulZ f) c.halfS
     f mzero den red hH hwf rho mon.ne_zero away jfac
     (by rw [h2hs]; exact hsurp)
  have qd' : Q.natDegree <= c.qDeg := qd.trans (by change c.J0 + 4 * c.s0 <= c.qDeg; exact hqD)
  let E := Eold ∪ bad
  have hLoss : E.card <= 2097152 * (42 * q) + 10000000000000000 * q :=
    (Finset.card_union_le Eold bad).trans
     (Nat.add_le_add (lossOld.trans (Nat.mul_le_mul_left 2097152 height)) badCard)
  have hSeed : ∀ j a, ((Q.coeff j).coeff a).natDegree <= c.pSeed1 * q := by
    intro j a
    have h1 : ((Q.coeff j).coeff a).natDegree <= q * c.seed0 + c.s0 * mixed q f.F := seed j a
    have h2 : c.s0 * mixed q f.F <= c.s0 * (42 * q) := Nat.mul_le_mul_left c.s0 height
    have h3 : (c.seed0 + c.s0 * 42) * q <= c.pSeed1 * q := Nat.mul_le_mul_right q hseed1
    have h4 : q * c.seed0 + c.s0 * (42 * q) = (c.seed0 + c.s0 * 42) * q := by ring
    omega
  have hEx2Eq : (ex2 f).card = ucu.exceptionalCount f := by
    have same : ujU d.D = ex2 f := (uAVg d).2
    rw [<- same, urY]; exact (ucu.uss d).symm
  have hMix : (ex2 f).card + 9 * (ex1 f).card + 16 * (three f).card <= 2137136 := by
    have cnt : (ex1 f).card <= count f.k 1 := by
      apply Finset.card_le_card; intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩
    rw [hEx2Eq, hExEq, h3eq, <- c3]; unfold exceptional; rw [<- c1] at cnt
    clear * - cnt hPlaneD hZ; omega
  have hms : (∑ i, missed c.plan f i) = c.b0 * (regular f).card + c.u0 * (ex1 f).card + c.v0 * (ex2 f).card :=
    (uAiT c.plan rfl f kcap).trans (by simp only [Cfg.plan, Nat.zero_mul, Nat.add_zero])
  have hpb : c.plan.base = c.base := rfl
  have hpb0 : c.plan.b = c.b0 := rfl
  have hpbo : c.plan.boost = 0 := rfl
  have hps : c.plan.s = c.s0 := rfl
  have hwtZ : (ubm Q wY : ℤ) + 2 * (c.b0 : ℤ) * ((regular f).card : ℤ) <=
      2 * ((c.base : ℤ) * 1476740 + c.b0 * ((regular f).card : ℤ) + c.u0 * ((ex1 f).card : ℤ) +
        c.v0 * ((ex2 f).card : ℤ) + c.b0 * ((three f).card : ℤ)) - 1 + (c.s0 : ℤ) * ((f.WF : ℤ) - 1048574) := by
    unfold Cfg.ulZ at wt; rw [hms, hwYsub, hpb, hpb0, hpbo, hps] at wt; dsimp only [A6430] at wt
    have hfl : 1048574 <= f.WF := by omega
    have hx : 1 <= 2 * (c.base * 1476740 + (c.b0 * (regular f).card + c.u0 * (ex1 f).card + c.v0 * (ex2 f).card) + (c.b0 + 0) * (three f).card) :=
      Nat.le_trans (Nat.mul_pos hbpos hApos) (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by decide))))
    have hZ0 := Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub hx, Nat.cast_sub hfl] at hZ0
    linarith only [hZ0]
  have hWmax : ubm Q wY <= c.pWt := by
    have hev' : ((ex2 f).card : ℤ) + 3 * ((three f).card : ℤ) <= 285945 := by rw [hEx2Eq]; exact_mod_cast evCap
    have hv' : ((three f).card : ℤ) <= 95315 := by exact_mod_cast vCap
    have hu' : ((ex2 f).card : ℤ) + 9 * ((ex1 f).card : ℤ) + 16 * ((three f).card : ℤ) <= 2137136 := by exact_mod_cast hMix
    have hwf' : (f.WF : ℤ) - 1048574 <= 4620895 := by omega
    exact Int.ofNat_le.mp (hWmax_aux (c.s0 : ℤ) (ubm Q wY : ℤ) c.base c.b0 c.u0 c.v0 c.pWt
      ((regular f).card : ℤ) ((ex1 f).card : ℤ) ((ex2 f).card : ℤ) ((three f).card : ℤ) (f.WF : ℤ)
      (Int.natCast_nonneg c.s0) (Int.natCast_nonneg c.u0) hcv (Int.natCast_nonneg _) hwtZ hwf' hev' hv' hu' hpWt)
  have hRoot : ∀ t ∈ S, t ∉ E -> BCHKSSubstitutionVanish.triEval Q t (P t) = 0 := by
    intro t ht he; obtain ⟨b⟩ := native t ht
    have pd : (P t).natDegree <= wY := b.message ▸ b.D.hPdeg
    have eq : evalContact (ubu f.F t) (P t) = 0 := by
      rw [<- b.message, <- b.contact]; unfold ubY.ubN.F; exact b.D.hFvan
    have fit (i : I) : i ∈ Az t ↔ (P t).eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval t := by
      rw [udz, <- b.fitSet, b.fullFits, b.message, b.received]
    have hcapt : c.ulZ f < ∑ i, if i ∈ Az t then 2 * primary c.plan f i else 2 * missed c.plan f i :=
      uA3S f.k (missed c.plan f) (Az t) c.plan.base (c.plan.b + c.plan.boost) A6430 (uld.upI b) (Nat.mul_pos hbpos hApos) (agreement t ht)
    exact capture t (fun h => he (Finset.mem_union_left _ h)) (P t) (Az t) pd eq fit
      (units t ht (fun h => he (Finset.mem_union_right _ h))) hcapt
  have hDef : ∀ t ∈ S, (ubm Q wY : ℤ) -
      (∑ i ∈ Az t, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (c.base : ℤ) * ((Az t).card - (A6430 : ℤ)) <= c.pGap := by
    intro t ht; obtain ⟨b⟩ := native t ht
    have hg : G_val f.WF f.k (Az t) <= 82130 := by have := gap t ht; omega
    have hcharge := uld.uz9 b kcap
    have hord := uAjL c.plan rfl rfl b kcap
      (fun i => lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) ord
    simp only [hpb, hpb0, hpbo, hps, Nat.add_zero] at hord
    push_cast at hord
    dsimp only [A6430] at hord ⊢
    have hE2le : ((ex2 f).card : ℤ) <= 285945 := by rw [hEx2Eq]; omega
    have hu' : ((ex2 f).card : ℤ) + 9 * ((ex1 f).card : ℤ) + 16 * ((three f).card : ℤ) <= 2137136 := by exact_mod_cast hMix
    exact hDef_aux (c.s0 : ℤ) (ubm Q wY : ℤ) c.base c.b0 c.u0 c.v0 c.pGap
      ((regular f).card : ℤ) ((ex1 f).card : ℤ) ((ex2 f).card : ℤ) ((three f).card : ℤ) (f.WF : ℤ)
      ((Az t).card : ℤ) (∑ i ∈ Az t, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) _ _
      (Int.natCast_nonneg c.s0) (Int.natCast_nonneg c.u0) hcv (Int.natCast_nonneg _) hwtZ hord hcharge hg hE2le hu' hpGap
  exact ⟨Q, E, qn, qd', hLoss, hSeed, hWmax, hRoot, hDef⟩
end ProximityPrize.SubmissionBinaryLower.Z45Core
namespace ProximityPrize.SubmissionBinaryLower.uAQcMid
section
open udR ucF
open udH (diagonalTop)
set_option maxHeartbeats 1500000
def umw:Fin 8->ℕ:= ![15298484,81353514835,839965411,85305248711132414,563997510209197424115,8613237550932429116,8214232296787,720060899845]
private theorem uAPq:
  affineMoments 1048575 1714 8922 1715 = ![1471470,1681399720,0,1763072870699140,2266870943501419255,0,0,0]:=
 uel' (by decide +kernel)
private theorem uAPr:
  affineMoments 1048575 1714 8922 8923 = ![13829586,67408041468,0,70682375653791456,424918999240668967723,0,0,0]:=udB_m uAPq (by decide +kernel)
theorem uAl8:
  affineMoments 1048575 1714 8922 10637=umw:=udB_t uAPr (by decide +kernel)
def umg:Fin 8->ℕ:= ![15282707,81231409925,838496513,85177212576287463,562890001191625293177,8594218546307989796,8196094340855,718382437921]
private theorem uAEA:
  affineMoments 1048575 1713 8918 1714 = ![1469755,1678460210,0,1759990575470645,2261587889479778825,0,0,0]:=
 uel' (by decide +kernel)
private theorem uAEB:
  affineMoments 1048575 1713 8918 8918 = ![13813809,67293281048,0,70562040766079357,423957680441881414073,0,0,0]:=udB_m uAEA (by decide +kernel)
private theorem uAEC:
  affineMoments 1048575 1713 8918 8919 = ![13815522,67308557582,0,70578059356252079,424100534229041748869,0,0,0]:=udB_s uAEB (by decide +kernel)
private theorem uAED:
  affineMoments 1048575 1713 8918 10631 = ![15282706,81231399294,838494800,85177201428888351,562889882683625333505,8594199450813310940,8196076129952,718379503552]:=udB_t uAEC (by decide +kernel)
theorem uAau:
  affineMoments 1048575 1713 8918 10632=umg:=udB_s uAED (by decide +kernel)
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N Ndom)
open ubi ubw ucq ucZ ueS uck ucz ucK ujb udC ueF udD ubY ubY.ubN ubY.ubh
open ucb ubQ ujV uoj udR uda ucF uby udH udj ucg ucB ubx udo uzs
open ueX (A6430)
open BetaKernel.Table.ZeroMiddle (tax exceptional finiteOnes u0L)
open ucV ucT.Weighted u9Q Z45Core
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def u7Y (q:ℕ):CapWitness:=
 ⟨true,1139,10584631555,103,109,428056,11703660208,(if q=1 then 22286194611 else 38721640185),0,0⟩
theorem uAhd (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 3028 15778 17034739633 312158983 q (489018714*q)
   (5929000000000000000*q) (u7Y q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
private def _cfg : Z45Core.Cfg :=
  ⟨1714, 8922, 857, 15778, 3763, 735, 488946726, 108, 222, 17034739633, 312158983, 489018714, 2826075, 39091917760, umw, umg, 12787297,
   12099524863, 32046071358687, 12108433778, 32077483872540, 12113883639, 32096835541212, 13081488889, 35559938243571, 13096698489, 35615035570380, 14151705448, 39504927834940, 14177504730, 39601010348940, 19549148264, 61087310779196, 19560569170, 61135774687957, 19592603454, 61269147199317⟩
private theorem _rk0 : rankKerD 3027 1713 = 12099524863 /\ localMoment 3027 1713 = 32046071358687 := ubt.ubs' (by decide +kernel)
private theorem _rk1 : rankKerD 3028 1713 = 12108433778 /\ localMoment 3028 1713 = 32077483872540 := ubt.ubs' (by decide +kernel)
private theorem _rk2 : rankKerD 3028 1714 = 12113883639 /\ localMoment 3028 1714 = 32096835541212 := ubt.ubs' (by decide +kernel)
private theorem _rk3 : rankKerD 3135 1713 = 13081488889 /\ localMoment 3135 1713 = 35559938243571 := ubt.ubs' (by decide +kernel)
private theorem _rk4 : rankKerD 3136 1714 = 13096698489 /\ localMoment 3136 1714 = 35615035570380 := ubt.ubs' (by decide +kernel)
private theorem _rk5 : rankKerD 3248 1713 = 14151705448 /\ localMoment 3248 1713 = 39504927834940 := ubt.ubs' (by decide +kernel)
private theorem _rk6 : rankKerD 3250 1714 = 14177504730 /\ localMoment 3250 1714 = 39601010348940 := ubt.ubs' (by decide +kernel)
private theorem _rk7 : rankKerD 3760 1713 = 19549148264 /\ localMoment 3760 1713 = 61087310779196 := ubt.ubs' (by decide +kernel)
private theorem _rk8 : rankKerD 3761 1713 = 19560569170 /\ localMoment 3761 1713 = 61135774687957 := ubt.ubs' (by decide +kernel)
private theorem _rk9 : rankKerD 3763 1714 = 19592603454 /\ localMoment 3763 1714 = 61269147199317 := ubt.ubs' (by decide +kernel)
private theorem _cert : Z45Core.Cert _cfg :=
  ⟨uAl8, uAau, by decide +kernel, by decide +kernel, _rk0, _rk1, _rk2, _rk3, _rk4, _rk5, _rk6, _rk7, _rk8, _rk9⟩
private theorem _unw : _cfg.checkUnW 12025950879 (-1470) (-1026) 216 = true := by decide +kernel
private theorem _c10 : _cfg.checkUF6 1 5 0 (-2147712186492044712209) 7472348259526529 17420471981697736 8708565235072182 (-8404761676019712) 525745631099506 (-718198923923479) 717077325419438 64496313120240 = true := by decide +kernel
private theorem _c11 : _cfg.checkUF6 1 42 0 (-2147853821958608141787) 7472347694066370 17420550661331714 8708644573965870 (-8404402382823968) 525563971248976 (-718229948294460) 716424634529672 64383746167872 = true := by decide +kernel
private theorem _c12 : _cfg.checkUF6 1 42 37 (-2147966376746704174240) 7472316669695389 17420630554693934 8708724467328090 (-8404402382823968) 525619733554852 (-718167845203272) 716331479956308 64372006735056 = true := by decide +kernel
private theorem _c20 : _cfg.checkUF6 2 10 0 (-4295424368591730315302) 14944696503770351 34840943927766666 17417130452333388 (-16809523334849762) 1051491261123644 (-1436397846378060) 1434154649371692 128992626108504 = true := by decide +kernel
private theorem _c21 : _cfg.checkUF6 2 84 0 (-4295707639524857174458) 14944695372850033 34841101287034622 17417289130120764 (-16808804748458274) 1051127941422584 (-1436459895120022) 1432849267592160 128767492203768 = true := by decide +kernel
private theorem _c22 : _cfg.checkUF6 2 84 74 (-4295932749101049239364) 14944633324108071 34841261073759062 17417448916845204 (-16808804748458274) 1051239466034336 (-1436335688937646) 1432662958445432 128744013338136 = true := by decide +kernel
private theorem uAeH (t n₀ n₁ v E z r B F:ℤ) (hf:0<=F) (hle:F<=n₁)
  (h₀:0<=n₀) (h₁:0<=n₁) (hv:0<=v) (hE:0<=E) (hr:0<=r) (hb:0<=B)
  (upper:t<=426595) (hzt:z<=t) (supply:z<=r+n₀+v+E+F+B)
  (hplane:t+2*(n₀+n₁)<=529289)
  (hderiv:1000*t+1360*(n₀+n₁)<334026001+1053*v)
  (hEv:E+3*v<=285945)
  (hMode:50000<=n₁ /\ n₁<=100000)
  (geo:Geo t n₀ n₁ v E B)
  (band:(20971520+690*v<=110*n₀+175*n₁+85*(8*t+12*n₀+7*n₁-2097176)))
  (cost:2097176+16*v+E+4*B<=8*t+12*n₀+7*n₁):
  0 < -2147712186492044712209+7472348259526529*t+17420471981697736*n₀+8708565235072182*n₁-8404761676019712*v+525745631099506*E-718198923923479*z+717077325419438*r+64496313120240*F /\
  0 < -2147853821958608141787+7472347694066370*t+17420550661331714*n₀+8708644573965870*n₁-8404402382823968*v+525563971248976*E-718229948294460*z+716424634529672*r+64383746167872*F /\
  0 < -2147966376746704174240+7472316669695389*t+17420630554693934*n₀+8708724467328090*n₁-8404402382823968*v+525619733554852*E-718167845203272*z+716331479956308*r+64372006735056*F /\
  0 < -4295424368591730315302+14944696503770351*t+34840943927766666*n₀+17417130452333388*n₁-16809523334849762*v+1051491261123644*E-1436397846378060*z+1434154649371692*r+128992626108504*F /\
  0 < -4295707639524857174458+14944695372850033*t+34841101287034622*n₀+17417289130120764*n₁-16808804748458274*v+1051127941422584*E-1436459895120022*z+1432849267592160*r+128767492203768*F /\
  0 < -4295932749101049239364+14944633324108071*t+34841261073759062*n₀+17417448916845204*n₁-16808804748458274*v+1051239466034336*E-1436335688937646*z+1432662958445432*r+128744013338136*F:=by
 obtain ⟨sp,alt⟩:=geo
 rcases alt with g|g|g|g <;> refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
private theorem _huxV (a : Profile) (r B : ℤ) (hb : 0 <= B) (upper : a.wf <= 5669469)
    (ht : 0 <= a.wf - 5242874) (hn0 : 0 <= a.n0) (hn1 : 0 <= a.n1) (hv : 0 <= a.n3)
    (hE : 0 <= a.e2) (_hf : 0 <= a.e1) (hr : 0 <= r) (hfle : a.e1 <= a.n1)
    (hZ : 2097176 + 16 * a.n3 + a.e2 + 4 * B <= 8 * (a.wf - 5242874) + 12 * a.n0 + 7 * a.n1)
    (hzt : a.tau <= a.wf - 5242874) (hzsup : a.tau <= r + a.n0 + a.n3 + a.e2 + a.e1 + B)
    (hplane : (a.wf - 5242874) + 2 * (a.n0 + a.n1) <= 529289)
    (hderiv : 1000 * (a.wf - 5242874) + 1360 * (a.n0 + a.n1) < 334026001 + 1053 * a.n3)
    (band : 20971520 + 690 * a.n3 <= 110 * a.n0 + 175 * a.n1 + 85 * (8 * (a.wf - 5242874) + 12 * a.n0 + 7 * a.n1 - 2097176))
    (hEv : a.e2 + 3 * a.n3 <= 285945)
    (hMode : 50000<=a.n1 /\ a.n1<=100000)
    (geo : Geo (a.wf - 5242874) a.n0 a.n1 a.n3 a.e2 B) :
    _cfg.uxV a r := by
  have hWexp := Z45Core.unW_of_check _unw a
  refine ⟨?_, ?_, ?_⟩
  . change 1048575 * ((8922 : ℤ) + 1714) + a.tau * 1714 <= _cfg.unW a.counts + (1714 : ℤ) * r
    rw [hWexp]; obtain ⟨sp, alt⟩ := geo; rcases alt with g | g | g | g <;> linarith
  . change 1048575 * ((8922 : ℤ) + 1714 - 5) + a.tau * (1714 - 1) <= _cfg.unW a.counts + (1714 : ℤ) * r - a.wf
    rw [hWexp]; obtain ⟨sp, alt⟩ := geo; rcases alt with g | g | g | g <;> linarith
  . have all := uAeH (a.wf - 5242874) a.n0 a.n1 a.n3 a.e2 a.tau r B a.e1 _hf hfle hn0 hn1 hv hE hr hb
      (by omega) hzt (by omega) hplane hderiv hEv hMode geo band hZ
    obtain ⟨c0, c1, c2, c3, c4, c5⟩ := all
    intro q hq ci
    rcases hq with rfl | rfl <;> fin_cases ci
    . change 0 < _cfg.uf6 1 5 0 a r; rw [Z45Core.uf6_of_check _c10]; linarith only [c0]
    . change 0 < _cfg.uf6 1 42 0 a r; rw [Z45Core.uf6_of_check _c11]; linarith only [c1]
    . change 0 < _cfg.uf6 1 42 37 a r; rw [Z45Core.uf6_of_check _c12]; linarith only [c2]
    . change 0 < _cfg.uf6 2 10 0 a r; rw [Z45Core.uf6_of_check _c20]; linarith only [c3]
    . change 0 < _cfg.uf6 2 84 0 a r; rw [Z45Core.uf6_of_check _c21]; linarith only [c4]
    . change 0 < _cfg.uf6 2 84 74 a r; rw [Z45Core.uf6_of_check _c22]; linarith only [c5]
def u3a (u₀ u₁ : I -> K) (q : ℕ) (S : Finset K) (P : K -> K[X]) (Az : K -> Finset I) : Prop :=
  _cfg.u3a u₀ u₁ q S P Az
theorem uAGi {u₀ u₁ : I -> K} {q : ℕ} (hq : q = 1 \/ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 <= f.WF) (wfHi : f.WF <= 5669469)
    (height : mixed q f.F <= 42 * q)
    (plane : (f.WF - 5242874) + 2 * (count f.k 0 + count f.k 1) <= 529289)
    (deriv : ujF.DerivativeGate f)
    (evCap : ucu.exceptionalCount f + 3 * (three f).card <= 285945)
    (vCap : (three f).card <= 95315)
    (geom : ujF.Geometry f)
    (S : Finset K) (P : K -> K[X]) (Az : K -> Finset I)
    (native : ∀ t ∈ S, Nonempty (NativeAt f t (P t) (Az t)))
    (agreement : ∀ t ∈ S, A6430 <= (Az t).card)
    (gap : ∀ t ∈ S, G_val f.WF f.k (Az t) < 82131)
    {z : K} (hz : z ∈ S) (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d)
    (s : ubh d.D) (mid : d.D.gj 1 = 0) (clean : MiddleStable f z)
    (R T : FractionRing K[X])
    (normal : (d.D.f1.map planeMap).eval (planeValue s) / planeMap (d.D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (band : 20971520 + 690 * (d.D.n3 : ℤ) <= 110 * (d.D.n0 : ℤ) + 175 * (d.D.n1 : ℤ) +
      85 * (8 * ((d.D.W_F : ℤ) - 5242874) + 12 * (d.D.n0 : ℤ) + 7 * (d.D.n1 : ℤ) - 2097176))
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den) (stable : tax d.D = den.natDegree)
    (large : 1000000 < S.card)
    (side : 50000<=d.D.n1 /\ d.D.n1<=100000)
    (geo : ∀ B : Finset (AlgebraicClosure K),
      (∀ x ∈ B, (∀ i : I, ucP.ι (BinaryIRSProfile.domain i) ≠ x) /\
       ((d.D.gj 2).map ucP.ι).eval x = 0 /\ ((d.D.gj 0).map ucP.ι).eval x = 0) ->
      Geo ((d.D.W_F : ℤ) - 5242874) d.D.n0 d.D.n1 d.D.n3 (exceptional d.D) B.card) :
    u3a u₀ u₁ q S P Az :=
  Z45Core.uAGi _cert (Side := fun n => 50000 <= n /\ n <= 100000) _huxV hq f wfLo wfHi height plane deriv evCap vCap geom
    S P Az native agreement gap hz d low s mid clean R T normal band den red stable large (by exact ⟨by exact_mod_cast side.1, by exact_mod_cast side.2⟩) geo
end
end ProximityPrize.SubmissionBinaryLower.uAQcMid
namespace ProximityPrize.SubmissionBinaryLower.uAQcLow
section
open udR ucF
open udH (diagonalTop)
set_option maxHeartbeats 1500000
def umw:Fin 8->ℕ:= ![21448004,121132966305,2346013311,127016974260884834,876171194866580506485,24819258378499564291,23669515891247,2832225662945]
private theorem uAPq:
  affineMoments 1048575 2414 8882 2415 = ![2917320,4694940320,0,4922994698573840,8914312650442580780,0,0,0]:=
 uel' (by decide +kernel)
private theorem uAPr:
  affineMoments 1048575 2414 8882 8883 = ![18534306,92907487358,0,97420447363146026,588475584582364849538,0,0,0]:=udB_m uAPq (by decide +kernel)
theorem uAl8:
  affineMoments 1048575 2414 8882 11297=umw:=udB_t uAPr (by decide +kernel)
def umg:Fin 8->ℕ:= ![21429467,120974700295,2343099613,126851020512533343,874637465040923455767,24777377275561417721,23629574914235,2827536550021]
private theorem uAEA:
  affineMoments 1048575 2413 8878 2414 = ![2914905,4689110510,0,4916881708467995,8899555892327070950,0,0,0]:=
 uel' (by decide +kernel)
private theorem uAEB:
  affineMoments 1048575 2413 8878 8878 = ![18515769,92763789838,0,97269769766282587,587237743640147826278,0,0,0]:=udB_m uAEA (by decide +kernel)
private theorem uAEC:
  affineMoments 1048575 2413 8878 8879 = ![18518182,92785212452,0,97292232980847559,587437172059055647694,0,0,0]:=udB_s uAEB (by decide +kernel)
private theorem uAED:
  affineMoments 1048575 2413 8878 11291 = ![21429466,120974689004,2343097200,126851008673075431,874637331361604171375,24777348706949476065,23629547669052,2827530727452]:=udB_t uAEC (by decide +kernel)
theorem uAau:
  affineMoments 1048575 2413 8878 11292=umg:=udB_s uAED (by decide +kernel)
end
abbrev Geo := ProximityPrize.SubmissionBinaryLower.uAQcMid.Geo
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N Ndom)
open ubi ubw ucq ucZ ueS uck ucz ucK ujb udC ueF udD ubY ubY.ubN ubY.ubh
open ucb ubQ ujV uoj udR uda ucF uby udH udj ucg ucB ubx udo uzs
open ueX (A6430)
open BetaKernel.Table.ZeroMiddle (tax exceptional finiteOnes u0L)
open ucV ucT.Weighted u9Q Z45Core
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def u7Y (q:ℕ):CapWitness:=
 ⟨true,1298,10962835194,117,99,428066,13333783965,(if q=1 then 24294522007 else 41923238833),0,0⟩
theorem uAhd (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 2942 18538 20041462363 355713193 q (444604489*q)
   (5929000000000000000*q) (u7Y q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
private def _cfg : Z45Core.Cfg :=
  ⟨2414, 8882, 1207, 18538, 3933, 991, 444503101, 63, 230, 20041462363, 355713193, 444604489, 4381211, 71374206328, umw, umg, 20918517,
   14658627230, 42349926986152, 14669915773, 42391695139637, 14674384582, 42411019936353, 15379232570, 45037173264505, 15395516665, 45101188647450, 17369717239, 52675368588941, 17399829957, 52796073904693, 28181304339, 99086682255261, 28197366785, 99161256670162, 28238396809, 99353428871802⟩
private theorem _rk0 : rankKerD 2941 2413 = 14658627230 /\ localMoment 2941 2413 = 42349926986152 := ubt.ubs' (by decide +kernel)
private theorem _rk1 : rankKerD 2942 2413 = 14669915773 /\ localMoment 2942 2413 = 42391695139637 := ubt.ubs' (by decide +kernel)
private theorem _rk2 : rankKerD 2942 2414 = 14674384582 /\ localMoment 2942 2414 = 42411019936353 := ubt.ubs' (by decide +kernel)
private theorem _rk3 : rankKerD 3004 2413 = 15379232570 /\ localMoment 3004 2413 = 45037173264505 := ubt.ubs' (by decide +kernel)
private theorem _rk4 : rankKerD 3005 2414 = 15395516665 /\ localMoment 3005 2414 = 45101188647450 := ubt.ubs' (by decide +kernel)
private theorem _rk5 : rankKerD 3170 2413 = 17369717239 /\ localMoment 3170 2413 = 52675368588941 := ubt.ubs' (by decide +kernel)
private theorem _rk6 : rankKerD 3172 2414 = 17399829957 /\ localMoment 3172 2414 = 52796073904693 := ubt.ubs' (by decide +kernel)
private theorem _rk7 : rankKerD 3930 2413 = 28181304339 /\ localMoment 3930 2413 = 99086682255261 := ubt.ubs' (by decide +kernel)
private theorem _rk8 : rankKerD 3931 2413 = 28197366785 /\ localMoment 3931 2413 = 99161256670162 := ubt.ubs' (by decide +kernel)
private theorem _rk9 : rankKerD 3933 2414 = 28238396809 /\ localMoment 3933 2414 = 99353428871802 := ubt.ubs' (by decide +kernel)
private theorem _cert : Z45Core.Cert _cfg :=
  ⟨uAl8, uAau, by decide +kernel, by decide +kernel, _rk0, _rk1, _rk2, _rk3, _rk4, _rk5, _rk6, _rk7, _rk8, _rk9⟩
private theorem _unw : _cfg.checkUnW 12845693423 (-1982) (-1522) 126 = true := by decide +kernel
private theorem _c10 : _cfg.checkUF6 1 5 0 (-2644750968350581023499) 9525343473859004 20066732200229842 10031231088301470 (-10384578061906794) 518881642122378 (-1295119573812249) 1293446395321138 14984110393854 = true := by decide +kernel
private theorem _c11 : _cfg.checkUF6 1 42 0 (-2645280635089393248933) 9525342680968725 20066944365079948 10031444088503758 (-10383794231277594) 518718560305440 (-1295206268497930) 1291623632251832 14896984993800 = true := by decide +kernel
private theorem _c12 : _cfg.checkUF6 1 42 37 (-2645570416943292739580) 9525255986283044 20067158038209080 10031657761632890 (-10383794231277594) 518882642294612 (-1295032771319742) 1291363386573868 14883401333724 = true := by decide +kernel
private theorem _c20 : _cfg.checkUF6 2 10 0 (-5289501930751482029446) 19050686926288541 40133464355315166 20062462154035508 (-20769156100451118) 1037763283077276 (-2590239144710800) 2586892787730992 29968220753940 = true := by decide +kernel
private theorem _c21 : _cfg.checkUF6 2 84 0 (-5290561264229106480314) 19050685340507983 40133888685015378 20062888154440084 (-20767588439192718) 1037437119443400 (-2590412534082162) 2583247261592380 29793969953832 = true := by decide +kernel
private theorem _c22 : _cfg.checkUF6 2 84 74 (-5291140827936905461608) 19050511951136621 40134316031273642 20063315500698348 (-20767588439192718) 1037765283421744 (-2590065539725786) 2582726770236452 29766802633680 = true := by decide +kernel
private theorem uAeH (t n₀ n₁ v E z r B F:ℤ) (hf:0<=F) (hle:F<=n₁)
  (h₀:0<=n₀) (h₁:0<=n₁) (hv:0<=v) (hE:0<=E) (hr:0<=r) (hb:0<=B)
  (upper:t<=426595) (hzt:z<=t) (supply:z<=r+n₀+v+E+F+B)
  (hplane:t+2*(n₀+n₁)<=529289)
  (hderiv:1000*t+1360*(n₀+n₁)<334026001+1053*v)
  (hEv:E+3*v<=285945)
  (hMode:n₁<=50000)
  (geo:Geo t n₀ n₁ v E B)
  (band:(20971520+690*v<=110*n₀+175*n₁+85*(8*t+12*n₀+7*n₁-2097176)))
  (cost:2097176+16*v+E+4*B<=8*t+12*n₀+7*n₁):
  0 < -2644750968350581023499+9525343473859004*t+20066732200229842*n₀+10031231088301470*n₁-10384578061906794*v+518881642122378*E-1295119573812249*z+1293446395321138*r+14984110393854*F /\
  0 < -2645280635089393248933+9525342680968725*t+20066944365079948*n₀+10031444088503758*n₁-10383794231277594*v+518718560305440*E-1295206268497930*z+1291623632251832*r+14896984993800*F /\
  0 < -2645570416943292739580+9525255986283044*t+20067158038209080*n₀+10031657761632890*n₁-10383794231277594*v+518882642294612*E-1295032771319742*z+1291363386573868*r+14883401333724*F /\
  0 < -5289501930751482029446+19050686926288541*t+40133464355315166*n₀+20062462154035508*n₁-20769156100451118*v+1037763283077276*E-2590239144710800*z+2586892787730992*r+29968220753940*F /\
  0 < -5290561264229106480314+19050685340507983*t+40133888685015378*n₀+20062888154440084*n₁-20767588439192718*v+1037437119443400*E-2590412534082162*z+2583247261592380*r+29793969953832*F /\
  0 < -5291140827936905461608+19050511951136621*t+40134316031273642*n₀+20063315500698348*n₁-20767588439192718*v+1037765283421744*E-2590065539725786*z+2582726770236452*r+29766802633680*F:=by
 obtain ⟨sp,alt⟩:=geo
 rcases alt with g|g|g|g <;> refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
private theorem _huxV (a : Profile) (r B : ℤ) (hb : 0 <= B) (upper : a.wf <= 5669469)
    (ht : 0 <= a.wf - 5242874) (hn0 : 0 <= a.n0) (hn1 : 0 <= a.n1) (hv : 0 <= a.n3)
    (hE : 0 <= a.e2) (_hf : 0 <= a.e1) (hr : 0 <= r) (hfle : a.e1 <= a.n1)
    (hZ : 2097176 + 16 * a.n3 + a.e2 + 4 * B <= 8 * (a.wf - 5242874) + 12 * a.n0 + 7 * a.n1)
    (hzt : a.tau <= a.wf - 5242874) (hzsup : a.tau <= r + a.n0 + a.n3 + a.e2 + a.e1 + B)
    (hplane : (a.wf - 5242874) + 2 * (a.n0 + a.n1) <= 529289)
    (hderiv : 1000 * (a.wf - 5242874) + 1360 * (a.n0 + a.n1) < 334026001 + 1053 * a.n3)
    (band : 20971520 + 690 * a.n3 <= 110 * a.n0 + 175 * a.n1 + 85 * (8 * (a.wf - 5242874) + 12 * a.n0 + 7 * a.n1 - 2097176))
    (hEv : a.e2 + 3 * a.n3 <= 285945)
    (hMode : a.n1<=50000)
    (geo : Geo (a.wf - 5242874) a.n0 a.n1 a.n3 a.e2 B) :
    _cfg.uxV a r := by
  have hWexp := Z45Core.unW_of_check _unw a
  refine ⟨?_, ?_, ?_⟩
  . change 1048575 * ((8882 : ℤ) + 2414) + a.tau * 2414 <= _cfg.unW a.counts + (2414 : ℤ) * r
    rw [hWexp]; obtain ⟨sp, alt⟩ := geo; rcases alt with g | g | g | g <;> linarith
  . change 1048575 * ((8882 : ℤ) + 2414 - 5) + a.tau * (2414 - 1) <= _cfg.unW a.counts + (2414 : ℤ) * r - a.wf
    rw [hWexp]; obtain ⟨sp, alt⟩ := geo; rcases alt with g | g | g | g <;> linarith
  . have all := uAeH (a.wf - 5242874) a.n0 a.n1 a.n3 a.e2 a.tau r B a.e1 _hf hfle hn0 hn1 hv hE hr hb
      (by omega) hzt (by omega) hplane hderiv hEv hMode geo band hZ
    obtain ⟨c0, c1, c2, c3, c4, c5⟩ := all
    intro q hq ci
    rcases hq with rfl | rfl <;> fin_cases ci
    . change 0 < _cfg.uf6 1 5 0 a r; rw [Z45Core.uf6_of_check _c10]; linarith only [c0]
    . change 0 < _cfg.uf6 1 42 0 a r; rw [Z45Core.uf6_of_check _c11]; linarith only [c1]
    . change 0 < _cfg.uf6 1 42 37 a r; rw [Z45Core.uf6_of_check _c12]; linarith only [c2]
    . change 0 < _cfg.uf6 2 10 0 a r; rw [Z45Core.uf6_of_check _c20]; linarith only [c3]
    . change 0 < _cfg.uf6 2 84 0 a r; rw [Z45Core.uf6_of_check _c21]; linarith only [c4]
    . change 0 < _cfg.uf6 2 84 74 a r; rw [Z45Core.uf6_of_check _c22]; linarith only [c5]
def u3a (u₀ u₁ : I -> K) (q : ℕ) (S : Finset K) (P : K -> K[X]) (Az : K -> Finset I) : Prop :=
  _cfg.u3a u₀ u₁ q S P Az
theorem uAGi {u₀ u₁ : I -> K} {q : ℕ} (hq : q = 1 \/ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 <= f.WF) (wfHi : f.WF <= 5669469)
    (height : mixed q f.F <= 42 * q)
    (plane : (f.WF - 5242874) + 2 * (count f.k 0 + count f.k 1) <= 529289)
    (deriv : ujF.DerivativeGate f)
    (evCap : ucu.exceptionalCount f + 3 * (three f).card <= 285945)
    (vCap : (three f).card <= 95315)
    (geom : ujF.Geometry f)
    (S : Finset K) (P : K -> K[X]) (Az : K -> Finset I)
    (native : ∀ t ∈ S, Nonempty (NativeAt f t (P t) (Az t)))
    (agreement : ∀ t ∈ S, A6430 <= (Az t).card)
    (gap : ∀ t ∈ S, G_val f.WF f.k (Az t) < 82131)
    {z : K} (hz : z ∈ S) (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d)
    (s : ubh d.D) (mid : d.D.gj 1 = 0) (clean : MiddleStable f z)
    (R T : FractionRing K[X])
    (normal : (d.D.f1.map planeMap).eval (planeValue s) / planeMap (d.D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (band : 20971520 + 690 * (d.D.n3 : ℤ) <= 110 * (d.D.n0 : ℤ) + 175 * (d.D.n1 : ℤ) +
      85 * (8 * ((d.D.W_F : ℤ) - 5242874) + 12 * (d.D.n0 : ℤ) + 7 * (d.D.n1 : ℤ) - 2097176))
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den) (stable : tax d.D = den.natDegree)
    (large : 1000000 < S.card)
    (side : d.D.n1<=50000)
    (geo : ∀ B : Finset (AlgebraicClosure K),
      (∀ x ∈ B, (∀ i : I, ucP.ι (BinaryIRSProfile.domain i) ≠ x) /\
       ((d.D.gj 2).map ucP.ι).eval x = 0 /\ ((d.D.gj 0).map ucP.ι).eval x = 0) ->
      Geo ((d.D.W_F : ℤ) - 5242874) d.D.n0 d.D.n1 d.D.n3 (exceptional d.D) B.card) :
    u3a u₀ u₁ q S P Az :=
  Z45Core.uAGi _cert (Side := fun n => n <= 50000) _huxV hq f wfLo wfHi height plane deriv evCap vCap geom
    S P Az native agreement gap hz d low s mid clean R T normal band den red stable large (by exact_mod_cast side) geo
end
end ProximityPrize.SubmissionBinaryLower.uAQcLow
namespace ProximityPrize.SubmissionBinaryLower.uAQcHigh
section
open udR ucF
open udH (diagonalTop)
set_option maxHeartbeats 1500000
def umw:Fin 8->ℕ:= ![12404252,66061946587,392548835,69270897396735510,465048940234220962795,4110920787803873260,3920483684355,261143444485]
private theorem uAPq:
  affineMoments 1048575 1330 9322 1331 = ![886446,785982120,0,824160808487940,822306446668842135,0,0,0]:=
 uel' (by decide +kernel)
private theorem uAPr:
  affineMoments 1048575 1330 9322 9323 = ![11519802,57424554852,0,60213945142420440,376509110531692006995,0,0,0]:=udB_m uAPq (by decide +kernel)
theorem uAl8:
  affineMoments 1048575 1330 9322 10653=umw:=udB_t uAPr (by decide +kernel)
def umg:Fin 8->ℕ:= ![12389611,65952998253,391664385,69156656913338871,464070560165218458713,4099810388528715700,3909887970695,260359231265]
private theorem uAEA:
  affineMoments 1048575 1329 9318 1330 = ![885115,784211890,0,822304590450805,819837676679452585,0,0,0]:=
 uel' (by decide +kernel)
private theorem uAEB:
  affineMoments 1048575 1329 9318 9318 = ![11505161,57320028768,0,60104341718933101,375621276795216778153,0,0,0]:=udB_m uAEA (by decide +kernel)
private theorem uAEC:
  affineMoments 1048575 1329 9318 9319 = ![11506490,57332412390,0,60117326874489295,375742272474689393845,0,0,0]:=udB_s uAEB (by decide +kernel)
private theorem uAED:
  affineMoments 1048575 1329 9318 10647 = ![12389610,65952987606,391663056,69156645749162175,464070441300229176401,4099795551337886716,3909873820832,260357465024]:=udB_t uAEC (by decide +kernel)
theorem uAau:
  affineMoments 1048575 1329 9318 10648=umg:=udB_s uAED (by decide +kernel)
end
abbrev Geo := ProximityPrize.SubmissionBinaryLower.uAQcMid.Geo
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N Ndom)
open ubi ubw ucq ucZ ueS uck ucz ucK ujb udC ueF udD ubY ubY.ubN ubY.ubh
open ucb ubQ ujV uoj udR uda ucF uby udH udj ucg ucB ubx udo uzs
open ueX (A6430)
open BetaKernel.Table.ZeroMiddle (tax exceptional finiteOnes u0L)
open ucV ucT.Weighted u9Q Z45Core
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def u7Y (q:ℕ):CapWitness:=
 ⟨true,900,11123847304,91,133,428032,9246986992,(if q=1 then 20368737144 else 36115059536),0,0⟩
theorem uAhd (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 3228 14642 15816909983 246519093 q (590542101*q)
   (5929000000000000000*q) (u7Y q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
private def _cfg : Z45Core.Cfg :=
  ⟨1330, 9322, 665, 14642, 3740, 512, 590486241, 153, 130, 15816909983, 246519093, 590542101, 1886208, 24122035968, umw, umg, 9294705,
   11388325067, 29917388413143, 11396024534, 29945087451132, 11403038291, 29967906769948, 12597262370, 34358065831740, 12613190261, 34414614736075, 12403509014, 33634149633020, 12427293796, 33719721588908, 15660178142, 46388906475373, 15669233699, 46426050680212, 15697253715, 46535670674460⟩
private theorem _rk0 : rankKerD 3227 1329 = 11388325067 /\ localMoment 3227 1329 = 29917388413143 := ubt.ubs' (by decide +kernel)
private theorem _rk1 : rankKerD 3228 1329 = 11396024534 /\ localMoment 3228 1329 = 29945087451132 := ubt.ubs' (by decide +kernel)
private theorem _rk2 : rankKerD 3228 1330 = 11403038291 /\ localMoment 3228 1330 = 29967906769948 := ubt.ubs' (by decide +kernel)
private theorem _rk3 : rankKerD 3380 1329 = 12597262370 /\ localMoment 3380 1329 = 34358065831740 := ubt.ubs' (by decide +kernel)
private theorem _rk4 : rankKerD 3381 1330 = 12613190261 /\ localMoment 3381 1330 = 34414614736075 := ubt.ubs' (by decide +kernel)
private theorem _rk5 : rankKerD 3356 1329 = 12403509014 /\ localMoment 3356 1329 = 33634149633020 := ubt.ubs' (by decide +kernel)
private theorem _rk6 : rankKerD 3358 1330 = 12427293796 /\ localMoment 3358 1330 = 33719721588908 := ubt.ubs' (by decide +kernel)
private theorem _rk7 : rankKerD 3737 1329 = 15660178142 /\ localMoment 3737 1329 = 46388906475373 := ubt.ubs' (by decide +kernel)
private theorem _rk8 : rankKerD 3738 1329 = 15669233699 /\ localMoment 3738 1329 = 46426050680212 := ubt.ubs' (by decide +kernel)
private theorem _rk9 : rankKerD 3740 1330 = 15697253715 /\ localMoment 3740 1330 = 46535670674460 := ubt.ubs' (by decide +kernel)
private theorem _cert : Z45Core.Cert _cfg :=
  ⟨uAl8, uAau, by decide +kernel, by decide +kernel, _rk0, _rk1, _rk2, _rk3, _rk4, _rk5, _rk6, _rk7, _rk8, _rk9⟩
private theorem _unw : _cfg.checkUnW 11681317087 (-1024) (-764) 306 = true := by decide +kernel
private theorem _c10 : _cfg.checkUF6 1 5 0 (-2180723612320170235933) 7315828824285554 18182471232618046 9089668039222666 (-8466752675733204) 400066194118570 (-522246919345165) 521284080087470 139090180715706 = true := by decide +kernel
private theorem _c11 : _cfg.checkUF6 1 42 0 (-2180750927109253375727) 7315828365869947 18182503673106048 9089701049471226 (-8466566365030626) 399988047236492 (-522261410927410) 520978987978680 138950242799700 = true := by decide +kernel
private theorem _c12 : _cfg.checkUF6 1 42 37 (-2180798086874595955092) 7315813874287702 18182537183147648 9089734559512826 (-8466566365030626) 400013048869092 (-522232395038270) 520935464194180 138940229056800 = true := by decide +kernel
private theorem _c20 : _cfg.checkUF6 2 10 0 (-4361447220947382604942) 14631657636181497 36364942434443542 18179336063051716 (-16933505337127710) 800132387559580 (-1044493837805880) 1042568159291820 278180361195792 = true := by decide +kernel
private theorem _c21 : _cfg.checkUF6 2 84 0 (-4361501850525548884530) 14631656719350283 36365007315419546 18179402083548836 (-16933132715722554) 799976093795424 (-1044522820970370) 1041957975074240 277900485363780 = true := by decide +kernel
private theorem _c22 : _cfg.checkUF6 2 84 74 (-4361596170056234043260) 14631627736185793 36365074335502746 18179469103632036 (-16933132715722554) 800026097060624 (-1044464789192090) 1041870927505240 277880457877980 = true := by decide +kernel
private theorem uAeH (t n₀ n₁ v E z r B F:ℤ) (hf:0<=F) (hle:F<=n₁)
  (h₀:0<=n₀) (h₁:0<=n₁) (hv:0<=v) (hE:0<=E) (hr:0<=r) (hb:0<=B)
  (upper:t<=426595) (hzt:z<=t) (supply:z<=r+n₀+v+E+F+B)
  (hplane:t+2*(n₀+n₁)<=529289)
  (hderiv:1000*t+1360*(n₀+n₁)<334026001+1053*v)
  (hEv:E+3*v<=285945)
  (hMode:100000<=n₁)
  (geo:Geo t n₀ n₁ v E B)
  (band:(20971520+690*v<=110*n₀+175*n₁+85*(8*t+12*n₀+7*n₁-2097176)))
  (cost:2097176+16*v+E+4*B<=8*t+12*n₀+7*n₁):
  0 < -2180723612320170235933+7315828824285554*t+18182471232618046*n₀+9089668039222666*n₁-8466752675733204*v+400066194118570*E-522246919345165*z+521284080087470*r+139090180715706*F /\
  0 < -2180750927109253375727+7315828365869947*t+18182503673106048*n₀+9089701049471226*n₁-8466566365030626*v+399988047236492*E-522261410927410*z+520978987978680*r+138950242799700*F /\
  0 < -2180798086874595955092+7315813874287702*t+18182537183147648*n₀+9089734559512826*n₁-8466566365030626*v+400013048869092*E-522232395038270*z+520935464194180*r+138940229056800*F /\
  0 < -4361447220947382604942+14631657636181497*t+36364942434443542*n₀+18179336063051716*n₁-16933505337127710*v+800132387559580*E-1044493837805880*z+1042568159291820*r+278180361195792*F /\
  0 < -4361501850525548884530+14631656719350283*t+36365007315419546*n₀+18179402083548836*n₁-16933132715722554*v+799976093795424*E-1044522820970370*z+1041957975074240*r+277900485363780*F /\
  0 < -4361596170056234043260+14631627736185793*t+36365074335502746*n₀+18179469103632036*n₁-16933132715722554*v+800026097060624*E-1044464789192090*z+1041870927505240*r+277880457877980*F:=by
 obtain ⟨sp,alt⟩:=geo
 rcases alt with g|g|g|g <;> refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
private theorem _huxV (a : Profile) (r B : ℤ) (hb : 0 <= B) (upper : a.wf <= 5669469)
    (ht : 0 <= a.wf - 5242874) (hn0 : 0 <= a.n0) (hn1 : 0 <= a.n1) (hv : 0 <= a.n3)
    (hE : 0 <= a.e2) (_hf : 0 <= a.e1) (hr : 0 <= r) (hfle : a.e1 <= a.n1)
    (hZ : 2097176 + 16 * a.n3 + a.e2 + 4 * B <= 8 * (a.wf - 5242874) + 12 * a.n0 + 7 * a.n1)
    (hzt : a.tau <= a.wf - 5242874) (hzsup : a.tau <= r + a.n0 + a.n3 + a.e2 + a.e1 + B)
    (hplane : (a.wf - 5242874) + 2 * (a.n0 + a.n1) <= 529289)
    (hderiv : 1000 * (a.wf - 5242874) + 1360 * (a.n0 + a.n1) < 334026001 + 1053 * a.n3)
    (band : 20971520 + 690 * a.n3 <= 110 * a.n0 + 175 * a.n1 + 85 * (8 * (a.wf - 5242874) + 12 * a.n0 + 7 * a.n1 - 2097176))
    (hEv : a.e2 + 3 * a.n3 <= 285945)
    (hMode : 100000<=a.n1)
    (geo : Geo (a.wf - 5242874) a.n0 a.n1 a.n3 a.e2 B) :
    _cfg.uxV a r := by
  have hWexp := Z45Core.unW_of_check _unw a
  refine ⟨?_, ?_, ?_⟩
  . change 1048575 * ((9322 : ℤ) + 1330) + a.tau * 1330 <= _cfg.unW a.counts + (1330 : ℤ) * r
    rw [hWexp]; obtain ⟨sp, alt⟩ := geo; rcases alt with g | g | g | g <;> linarith
  . change 1048575 * ((9322 : ℤ) + 1330 - 5) + a.tau * (1330 - 1) <= _cfg.unW a.counts + (1330 : ℤ) * r - a.wf
    rw [hWexp]; obtain ⟨sp, alt⟩ := geo; rcases alt with g | g | g | g <;> linarith
  . have all := uAeH (a.wf - 5242874) a.n0 a.n1 a.n3 a.e2 a.tau r B a.e1 _hf hfle hn0 hn1 hv hE hr hb
      (by omega) hzt (by omega) hplane hderiv hEv hMode geo band hZ
    obtain ⟨c0, c1, c2, c3, c4, c5⟩ := all
    intro q hq ci
    rcases hq with rfl | rfl <;> fin_cases ci
    . change 0 < _cfg.uf6 1 5 0 a r; rw [Z45Core.uf6_of_check _c10]; linarith only [c0]
    . change 0 < _cfg.uf6 1 42 0 a r; rw [Z45Core.uf6_of_check _c11]; linarith only [c1]
    . change 0 < _cfg.uf6 1 42 37 a r; rw [Z45Core.uf6_of_check _c12]; linarith only [c2]
    . change 0 < _cfg.uf6 2 10 0 a r; rw [Z45Core.uf6_of_check _c20]; linarith only [c3]
    . change 0 < _cfg.uf6 2 84 0 a r; rw [Z45Core.uf6_of_check _c21]; linarith only [c4]
    . change 0 < _cfg.uf6 2 84 74 a r; rw [Z45Core.uf6_of_check _c22]; linarith only [c5]
def u3a (u₀ u₁ : I -> K) (q : ℕ) (S : Finset K) (P : K -> K[X]) (Az : K -> Finset I) : Prop :=
  _cfg.u3a u₀ u₁ q S P Az
theorem uAGi {u₀ u₁ : I -> K} {q : ℕ} (hq : q = 1 \/ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 <= f.WF) (wfHi : f.WF <= 5669469)
    (height : mixed q f.F <= 42 * q)
    (plane : (f.WF - 5242874) + 2 * (count f.k 0 + count f.k 1) <= 529289)
    (deriv : ujF.DerivativeGate f)
    (evCap : ucu.exceptionalCount f + 3 * (three f).card <= 285945)
    (vCap : (three f).card <= 95315)
    (geom : ujF.Geometry f)
    (S : Finset K) (P : K -> K[X]) (Az : K -> Finset I)
    (native : ∀ t ∈ S, Nonempty (NativeAt f t (P t) (Az t)))
    (agreement : ∀ t ∈ S, A6430 <= (Az t).card)
    (gap : ∀ t ∈ S, G_val f.WF f.k (Az t) < 82131)
    {z : K} (hz : z ∈ S) (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d)
    (s : ubh d.D) (mid : d.D.gj 1 = 0) (clean : MiddleStable f z)
    (R T : FractionRing K[X])
    (normal : (d.D.f1.map planeMap).eval (planeValue s) / planeMap (d.D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (band : 20971520 + 690 * (d.D.n3 : ℤ) <= 110 * (d.D.n0 : ℤ) + 175 * (d.D.n1 : ℤ) +
      85 * (8 * ((d.D.W_F : ℤ) - 5242874) + 12 * (d.D.n0 : ℤ) + 7 * (d.D.n1 : ℤ) - 2097176))
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den) (stable : tax d.D = den.natDegree)
    (large : 1000000 < S.card)
    (side : 100000<=d.D.n1)
    (geo : ∀ B : Finset (AlgebraicClosure K),
      (∀ x ∈ B, (∀ i : I, ucP.ι (BinaryIRSProfile.domain i) ≠ x) /\
       ((d.D.gj 2).map ucP.ι).eval x = 0 /\ ((d.D.gj 0).map ucP.ι).eval x = 0) ->
      Geo ((d.D.W_F : ℤ) - 5242874) d.D.n0 d.D.n1 d.D.n3 (exceptional d.D) B.card) :
    u3a u₀ u₁ q S P Az :=
  Z45Core.uAGi _cert (Side := fun n => 100000 <= n) _huxV hq f wfLo wfHi height plane deriv evCap vCap geom
    S P Az native agreement gap hz d low s mid clean R T normal band den red stable large (by exact_mod_cast side) geo
end
end ProximityPrize.SubmissionBinaryLower.uAQcHigh
end UnitZ45OuterExteriorJetCap1_6430
