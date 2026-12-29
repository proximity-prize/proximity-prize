import ProximityPrize.SubmissionBinaryLower.GatePlane41
set_option Elab.async false
set_option linter.all false
noncomputable section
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
namespace uAY8
private theorem uow:
 affineMoments 1048575 1328 43336 1329=
  ![883785,782444320,0,820451161621840,0xb57e5bfe6dc7c94,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem u2C:
 affineMoments 1048575 1328 43336 43335=
  ![56688756,1246991164708,0,0x1225664744ad444c,0x8006ab302fb49d67c94,0,0,0]:=by
 apply udB 1048575 1328 43336 1329 21003 0 1328 0 1329 0 0 (by decide) _ _ uow
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uox:
 affineMoments 1048575 1328 43336 43336=
  ![56690084,1247048713588,0,0x12259d294631b214,0x8008efd6eaa2209f70c,0,0,0]:=by
 rw[show (43336:ℕ)=43335+1 by decide,momentsNext,u2C]
 decide +kernel
private theorem uoy:
 moments 1048575 1328 43336=
  (56690084,1247048713588,0x12259d294631b214,0x8008efd6eaa2209f70c):=by
 rw[uj1,uox];rfl
private theorem uot:
 affineMoments 1048575 1327 43331 1328=
  ![882456,780679408,0,818600519903896,0xb4f2a872869e214,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem u2B:
 affineMoments 1048575 1327 43331 43330=
  ![56640111,1245765489576,0,0x1220d5627991aa37,0x7fe2a9eeac97085e274,0,0,0]:=by
 apply udB 1048575 1327 43331 1328 21001 0 1327 0 1328 0 0 (by decide) _ _ uot
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uou:
 affineMoments 1048575 1327 43331 43331=
  ![56641438,1245822988486,0,0x12210c3847f6e060,0x7fe4ee03329775eea06,0,0,0]:=by
 rw[show (43331:ℕ)=43330+1 by decide,momentsNext,u2B]
 decide +kernel
private theorem uov:
 moments 1048575 1327 43331=
  (56641438,1245822988486,0x12210c3847f6e060,0x7fe4ee03329775eea06):=by
 rw[uj1,uou];rfl
private theorem uuX:
 rankKerD 14816 1328=278959712360/\localMoment 14816 1328=0xa3be69f8f05c4:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuW:
 rankKerD 14816 1327=278758978208/\localMoment 14816 1327=0xa39edb3b1f274:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem u4Y:
 rankKerD 14814 1328=278882747705/\localMoment 14814 1328=0xa3ad71038b252:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuT:
 rankKerD 14813 1327=278643620117/\localMoment 14813 1327=0xa3856b23760e4:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuS:
 rankKerD 15354 1328=300049160375/\localMoment 15354 1328=0xb63c726abb84e:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuR:
 rankKerD 15352 1327=299753143860/\localMoment 15352 1327=0xb6071cafdc93c:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem u4X:
 rankKerD 14812 1328=278805793678/\localMoment 14812 1328=0xa39c793a727d0:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuQ:
 rankKerD 14810 1327=278528285921/\localMoment 14810 1327=0xa36bfdaeeb58a:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuV:
 rankKerD 21004 1328=567974846950/\localMoment 21004 1328=8206994754923840:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuU:
 rankKerD 21001 1327=567396024603/\localMoment 21001 1327=8197303404892428:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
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
 let T:=1234435228*q
 ((W+1)*(((T:ℤ)+1)*56690084-q*1247048713588) -
  (((T:ℤ)+1)*0x12259d294631b214-q*0x8008efd6eaa2209f70c)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*56641438-q*1245822988486) -
  (((T:ℤ)-H+1)*0x12210c3847f6e060-q*0x7fe4ee03329775eea06)) -
 2*(uhE q T H n₀ n₁ n₃ nᵣ nₑ +
  (nᵣ:ℤ)*(feeRows 15354 1328 542 43335:ℤ)*((T:ℤ)+1328*H+1))
def ug6 (q:ℕ) (upper:Bool) (t n₀ n₁ n₃ nₑ:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -0x64e213154ce8f95943e+0xf7f9ad69a48920*t+0x2a163d3e01cfa26*n₀+0x150a351f227698a*n₁-4928776948160*n₃+661793052464*nₑ
  else
   -0x64e21c3204135c07c8a+0xf7f9abc041495c*t+0x2a163e2228efbe6*n₀+0x150a362762c4ce6*n₁+357269090260*n₃+742415514524*nₑ
 else
  if upper=false then
   -0xc9c426293ae39fe1576+0x1eff35acfea46ae*t+0x542c7a7b7130282*n₀+0x2a146a3dfbb8e02*n₁-9857553893788*n₃+1323586104928*nₑ
  else
   -0xc9c43862a938653e60e+0x1eff3577d23c726*t+0x542c7c43bf70602*n₀+0x2a146c4e7c554ba*n₁+714538183052*n₃+1484831029048*nₑ
theorem unk (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
 (t:ℤ) (n₀ n₁ n₃ nᵣ nₑ:ℕ) (partition:n₀+n₁+n₃+nᵣ+nₑ=2097152):
 ueB q (29624*A6430-1+1084*(nᵣ:ℤ)+2*(235920-t)+12388*(n₃:ℤ))
  (t+5242874) ((if upper then 42 else 0)*q) n₀ n₁ n₃ nᵣ nₑ=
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
 (t n₀ n₁ n₃ nₑ:ℕ) (h3:n₃<=t) (hv:n₃<=95320) (hfail: ¬ulO q t n₀ n₁ n₃ nₑ):
 1000*t+1334*(n₀+n₁)<=426756000:=by
 have result:1000*t+1334*(n₀+n₁)<=426756000:=by
  unfold ulO at hfail
  push Not at hfail
  by_cases h0:0<ug6 q false t n₀ n₁ n₃ nₑ
  ·have h1:=hfail h0
   rcases hq with rfl | rfl<;>unfold ug6 at h1<;>omega
  ·have h1:ug6 q false t n₀ n₁ n₃ nₑ<=0:=le_of_not_gt h0
   rcases hq with rfl | rfl<;>unfold ug6 at h1<;>omega
 exact result
def u7Y (q:ℕ):CapWitness:=
 ⟨true,467,15279888672,214,261,427904,4807328214,(if q=1 then 20085119734 else 37767721387),0,0⟩
theorem jiv (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 14815 48647 51092320159 122124599 q (1234491004*q)
  (0x52619e72dbac8000*q) (u7Y q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
def uj2 (u₀ u₁:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=48647/\
  E.card<=2097152*(42*q)/\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=1234491004*q)/\
  ubm Q wY<=51092320159/\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(14815:ℤ)*((Az z).card-(A6430:ℤ))<=122124599)
private theorem un8 (W q T:ℕ) (h:1048575*43335<=W) (r:q*43335<=T+1):
 (linearDimension 1048575 W 1328 q T 43335 1:ℤ)=
  ((W:ℤ)+1)*(((T:ℤ)+1)*56690084-q*1247048713588) -
   (((T:ℤ)+1)*0x12259d294631b214-q*0x8008efd6eaa2209f70c):=by
 have ss:=ulF 1048575 W 1328 q T 43335 1 (by decide) (by decide) h r
 dsimp only at ss
 rw[uoy] at ss
 dsimp only at ss
 zify at ss
 linear_combination ss
private theorem un5 (W WF q T H:ℕ) (hW:WF<=W) (hT:H<=T)
 (h:1048575*43330<=W-WF) (r:q*43330<=T-H+1):
 (linearDimension 1048575 (W-WF) 1327 q (T-H) 43330 2:ℤ)=
  ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*56641438-q*1245822988486) -
   (((T:ℤ)-H+1)*0x12210c3847f6e060-q*0x7fe4ee03329775eea06):=by
 have cs:=ulF 1048575 (W-WF) 1327 q (T-H) 43330 2 (by decide) (by decide) h r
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
  (if i∈s0 then uc6 q T H 14816 0 else 0) +
  (if i∈s1 then uc6 q T H 14814 1 else 0) +
  (if i∈s2e then uc6 q T H 14812 2 else 0) +
  (if i∈s2r then uc6 q T H 15354 2 else 0) +
  (if i∈s3 then uc6 q T H 21004 3 else 0):=by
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
 (kcap: ∀ i,f.k i<=3) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5690874)
 (Az:Finset I) (many:A6430<=Az.card) (forced:three f ⊆ Az)
 (gapLo:0<=G_val f.WF f.k Az):
 ufJ f < ∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:=by
 have hsplit (i:I):
  ((if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ)=
   (if i∈regular f then (1084:ℤ) else 0) +
   (if i∈three f then (12384:ℤ) else 0) +
   (if i∈Az then (29624:ℤ)+(if f.k i=0 then 8 else 0)+(if f.k i=1 then 4 else 0) else 0):=by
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
  1084*((regular f).card:ℤ)+12384*((three f).card:ℤ)+29624*(Az.card:ℤ) +
  8*((Az.filter fun i=>f.k i=0).card:ℤ) +
  4*((Az.filter fun i=>f.k i=1).card:ℤ):=by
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
  29624*A6430-1+1084*((regular f).card:ℤ) +
   2*(235920-((f.WF-5242874:ℕ):ℤ))+12388*((three f).card:ℤ):=by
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
private theorem usE (wf nr n₃:ℕ) (hwfLo:5242874<=wf) (hwfHi:wf<=5690874)
 (hnr:2097152-243000-285962<=nr):
 let W:=29624*1476740+1084*nr+2*235920+12388*n₃-2*(wf-5242874)-1
 1048575*43335<=W/\1048575*43330<=W-wf/\wf<=W:=by
 dsimp only;omega
private theorem usF (wf nr n₃ Wq:ℕ) (hwfLo:5242874<=wf) (hwfHi:wf<=5690874)
 (hn₃:n₃<=95320)
 (hwt:Wq+1084*nr<=
  (29624*1476740+1084*nr+2*235920+12388*n₃-2*(wf-5242874)-1) +
   1328*(wf-1048574)):
 Wq<=51092320159:=by
 omega
theorem usB {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5690874)
 (height:mixed q f.F<=42*q) (kcap: ∀ i,f.k i<=3)
 (h3:count f.k 3<=f.WF-5242874)
 (pCap:count f.k 0+count f.k 1<=243000+2*count f.k 3)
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
 (gapHi: ∀ z∈S,G_val f.WF f.k (Az z)<=92100):
 uj2 u₀ u₁ q S P Az\/
  (1000*(f.WF-5242874)+1334*(count f.k 0+count f.k 1)<=426756000):=by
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
  let T:=1234435228*q
  let W:=ufJ f
  have hWint:(W:ℤ)=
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
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have hEvCap':exc2.card+3*count f.k 3<=285962:=by rw[<- h3eq];exact evCap
  have hRegLo:2097152-243000-285962<=(regular f).card:=by omega
  obtain ⟨hsr,hcr,hWle⟩:=usE f.WF (regular f).card (three f).card wfLo wfHi hRegLo
  have hrt:q*43335<=T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*43330<=T-H+1:=by rcases hq with rfl | rfl<;>omega
  have hloc (i:I):
   uc6 q T H (ucC f i) (f.k i)=
    (Fintype.card (Seeds (ucC f i) 1328 q T):ℤ) -
     Fintype.card (Seeds (ucC f i-f.k i) 1327 q (T-H)):=by
   have hd:ucC f i<=21004:=by unfold ucC;split_ifs<;>omega
   have hr1:q*(1328+2*ucC f i)<=T+1:=by rcases hq with rfl | rfl<;>omega
   have hr2:q*(1327+2*(ucC f i-f.k i))<=T-H+1:=by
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
  let R:=↥(regular f)
  have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):ucC f r.val=15354:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[ucC,hr,r.property]
  have hTestsSum:
   (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 1328 542 43335 (T+1328*H)))=
    (regular f).card*(feeRows 15354 1328 542 43335*(T+1328*H+1)):=by
   exact uvr 15354 1328 542 43335 (T+1328*H) (by decide)
    (by decide) _ (fun r:R=>ucC f r.val) hRcard hRdepth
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
   have hcast:(((regular f).card*(feeRows 15354 1328 542 43335*(T+1328*H+1)):ℕ):ℤ)=
    ((regular f).card:ℤ)*(feeRows 15354 1328 542 43335:ℤ)*((T:ℤ)+1328*H+1):=by
    push_cast;ring
   omega
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=usG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=1328) (q:=q) (T:=T) (H:=H) (J:=43335)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (ucC f) (ufg f)
   (Subtype.val:R->I) (fun _=>542) (regular f) 542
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
  have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree<=1234491004*q:=by
   intro j a
   have:T+1328*H<=1234491004*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have hWmax:ubm Q wY<=51092320159:=by
   have h1:ubm Q wY+1084*(regular f).card<=
    W+1328*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   exact usF f.WF (regular f).card (three f).card (ubm Q wY) wfLo wfHi vCap h1
  have hRoot: ∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (van z hz)
    (fun i=>by rw[udz];exact agree z hz i)
    (un6 f kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (gapLo z hz))
  have hDef: ∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(14815:ℤ)*((Az z).card-(A6430:ℤ))<=122124599:=by
   intro z hz
   have hsite (i:I):
    (29630:ℤ)+1326*ucU.charge (f.k i) +
     (if i∈three f then (12388:ℤ) else 0)<=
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
   have hintW:(ubm Q wY:ℤ)+1084*((regular f).card:ℤ)<=
    (29624*A6430-1+1084*((regular f).card:ℤ) +
     2*(235920-((f.WF-5242874:ℕ):ℤ))+12388*((three f).card:ℤ)) +
    1328*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub hfl] at this
    rw[hWint,<- h3eq,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   push_cast at hsumL ⊢
   change _<=(122124599:ℤ)
   dsimp only[A6430] at hintW ⊢
   omega
  exact ⟨Q,E,qn,qd.trans (by decide),hEcard,hSeed,hWmax,hRoot,hDef⟩
 ·right
  exact usD q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card h3 vCap hpass
end uAY8
end ProximityPrize.SubmissionBinaryLower.ueX
end
section
end
end UnitGroupOfStrongFourthGates6430
section UnitZ45OuterExteriorJetCap1_6430
namespace ProximityPrize.SubmissionBinaryLower.uAQcMid
section
open udR ucF
open udH (diagonalTop)
set_option maxHeartbeats 1500000
noncomputable def umw:Fin 8->ℕ:=![15298484,81353514835,839965411,85305248711132414,0x1e9309ab592ff5bdf3,0x77885deaed62093c,8214232296787,720060899845]
private theorem xy9:
 affineMoments 1048575 1714 8922 1715=![1471470,1681399720,0,0x64381642bd084,0x1f758b1cdb0e82f7,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem xCF:
 affineMoments 1048575 1714 8922 8923=![13829586,67408041468,0,0xfb1d3f04b996e0,0x1708ef8a7df68d732b,0,0,0]:=by
 apply udB 1048575 1714 8922 1715 3604 0 1714 0 1715 0 0 (by decide) _ _ xy9
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem jwk:
 affineMoments 1048575 1714 8922 10637=umw:=by
 apply udB 1048575 1714 8922 8923 857 1 1713 2 1713 2 (-2) (by decide) _ _ xCF
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
noncomputable def umg:Fin 8->ℕ:=![15282707,81231409925,838496513,85177212576287463,0x1e83ab01c3c607fd79,0x7744cc3bd6c30124,8196094340855,718382437921]
private theorem xHy:
 affineMoments 1048575 1713 8918 1714=![1469755,1678460210,0,0x640b3bd0f1835,0x1f62c633fcc48209,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem xDx:
 affineMoments 1048575 1713 8918 8918=![13813809,67293281048,0,0xfaafcd5e7d217d,0x16fb98402348ea49b9,0,0,0]:=by
 apply udB 1048575 1713 8918 1714 3602 0 1713 0 1714 0 0 (by decide) _ _ xHy
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem xMh:
 affineMoments 1048575 1713 8918 8919=![13815522,67308557582,0,0xfabe5efcdda7af,0x16fd93c4e67f6d1b85,0,0,0]:=by
 rw[show (8919:ℕ)=8918+1 by decide,momentsNext,xDx]
 decide +kernel
private theorem xJf:
 affineMoments 1048575 1713 8918 10631=![15282706,81231399294,838494800,85177201428888351,0x1e83aa95fb7aca6301,0x7744baddd295a7dc,8196076129952,718379503552]:=by
 apply udB 1048575 1713 8918 8919 856 1 1713 2 1711 2 (-2) (by decide) _ _ xMh
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem xW3:
 affineMoments 1048575 1713 8918 10632=umg:=by
 rw[show (10632:ℕ)=10631+1 by decide,momentsNext,xJf]
 decide +kernel
def Geo (t n₀ n₁ v E B:ℤ):Prop:=
 let h:=8*t+12*n₀+7*n₁-2097176
 12*t+20*n₀+21*(n₁+h)<8388608+160*v/\
 (424000<n₁+h\/41943040+1320*v<=160*n₀+350*n₁+110*h\/
  3*n₁+2*E+16*v+2*B<=1536+h\/93*n₁+32*(2*E+16*v+4*B)<=35*h)
theorem jb1 (t n₀ n₁ v E z r B F:ℤ) (hf:0<=F) (hle:F<=n₁)
 (h₀:0<=n₀) (h₁:0<=n₁) (hv:0<=v) (hE:0<=E) (hr:0<=r) (hb:0<=B)
 (upper:t<=427000) (hzt:z<=t) (supply:z<=r+n₀+v+E+F+B)
 (hplane:t+2*(n₀+n₁)<=529398)
 (hderiv:1000*t+1360*(n₀+n₁)<334037001+1053*v)
 (hEv:E+3*v<=285962)
 (hMode:50000<=n₁/\n₁<=100000)
 (geo:Geo t n₀ n₁ v E B)
 (band:(20971520+690*v<=110*n₀+175*n₁+85*(8*t+12*n₀+7*n₁-2097176)))
 (cost:2097176+16*v+E+4*B<=8*t+12*n₀+7*n₁):
 0 < -0x688f5c7a54c5e12221+6710639497743989*t+0x3794c2f7f27530*n₀+7820844461841462*n₁-7548007950552072*v+472147978030546*E-644987255547919*z+643951084894958*r+57918468269520*F/\
 0 < -0x689153ab099dfd46eb+6710638932283830*t+0x3794d5499e656a*n₀+7820923800735150*n₁-7547648657356328*v+471966318180016*E-645018279918900*z+643298394005192*r+57805901317152*F/\
 0 < -0x6892e38b05603905b0+6710607907912849*t+0x3794e7e3a25b96*n₀+7821003694097370*n₁-7547648657356328*v+472022080485892*E-644956176827712*z+643205239431828*r+57794161884336*F/\
 0 < -0xd11eb8f0aadec12246+0x2fae95060bead7*t+0x6f2985edc5435a*n₀+0x3792087eebf24c*n₁-0x35a1bf1848ccf2*v+944295954985724*E-1289974509626940*z+1287902168322732*r+115836936407064*F/\
 0 < -0xd122a752148ef96bda+0x2fae94c2a37159*t+0x6f29aa911d23ce*n₀+0x37922d70dad53c*n₁-0x35a117c932a132*v+943932635284664*E-1290036558368902*z+1286596786543200*r+115611802502328*F/\
 0 < -0xd125c7120c1370e964+0x2fae86503ec70f*t+0x6f29cfc5251026*n₀+0x379252a4e2c194*n₁-0x35a117c932a132*v+944044159896416*E-1289912352186526*z+1286410477396472*r+115588323636696*F:=by
 obtain ⟨sp,alt⟩:=geo
 rcases alt with g|g|g|g
 ·refine ⟨?_,?_,?_,?_,?_,?_⟩<;>linarith only[h₀,hE,hb,hle,hzt,supply,cost,hMode.1,g]
 ·refine ⟨?_,?_,?_,?_,?_,?_⟩<;>linarith only[h₀,hv,hb,hle,hzt,supply,cost,hMode.2,g]
 ·refine ⟨?_,?_,?_,?_,?_,?_⟩<;>linarith only[h₀,hv,hE,hb,hle,hzt,supply,hMode.1,g]
 ·refine ⟨?_,?_,?_,?_,?_,?_⟩<;>linarith only[h₀,hE,hb,hle,hzt,supply,band,hMode.1,g]
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N Ndom)
open ubi ubw ucq ucZ ueS
open uck ucz ucK ujb udC ueF
open udD (G_val)
open ubY ubY.ubN ubY.ubh
open ucb ubQ ujV uoj
open udR uda ucF uby
open udH (diagonalTop)
open udj (regular three)
open ucg (count ueQ)
open ucB (planeMap planeValue)
open ubx (linePow udz)
open udo (CapWitness)
open uzs
open ueX (A6430)
open BetaKernel.Table.ZeroMiddle (tax exceptional finiteOnes u0L)
open ucV ucT.Weighted
section
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation (priority:=high) "X" =>Polynomial.X
noncomputable abbrev uc0:Plan:=⟨3763,1714,735,8922,0,439105506,0,108,222,0⟩
def u7Y (q:ℕ):CapWitness:=
 ⟨true,1313,10819975432,101,96,428069,13498796913,(if q=1 then 24316675193 else 41885033074),0,0⟩
theorem jiv (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 3028 15778 17075446927 343937127 q (439177494*q)
  (0x52480a16394a8000*q) (u7Y q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
def uiF (q:ℕ) (c:Fin 3):ℕ:=![5*q,42*q,42*q] c
def uiG (q:ℕ) (c:Fin 3):ℕ:=![0,0,37*q] c
private theorem xQr:
 rankKerD 3027 1713=12099524863/\localMoment 3027 1713=32046071358687:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem xNp:
 rankKerD 3028 1713=12108433778/\localMoment 3028 1713=32077483872540:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem xOQ:
 rankKerD 3028 1714=12113883639/\localMoment 3028 1714=32096835541212:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem xVg:
 rankKerD 3135 1713=13081488889/\localMoment 3135 1713=35559938243571:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem xPD:
 rankKerD 3136 1714=13096698489/\localMoment 3136 1714=35615035570380:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem xSO:
 rankKerD 3248 1713=14151705448/\localMoment 3248 1713=39504927834940:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem xOf:
 rankKerD 3250 1714=14177504730/\localMoment 3250 1714=39601010348940:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem xUO:
 rankKerD 3760 1713=19549148264/\localMoment 3760 1713=61087310779196:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem xSS:
 rankKerD 3761 1713=19560569170/\localMoment 3761 1713=61135774687957:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem xVm:
 rankKerD 3763 1714=19592603454/\localMoment 3763 1714=61269147199317:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
noncomputable def ukW (c:Fin 6):ℤ × ℤ × ℤ:=![(5449861,12108433778,-19351668672),(14358776,12099524863,-50764182525),(15209600,13081488889,-55097326809),(32034284,19560569170,-133372511360),(25799282,14151705448,-96082514000),(43455190,19549148264,-181836420121)] c
noncomputable def ukY:Fin 6->ℤ:=![0,0,0,2826075,0,0]
noncomputable def ukw:Fin 6->ℤ:=![0,0,787104,0,429792,0]
noncomputable def ukx:Fin 6->ℤ:=![0,0,2189743362,0,4867590426,0]
noncomputable def umj:ℕ:=12787297
theorem xFN:
 (∑ i:Fin 857,(uc0.J+3*uc0.s+2*i.val+1))=umj:=by
 have total (a:ℕ):(∑ i:Fin 857,(a+2*i.val+1))=857*(a+1)+2*(857*856/2):=by
  have eq (i:Fin 857):a+2*i.val+1=(a+1)+2*i.val:=by omega
  simp only[eq,Finset.sum_add_distrib,<- Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul]
  rw[Finset.sum_fin_eq_sum_range]
  have cutEq:(∑ i∈Finset.range 857,if h:i<857 then (⟨i,h⟩:Fin 857).val else 0)=
   ∑ i∈Finset.range 857,i:=by
   apply Finset.sum_congr rfl
   intro i hi
   simp[Finset.mem_range.mp hi]
  rw[cutEq,Finset.sum_range_id]
  omega
 rw[total]
 decide
private theorem uxM (n:ℕ) (a b c:ℤ):
 6*(∑ i∈Finset.range n,(a+b*(i:ℤ)+c*(i:ℤ)*(i:ℤ)))=
  6*(n:ℤ)*a+3*(n:ℤ)*((n:ℤ)-1)*b +
   (n:ℤ)*((n:ℤ)-1)*(2*(n:ℤ)-1)*c:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Finset.sum_range_succ,mul_add,ih]
  push_cast
  ring
private theorem u81 (s J T H depth d:ℕ):
 usa s J T H depth d=
  (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*d))*((T:ℤ)+1) +
  (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*(d*i+J+5*i+1)))*(H:ℤ):=by
 unfold usa
 rw[Finset.sum_mul,Finset.sum_mul,<- Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i _
 ring
private theorem jr6:
 (∑ i∈Finset.range 222,(((((1714:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ))))=429792:=by
 have h:=uxM 222 1715 2 0
 have eq:(∑ i∈Finset.range 222,(((((1714:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ))))=
  ∑ i∈Finset.range 222,((1715:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw[eq]
 generalize (∑ i∈Finset.range 222,((1715:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem xW6:
 (∑ i∈Finset.range 222,
  (((((1714:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((8922+1714:ℕ):ℤ)+5*i+1))))=
  4867590426:=by
 have h:=uxM 222 18242455 31564 12
 have eq:(∑ i∈Finset.range 222,
  (((((1714:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((8922+1714:ℕ):ℤ)+5*i+1))))=
  ∑ i∈Finset.range 222,((18242455:ℤ)+(31564:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw[eq]
 generalize (∑ i∈Finset.range 222,((18242455:ℤ)+(31564:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem jwt:
 (∑ i∈Finset.range 108,(((((1714:ℕ):ℤ)+2*i+1)*((4:ℕ):ℤ))))=787104:=by
 have h:=uxM 108 6860 8 0
 have eq:(∑ i∈Finset.range 108,(((((1714:ℕ):ℤ)+2*i+1)*((4:ℕ):ℤ))))=
  ∑ i∈Finset.range 108,((6860:ℤ)+8*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw[eq]
 generalize (∑ i∈Finset.range 108,((6860:ℤ)+8*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem jHy:
 (∑ i∈Finset.range 108,
  (((((1714:ℕ):ℤ)+2*i+1)*(((4:ℕ):ℤ)*i+((8922+1714:ℕ):ℤ)+5*i+1))))=
  2189743362:=by
 have h:=uxM 108 18242455 36709 18
 have eq:(∑ i∈Finset.range 108,
  (((((1714:ℕ):ℤ)+2*i+1)*(((4:ℕ):ℤ)*i+((8922+1714:ℕ):ℤ)+5*i+1))))=
  ∑ i∈Finset.range 108,((18242455:ℤ)+(36709:ℤ)*(i:ℤ)+18*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw[eq]
 generalize (∑ i∈Finset.range 108,((18242455:ℤ)+(36709:ℤ)*(i:ℤ)+18*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
noncomputable def weg:Fin 6->ℤ:=![0,0,0,39091917760,0,0]
def uie (q H:ℕ) (n:Fin 6->ℤ):ℤ:=
 let T:ℤ:=q*uc0.seed
 ∑ c,n c*((ukW c).1*(T+1)+(ukW c).2.1*H+(ukW c).2.2*q +
  ukY c*(T+(uc0.s:ℤ)*H+1)-weg c*q +
  ukw c*(T+1)+ukx c*H)
theorem xB8 (q H:ℕ) (n:Fin 6->ℕ):
 uxv uc0 q H n=uie q H (fun c=>n c):=by
 unfold uxv uie
 apply Finset.sum_congr rfl
 intro c _
 have hp:wi4 uc0 q H c=
  (ukW c).1*(q*uc0.seed+1) +
  (ukW c).2.1*H+(ukW c).2.2*q:=by
  fin_cases c <;>
   norm_num[wi4,ukW,uc0,Plan.base,wrR,wiL,wfL,
    xQr.1,xQr.2,
    xNp.1,xNp.2,
    xOQ.1,xOQ.2,
    xVg.1,xVg.2,
    xPD.1,xPD.2,
    xSO.1,xSO.2,
    xOf.1,xOf.2,
    xUO.1,xUO.2,
    xSS.1,xSS.2,
    xVm.1,xVm.2] <;>
   ring
 have hr:weF uc0 q H c=
  ukY c*(q*uc0.seed+(uc0.s:ℤ)*H+1)-weg c*q:=by
  fin_cases c
  ·simp[weF,weg,ukY,ubo.TightTests,ubo.Slice]
  ·simp[weF,weg,ukY,ubo.TightTests,ubo.Slice,Plan.base,wiL,wfL]
   exact Fintype.card_eq_zero_iff.mpr ⟨fun a =>Fin.elim0 a.1.1⟩
  ·simp[weF,weg,ukY,ubo.TightTests,ubo.Slice]
  ·change (Fintype.card (ubo.TightTests 3763 1714 735 8922 q
    (q*439105506+1714*H)):ℤ)=2826075*((q:ℤ)*439105506+1714*H+1)-39091917760*q
   have ct:=ubo.uvV 3763 1714 735 8922 q (q*439105506+1714*H) (by decide) (by decide) (by omega)
   rw[show ubo.usd 3763 1714 735 8922=234551506560 by decide] at ct
   generalize Fintype.card (ubo.TightTests 3763 1714 735 8922 q (q*439105506+1714*H))=nn at ct ⊢
   clear*-ct
   zify at ct
   norm_num at ct ⊢
   linarith only[ct]
  ·simp[weF,weg,ukY,ubo.TightTests,ubo.Slice]
  ·simp[weF,weg,ukY,ubo.TightTests,ubo.Slice]
 have ht:unv uc0 q H c=
  ukw c*(q*uc0.seed+1)+ukx c*H:=by
  fin_cases c
  ·simp[unv,ukw,ukx]
  ·simp[unv,ukw,ukx]
  ·change usa 1714 (8922+1714) (q*439105506) H 108 4=
    787104*((q:ℤ)*439105506+1)+2189743362*H
   rw[u81,jwt,jHy]
   push_cast;ring
  ·simp[unv,ukw,ukx]
  ·change usa 1714 (8922+1714) (q*439105506) H 222 1=
    429792*((q:ℤ)*439105506+1)+4867590426*H
   rw[u81,jr6,xW6]
   push_cast;ring
  ·simp[unv,ukw,ukx]
 rw[hp,hr,ht]
 ring
def unW (n:Fin 6->ℤ):ℤ:=
 2*((uc0.base:ℤ)*A6430+(∑ c,n c*wfL uc0 c) +
  ((uc0.b:ℤ)+uc0.boost)*n 5)-1
def ukX (q H h:ℕ) (a:Profile):ℤ:=
 let W:=unW a.counts
 let T:ℤ:=q*uc0.seed
 wcR umw W T q h a.tau 1 -
  wcR umg (W-a.wf) (T-H) q h a.tau 2 -
  2*uie q H a.counts
def ukQ (q H h:ℕ):ℤ:=
 let T:ℤ:=q*uc0.seed
 1714*(umU umw T q h -
  umU umg (T-H) q h) -
 2*(umj:ℤ)*(T+(uc0.s:ℤ)*H+1)
def uf6 (q H h:ℕ) (a:Profile) (r:ℤ):ℤ:=
 ukX q H h a+ukQ q H h*r
def uxV (a:Profile) (r:ℤ):Prop:=
 let W:=unW a.counts+1714*r
 1048575*((uc0.J:ℤ)+uc0.s)+a.tau*uc0.s<=W/\
 1048575*((uc0.J:ℤ)+uc0.s-5)+a.tau*(uc0.s-1)<=W-a.wf/\
 ∀ q:ℕ,q=1\/q=2->∀ c:Fin 3,
  0<uf6 q (uiF q c) (uiG q c) a r
theorem xEA (a:Profile) (r B:ℤ) (hb:0<=B) (upper:a.wf<=5669874)
 (ht:0<=a.wf-5242874) (hn0:0<=a.n0) (hn1:0<=a.n1) (hv:0<=a.n3)
 (hE:0<=a.e2) (_hf:0<=a.e1) (hr:0<=r) (hfle:a.e1<=a.n1)
 (hZ:2097176+16*a.n3+a.e2+4*B<=8*(a.wf-5242874)+12*a.n0+7*a.n1)
 (hzt:a.tau<=a.wf-5242874)
 (hzsup:a.tau<=r+a.n0+a.n3+a.e2+a.e1+B)
 (hplane:(a.wf-5242874)+2*(a.n0+a.n1)<=529398)
 (hderiv:1000*(a.wf-5242874)+1360*(a.n0+a.n1)<334037001+1053*a.n3)
 (band:(20971520+690*a.n3<=110*a.n0+175*a.n1+85*(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176)))
 (hEv:a.e2+3*a.n3<=285962)
 (hMode:50000<=a.n1/\a.n1<=100000)
 (geo:Geo (a.wf-5242874) a.n0 a.n1 a.n3 a.e2 B):
 uxV a r:=by
 set t:ℤ:=a.wf-5242874
 have hwf:a.wf=t+5242874:=by dsimp[t];omega
 have hWexp:unW a.counts=
  12025950879-1470*(a.n0+a.n1)-1026*a.e2+216*a.e1:=by
  unfold unW Profile.counts uc0 Plan.base wfL A6430
  rw[Fin.sum_univ_six]
  simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
  ring
 refine ⟨?_,?_,?_⟩
 ·
  dsimp only
  rw[hWexp]
  change 1048575*((8922:ℤ)+1714)+a.tau*1714<=_
  obtain ⟨sp,alt⟩:=geo
  rcases alt with g|g|g|g<;>omega
 ·
  dsimp only
  rw[hWexp,hwf]
  change 1048575*((8922:ℤ)+1714-5)+a.tau*(1714-1)<=_
  obtain ⟨sp,alt⟩:=geo
  rcases alt with g|g|g|g<;>omega
 ·have all:=jb1 t a.n0 a.n1 a.n3 a.e2 a.tau r B a.e1 _hf hfle hn0 hn1 hv hE hr hb
   (by omega) hzt (by omega) hplane hderiv hEv hMode geo band hZ
  obtain ⟨c0,c1,c2,c3,c4,c5⟩:=all
  intro q hq c
  rcases hq with rfl | rfl<;>fin_cases c
  ·have hval:uf6 1 (uiF 1 0) (uiG 1 0) a r=
    -0x688f5c7a54c5e12221+6710639497743989*t+0x3794c2f7f27530*a.n0+7820844461841462*a.n1-7548007950552072*a.n3+472147978030546*a.e2-644987255547919*a.tau+643951084894958*r+57918468269520*a.e1:=by
    unfold uf6 ukX ukQ umU
     wcR uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,weg,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 0) (uiG 1 0) a r
   rw[hval];exact c0
  ·have hval:uf6 1 (uiF 1 1) (uiG 1 1) a r=
    -0x689153ab099dfd46eb+6710638932283830*t+0x3794d5499e656a*a.n0+7820923800735150*a.n1-7547648657356328*a.n3+471966318180016*a.e2-645018279918900*a.tau+643298394005192*r+57805901317152*a.e1:=by
    unfold uf6 ukX ukQ umU
     wcR uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,weg,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 1) (uiG 1 1) a r
   rw[hval];exact c1
  ·have hval:uf6 1 (uiF 1 2) (uiG 1 2) a r=
    -0x6892e38b05603905b0+6710607907912849*t+0x3794e7e3a25b96*a.n0+7821003694097370*a.n1-7547648657356328*a.n3+472022080485892*a.e2-644956176827712*a.tau+643205239431828*r+57794161884336*a.e1:=by
    unfold uf6 ukX ukQ umU
     wcR uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,weg,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 2) (uiG 1 2) a r
   rw[hval];exact c2
  ·have hval:uf6 2 (uiF 2 0) (uiG 2 0) a r=
    -0xd11eb8f0aadec12246+0x2fae95060bead7*t+0x6f2985edc5435a*a.n0+0x3792087eebf24c*a.n1-0x35a1bf1848ccf2*a.n3+944295954985724*a.e2-1289974509626940*a.tau+1287902168322732*r+115836936407064*a.e1:=by
    unfold uf6 ukX ukQ umU
     wcR uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,weg,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 0) (uiG 2 0) a r
   rw[hval];exact c3
  ·have hval:uf6 2 (uiF 2 1) (uiG 2 1) a r=
    -0xd122a752148ef96bda+0x2fae94c2a37159*t+0x6f29aa911d23ce*a.n0+0x37922d70dad53c*a.n1-0x35a117c932a132*a.n3+943932635284664*a.e2-1290036558368902*a.tau+1286596786543200*r+115611802502328*a.e1:=by
    unfold uf6 ukX ukQ umU
     wcR uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,weg,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 1) (uiG 2 1) a r
   rw[hval];exact c4
  ·have hval:uf6 2 (uiF 2 2) (uiG 2 2) a r=
    -0xd125c7120c1370e964+0x2fae86503ec70f*t+0x6f29cfc5251026*a.n0+0x379252a4e2c194*a.n1-0x35a117c932a132*a.n3+944044159896416*a.e2-1289912352186526*a.tau+1286410477396472*r+115588323636696*a.e1:=by
    unfold uf6 ukX ukQ umU
     wcR uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,weg,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 2) (uiG 2 2) a r
   rw[hval];exact c5
end
section
open u9Q
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation (priority:=high) "X" =>Polynomial.X
attribute [local irreducible] rankKerD localMoment
section
noncomputable def ulZ {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(uc0.base*A6430+(∑ i,missed uc0 f i) +
  (uc0.b+uc0.boost)*(three f).card)-1
def u3c {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (d:K[X][X]) (rho:K[X]):Prop:=
 let S:=uc0.s
 let J:=uc0.J
 let T:=q*uc0.seed
 let H:=mixed q f.F
 let W:=ulZ f+1714*rho.natDegree
 let R:=↥(regularSites f)
 let E:=↥(wfV f)
 (∑ i,Fintype.card (Seeds (primary uc0 f i) S q T)) +
  (∑ i:R,Fintype.card (ubo.TightTests (wja uc0 f i.val) S (missed uc0 f i.val) J q (T+S*H))) +
  Fintype.card (ud2 E S (J+S) T H (fun e=>missed uc0 f e.val)) +
  Fintype.card (uwS 857 J S (T+S*H) rho.natDegree) +
  Fintype.card (GradedSlots wY (W-f.WF) (S-1) q (T-H) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY W S q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary uc0 f i-f.k i) (S-1) q (T-H))) +
  Fintype.card (ud7 E S (J+S) T H (fun e=>missed uc0 f e.val) (fun e=>tailDegree f e.val))
def u3b {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (d:K[X][X]) (rho:K[X]):Prop:=
 ∀ u:Global K wY (ulZ f+2*857*rho.natDegree) uc0.s q (q*uc0.seed),
  (changedOrdinate (shearRatio d) (source q (q*uc0.seed) u)).natDegree<=uc0.J->
  u0J f.F rho 857 uc0.J (q*uc0.seed+uc0.s*mixed q f.F) u=0->
  umZ (rho^(2*857))∣resultant f.F (source q (q*uc0.seed) u) 1 uc0.s
private theorem xDi (q H h:ℕ) (hq:q=1\/q=2) (hi:H<=42*q)
 (room:h+5*q<=H) (a:Profile) (r:ℤ)
 (positive: ∀ c:Fin 3,0<uf6 q (uiF q c) (uiG q c) a r):
 0<uf6 q H h a r:=by
 have p₀:0<uf6 q (5*q) 0 a r:=positive 0
 have p₁:0<uf6 q (42*q) 0 a r:=positive 1
 have p₂:0<uf6 q (42*q) (37*q) a r:=positive 2
 have debtLine:37*(q:ℤ)*uie q H a.counts=
  (42*(q:ℤ)-H)*uie q (5*q) a.counts +
  ((H:ℤ)-5*q-h)*uie q (42*q) a.counts +
  h*uie q (42*q) a.counts:=by
  unfold uie
  push_cast
  simp only[Finset.mul_sum,<- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _;ring
 have eq:37*(q:ℤ)*ukX q H h a=
  (42*(q:ℤ)-H)*ukX q (5*q) 0 a +
  ((H:ℤ)-5*q-h)*ukX q (42*q) 0 a +
  h*ukX q (42*q) (37*q) a:=by
  unfold ukX
  push_cast
  have lhs:=xpz umw q H h (unW a.counts)
   (q*uc0.seed) a.tau 1 0
  have rhs:=xpz umg q H h (unW a.counts-a.wf)
   (q*uc0.seed) a.tau 2 1
  simp only[zero_mul,sub_zero,one_mul] at lhs rhs
  linear_combination lhs-rhs-2*debtLine
 have delta:37*(q:ℤ)*ukQ q H h=
  (42*(q:ℤ)-H)*ukQ q (5*q) 0 +
  ((H:ℤ)-5*q-h)*ukQ q (42*q) 0 +
  h*ukQ q (42*q) (37*q):=by
  unfold ukQ umU
  push_cast;ring
 have eq':37*(q:ℤ)*uf6 q H h a r=
  (42*(q:ℤ)-H)*uf6 q (5*q) 0 a r +
  ((H:ℤ)-5*q-h)*uf6 q (42*q) 0 a r +
  h*uf6 q (42*q) (37*q) a r:=by
  unfold uf6
  linear_combination eq+r*delta
 have qp:0<q:=by omega
 have z₀:0<=42*(q:ℤ)-H:=by omega
 have z₁:0<=(H:ℤ)-5*q-h:=by omega
 have z₂:0<=(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 ·have:=mul_pos e p₀;have:=mul_nonneg z₁ p₁.le;have:=mul_nonneg z₂ p₂.le;omega
 ·have:=mul_nonneg z₀ p₀.le;have:=mul_pos e p₁;have:=mul_nonneg z₂ p₂.le;omega
 ·have:=mul_nonneg z₀ p₀.le;have:=mul_nonneg z₁ p₁.le;have:=mul_pos e p₂;omega
private theorem xx7 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (cap: ∀ i,f.k i<=3):
 (ulZ f:ℤ)=unW (fun c=>wfC f c):=by
 exact Xhk uc0 (by decide) (missed uc0 f) (wfb f) (wfC f) (three f)
  (fun i=>(xO5 uc0 f i (cap i)).2.1) (zgR f (wfL uc0))
  (jXl f cap).2.2.2.2.2.symm
theorem xw1 {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (height:mixed q f.F<=42*q)
 {z:K} {P:K[X]} {Az:Finset I} (native:NativeAt f z P Az)
 (cap: ∀ i,f.k i<=3) (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (rho:K[X]) (pass:uxV (wcQ native d.natDegree) rho.natDegree):
 u3c f d rho:=by
 let p:=uc0
 let H:=mixed q f.F
 let h:=seedDegree d
 let tau:=d.natDegree
 let r:=rho.natDegree
 let W:=ulZ f+1714*r
 let T:=q*p.seed
 let a:=wcQ native tau
 have wEq:(W:ℤ)=unW a.counts+1714*(r:ℤ):=by
  dsimp only[W]
  push_cast
  rw[<- xrg native cap tau,xx7 f cap]
 have aW:a.wf=(f.WF:ℤ):=by simp only[a,wcQ,native.weight]
 have aT:a.tau=(tau:ℤ):=rfl
 have hrooms:f.WF<=W/\1048575*(p.J+p.s)+tau*p.s<=W/\
  1048575*(p.J-4+(p.s-1))+tau*(p.s-1)<=W-f.WF:=by
  have sr:=pass.1
  have cr:=pass.2.1
  rw[<- wEq,aT] at sr
  rw[<- wEq,aW,aT] at cr
  dsimp only[p,uc0] at sr cr ⊢
  omega
 obtain ⟨wle,sr,cr⟩:=hrooms
 have hshape:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hseedRooms:H<=T/\q*(p.J+p.s)+h*p.s<=T+1/\
  q*(p.J-4+(p.s-1))+h*(p.s-1)<=T-H+1:=by
  dsimp only[T,p,uc0,H,h] at *
  rcases hq with rfl | rfl<;>omega
 obtain ⟨hT,ss,cs⟩:=hseedRooms
 have pos:=xDi q H h hq height hshape a r (pass.2.2 q hq)
 have src:=(ufl 1048575 W p.s q T p.J tau h (by decide) sr ss).1
 have cof:=(ufl 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h (by decide) cr cs).2
 have hsrcEq:rectangleDimension 1048575 W p.s q T p.J tau h 1=
  wcR umw W ((q:ℤ)*p.seed) q h tau 1:=by
  change rectangleDimension 1048575 W 1714 q (q*439105506) 8922 tau h 1=
   wcR umw W ((q:ℤ)*439105506) q h tau 1
  have ht:((q*439105506:ℕ):ℤ)=(q:ℤ)*439105506:=by push_cast;rfl
  rw[<- ht]
  exact (ufm 1048575 W 1714 q (q*439105506) 8922 tau h 1 (by decide) (by decide)).trans
   (congrArg (fun m=>wcR m W (q*439105506:ℕ) q h tau 1) jwk)
 have hcofEq:rectangleDimension 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h 2=
  wcR umg ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2:=by
  change rectangleDimension 1048575 (W-f.WF) 1713 q (q*439105506-H) 8918 tau h 2=
   wcR umg ((W:ℤ)-f.WF) ((q:ℤ)*439105506-H) q h tau 2
  have ht:((q*439105506-H:ℕ):ℤ)=(q:ℤ)*439105506-H:=by
   rw[Nat.cast_sub hT,Nat.cast_mul,Nat.cast_ofNat]
  rw[<- Nat.cast_sub wle,<- ht]
  exact (ufm 1048575 (W-f.WF) 1713 q (q*439105506-H) 8918 tau h 2 (by decide) (by decide)).trans
   (congrArg (fun m=>wcR m (W-f.WF:ℕ) (q*439105506-H:ℕ) q h tau 2) xW3)
 rw[hsrcEq] at src
 rw[hcofEq] at cof
 have hprim: ∀ i:I,primary p f i<=5500:=by
  intro i;have hi0:=cap i;unfold uoj.primary missed;dsimp only[p,uc0,Plan.base];interval_cases e0:f.k i<;>split_ifs<;>decide
 have debt:=FnE p f cap H hT (by decide)
  (fun i=>by have:=hprim i;dsimp only[p,uc0] at *;rcases hq with rfl | rfl<;>omega)
  (fun i=>by have:=hprim i;have:=Nat.sub_le (primary p f i) (f.k i);dsimp only[p,uc0] at *;rcases hq with rfl | rfl<;>omega)
 have de:uxv p q H (wfC f)<=uie q H a.counts:=
  le_of_eq ((xB8 q H (wfC f)).trans
   (congrArg (uie q H) (xrg native cap tau)))
 have debt':=le_trans debt de
 let extRows:=Fintype.card (uwS 857 p.J p.s (T+p.s*H) r)
 have eRows:(extRows:ℤ)=(umj:ℤ)*((q:ℤ)*p.seed+(p.s:ℤ)*H+1)*r:=by
  dsimp only[extRows,T,p]
  rw[Fn1,xFN]
  push_cast;rfl
 have hwfEq:wcR umw W ((q:ℤ)*p.seed) q h tau 1 -
  wcR umg ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2 -
  2*uie q H a.counts-2*(extRows:ℤ)=uf6 q H h a r:=by
  unfold uf6 ukX ukQ umU wcR
  rw[wEq,<- aW,<- aT,eRows]
  ring
 have hpos':0 < wcR umw W ((q:ℤ)*p.seed) q h tau 1 -
  wcR umg ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2 -
  2*uie q H a.counts-2*(extRows:ℤ):=hwfEq.symm ▸ pos
 dsimp only[u3c]
 rw[uf2 wY (ulZ f+1714*rho.natDegree-f.WF) (uc0.s-1) q
  (q*uc0.seed-mixed q f.F) (uc0.J-4) d.natDegree (seedDegree d) (by decide:1<wY),
  uf2 wY (ulZ f+1714*rho.natDegree) uc0.s q
   (q*uc0.seed) uc0.J d.natDegree (seedDegree d) (by decide:1<wY)]
 dsimp only[p,T,H,h,tau,r,W,extRows,uc0] at src cof debt' hpos' ⊢
 dsimp only[wY]
 apply Int.ofNat_lt.mp
 simp only[Nat.cast_add]
 linarith only[src,cof,debt',hpos']
end
section
def u3a (u₀ u₁:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=15778/\
  E.card<=2097152*(42*q)+0x2386f26fc10000*q/\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=439177494*q)/\
  ubm Q wY<=17075446927/\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(3028:ℤ)*((Az z).card-(A6430:ℤ))<=343937127)
private theorem jBu {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
 {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (agreement:A6430<=Az.card):
 ulZ f < ∑ i,if i∈Az then 2*primary uc0 f i else 2*missed uc0 f i:=by
 exact VGV f.k (missed uc0 f) Az uc0.base (uc0.b+uc0.boost) A6430
  (uld.upI d) (by decide) agreement
private theorem xX5 (w reg ex3 ex2 ex1 wf c lineSum ordSum gap:ℤ)
 (hwt:w+1470*reg<=
  2*(3028*(A6430:ℤ)+735*reg+108*ex1+222*ex2 +
   735*ex3)-1+1714*(wf-1048574))
 (hord:(2*3028)*c+2*735*ex3+1714*ordSum<=lineSum)
 (charge:gap=wf-1048574-ordSum)
 (hg:gap<=85000) (he:ex2<=285962) (hu:ex1<=330000):
 w-lineSum+2*3028*(c-(A6430:ℤ))<=343937127:=by
 linarith only[hwt,hord,charge,hg,he,hu]
private theorem xFF (a r u e:ℕ)
 (z:a=uc0.b*r+uc0.u*u+uc0.v*e):a=735*r+108*u+222*e:=by
 dsimp only[uc0] at z
 simpa only [Nat.zero_mul,Nat.add_zero] using z
private theorem jin (w reg ex3 ex2 ex1 wf:ℕ) (hwf:wf<=5669874)
 (hev:ex2+3*ex3<=285962) (hv:ex3<=95320) (hu:ex1<=330000)
 (h:w+2*735*reg<=
  2*(3028*1476740+(735*reg+108*ex1+222*ex2)+(735+0)*ex3)-1 +
  1714*(wf-1048574)):w<=17075446927:=by
 have h1:wf-1048574<=4621300:=by omega
 have hx:1<=2*(3028*1476740+(735*reg+108*ex1+222*ex2)+(735+0)*ex3):=by
  exact Nat.succ_le_of_lt (Nat.mul_pos (by decide)
   (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _))
 have hw:=h.trans (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left _ h1))
 have h6:=Nat.add_le_add_right hw 1
 rw[add_right_comm (_-1) _ 1,Nat.sub_add_cancel hx] at h6
 norm_num at h6
 linarith only[h6,hev,hv,hu]
private theorem jrN (w reg ex3 ex2 ex1 wf:ℕ) (hwf:1048574<=wf)
 (h:w+2*735*reg<=
  2*(3028*1476740+(735*reg+108*ex1+222*ex2)+(735+0)*ex3)-1 +
  1714*(wf-1048574)):
 (w:ℤ)+1470*(reg:ℤ)<=
  2*(3028*(1476740:ℤ)+735*(reg:ℤ)+108*(ex1:ℤ)+222*(ex2:ℤ)+735*(ex3:ℤ))-1 +
  1714*((wf:ℤ)-1048574):=by
 have hx:1<=2*(3028*1476740+(735*reg+108*ex1+222*ex2)+(735+0)*ex3):=by
  exact Nat.succ_le_of_lt (Nat.mul_pos (by decide)
   (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _))
 zify [hwf,hx] at h
 linarith only[h]
theorem xA9 {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5669874)
 (height:mixed q f.F<=42*q) (kcap: ∀ i,f.k i<=3)
 (plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)<=529398)
 (deriv:ujF.DerivativeGate f)
 (evCap:ucu.exceptionalCount f+3*(three f).card<=285962)
 (vCap:(three f).card<=95320)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
 (agreement: ∀ t∈S,A6430<=(Az t).card)
 (gap: ∀ t∈S,G_val f.WF f.k (Az t)<85001)
 {z:K} (hz:z∈S) (d:NativeAt f z (P z) (Az z))
 (s:ubh d.D) (mid:d.D.gj 1=0) (mzero:(f.F.coeff 1).coeff 2=0)
 (R T:FractionRing K[X])
 (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2)=
  (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
 (band:(20971520+690*(d.D.n3:ℤ)<=110*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+85*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)))
 (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (stable:tax d.D=den.natDegree)
 (rho:K[X]) (pn:rho≠0) (away: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0)
 (supply:u9X d.D rho.natDegree)
 (bad:Finset K) (badCard:bad.card<=0x2386f26fc10000*q)
 (units: ∀ t∈S,t ∉ bad->IsCoprime rho (((ubu f.F t).coeff 1).eval (P t)))
 (side:50000<=d.D.n1/\d.D.n1<=100000)
 (geo:∀ B:Finset (AlgebraicClosure K),
  (∀ x∈B,(∀ i:I,ucP.ι (BinaryIRSProfile.domain i)≠x)/\
   ((d.D.gj 2).map ucP.ι).eval x=0/\((d.D.gj 0).map ucP.ι).eval x=0)->
  Geo ((d.D.W_F:ℤ)-5242874) d.D.n0 d.D.n1 d.D.n3 (exceptional d.D) B.card)
 (jetFactor:u3b f den rho):
 u3a u₀ u₁ q S P Az:=by
 have dcap: ∀ i,d.D.k i<=3:=fun i=>d.orders.symm ▸ kcap i
 obtain ⟨c0,c1,_,c3⟩:=ueQ d kcap
 have hExEq:ucu.exceptionalCount f=exceptional d.D:=ucu.uss d
 have h3eq:(three f).card=count f.k 3:=rfl
 have hPlaneD:(d.D.W_F-5242874)+2*(d.D.n0+d.D.n1)<=529398:=by
  rw[d.weight,c0,c1];exact plane
 have hEvD:exceptional d.D+3*d.D.n3<=285962:=by
  rw[<- hExEq,c3,<- h3eq];exact evCap
 obtain ⟨B,_,countB,common⟩:=supply
 have hZ:=uqc.uAYB s mid dcap R T normal B common
 have hwD:5242874<=d.D.W_F:=by rw[d.weight];exact wfLo
 have taxB:tax d.D<=rho.natDegree+d.D.n0+finiteOnes d.D+exceptional d.D+d.D.n3+B.card:=countB
 have hDegG2:(d.D.gj 2).natDegree<=d.D.W_F-5242874:=by
  have h:=d.D.uh3 2
  have hw5:(2*((2:Fin 3):ℕ)+1)*wY=5242875:=by decide
  rw[hw5] at h
  have hsub:d.D.W_F+1-5242875=d.D.W_F-5242874:=Nat.succ_sub_succ d.D.W_F 5242874
  exact hsub ▸ h
 have hzt:tax d.D<=d.D.W_F-5242874:=by
  have hden:(denominator (d.D.gj 2)).natDegree<=(d.D.gj 2).natDegree:=by
   obtain ⟨g,gn,_,fact⟩:=udk.u6m (d.D.gj 2) d.D.ucc
   have hdn:denominator (d.D.gj 2)≠0:=fun h=>d.D.ucc (by simpa [h] using fact.symm)
   have hd:=congrArg Polynomial.natDegree fact
   rw[Polynomial.natDegree_mul gn hdn] at hd
   omega
  exact hden.trans hDegG2
 have hpass:uxV (wcQ d den.natDegree) rho.natDegree:=by
  apply xEA (wcQ d den.natDegree) rho.natDegree B.card
  ·exact Int.natCast_nonneg _
  ·simp only[wcQ,d.weight];omega
  ·simp only[wcQ];rw[d.weight];omega
  ·simp only[wcQ];exact Int.natCast_nonneg _
  ·simp only[wcQ];exact Int.natCast_nonneg _
  ·simp only[wcQ];exact Int.natCast_nonneg _
  ·simp only[wcQ];exact Int.natCast_nonneg _
  ·simp only[wcQ];exact Int.natCast_nonneg _
  ·exact Int.natCast_nonneg _
  ·simp only[wcQ];exact_mod_cast u0L d.D
  ·simp only[wcQ];omega
  ·simp only[wcQ,<- stable];rw[d.weight] at hzt ⊢;omega
  ·simp only[wcQ,<- stable];unfold exceptional finiteOnes at taxB;omega
  ·simp only[wcQ]
   have hw:5242874<=d.D.W_F:=by rw[d.weight];exact wfLo
   have h1:((d.D.W_F-5242874:ℕ):ℤ)+2*((d.D.n0:ℤ)+d.D.n1)<=529398:=by
    exact_mod_cast hPlaneD
   rwa [Nat.cast_sub hw] at h1
  ·unfold ujF.DerivativeGate at deriv
   simp only[wcQ,d.weight,c0,c1]
   omega
  ·exact band
  ·simp only[wcQ];unfold exceptional at hEvD;exact_mod_cast hEvD
  ·simpa only [wcQ] using (show 50000<=(d.D.n1:ℤ)/\(d.D.n1:ℤ)<=100000 from by exact_mod_cast side)
  ·exact geo B common
 have hsurp:=xw1 hq f height d kcap den red rho hpass
 have hH:mixed q f.F<=q*uc0.seed:=
  height.trans (by simpa only [Nat.mul_comm 42 q] using Nat.mul_le_mul_left q (by decide:42<=uc0.seed))
 have hwf:wY-1<=f.WF:=(by decide:wY-1<=5242874).trans wfLo
 obtain ⟨Q,Eold,qn,qd,lossOld,seed,wt,ord,capture⟩:=
  VBn uc0 rfl (by decide) (by decide) (ulZ f) 857
   f mzero den red hH hwf rho pn away jetFactor
   (by rw[show 2*857=1714 by decide];exact hsurp)
 have qd':Q.natDegree<=15778:=qd.trans (by decide:uc0.J+4*uc0.s<=15778)
 let E:=Eold ∪ bad
 have hLoss:E.card<=2097152*(42*q)+0x2386f26fc10000*q:=
  (Finset.card_union_le Eold bad).trans
   (Nat.add_le_add (lossOld.trans (Nat.mul_le_mul_left 2097152 height)) badCard)
 have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree<=439177494*q:=by
  intro j a
  have h2:q*uc0.seed+uc0.s*mixed q f.F<=439177494*q:=by
   change q*439105506+1714*mixed q f.F<=439177494*q;omega
  exact (seed j a).trans h2
 have hEx2Eq:(ex2 f).card=ucu.exceptionalCount f:=by
  have same:ujU d.D=ex2 f:=(uAVg d).2
  rw[<- same,urY]
  exact (ucu.uss d).symm
 have hU:(ex1 f).card<=330000:=by
  have cnt:(ex1 f).card<=count f.k 1:=by
   apply Finset.card_le_card
   intro i hi
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
  rw[<-c1] at cnt
  have space:=(geo B common).1
  have hm:d.D.n1<=320995:=by
   clear*-space hZ hwD
   omega
  exact cnt.trans (hm.trans (by decide))
 have hms:(∑ i,missed uc0 f i)=735*(regular f).card+108*(ex1 f).card+222*(ex2 f).card:=by
  exact xFF _ _ _ _ (Vok uc0 rfl f kcap)
 have hbase3000:uc0.base=3028:=by decide
 have hw1:wY-1=1048574:=by decide
 have hWmax:ubm Q wY<=17075446927:=by
  unfold ulZ at wt
  rw[hms,hbase3000,hw1] at wt
  dsimp only[uc0,A6430] at wt
  have hev':(ex2 f).card+3*(three f).card<=285962:=by rw[hEx2Eq];exact evCap
  exact jin _ _ _ _ _ _ wfHi hev' vCap hU wt
 have hRoot: ∀ t∈S,t ∉ E->BCHKSSubstitutionVanish.triEval Q t (P t)=0:=by
  intro t ht he
  obtain ⟨b⟩:=native t ht
  have pd:(P t).natDegree<=wY:=b.message ▸ b.D.hPdeg
  have eq:evalContact (ubu f.F t) (P t)=0:=by
   rw[<- b.message,<- b.contact]
   unfold ubY.ubN.F
   exact b.D.hFvan
  have fit (i:I):i∈Az t↔(P t).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval t:=by
   rw[udz,<- b.fitSet,b.fullFits,b.message,b.received]
  exact capture t (fun h=>he (Finset.mem_union_left _ h)) (P t) (Az t) pd eq fit
   (units t ht (fun h=>he (Finset.mem_union_right _ h))) (jBu b (agreement t ht))
 have hDef: ∀ t∈S,(ubm Q wY:ℤ) -
  (∑ i∈Az t,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
  2*(3028:ℤ)*((Az t).card-(A6430:ℤ))<=343937127:=by
  intro t ht
  obtain ⟨b⟩:=native t ht
  have hg:G_val f.WF f.k (Az t)<=85000:=by have:=gap t ht;omega
  have hcharge:=uld.uz9 b kcap
  have hord:=Fha uc0 rfl rfl b kcap
   (fun i=>lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) ord
  unfold ulZ at wt
  rw[hms,hbase3000,hw1] at wt
  dsimp only[uc0,A6430] at wt
  have hfl:1048574<=f.WF:=by omega
  have hwtZ:(ubm Q wY:ℤ)+1470*((regular f).card:ℤ)<=
   2*(3028*(A6430:ℤ)+735*((regular f).card:ℤ)+108*((ex1 f).card:ℤ)+222*((ex2 f).card:ℤ) +
    735*((three f).card:ℤ))-1+1714*((f.WF:ℤ)-1048574):=
   jrN _ _ _ _ _ _ hfl wt
  have hE2le:((ex2 f).card:ℤ)<=285962:=by rw[hEx2Eq];omega
  change (2*(3028:ℤ))*((Az t).card:ℤ)+2*(735:ℤ)*((three f).card:ℤ) +
   (1714:ℤ)*_<=_ at hord
  exact xX5 _ _ _ _ _ _ _ _ _ _ hwtZ hord hcharge hg hE2le (by exact_mod_cast hU)
 exact ⟨Q,E,qn,qd',hLoss,hSeed,hWmax,hRoot,hDef⟩
theorem xEg {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5669874)
 (height:mixed q f.F<=42*q)
 (plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)<=529398)
 (deriv:ujF.DerivativeGate f)
 (evCap:ucu.exceptionalCount f+3*(three f).card<=285962)
 (vCap:(three f).card<=95320)
 (geom:ujF.Geometry f)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
 (agreement: ∀ t∈S,A6430<=(Az t).card)
 (gap: ∀ t∈S,G_val f.WF f.k (Az t)<85001)
 {z:K} (hz:z∈S) (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
 (s:ubh d.D) (mid:d.D.gj 1=0) (clean:wjh f z)
 (R T:FractionRing K[X])
 (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2)=
  (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
 (band:(20971520+690*(d.D.n3:ℤ)<=110*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+85*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)))
 (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (stable:tax d.D=den.natDegree)
 (large:1000000<S.card)
 (side:50000<=d.D.n1/\d.D.n1<=100000)
 (geo:∀ B:Finset (AlgebraicClosure K),
  (∀ x∈B,(∀ i:I,ucP.ι (BinaryIRSProfile.domain i)≠x)/\
   ((d.D.gj 2).map ucP.ι).eval x=0/\((d.D.gj 0).map ucP.ι).eval x=0)->
  Geo ((d.D.W_F:ℤ)-5242874) d.D.n0 d.D.n1 d.D.n3 (exceptional d.D) B.card):
 u3a u₀ u₁ q S P Az:=by
 let use (t:K) (ht:t∈S):NativeAt f t (P t) (Az t):=
  if eq:t=z then eq ▸ d else (native t ht).some
 have anchor:use z hz=d:=by simp[use]
 have low':LowRepresentative (use z hz):=anchor.symm ▸ low
 have mid':(use z hz).D.gj 1=0:=anchor.symm ▸ mid
 obtain ⟨z₁,h₁,sep⟩:=Finset.exists_mem_ne (s:=S) (by omega) z
 have big:2*(f.WF-5242874)<S.card:=by omega
 have many:mixed q f.F+(f.WF-5242874)/3<S.card:=by rcases hq with rfl | rfl<;>omega
 obtain ⟨rho,mon,degree,simple,countSup,points⟩:=
  FDs hq S P Az use hz h₁ sep.symm low' geom clean mid' big many den red
 rw[anchor] at degree countSup points
 have mzero:=d.wi3 clean mid
 obtain ⟨bad,price,units⟩:=VdO S P Az use z d mzero rho mon
  (fun x hx=>⟨(points x hx).2.1,(points x hx).2.2.2.1⟩)
 have dmax:=d.D.uh3 2
 change (d.D.gj 2).natDegree<=d.D.W_F+1-5242875 at dmax
 rw[d.weight] at dmax
 have dr:rho.natDegree<=427000:=by omega
 have cm:rho.natDegree*mixed q f.F<=427000*(42*q):=Nat.mul_le_mul dr height
 have reserve:427000*(42*q)<=0x2386f26fc10000*q:=by
  rw[<- Nat.mul_assoc];exact Nat.mul_le_mul_right q (by decide)
 have away: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0:=by
  intro i zeros
  have mapped:(rho.map (algebraMap K (AlgebraicClosure K))).eval
   (algebraMap K (AlgebraicClosure K) (BinaryIRSProfile.domain i))=0:=by
   rw[eval_map_apply,zeros,map_zero]
  exact (points _ mapped).1 i rfl
 have jfac:u3b f den rho:=by
  intro u capU tests
  exact FpO f den red mzero
   (ulZ f+2*857*rho.natDegree) uc0.s (q*uc0.seed) uc0.J 857
   rho mon simple (fun x hx=>(points x hx).2.2) u capU tests
 have kcap: ∀ i,f.k i<=3:=fun i=>d.orders ▸ low.orderCap i
 exact xA9 hq f wfLo wfHi height kcap plane deriv evCap vCap S P Az
  native agreement gap hz d s mid mzero R T normal band den red stable rho mon.ne_zero away
  countSup bad (price.trans (cm.trans reserve)) units side geo jfac
end
end
end
end ProximityPrize.SubmissionBinaryLower.uAQcMid
end UnitZ45OuterExteriorJetCap1_6430
section UnitZ45OuterExteriorJetCap1_6430
namespace ProximityPrize.SubmissionBinaryLower.uAQcLow
abbrev Geo:=ProximityPrize.SubmissionBinaryLower.uAQcMid.Geo
section
open udR ucF
open udH (diagonalTop)
set_option maxHeartbeats 1500000
noncomputable def umw:Fin 8->ℕ:=![11159681,45874659913,839965411,0xaae56f3c561324,0xd1d50a5b695b08538,0x5a06b0c27fb211c6,6186555794633,720060899845]
private theorem xy9:
 affineMoments 1048575 1714 6508 1715=![1471470,1681399720,0,1763072870699140,0x1f758b1cdb0e82f7,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem xCF:
 affineMoments 1048575 1714 6508 6509=![9690783,35475106318,0,0x8427a8888df3ea,0x8ea697d91b2849cfa,0,0,0]:=by
 apply udB 1048575 1714 6508 1715 2397 0 1714 0 1715 0 0 (by decide) _ _ xy9
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem jwk:
 affineMoments 1048575 1714 6508 8223=umw:=by
 apply udB 1048575 1714 6508 6509 857 1 1713 2 1713 2 (-2) (by decide) _ _ xCF
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
noncomputable def umg:Fin 8->ℕ:=![11146318,45791862165,838496513,0xaa9678f70933ae,0xd15364bcf835f09e6,0x59d054b9a7789892,6171963758473,718382437921]
private theorem xHy:
 affineMoments 1048575 1713 6504 1714=![1469755,1678460210,0,1759990575470645,0x1f62c633fcc48209,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem xDx:
 affineMoments 1048575 1713 6504 6504=![9677420,35399653060,0,0x83dfb3595a9928,0x8e3d26a67bfe094e4,0,0,0]:=by
 apply udB 1048575 1713 6504 1714 2395 0 1713 0 1714 0 0 (by decide) _ _ xHy
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem xMh:
 affineMoments 1048575 1713 6504 6505=![9679133,35410794412,0,0x83ea53671a3868,0x8e4e05cc50c4686e4,0,0,0]:=by
 rw[show (6505:ℕ)=6504+1 by decide,momentsNext,xDx]
 decide +kernel
private theorem xJf:
 affineMoments 1048575 1713 6504 8217=![11146317,45791853948,838494800,0xaa9676f5795a78,0xd15360b6b612c13a0,0x59d0474d33ec263c,6171949682752,718379503552]:=by
 apply udB 1048575 1713 6504 6505 856 1 1713 2 1711 2 (-2) (by decide) _ _ xMh
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem xW3:
 affineMoments 1048575 1713 6504 8218=umg:=by
 rw[show (8218:ℕ)=8217+1 by decide,momentsNext,xJf]
 decide +kernel
theorem jb1 (t n₀ n₁ v E z r B F:ℤ) (hf:0<=F) (hle:F<=n₁)
 (h₀:0<=n₀) (h₁:0<=n₁) (hv:0<=v) (hE:0<=E) (hr:0<=r) (hb:0<=B)
 (upper:t<=427000) (hzt:z<=t) (supply:z<=r+n₀+v+E+F+B)
 (hplane:t+2*(n₀+n₁)<=529398)
 (hderiv:1000*t+1360*(n₀+n₁)<334037001+1053*v)
 (hEv:E+3*v<=285962)
 (hMode:n₁<=50000)
 (geo:Geo t n₀ n₁ v E B)
 (band:(20971520+690*v<=110*n₀+175*n₁+85*(8*t+12*n₀+7*n₁-2097176)))
 (cost:2097176+16*v+E+4*B<=8*t+12*n₀+7*n₁):
 0 < -0x4ae33f7aeadd0e63a7+4959714843193513*t+0x258380cc037faa*n₀+5278060606619294*n₁-5412696864854014*v+325554330508766*E-653602978350753*z+652620595383112*r-10464875788960*F/\
 0 < -0x4ae5cda08fe470bbe3+4959714430779747*t+0x258392406bb064*n₀+5278136013185246*n₁-5412412912428898*v+325445004094320*E-653634002721734*z+651967981038872*r-10558326481760*F/\
 0 < -0x4ae7387a91969c965c+4959683406408766*t+0x2583a3e43c9818*n₀+5278211776006290*n₁-5412412912428898*v+325498375034252*E-653571899630546*z+651874826465508*r-10570826803740*F/\
 0 < -0x95c67ef302e8b01c36+9919429675240708*t+0x4b0701969ce6fe*n₀+0x2580bc7e69fe74*n₁-0x2675a36316831e*v+651108660285820*E-1307205955232608*z+1305241189299040*r-20929751554460*F/\
 0 < -0x95cb9b3e4cf774ccae+9919428850413176*t+0x4b07247f6d4872*n₀+0x2580df9b93c2f4*n₁-0x26751f295231e6*v+650890007456928*E-1307268003974570*z+1303935960610560*r-21116652940060*F/\
 0 < -0x95ce70f2505bcc81a0+9919366801671214*t+0x4b0747c70f17da*n₀+0x258102e335925c*n₁-0x26751f295231e6*v+650996749336792*E-1307143797792194*z+1303749651463832*r-21141653584020*F:=by
 obtain ⟨sp,alt⟩:=geo
 rcases alt with g|g|g|g
 ·refine ⟨?_,?_,?_,?_,?_,?_⟩<;>linarith only[h₀,hE,hb,hle,hzt,supply,cost,sp,g]
 ·refine ⟨?_,?_,?_,?_,?_,?_⟩<;>linarith only[hv,hr,hle,hzt,supply,cost,sp,hMode,g]
 ·refine ⟨?_,?_,?_,?_,?_,?_⟩<;>linarith only[h₀,hv,hE,hle,hzt,supply,band,cost,g]
 ·refine ⟨?_,?_,?_,?_,?_,?_⟩<;>linarith only[h₀,hv,hb,hle,hzt,supply,band,hMode,g]
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N Ndom)
open ubi ubw ucq ucZ ueS
open uck ucz ucK ujb udC ueF
open udD (G_val)
open ubY ubY.ubN ubY.ubh
open ucb ubQ ujV uoj
open udR uda ucF uby
open udH (diagonalTop)
open udj (regular three)
open ucg (count ueQ)
open ucB (planeMap planeValue)
open ubx (linePow udz)
open udo (CapWitness)
open uzs
open ueX (A6430)
open BetaKernel.Table.ZeroMiddle (tax exceptional finiteOnes u0L)
open ucV ucT.Weighted
section
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation (priority:=high) "X" =>Polynomial.X
noncomputable abbrev uc0:Plan:=⟨2857,1714,697,6508,0,444968525,0,115,206,0⟩
def u7Y (q:ℕ):CapWitness:=
 ⟨true,1296,11054587514,84,95,428070,13321181970,(if q=1 then 24373672332 else 42087829929),0,0⟩
theorem jiv (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 2160 13364 14509201903 339406343 q (445040513*q)
  (0x52480a16394a8000*q) (u7Y q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
def uiF (q:ℕ) (c:Fin 3):ℕ:=![5*q,42*q,42*q] c
def uiG (q:ℕ) (c:Fin 3):ℕ:=![0,0,37*q] c
private theorem xQr:
 rankKerD 2159 1713=5659065985/\localMoment 2159 1713=11857626211075:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem xNp:
 rankKerD 2160 1713=5665000264/\localMoment 2160 1713=11873609287996:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem xOQ:
 rankKerD 2160 1714=5667433825/\localMoment 2160 1714=11881169214860:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem xVg:
 rankKerD 2274 1713=6363972055/\localMoment 2274 1713=13794416759060:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem xPD:
 rankKerD 2275 1714=6373047030/\localMoment 2275 1714=13820838655365:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem xSO:
 rankKerD 2364 1713=6947251750/\localMoment 2364 1713=15453419795420:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem xOf:
 rankKerD 2366 1714=6963541844/\localMoment 2366 1714=15501430354060:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem xUO:
 rankKerD 2854 1713=10609862345/\localMoment 2854 1713=26918055950980:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem xSS:
 rankKerD 2855 1713=10618178389/\localMoment 2855 1713=26945981197611:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem xVm:
 rankKerD 2857 1714=10639557207/\localMoment 2857 1714=27018279803823:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
noncomputable def ukW (c:Fin 6):ℤ × ℤ × ℤ:=![(2433561,5665000264,-7559926864),(8367840,5659065985,-23543003785),(9074975,6363972055,-26421896305),(21378818,10618178389,-72298606212),(16290094,6947251750,-48010558640),(29694862,10609862345,-100223852843)] c
def ukY:Fin 6->ℤ:=![0,0,0,2233885,0,0]
def ukw:Fin 6->ℤ:=![0,0,841340,0,395520,0]
def ukx:Fin 6->ℤ:=![0,0,1839767700,0,3504347370,0]
def umj:ℕ:=10718499
theorem xFN:
 (∑ i:Fin 857,(uc0.J+3*uc0.s+2*i.val+1))=umj:=by
 have total (a:ℕ):(∑ i:Fin 857,(a+2*i.val+1))=857*(a+1)+2*(857*856/2):=by
  have eq (i:Fin 857):a+2*i.val+1=(a+1)+2*i.val:=by omega
  simp only[eq,Finset.sum_add_distrib,<- Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul]
  rw[Finset.sum_fin_eq_sum_range]
  have cutEq:(∑ i∈Finset.range 857,if h:i<857 then (⟨i,h⟩:Fin 857).val else 0)=
   ∑ i∈Finset.range 857,i:=by
   apply Finset.sum_congr rfl
   intro i hi
   simp[Finset.mem_range.mp hi]
  rw[cutEq,Finset.sum_range_id]
  omega
 rw[total]
 decide
private theorem uxM (n:ℕ) (a b c:ℤ):
 6*(∑ i∈Finset.range n,(a+b*(i:ℤ)+c*(i:ℤ)*(i:ℤ)))=
  6*(n:ℤ)*a+3*(n:ℤ)*((n:ℤ)-1)*b +
   (n:ℤ)*((n:ℤ)-1)*(2*(n:ℤ)-1)*c:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Finset.sum_range_succ,mul_add,ih]
  push_cast
  ring
private theorem u81 (s J T H depth d:ℕ):
 usa s J T H depth d=
  (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*d))*((T:ℤ)+1) +
  (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*(d*i+J+5*i+1)))*(H:ℤ):=by
 unfold usa
 rw[Finset.sum_mul,Finset.sum_mul,<- Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i _
 ring
private theorem jr6:
 (∑ i∈Finset.range 206,(((((1714:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ))))=395520:=by
 have h:=uxM 206 1715 2 0
 have eq:(∑ i∈Finset.range 206,(((((1714:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ))))=
  ∑ i∈Finset.range 206,((1715:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw[eq]
 generalize (∑ i∈Finset.range 206,((1715:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem xW6:
 (∑ i∈Finset.range 206,
  (((((1714:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((6508+1714:ℕ):ℤ)+5*i+1))))=
  3504347370:=by
 have h:=uxM 206 14102445 26736 12
 have eq:(∑ i∈Finset.range 206,
  (((((1714:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((6508+1714:ℕ):ℤ)+5*i+1))))=
  ∑ i∈Finset.range 206,((14102445:ℤ)+(26736:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw[eq]
 generalize (∑ i∈Finset.range 206,((14102445:ℤ)+(26736:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem jwt:
 (∑ i∈Finset.range 115,(((((1714:ℕ):ℤ)+2*i+1)*((4:ℕ):ℤ))))=841340:=by
 have h:=uxM 115 6860 8 0
 have eq:(∑ i∈Finset.range 115,(((((1714:ℕ):ℤ)+2*i+1)*((4:ℕ):ℤ))))=
  ∑ i∈Finset.range 115,((6860:ℤ)+8*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw[eq]
 generalize (∑ i∈Finset.range 115,((6860:ℤ)+8*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem jHy:
 (∑ i∈Finset.range 115,
  (((((1714:ℕ):ℤ)+2*i+1)*(((4:ℕ):ℤ)*i+((6508+1714:ℕ):ℤ)+5*i+1))))=
  1839767700:=by
 have h:=uxM 115 14102445 31881 18
 have eq:(∑ i∈Finset.range 115,
  (((((1714:ℕ):ℤ)+2*i+1)*(((4:ℕ):ℤ)*i+((6508+1714:ℕ):ℤ)+5*i+1))))=
  ∑ i∈Finset.range 115,((14102445:ℤ)+(31881:ℤ)*(i:ℤ)+18*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw[eq]
 generalize (∑ i∈Finset.range 115,((14102445:ℤ)+(31881:ℤ)*(i:ℤ)+18*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
noncomputable def weg:Fin 6->ℤ:=![0,0,0,26218520674,0,0]
def uie (q H:ℕ) (n:Fin 6->ℤ):ℤ:=
 let T:ℤ:=q*uc0.seed
 ∑ c,n c*((ukW c).1*(T+1)+(ukW c).2.1*H+(ukW c).2.2*q +
  ukY c*(T+(uc0.s:ℤ)*H+1)-weg c*q +
  ukw c*(T+1)+ukx c*H)
theorem xB8 (q H:ℕ) (n:Fin 6->ℕ):
 uxv uc0 q H n=uie q H (fun c=>n c):=by
 unfold uxv uie
 apply Finset.sum_congr rfl
 intro c _
 have hp:wi4 uc0 q H c=
  (ukW c).1*(q*uc0.seed+1) +
  (ukW c).2.1*H+(ukW c).2.2*q:=by
  fin_cases c <;>
   norm_num[wi4,ukW,uc0,Plan.base,wrR,wiL,wfL,
    xQr.1,xQr.2,
    xNp.1,xNp.2,
    xOQ.1,xOQ.2,
    xVg.1,xVg.2,
    xPD.1,xPD.2,
    xSO.1,xSO.2,
    xOf.1,xOf.2,
    xUO.1,xUO.2,
    xSS.1,xSS.2,
    xVm.1,xVm.2] <;>
   ring
 have hr:weF uc0 q H c=
  ukY c*(q*uc0.seed+(uc0.s:ℤ)*H+1)-weg c*q:=by
  fin_cases c
  ·simp[weF,weg,ukY,ubo.TightTests,ubo.Slice]
  ·simp[weF,weg,ukY,ubo.TightTests,ubo.Slice,Plan.base,wiL,wfL]
   exact Fintype.card_eq_zero_iff.mpr ⟨fun a =>Fin.elim0 a.1.1⟩
  ·simp[weF,weg,ukY,ubo.TightTests,ubo.Slice]
  ·change (Fintype.card (ubo.TightTests 2857 1714 697 6508 q
    (q*444968525+1714*H)):ℤ)=2233885*((q:ℤ)*444968525+1714*H+1)-26218520674*q
   have ct:=ubo.uvV 2857 1714 697 6508 q (q*444968525+1714*H) (by decide) (by decide) (by omega)
   rw[show ubo.usd 2857 1714 697 6508=157311124044 by decide] at ct
   generalize Fintype.card (ubo.TightTests 2857 1714 697 6508 q (q*444968525+1714*H))=nn at ct ⊢
   clear*-ct
   zify at ct
   norm_num at ct ⊢
   linarith only[ct]
  ·simp[weF,weg,ukY,ubo.TightTests,ubo.Slice]
  ·simp[weF,weg,ukY,ubo.TightTests,ubo.Slice]
 have ht:unv uc0 q H c=
  ukw c*(q*uc0.seed+1)+ukx c*H:=by
  fin_cases c
  ·simp[unv,ukw,ukx]
  ·simp[unv,ukw,ukx]
  ·change usa 1714 (6508+1714) (q*444968525) H 115 4=
    841340*((q:ℤ)*444968525+1)+1839767700*H
   rw[u81,jwt,jHy]
   push_cast;ring
  ·simp[unv,ukw,ukx]
  ·change usa 1714 (6508+1714) (q*444968525) H 206 1=
    395520*((q:ℤ)*444968525+1)+3504347370*H
   rw[u81,jr6,xW6]
   push_cast;ring
  ·simp[unv,ukw,ukx]
 rw[hp,hr,ht]
 ring
def unW (n:Fin 6->ℤ):ℤ:=
 2*((uc0.base:ℤ)*A6430+(∑ c,n c*wfL uc0 c) +
  ((uc0.b:ℤ)+uc0.boost)*n 5)-1
def ukX (q H h:ℕ) (a:Profile):ℤ:=
 let W:=unW a.counts
 let T:ℤ:=q*uc0.seed
 wcR umw W T q h a.tau 1 -
  wcR umg (W-a.wf) (T-H) q h a.tau 2 -
  2*uie q H a.counts
def ukQ (q H h:ℕ):ℤ:=
 let T:ℤ:=q*uc0.seed
 1714*(umU umw T q h -
  umU umg (T-H) q h) -
 2*(umj:ℤ)*(T+(uc0.s:ℤ)*H+1)
def uf6 (q H h:ℕ) (a:Profile) (r:ℤ):ℤ:=
 ukX q H h a+ukQ q H h*r
def uxV (a:Profile) (r:ℤ):Prop:=
 let W:=unW a.counts+1714*r
 1048575*((uc0.J:ℤ)+uc0.s)+a.tau*uc0.s<=W/\
 1048575*((uc0.J:ℤ)+uc0.s-5)+a.tau*(uc0.s-1)<=W-a.wf/\
 ∀ q:ℕ,q=1\/q=2->∀ c:Fin 3,
  0<uf6 q (uiF q c) (uiG q c) a r
theorem xEA (a:Profile) (r B:ℤ) (hb:0<=B) (upper:a.wf<=5669874)
 (ht:0<=a.wf-5242874) (hn0:0<=a.n0) (hn1:0<=a.n1) (hv:0<=a.n3)
 (hE:0<=a.e2) (_hf:0<=a.e1) (hr:0<=r) (hfle:a.e1<=a.n1)
 (hZ:2097176+16*a.n3+a.e2+4*B<=8*(a.wf-5242874)+12*a.n0+7*a.n1)
 (hzt:a.tau<=a.wf-5242874)
 (hzsup:a.tau<=r+a.n0+a.n3+a.e2+a.e1+B)
 (hplane:(a.wf-5242874)+2*(a.n0+a.n1)<=529398)
 (hderiv:1000*(a.wf-5242874)+1360*(a.n0+a.n1)<334037001+1053*a.n3)
 (band:(20971520+690*a.n3<=110*a.n0+175*a.n1+85*(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176)))
 (hEv:a.e2+3*a.n3<=285962)
 (hMode:a.n1<=50000)
 (geo:Geo (a.wf-5242874) a.n0 a.n1 a.n3 a.e2 B):
 uxV a r:=by
 set t:ℤ:=a.wf-5242874
 have hwf:a.wf=t+5242874:=by dsimp[t];omega
 have hWexp:unW a.counts=
  9302946687-1394*(a.n0+a.n1)-982*a.e2+230*a.e1:=by
  unfold unW Profile.counts uc0 Plan.base wfL A6430
  rw[Fin.sum_univ_six]
  simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
  ring
 refine ⟨?_,?_,?_⟩
 ·
  dsimp only
  rw[hWexp]
  change 1048575*((6508:ℤ)+1714)+a.tau*1714<=_
  obtain ⟨sp,alt⟩:=geo
  rcases alt with g|g|g|g<;>omega
 ·
  dsimp only
  rw[hWexp,hwf]
  change 1048575*((6508:ℤ)+1714-5)+a.tau*(1714-1)<=_
  obtain ⟨sp,alt⟩:=geo
  rcases alt with g|g|g|g<;>omega
 ·have all:=jb1 t a.n0 a.n1 a.n3 a.e2 a.tau r B a.e1 _hf hfle hn0 hn1 hv hE hr hb
   (by omega) hzt (by omega) hplane hderiv hEv hMode geo band hZ
  obtain ⟨c0,c1,c2,c3,c4,c5⟩:=all
  intro q hq c
  rcases hq with rfl | rfl<;>fin_cases c
  ·have hval:uf6 1 (uiF 1 0) (uiG 1 0) a r=
    -0x4ae33f7aeadd0e63a7+4959714843193513*t+0x258380cc037faa*a.n0+5278060606619294*a.n1-5412696864854014*a.n3+325554330508766*a.e2-653602978350753*a.tau+652620595383112*r-10464875788960*a.e1:=by
    unfold uf6 ukX ukQ umU
     wcR uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,weg,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 0) (uiG 1 0) a r
   rw[hval];exact c0
  ·have hval:uf6 1 (uiF 1 1) (uiG 1 1) a r=
    -0x4ae5cda08fe470bbe3+4959714430779747*t+0x258392406bb064*a.n0+5278136013185246*a.n1-5412412912428898*a.n3+325445004094320*a.e2-653634002721734*a.tau+651967981038872*r-10558326481760*a.e1:=by
    unfold uf6 ukX ukQ umU
     wcR uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,weg,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 1) (uiG 1 1) a r
   rw[hval];exact c1
  ·have hval:uf6 1 (uiF 1 2) (uiG 1 2) a r=
    -0x4ae7387a91969c965c+4959683406408766*t+0x2583a3e43c9818*a.n0+5278211776006290*a.n1-5412412912428898*a.n3+325498375034252*a.e2-653571899630546*a.tau+651874826465508*r-10570826803740*a.e1:=by
    unfold uf6 ukX ukQ umU
     wcR uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,weg,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 2) (uiG 1 2) a r
   rw[hval];exact c2
  ·have hval:uf6 2 (uiF 2 0) (uiG 2 0) a r=
    -0x95c67ef302e8b01c36+9919429675240708*t+0x4b0701969ce6fe*a.n0+0x2580bc7e69fe74*a.n1-0x2675a36316831e*a.n3+651108660285820*a.e2-1307205955232608*a.tau+1305241189299040*r-20929751554460*a.e1:=by
    unfold uf6 ukX ukQ umU
     wcR uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,weg,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 0) (uiG 2 0) a r
   rw[hval];exact c3
  ·have hval:uf6 2 (uiF 2 1) (uiG 2 1) a r=
    -0x95cb9b3e4cf774ccae+9919428850413176*t+0x4b07247f6d4872*a.n0+0x2580df9b93c2f4*a.n1-0x26751f295231e6*a.n3+650890007456928*a.e2-1307268003974570*a.tau+1303935960610560*r-21116652940060*a.e1:=by
    unfold uf6 ukX ukQ umU
     wcR uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,weg,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 1) (uiG 2 1) a r
   rw[hval];exact c4
  ·have hval:uf6 2 (uiF 2 2) (uiG 2 2) a r=
    -0x95ce70f2505bcc81a0+9919366801671214*t+0x4b0747c70f17da*a.n0+0x258102e335925c*a.n1-0x26751f295231e6*a.n3+650996749336792*a.e2-1307143797792194*a.tau+1303749651463832*r-21141653584020*a.e1:=by
    unfold uf6 ukX ukQ umU
     wcR uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,weg,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 2) (uiG 2 2) a r
   rw[hval];exact c5
end
section
open u9Q
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation (priority:=high) "X" =>Polynomial.X
attribute [local irreducible] rankKerD localMoment
section
noncomputable def ulZ {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(uc0.base*A6430+(∑ i,missed uc0 f i) +
  (uc0.b+uc0.boost)*(three f).card)-1
def u3c {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (d:K[X][X]) (rho:K[X]):Prop:=
 let S:=uc0.s
 let J:=uc0.J
 let T:=q*uc0.seed
 let H:=mixed q f.F
 let W:=ulZ f+1714*rho.natDegree
 let R:=↥(regularSites f)
 let E:=↥(wfV f)
 (∑ i,Fintype.card (Seeds (primary uc0 f i) S q T)) +
  (∑ i:R,Fintype.card (ubo.TightTests (wja uc0 f i.val) S (missed uc0 f i.val) J q (T+S*H))) +
  Fintype.card (ud2 E S (J+S) T H (fun e=>missed uc0 f e.val)) +
  Fintype.card (uwS 857 J S (T+S*H) rho.natDegree) +
  Fintype.card (GradedSlots wY (W-f.WF) (S-1) q (T-H) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY W S q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary uc0 f i-f.k i) (S-1) q (T-H))) +
  Fintype.card (ud7 E S (J+S) T H (fun e=>missed uc0 f e.val) (fun e=>tailDegree f e.val))
def u3b {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (d:K[X][X]) (rho:K[X]):Prop:=
 ∀ u:Global K wY (ulZ f+2*857*rho.natDegree) uc0.s q (q*uc0.seed),
  (changedOrdinate (shearRatio d) (source q (q*uc0.seed) u)).natDegree<=uc0.J->
  u0J f.F rho 857 uc0.J (q*uc0.seed+uc0.s*mixed q f.F) u=0->
  umZ (rho^(2*857))∣resultant f.F (source q (q*uc0.seed) u) 1 uc0.s
private theorem xDi (q H h:ℕ) (hq:q=1\/q=2) (hi:H<=42*q)
 (room:h+5*q<=H) (a:Profile) (r:ℤ)
 (positive: ∀ c:Fin 3,0<uf6 q (uiF q c) (uiG q c) a r):
 0<uf6 q H h a r:=by
 have p₀:0<uf6 q (5*q) 0 a r:=positive 0
 have p₁:0<uf6 q (42*q) 0 a r:=positive 1
 have p₂:0<uf6 q (42*q) (37*q) a r:=positive 2
 have debtLine:37*(q:ℤ)*uie q H a.counts=
  (42*(q:ℤ)-H)*uie q (5*q) a.counts +
  ((H:ℤ)-5*q-h)*uie q (42*q) a.counts +
  h*uie q (42*q) a.counts:=by
  unfold uie
  push_cast
  simp only[Finset.mul_sum,<- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _;ring
 have eq:37*(q:ℤ)*ukX q H h a=
  (42*(q:ℤ)-H)*ukX q (5*q) 0 a +
  ((H:ℤ)-5*q-h)*ukX q (42*q) 0 a +
  h*ukX q (42*q) (37*q) a:=by
  unfold ukX
  push_cast
  have lhs:=xpz umw q H h (unW a.counts)
   (q*uc0.seed) a.tau 1 0
  have rhs:=xpz umg q H h (unW a.counts-a.wf)
   (q*uc0.seed) a.tau 2 1
  simp only[zero_mul,sub_zero,one_mul] at lhs rhs
  linear_combination lhs-rhs-2*debtLine
 have delta:37*(q:ℤ)*ukQ q H h=
  (42*(q:ℤ)-H)*ukQ q (5*q) 0 +
  ((H:ℤ)-5*q-h)*ukQ q (42*q) 0 +
  h*ukQ q (42*q) (37*q):=by
  unfold ukQ umU
  push_cast;ring
 have eq':37*(q:ℤ)*uf6 q H h a r=
  (42*(q:ℤ)-H)*uf6 q (5*q) 0 a r +
  ((H:ℤ)-5*q-h)*uf6 q (42*q) 0 a r +
  h*uf6 q (42*q) (37*q) a r:=by
  unfold uf6
  linear_combination eq+r*delta
 have qp:0<q:=by omega
 have z₀:0<=42*(q:ℤ)-H:=by omega
 have z₁:0<=(H:ℤ)-5*q-h:=by omega
 have z₂:0<=(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 ·have:=mul_pos e p₀;have:=mul_nonneg z₁ p₁.le;have:=mul_nonneg z₂ p₂.le;omega
 ·have:=mul_nonneg z₀ p₀.le;have:=mul_pos e p₁;have:=mul_nonneg z₂ p₂.le;omega
 ·have:=mul_nonneg z₀ p₀.le;have:=mul_nonneg z₁ p₁.le;have:=mul_pos e p₂;omega
private theorem xx7 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (cap: ∀ i,f.k i<=3):
 (ulZ f:ℤ)=unW (fun c=>wfC f c):=by
 exact Xhk uc0 (by decide) (missed uc0 f) (wfb f) (wfC f) (three f)
  (fun i=>(xO5 uc0 f i (cap i)).2.1) (zgR f (wfL uc0))
  (jXl f cap).2.2.2.2.2.symm
theorem xw1 {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (height:mixed q f.F<=42*q)
 {z:K} {P:K[X]} {Az:Finset I} (native:NativeAt f z P Az)
 (cap: ∀ i,f.k i<=3) (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (rho:K[X]) (pass:uxV (wcQ native d.natDegree) rho.natDegree):
 u3c f d rho:=by
 let p:=uc0
 let H:=mixed q f.F
 let h:=seedDegree d
 let tau:=d.natDegree
 let r:=rho.natDegree
 let W:=ulZ f+1714*r
 let T:=q*p.seed
 let a:=wcQ native tau
 have wEq:(W:ℤ)=unW a.counts+1714*(r:ℤ):=by
  dsimp only[W]
  push_cast
  rw[<- xrg native cap tau,xx7 f cap]
 have aW:a.wf=(f.WF:ℤ):=by simp only[a,wcQ,native.weight]
 have aT:a.tau=(tau:ℤ):=rfl
 have hrooms:f.WF<=W/\1048575*(p.J+p.s)+tau*p.s<=W/\
  1048575*(p.J-4+(p.s-1))+tau*(p.s-1)<=W-f.WF:=by
  have sr:=pass.1
  have cr:=pass.2.1
  rw[<- wEq,aT] at sr
  rw[<- wEq,aW,aT] at cr
  dsimp only[p,uc0] at sr cr ⊢
  omega
 obtain ⟨wle,sr,cr⟩:=hrooms
 have hshape:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hseedRooms:H<=T/\q*(p.J+p.s)+h*p.s<=T+1/\
  q*(p.J-4+(p.s-1))+h*(p.s-1)<=T-H+1:=by
  dsimp only[T,p,uc0,H,h] at *
  rcases hq with rfl | rfl<;>omega
 obtain ⟨hT,ss,cs⟩:=hseedRooms
 have pos:=xDi q H h hq height hshape a r (pass.2.2 q hq)
 have src:=(ufl 1048575 W p.s q T p.J tau h (by decide) sr ss).1
 have cof:=(ufl 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h (by decide) cr cs).2
 have hsrcEq:rectangleDimension 1048575 W p.s q T p.J tau h 1=
  wcR umw W ((q:ℤ)*p.seed) q h tau 1:=by
  change rectangleDimension 1048575 W 1714 q (q*444968525) 6508 tau h 1=
   wcR umw W ((q:ℤ)*444968525) q h tau 1
  have ht:((q*444968525:ℕ):ℤ)=(q:ℤ)*444968525:=by push_cast;rfl
  rw[<- ht]
  exact (ufm 1048575 W 1714 q (q*444968525) 6508 tau h 1 (by decide) (by decide)).trans
   (congrArg (fun m=>wcR m W (q*444968525:ℕ) q h tau 1) jwk)
 have hcofEq:rectangleDimension 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h 2=
  wcR umg ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2:=by
  change rectangleDimension 1048575 (W-f.WF) 1713 q (q*444968525-H) 6504 tau h 2=
   wcR umg ((W:ℤ)-f.WF) ((q:ℤ)*444968525-H) q h tau 2
  have ht:((q*444968525-H:ℕ):ℤ)=(q:ℤ)*444968525-H:=by
   rw[Nat.cast_sub hT,Nat.cast_mul,Nat.cast_ofNat]
  rw[<- Nat.cast_sub wle,<- ht]
  exact (ufm 1048575 (W-f.WF) 1713 q (q*444968525-H) 6504 tau h 2 (by decide) (by decide)).trans
   (congrArg (fun m=>wcR m (W-f.WF:ℕ) (q*444968525-H:ℕ) q h tau 2) xW3)
 rw[hsrcEq] at src
 rw[hcofEq] at cof
 have hprim: ∀ i:I,primary p f i<=5500:=by
  intro i;have hi0:=cap i;unfold uoj.primary missed;dsimp only[p,uc0,Plan.base];interval_cases e0:f.k i<;>split_ifs<;>decide
 have debt:=FnE p f cap H hT (by decide)
  (fun i=>by have:=hprim i;dsimp only[p,uc0] at *;rcases hq with rfl | rfl<;>omega)
  (fun i=>by have:=hprim i;have:=Nat.sub_le (primary p f i) (f.k i);dsimp only[p,uc0] at *;rcases hq with rfl | rfl<;>omega)
 have de:uxv p q H (wfC f)<=uie q H a.counts:=
  le_of_eq ((xB8 q H (wfC f)).trans
   (congrArg (uie q H) (xrg native cap tau)))
 have debt':=le_trans debt de
 let extRows:=Fintype.card (uwS 857 p.J p.s (T+p.s*H) r)
 have eRows:(extRows:ℤ)=(umj:ℤ)*((q:ℤ)*p.seed+(p.s:ℤ)*H+1)*r:=by
  dsimp only[extRows,T,p]
  rw[Fn1,xFN]
  push_cast;rfl
 have hwfEq:wcR umw W ((q:ℤ)*p.seed) q h tau 1 -
  wcR umg ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2 -
  2*uie q H a.counts-2*(extRows:ℤ)=uf6 q H h a r:=by
  unfold uf6 ukX ukQ umU wcR
  rw[wEq,<- aW,<- aT,eRows]
  ring
 have hpos':0 < wcR umw W ((q:ℤ)*p.seed) q h tau 1 -
  wcR umg ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2 -
  2*uie q H a.counts-2*(extRows:ℤ):=hwfEq.symm ▸ pos
 dsimp only[u3c]
 rw[uf2 wY (ulZ f+1714*rho.natDegree-f.WF) (uc0.s-1) q
  (q*uc0.seed-mixed q f.F) (uc0.J-4) d.natDegree (seedDegree d) (by decide:1<wY),
  uf2 wY (ulZ f+1714*rho.natDegree) uc0.s q
   (q*uc0.seed) uc0.J d.natDegree (seedDegree d) (by decide:1<wY)]
 dsimp only[p,T,H,h,tau,r,W,extRows,uc0] at src cof debt' hpos' ⊢
 dsimp only[wY]
 apply Int.ofNat_lt.mp
 simp only[Nat.cast_add]
 linarith only[src,cof,debt',hpos']
end
section
def u3a (u₀ u₁:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=13364/\
  E.card<=2097152*(42*q)+0x2386f26fc10000*q/\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=445040513*q)/\
  ubm Q wY<=14509201903/\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(2160:ℤ)*((Az z).card-(A6430:ℤ))<=339406343)
private theorem jBu {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
 {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (agreement:A6430<=Az.card):
 ulZ f < ∑ i,if i∈Az then 2*primary uc0 f i else 2*missed uc0 f i:=by
 exact VGV f.k (missed uc0 f) Az uc0.base (uc0.b+uc0.boost) A6430
  (uld.upI d) (by decide) agreement
private theorem xX5 (w reg ex3 ex2 ex1 wf c lineSum ordSum gap:ℤ)
 (hwt:w+1394*reg<=
  2*(2160*(A6430:ℤ)+697*reg+115*ex1+206*ex2 +
   697*ex3)-1+1714*(wf-1048574))
 (hord:(2*2160)*c+2*697*ex3+1714*ordSum<=lineSum)
 (charge:gap=wf-1048574-ordSum)
 (hg:gap<=85000) (he:ex2<=285962) (hu:ex1<=330000):
 w-lineSum+2*2160*(c-(A6430:ℤ))<=339406343:=by
 linarith only[hwt,hord,charge,hg,he,hu]
private theorem xFF (a r u e:ℕ)
 (z:a=uc0.b*r+uc0.u*u+uc0.v*e):a=697*r+115*u+206*e:=by
 dsimp only[uc0] at z
 simpa only [Nat.zero_mul,Nat.add_zero] using z
private theorem jin (w reg ex3 ex2 ex1 wf:ℕ) (hwf:wf<=5669874)
 (hev:ex2+3*ex3<=285962) (hv:ex3<=95320) (hu:ex1<=330000)
 (h:w+2*697*reg<=
  2*(2160*1476740+(697*reg+115*ex1+206*ex2)+(697+0)*ex3)-1 +
  1714*(wf-1048574)):w<=14509201903:=by
 have h1:wf-1048574<=4621300:=by omega
 have hx:1<=2*(2160*1476740+(697*reg+115*ex1+206*ex2)+(697+0)*ex3):=by
  exact Nat.succ_le_of_lt (Nat.mul_pos (by decide)
   (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _))
 have hw:=h.trans (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left _ h1))
 have h6:=Nat.add_le_add_right hw 1
 rw[add_right_comm (_-1) _ 1,Nat.sub_add_cancel hx] at h6
 norm_num at h6
 linarith only[h6,hev,hv,hu]
private theorem jrN (w reg ex3 ex2 ex1 wf:ℕ) (hwf:1048574<=wf)
 (h:w+2*697*reg<=
  2*(2160*1476740+(697*reg+115*ex1+206*ex2)+(697+0)*ex3)-1 +
  1714*(wf-1048574)):
 (w:ℤ)+1394*(reg:ℤ)<=
  2*(2160*(1476740:ℤ)+697*(reg:ℤ)+115*(ex1:ℤ)+206*(ex2:ℤ)+697*(ex3:ℤ))-1 +
  1714*((wf:ℤ)-1048574):=by
 have hx:1<=2*(2160*1476740+(697*reg+115*ex1+206*ex2)+(697+0)*ex3):=by
  exact Nat.succ_le_of_lt (Nat.mul_pos (by decide)
   (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _))
 zify [hwf,hx] at h
 linarith only[h]
theorem xA9 {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5669874)
 (height:mixed q f.F<=42*q) (kcap: ∀ i,f.k i<=3)
 (plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)<=529398)
 (deriv:ujF.DerivativeGate f)
 (evCap:ucu.exceptionalCount f+3*(three f).card<=285962)
 (vCap:(three f).card<=95320)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
 (agreement: ∀ t∈S,A6430<=(Az t).card)
 (gap: ∀ t∈S,G_val f.WF f.k (Az t)<85001)
 {z:K} (hz:z∈S) (d:NativeAt f z (P z) (Az z))
 (s:ubh d.D) (mid:d.D.gj 1=0) (mzero:(f.F.coeff 1).coeff 2=0)
 (R T:FractionRing K[X])
 (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2)=
  (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
 (band:(20971520+690*(d.D.n3:ℤ)<=110*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+85*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)))
 (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (stable:tax d.D=den.natDegree)
 (rho:K[X]) (pn:rho≠0) (away: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0)
 (supply:u9X d.D rho.natDegree)
 (bad:Finset K) (badCard:bad.card<=0x2386f26fc10000*q)
 (units: ∀ t∈S,t ∉ bad->IsCoprime rho (((ubu f.F t).coeff 1).eval (P t)))
 (side:d.D.n1<=50000)
 (geo:∀ B:Finset (AlgebraicClosure K),
  (∀ x∈B,(∀ i:I,ucP.ι (BinaryIRSProfile.domain i)≠x)/\
   ((d.D.gj 2).map ucP.ι).eval x=0/\((d.D.gj 0).map ucP.ι).eval x=0)->
  Geo ((d.D.W_F:ℤ)-5242874) d.D.n0 d.D.n1 d.D.n3 (exceptional d.D) B.card)
 (jetFactor:u3b f den rho):
 u3a u₀ u₁ q S P Az:=by
 have dcap: ∀ i,d.D.k i<=3:=fun i=>d.orders.symm ▸ kcap i
 obtain ⟨c0,c1,_,c3⟩:=ueQ d kcap
 have hExEq:ucu.exceptionalCount f=exceptional d.D:=ucu.uss d
 have h3eq:(three f).card=count f.k 3:=rfl
 have hPlaneD:(d.D.W_F-5242874)+2*(d.D.n0+d.D.n1)<=529398:=by
  rw[d.weight,c0,c1];exact plane
 have hEvD:exceptional d.D+3*d.D.n3<=285962:=by
  rw[<- hExEq,c3,<- h3eq];exact evCap
 obtain ⟨B,_,countB,common⟩:=supply
 have hZ:=uqc.uAYB s mid dcap R T normal B common
 have hwD:5242874<=d.D.W_F:=by rw[d.weight];exact wfLo
 have taxB:tax d.D<=rho.natDegree+d.D.n0+finiteOnes d.D+exceptional d.D+d.D.n3+B.card:=countB
 have hDegG2:(d.D.gj 2).natDegree<=d.D.W_F-5242874:=by
  have h:=d.D.uh3 2
  have hw5:(2*((2:Fin 3):ℕ)+1)*wY=5242875:=by decide
  rw[hw5] at h
  have hsub:d.D.W_F+1-5242875=d.D.W_F-5242874:=Nat.succ_sub_succ d.D.W_F 5242874
  exact hsub ▸ h
 have hzt:tax d.D<=d.D.W_F-5242874:=by
  have hden:(denominator (d.D.gj 2)).natDegree<=(d.D.gj 2).natDegree:=by
   obtain ⟨g,gn,_,fact⟩:=udk.u6m (d.D.gj 2) d.D.ucc
   have hdn:denominator (d.D.gj 2)≠0:=fun h=>d.D.ucc (by simpa [h] using fact.symm)
   have hd:=congrArg Polynomial.natDegree fact
   rw[Polynomial.natDegree_mul gn hdn] at hd
   omega
  exact hden.trans hDegG2
 have hpass:uxV (wcQ d den.natDegree) rho.natDegree:=by
  apply xEA (wcQ d den.natDegree) rho.natDegree B.card
  ·exact Int.natCast_nonneg _
  ·simp only[wcQ,d.weight];omega
  ·simp only[wcQ];rw[d.weight];omega
  ·simp only[wcQ];exact Int.natCast_nonneg _
  ·simp only[wcQ];exact Int.natCast_nonneg _
  ·simp only[wcQ];exact Int.natCast_nonneg _
  ·simp only[wcQ];exact Int.natCast_nonneg _
  ·simp only[wcQ];exact Int.natCast_nonneg _
  ·exact Int.natCast_nonneg _
  ·simp only[wcQ];exact_mod_cast u0L d.D
  ·simp only[wcQ];omega
  ·simp only[wcQ,<- stable];rw[d.weight] at hzt ⊢;omega
  ·simp only[wcQ,<- stable];unfold exceptional finiteOnes at taxB;omega
  ·simp only[wcQ]
   have hw:5242874<=d.D.W_F:=by rw[d.weight];exact wfLo
   have h1:((d.D.W_F-5242874:ℕ):ℤ)+2*((d.D.n0:ℤ)+d.D.n1)<=529398:=by
    exact_mod_cast hPlaneD
   rwa [Nat.cast_sub hw] at h1
  ·unfold ujF.DerivativeGate at deriv
   simp only[wcQ,d.weight,c0,c1]
   omega
  ·exact band
  ·simp only[wcQ];unfold exceptional at hEvD;exact_mod_cast hEvD
  ·simpa only [wcQ] using (show (d.D.n1:ℤ)<=50000 from by exact_mod_cast side)
  ·exact geo B common
 have hsurp:=xw1 hq f height d kcap den red rho hpass
 have hH:mixed q f.F<=q*uc0.seed:=
  height.trans (by simpa only [Nat.mul_comm 42 q] using Nat.mul_le_mul_left q (by decide:42<=uc0.seed))
 have hwf:wY-1<=f.WF:=(by decide:wY-1<=5242874).trans wfLo
 obtain ⟨Q,Eold,qn,qd,lossOld,seed,wt,ord,capture⟩:=
  VBn uc0 rfl (by decide) (by decide) (ulZ f) 857
   f mzero den red hH hwf rho pn away jetFactor
   (by rw[show 2*857=1714 by decide];exact hsurp)
 have qd':Q.natDegree<=13364:=qd.trans (by decide:uc0.J+4*uc0.s<=13364)
 let E:=Eold ∪ bad
 have hLoss:E.card<=2097152*(42*q)+0x2386f26fc10000*q:=
  (Finset.card_union_le Eold bad).trans
   (Nat.add_le_add (lossOld.trans (Nat.mul_le_mul_left 2097152 height)) badCard)
 have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree<=445040513*q:=by
  intro j a
  have h2:q*uc0.seed+uc0.s*mixed q f.F<=445040513*q:=by
   change q*444968525+1714*mixed q f.F<=445040513*q;omega
  exact (seed j a).trans h2
 have hEx2Eq:(ex2 f).card=ucu.exceptionalCount f:=by
  have same:ujU d.D=ex2 f:=(uAVg d).2
  rw[<- same,urY]
  exact (ucu.uss d).symm
 have hU:(ex1 f).card<=330000:=by
  have cnt:(ex1 f).card<=count f.k 1:=by
   apply Finset.card_le_card
   intro i hi
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
  rw[<-c1] at cnt
  have space:=(geo B common).1
  have hm:d.D.n1<=320995:=by
   clear*-space hZ hwD
   omega
  exact cnt.trans (hm.trans (by decide))
 have hms:(∑ i,missed uc0 f i)=697*(regular f).card+115*(ex1 f).card+206*(ex2 f).card:=by
  exact xFF _ _ _ _ (Vok uc0 rfl f kcap)
 have hbase3000:uc0.base=2160:=by decide
 have hw1:wY-1=1048574:=by decide
 have hWmax:ubm Q wY<=14509201903:=by
  unfold ulZ at wt
  rw[hms,hbase3000,hw1] at wt
  dsimp only[uc0,A6430] at wt
  have hev':(ex2 f).card+3*(three f).card<=285962:=by rw[hEx2Eq];exact evCap
  exact jin _ _ _ _ _ _ wfHi hev' vCap hU wt
 have hRoot: ∀ t∈S,t ∉ E->BCHKSSubstitutionVanish.triEval Q t (P t)=0:=by
  intro t ht he
  obtain ⟨b⟩:=native t ht
  have pd:(P t).natDegree<=wY:=b.message ▸ b.D.hPdeg
  have eq:evalContact (ubu f.F t) (P t)=0:=by
   rw[<- b.message,<- b.contact]
   unfold ubY.ubN.F
   exact b.D.hFvan
  have fit (i:I):i∈Az t↔(P t).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval t:=by
   rw[udz,<- b.fitSet,b.fullFits,b.message,b.received]
  exact capture t (fun h=>he (Finset.mem_union_left _ h)) (P t) (Az t) pd eq fit
   (units t ht (fun h=>he (Finset.mem_union_right _ h))) (jBu b (agreement t ht))
 have hDef: ∀ t∈S,(ubm Q wY:ℤ) -
  (∑ i∈Az t,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
  2*(2160:ℤ)*((Az t).card-(A6430:ℤ))<=339406343:=by
  intro t ht
  obtain ⟨b⟩:=native t ht
  have hg:G_val f.WF f.k (Az t)<=85000:=by have:=gap t ht;omega
  have hcharge:=uld.uz9 b kcap
  have hord:=Fha uc0 rfl rfl b kcap
   (fun i=>lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) ord
  unfold ulZ at wt
  rw[hms,hbase3000,hw1] at wt
  dsimp only[uc0,A6430] at wt
  have hfl:1048574<=f.WF:=by omega
  have hwtZ:(ubm Q wY:ℤ)+1394*((regular f).card:ℤ)<=
   2*(2160*(A6430:ℤ)+697*((regular f).card:ℤ)+115*((ex1 f).card:ℤ)+206*((ex2 f).card:ℤ) +
    697*((three f).card:ℤ))-1+1714*((f.WF:ℤ)-1048574):=
   jrN _ _ _ _ _ _ hfl wt
  have hE2le:((ex2 f).card:ℤ)<=285962:=by rw[hEx2Eq];omega
  change (2*(2160:ℤ))*((Az t).card:ℤ)+2*(697:ℤ)*((three f).card:ℤ) +
   (1714:ℤ)*_<=_ at hord
  exact xX5 _ _ _ _ _ _ _ _ _ _ hwtZ hord hcharge hg hE2le (by exact_mod_cast hU)
 exact ⟨Q,E,qn,qd',hLoss,hSeed,hWmax,hRoot,hDef⟩
theorem xEg {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5669874)
 (height:mixed q f.F<=42*q)
 (plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)<=529398)
 (deriv:ujF.DerivativeGate f)
 (evCap:ucu.exceptionalCount f+3*(three f).card<=285962)
 (vCap:(three f).card<=95320)
 (geom:ujF.Geometry f)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
 (agreement: ∀ t∈S,A6430<=(Az t).card)
 (gap: ∀ t∈S,G_val f.WF f.k (Az t)<85001)
 {z:K} (hz:z∈S) (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
 (s:ubh d.D) (mid:d.D.gj 1=0) (clean:wjh f z)
 (R T:FractionRing K[X])
 (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2)=
  (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
 (band:(20971520+690*(d.D.n3:ℤ)<=110*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+85*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)))
 (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (stable:tax d.D=den.natDegree)
 (large:1000000<S.card)
 (side:d.D.n1<=50000)
 (geo:∀ B:Finset (AlgebraicClosure K),
  (∀ x∈B,(∀ i:I,ucP.ι (BinaryIRSProfile.domain i)≠x)/\
   ((d.D.gj 2).map ucP.ι).eval x=0/\((d.D.gj 0).map ucP.ι).eval x=0)->
  Geo ((d.D.W_F:ℤ)-5242874) d.D.n0 d.D.n1 d.D.n3 (exceptional d.D) B.card):
 u3a u₀ u₁ q S P Az:=by
 let use (t:K) (ht:t∈S):NativeAt f t (P t) (Az t):=
  if eq:t=z then eq ▸ d else (native t ht).some
 have anchor:use z hz=d:=by simp[use]
 have low':LowRepresentative (use z hz):=anchor.symm ▸ low
 have mid':(use z hz).D.gj 1=0:=anchor.symm ▸ mid
 obtain ⟨z₁,h₁,sep⟩:=Finset.exists_mem_ne (s:=S) (by omega) z
 have big:2*(f.WF-5242874)<S.card:=by omega
 have many:mixed q f.F+(f.WF-5242874)/3<S.card:=by rcases hq with rfl | rfl<;>omega
 obtain ⟨rho,mon,degree,simple,countSup,points⟩:=
  FDs hq S P Az use hz h₁ sep.symm low' geom clean mid' big many den red
 rw[anchor] at degree countSup points
 have mzero:=d.wi3 clean mid
 obtain ⟨bad,price,units⟩:=VdO S P Az use z d mzero rho mon
  (fun x hx=>⟨(points x hx).2.1,(points x hx).2.2.2.1⟩)
 have dmax:=d.D.uh3 2
 change (d.D.gj 2).natDegree<=d.D.W_F+1-5242875 at dmax
 rw[d.weight] at dmax
 have dr:rho.natDegree<=427000:=by omega
 have cm:rho.natDegree*mixed q f.F<=427000*(42*q):=Nat.mul_le_mul dr height
 have reserve:427000*(42*q)<=0x2386f26fc10000*q:=by
  rw[<- Nat.mul_assoc];exact Nat.mul_le_mul_right q (by decide)
 have away: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0:=by
  intro i zeros
  have mapped:(rho.map (algebraMap K (AlgebraicClosure K))).eval
   (algebraMap K (AlgebraicClosure K) (BinaryIRSProfile.domain i))=0:=by
   rw[eval_map_apply,zeros,map_zero]
  exact (points _ mapped).1 i rfl
 have jfac:u3b f den rho:=by
  intro u capU tests
  exact FpO f den red mzero
   (ulZ f+2*857*rho.natDegree) uc0.s (q*uc0.seed) uc0.J 857
   rho mon simple (fun x hx=>(points x hx).2.2) u capU tests
 have kcap: ∀ i,f.k i<=3:=fun i=>d.orders ▸ low.orderCap i
 exact xA9 hq f wfLo wfHi height kcap plane deriv evCap vCap S P Az
  native agreement gap hz d s mid mzero R T normal band den red stable rho mon.ne_zero away
  countSup bad (price.trans (cm.trans reserve)) units side geo jfac
end
end
end
end ProximityPrize.SubmissionBinaryLower.uAQcLow
end UnitZ45OuterExteriorJetCap1_6430
section UnitZ45OuterExteriorJetCap1_6430
namespace ProximityPrize.SubmissionBinaryLower.uAQcHigh
abbrev Geo:=ProximityPrize.SubmissionBinaryLower.uAQcMid.Geo
section
open udR ucF
open udH (diagonalTop)
set_option maxHeartbeats 1500000
noncomputable def umw:Fin 8->ℕ:=![19545300,128143871700,839964554,0x1dd5f63312c991c,0x3c0fa2515bfaf53404,0x95cf22ad14de09e1,10294815381136,720059430090]
private theorem xy9:
 affineMoments 1048575 1714 11399 1715=![1471470,1681399720,0,1763072870699140,0x1f758b1cdb0e82f7,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem xCF:
 affineMoments 1048575 1714 11399 11399=![18074688,110540400958,0,0x19bcb6d552dedc6,0x3011cfe6381d5807c9,0,0,0]:=by
 apply udB 1048575 1714 11399 1715 4842 0 1714 0 1715 0 0 (by decide) _ _ xy9
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem xStep:
 affineMoments 1048575 1714 11399 11400=![18076402,110559938844,0,0x19bde0f51cd675f,0x30150d910fbe577378,0,0,0]:=by
 rw[show (11400:ℕ)=11399+1 by decide,momentsNext,xCF]
 decide +kernel
theorem jwk:
 affineMoments 1048575 1714 11399 13114=umw:=by
 apply udB 1048575 1714 11399 11400 857 1 1714 2 1712 2 (-2) (by decide) _ _ xStep
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
noncomputable def umg:Fin 8->ℕ:=![19527046,127975376298,838495656,0x1dcbeb2aa1b3f54,0x3bf5b87d7c20385834,0x957e03181cdd6a14,10273038970000,718380969880]
private theorem xHy:
 affineMoments 1048575 1713 11395 1714=![1469755,1678460210,0,1759990575470645,0x1f62c633fcc48209,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem xDx:
 affineMoments 1048575 1713 11395 11396=![18059862,110418318962,0,0x19b570030f526ac,0x3000efbd3d789f7028,0,0,0]:=by
 apply udB 1048575 1713 11395 1714 4841 0 1713 0 1714 0 0 (by decide) _ _ xHy
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem xJf:
 affineMoments 1048575 1713 11395 13108=![19527046,127975376298,838495656,0x1dcbeb2aa1b3f54,0x3bf5b87d7c20385834,0x957e03181cdd6a14,10273038970000,718380969880]:=by
 apply udB 1048575 1713 11395 11396 856 1 1712 2 1712 2 (-2) (by decide) _ _ xDx
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem xW3:
 affineMoments 1048575 1713 11395 13109=umg:=by
 rw[show (13109:ℕ)=13108+1 by decide,momentsNext,xJf]
 decide +kernel
theorem jb1 (t n₀ n₁ v E z r B F:ℤ) (hf:0<=F) (hle:F<=n₁)
 (h₀:0<=n₀) (h₁:0<=n₁) (hv:0<=v) (hE:0<=E) (hr:0<=r) (hb:0<=B)
 (upper:t<=427000) (hzt:z<=t) (supply:z<=r+n₀+v+E+F+B)
 (hplane:t+2*(n₀+n₁)<=529398)
 (hderiv:1000*t+1360*(n₀+n₁)<334037001+1053*v)
 (hEv:E+3*v<=285962)
 (hMode:100000<=n₁)
 (geo:Geo t n₀ n₁ v E B)
 (band:(20971520+690*v<=110*n₀+175*n₁+85*(8*t+12*n₀+7*n₁-2097176)))
 (cost:2097176+16*v+E+4*B<=8*t+12*n₀+7*n₁):
 0 < -0xa39f0a50ec8fcc5580+0x24332734731704*t+0x5946e80c0a697e*n₀+0x2ca1d4e044183a*n₁-0x29d240c7762b9e*v+441576771818302*E-766472808360908*z+765218991229264*r+139674270815170*F/\
 0 < -0xa3a001bd492725e672+0x24332709629aa6*t+0x5946f8698e39c2*n₀+0x2ca1e572e439d8*n₁-0x29d1e73fc61fa4*v+441479101924334*E-766503832700180*z+764566221764596*r+139538959800520*F/\
 0 < -0xa3a16a3856707096b9+0x24331fd030c15e*t+0x5947092a9be4fa*n₀+0x2ca1f633f1e510*n₁-0x29d1e73fc61fa4*v+441536929500798*E-766441729672410*z+764473067191232*r+139527546463060*F/\
 0 < -0x1473e149c967341c72e+0x48664e67bc3882*t+0xb28dd01535fe1e*n₀+0x5943a9bf18d368*n₁-0x53a4818d941ce6*v+883153542790304*E-1532945615252918*z+1530437980991344*r+279348541362590*F/\
 0 < -0x1474003754fa1f4e912+0x48664e119b3fc6*t+0xb28df0d03d9ea6*n₀+0x5943cae45916a4*n₁-0x53a3ce7e3404f2*v+882958203002368*E-1533007663931462*z+1529132442062008*r+279077919333290*F/\
 0 < -0x14742d46b6a348a49a0+0x48663f9f378d36*t+0xb28e125258f516*n₀+0x5943ec66746d14*n₁-0x53a3ce7e3404f2*v+883073858155296*E-1532883457875922*z+1528946132915280*r+279055092658370*F:=by
 obtain ⟨sp,alt⟩:=geo
 rcases alt with g|g|g|g
 ·refine ⟨?_,?_,?_,?_,?_,?_⟩<;>linarith only[h₀,hE,hb,hle,hzt,supply,cost,hMode,g]
 ·refine ⟨?_,?_,?_,?_,?_,?_⟩
  ·linarith only[h₀,hv,hb,hle,hzt,supply,cost,hMode,g]
  ·linarith only[h₀,hv,hb,hle,hzt,supply,cost,hMode,g]
  ·linarith only[h₀,hv,hE,hb,hle,hzt,supply,cost,g]
  ·linarith only[h₀,hv,hb,hle,hzt,supply,cost,hMode,g]
  ·linarith only[h₀,hv,hb,hle,hzt,supply,cost,hMode,g]
  ·linarith only[h₀,hv,hE,hb,hle,hzt,supply,cost,g]
 ·exfalso;linarith only[h₀,hv,hE,hb,sp,hMode,g]
 ·exfalso;linarith only[h₀,hv,hE,hb,sp,hMode,g]
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N Ndom)
open ubi ubw ucq ucZ ueS
open uck ucz ucK ujb udC ueF
open udD (G_val)
open ubY ubY.ubN ubY.ubh
open ucb ubQ ujV uoj
open udR uda ucF uby
open udH (diagonalTop)
open udj (regular three)
open ucg (count ueQ)
open ucB (planeMap planeValue)
open ubx (linePow udz)
open udo (CapWitness)
open uzs
open ueX (A6430)
open BetaKernel.Table.ZeroMiddle (tax exceptional finiteOnes u0L)
open ucV ucT.Weighted
section
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation (priority:=high) "X" =>Polynomial.X
noncomputable abbrev uc0:Plan:=⟨4604,1714,662,11399,0,521813217,0,105,130,0⟩
def u7Y (q:ℕ):CapWitness:=
 ⟨true,1105,10626604024,119,114,428051,11359475957,(if q=1 then 21983982829 else 38289313942),0,0⟩
theorem jiv (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 3942 18255 19759030559 289340119 q (521885205*q)
  (0x52480a16394a8000*q) (u7Y q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
def uiF (q:ℕ) (c:Fin 3):ℕ:=![5*q,42*q,42*q] c
def uiG (q:ℕ) (c:Fin 3):ℕ:=![0,0,37*q] c
private theorem xQr:
 rankKerD 3941 1713=21672158080/\localMoment 3941 1713=70285862040577:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem xNp:
 rankKerD 3942 1713=21684199273/\localMoment 3942 1713=70339103399812:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem xOQ:
 rankKerD 3942 1714=21694454032/\localMoment 3942 1714=70380785364428:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem xVg:
 rankKerD 4046 1713=22955194765/\localMoment 4046 1713=76025010446372:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem xPD:
 rankKerD 4047 1714=22978509532/\localMoment 4047 1714=76126159271393:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem xSO:
 rankKerD 4070 1713=23253765289/\localMoment 4070 1713=77379457354116:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem xOf:
 rankKerD 4072 1714=23289809157/\localMoment 4072 1714=77538909039468:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem xUO:
 rankKerD 4601 1713=30364615150/\localMoment 4601 1713=111627790342317:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem xSS:
 rankKerD 4602 1713=30378918163/\localMoment 4602 1713=111700354429812:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem xVm:
 rankKerD 4604 1714=30422312675/\localMoment 4604 1714=111911482982140:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
noncomputable def ukW (c:Fin 6):ℤ × ℤ × ℤ:=![(10254759,21684199273,-41681964616),(22295952,21672158080,-94923323851),(23314767,22955194765,-101148825021),(43394512,30378918163,-211128552328),(36043868,23253765289,-159451685352),(57697525,30364615150,-283692639823)] c
def ukY:Fin 6->ℤ:=![0,0,0,3023354,0,0]
def ukw:Fin 6->ℤ:=![0,0,763980,0,239720,0]
def ukx:Fin 6->ℤ:=![0,0,2595830370,0,3238656590,0]
def umj:ℕ:=14910086
theorem xFN:
 (∑ i:Fin 857,(uc0.J+3*uc0.s+2*i.val+1))=umj:=by
 have total (a:ℕ):(∑ i:Fin 857,(a+2*i.val+1))=857*(a+1)+2*(857*856/2):=by
  have eq (i:Fin 857):a+2*i.val+1=(a+1)+2*i.val:=by omega
  simp only[eq,Finset.sum_add_distrib,<- Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul]
  rw[Finset.sum_fin_eq_sum_range]
  have cutEq:(∑ i∈Finset.range 857,if h:i<857 then (⟨i,h⟩:Fin 857).val else 0)=
   ∑ i∈Finset.range 857,i:=by
   apply Finset.sum_congr rfl
   intro i hi
   simp[Finset.mem_range.mp hi]
  rw[cutEq,Finset.sum_range_id]
  omega
 rw[total]
 decide
private theorem uxM (n:ℕ) (a b c:ℤ):
 6*(∑ i∈Finset.range n,(a+b*(i:ℤ)+c*(i:ℤ)*(i:ℤ)))=
  6*(n:ℤ)*a+3*(n:ℤ)*((n:ℤ)-1)*b +
   (n:ℤ)*((n:ℤ)-1)*(2*(n:ℤ)-1)*c:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Finset.sum_range_succ,mul_add,ih]
  push_cast
  ring
private theorem u81 (s J T H depth d:ℕ):
 usa s J T H depth d=
  (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*d))*((T:ℤ)+1) +
  (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*(d*i+J+5*i+1)))*(H:ℤ):=by
 unfold usa
 rw[Finset.sum_mul,Finset.sum_mul,<- Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i _
 ring
private theorem jr6:
 (∑ i∈Finset.range 130,(((((1714:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ))))=239720:=by
 have h:=uxM 130 1715 2 0
 have eq:(∑ i∈Finset.range 130,(((((1714:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ))))=
  ∑ i∈Finset.range 130,((1715:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw[eq]
 generalize (∑ i∈Finset.range 130,((1715:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem xW6:
 (∑ i∈Finset.range 130,
  (((((1714:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((11399+1714:ℕ):ℤ)+5*i+1))))=
  3238656590:=by
 have h:=uxM 130 22490510 36518 12
 have eq:(∑ i∈Finset.range 130,
  (((((1714:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((11399+1714:ℕ):ℤ)+5*i+1))))=
  ∑ i∈Finset.range 130,((22490510:ℤ)+(36518:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw[eq]
 generalize (∑ i∈Finset.range 130,((22490510:ℤ)+(36518:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem jwt:
 (∑ i∈Finset.range 105,(((((1714:ℕ):ℤ)+2*i+1)*((4:ℕ):ℤ))))=763980:=by
 have h:=uxM 105 6860 8 0
 have eq:(∑ i∈Finset.range 105,(((((1714:ℕ):ℤ)+2*i+1)*((4:ℕ):ℤ))))=
  ∑ i∈Finset.range 105,((6860:ℤ)+8*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw[eq]
 generalize (∑ i∈Finset.range 105,((6860:ℤ)+8*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem jHy:
 (∑ i∈Finset.range 105,
  (((((1714:ℕ):ℤ)+2*i+1)*(((4:ℕ):ℤ)*i+((11399+1714:ℕ):ℤ)+5*i+1))))=
  2595830370:=by
 have h:=uxM 105 22490510 41663 18
 have eq:(∑ i∈Finset.range 105,
  (((((1714:ℕ):ℤ)+2*i+1)*(((4:ℕ):ℤ)*i+((11399+1714:ℕ):ℤ)+5*i+1))))=
  ∑ i∈Finset.range 105,((22490510:ℤ)+(41663:ℤ)*(i:ℤ)+18*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw[eq]
 generalize (∑ i∈Finset.range 105,((22490510:ℤ)+(41663:ℤ)*(i:ℤ)+18*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
noncomputable def weg:Fin 6->ℤ:=![0,0,0,48240657277,0,0]
def uie (q H:ℕ) (n:Fin 6->ℤ):ℤ:=
 let T:ℤ:=q*uc0.seed
 ∑ c,n c*((ukW c).1*(T+1)+(ukW c).2.1*H+(ukW c).2.2*q +
  ukY c*(T+(uc0.s:ℤ)*H+1)-weg c*q +
  ukw c*(T+1)+ukx c*H)
theorem xB8 (q H:ℕ) (n:Fin 6->ℕ):
 uxv uc0 q H n=uie q H (fun c=>n c):=by
 unfold uxv uie
 apply Finset.sum_congr rfl
 intro c _
 have hp:wi4 uc0 q H c=
  (ukW c).1*(q*uc0.seed+1) +
  (ukW c).2.1*H+(ukW c).2.2*q:=by
  fin_cases c <;>
   norm_num[wi4,ukW,uc0,Plan.base,wrR,wiL,wfL,
    xQr.1,xQr.2,
    xNp.1,xNp.2,
    xOQ.1,xOQ.2,
    xVg.1,xVg.2,
    xPD.1,xPD.2,
    xSO.1,xSO.2,
    xOf.1,xOf.2,
    xUO.1,xUO.2,
    xSS.1,xSS.2,
    xVm.1,xVm.2] <;>
   ring
 have hr:weF uc0 q H c=
  ukY c*(q*uc0.seed+(uc0.s:ℤ)*H+1)-weg c*q:=by
  fin_cases c
  ·simp[weF,weg,ukY,ubo.TightTests,ubo.Slice]
  ·simp[weF,weg,ukY,ubo.TightTests,ubo.Slice,Plan.base,wiL,wfL]
   exact Fintype.card_eq_zero_iff.mpr ⟨fun a =>Fin.elim0 a.1.1⟩
  ·simp[weF,weg,ukY,ubo.TightTests,ubo.Slice]
  ·change (Fintype.card (ubo.TightTests 4604 1714 662 11399 q
    (q*521813217+1714*H)):ℤ)=3023354*((q:ℤ)*521813217+1714*H+1)-48240657277*q
   have ct:=ubo.uvV 4604 1714 662 11399 q (q*521813217+1714*H) (by decide) (by decide) (by omega)
   rw[show ubo.usd 4604 1714 662 11399=289443943662 by decide] at ct
   generalize Fintype.card (ubo.TightTests 4604 1714 662 11399 q (q*521813217+1714*H))=nn at ct ⊢
   clear*-ct
   zify at ct
   norm_num at ct ⊢
   linarith only[ct]
  ·simp[weF,weg,ukY,ubo.TightTests,ubo.Slice]
  ·simp[weF,weg,ukY,ubo.TightTests,ubo.Slice]
 have ht:unv uc0 q H c=
  ukw c*(q*uc0.seed+1)+ukx c*H:=by
  fin_cases c
  ·simp[unv,ukw,ukx]
  ·simp[unv,ukw,ukx]
  ·change usa 1714 (11399+1714) (q*521813217) H 105 4=
    763980*((q:ℤ)*521813217+1)+2595830370*H
   rw[u81,jwt,jHy]
   push_cast;ring
  ·simp[unv,ukw,ukx]
  ·change usa 1714 (11399+1714) (q*521813217) H 130 1=
    239720*((q:ℤ)*521813217+1)+3238656590*H
   rw[u81,jr6,xW6]
   push_cast;ring
  ·simp[unv,ukw,ukx]
 rw[hp,hr,ht]
 ring
def unW (n:Fin 6->ℤ):ℤ:=
 2*((uc0.base:ℤ)*A6430+(∑ c,n c*wfL uc0 c) +
  ((uc0.b:ℤ)+uc0.boost)*n 5)-1
def ukX (q H h:ℕ) (a:Profile):ℤ:=
 let W:=unW a.counts
 let T:ℤ:=q*uc0.seed
 wcR umw W T q h a.tau 1 -
  wcR umg (W-a.wf) (T-H) q h a.tau 2 -
  2*uie q H a.counts
def ukQ (q H h:ℕ):ℤ:=
 let T:ℤ:=q*uc0.seed
 1714*(umU umw T q h -
  umU umg (T-H) q h) -
 2*(umj:ℤ)*(T+(uc0.s:ℤ)*H+1)
def uf6 (q H h:ℕ) (a:Profile) (r:ℤ):ℤ:=
 ukX q H h a+ukQ q H h*r
def uxV (a:Profile) (r:ℤ):Prop:=
 let W:=unW a.counts+1714*r
 1048575*((uc0.J:ℤ)+uc0.s)+a.tau*uc0.s<=W/\
 1048575*((uc0.J:ℤ)+uc0.s-5)+a.tau*(uc0.s-1)<=W-a.wf/\
 ∀ q:ℕ,q=1\/q=2->∀ c:Fin 3,
  0<uf6 q (uiF q c) (uiG q c) a r
theorem xEA (a:Profile) (r B:ℤ) (hb:0<=B) (upper:a.wf<=5669874)
 (ht:0<=a.wf-5242874) (hn0:0<=a.n0) (hn1:0<=a.n1) (hv:0<=a.n3)
 (hE:0<=a.e2) (_hf:0<=a.e1) (hr:0<=r) (hfle:a.e1<=a.n1)
 (hZ:2097176+16*a.n3+a.e2+4*B<=8*(a.wf-5242874)+12*a.n0+7*a.n1)
 (hzt:a.tau<=a.wf-5242874)
 (hzsup:a.tau<=r+a.n0+a.n3+a.e2+a.e1+B)
 (hplane:(a.wf-5242874)+2*(a.n0+a.n1)<=529398)
 (hderiv:1000*(a.wf-5242874)+1360*(a.n0+a.n1)<334037001+1053*a.n3)
 (band:(20971520+690*a.n3<=110*a.n0+175*a.n1+85*(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176)))
 (hEv:a.e2+3*a.n3<=285962)
 (hMode:100000<=a.n1)
 (geo:Geo (a.wf-5242874) a.n0 a.n1 a.n3 a.e2 B):
 uxV a r:=by
 set t:ℤ:=a.wf-5242874
 have hwf:a.wf=t+5242874:=by dsimp[t];omega
 have hWexp:unW a.counts=
  14419247407-1324*(a.n0+a.n1)-1064*a.e2+210*a.e1:=by
  unfold unW Profile.counts uc0 Plan.base wfL A6430
  rw[Fin.sum_univ_six]
  simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
  ring
 refine ⟨?_,?_,?_⟩
 ·
  dsimp only
  rw[hWexp]
  change 1048575*((11399:ℤ)+1714)+a.tau*1714<=_
  obtain ⟨sp,alt⟩:=geo
  rcases alt with g|g|g|g<;>omega
 ·
  dsimp only
  rw[hWexp,hwf]
  change 1048575*((11399:ℤ)+1714-5)+a.tau*(1714-1)<=_
  obtain ⟨sp,alt⟩:=geo
  rcases alt with g|g|g|g<;>omega
 ·have all:=jb1 t a.n0 a.n1 a.n3 a.e2 a.tau r B a.e1 _hf hfle hn0 hn1 hv hE hr hb
   (by omega) hzt (by omega) hplane hderiv hEv hMode geo band hZ
  obtain ⟨c0,c1,c2,c3,c4,c5⟩:=all
  intro q hq c
  rcases hq with rfl | rfl<;>fin_cases c
  ·have hval:uf6 1 (uiF 1 0) (uiG 1 0) a r=
    -0xa39f0a50ec8fcc5580+0x24332734731704*t+0x5946e80c0a697e*a.n0+0x2ca1d4e044183a*a.n1-0x29d240c7762b9e*a.n3+441576771818302*a.e2-766472808360908*a.tau+765218991229264*r+139674270815170*a.e1:=by
    unfold uf6 ukX ukQ umU
     wcR uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,weg,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 0) (uiG 1 0) a r
   rw[hval];exact c0
  ·have hval:uf6 1 (uiF 1 1) (uiG 1 1) a r=
    -0xa3a001bd492725e672+0x24332709629aa6*t+0x5946f8698e39c2*a.n0+0x2ca1e572e439d8*a.n1-0x29d1e73fc61fa4*a.n3+441479101924334*a.e2-766503832700180*a.tau+764566221764596*r+139538959800520*a.e1:=by
    unfold uf6 ukX ukQ umU
     wcR uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,weg,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 1) (uiG 1 1) a r
   rw[hval];exact c1
  ·have hval:uf6 1 (uiF 1 2) (uiG 1 2) a r=
    -0xa3a16a3856707096b9+0x24331fd030c15e*t+0x5947092a9be4fa*a.n0+0x2ca1f633f1e510*a.n1-0x29d1e73fc61fa4*a.n3+441536929500798*a.e2-766441729672410*a.tau+764473067191232*r+139527546463060*a.e1:=by
    unfold uf6 ukX ukQ umU
     wcR uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,weg,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 2) (uiG 1 2) a r
   rw[hval];exact c2
  ·have hval:uf6 2 (uiF 2 0) (uiG 2 0) a r=
    -0x1473e149c967341c72e+0x48664e67bc3882*t+0xb28dd01535fe1e*a.n0+0x5943a9bf18d368*a.n1-0x53a4818d941ce6*a.n3+883153542790304*a.e2-1532945615252918*a.tau+1530437980991344*r+279348541362590*a.e1:=by
    unfold uf6 ukX ukQ umU
     wcR uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,weg,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 0) (uiG 2 0) a r
   rw[hval];exact c3
  ·have hval:uf6 2 (uiF 2 1) (uiG 2 1) a r=
    -0x1474003754fa1f4e912+0x48664e119b3fc6*t+0xb28df0d03d9ea6*a.n0+0x5943cae45916a4*a.n1-0x53a3ce7e3404f2*a.n3+882958203002368*a.e2-1533007663931462*a.tau+1529132442062008*r+279077919333290*a.e1:=by
    unfold uf6 ukX ukQ umU
     wcR uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,weg,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 1) (uiG 2 1) a r
   rw[hval];exact c4
  ·have hval:uf6 2 (uiF 2 2) (uiG 2 2) a r=
    -0x14742d46b6a348a49a0+0x48663f9f378d36*t+0xb28e125258f516*a.n0+0x5943ec66746d14*a.n1-0x53a3ce7e3404f2*a.n3+883073858155296*a.e2-1532883457875922*a.tau+1528946132915280*r+279055092658370*a.e1:=by
    unfold uf6 ukX ukQ umU
     wcR uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,weg,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 2) (uiG 2 2) a r
   rw[hval];exact c5
end
section
open u9Q
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation (priority:=high) "X" =>Polynomial.X
attribute [local irreducible] rankKerD localMoment
section
noncomputable def ulZ {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(uc0.base*A6430+(∑ i,missed uc0 f i) +
  (uc0.b+uc0.boost)*(three f).card)-1
def u3c {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (d:K[X][X]) (rho:K[X]):Prop:=
 let S:=uc0.s
 let J:=uc0.J
 let T:=q*uc0.seed
 let H:=mixed q f.F
 let W:=ulZ f+1714*rho.natDegree
 let R:=↥(regularSites f)
 let E:=↥(wfV f)
 (∑ i,Fintype.card (Seeds (primary uc0 f i) S q T)) +
  (∑ i:R,Fintype.card (ubo.TightTests (wja uc0 f i.val) S (missed uc0 f i.val) J q (T+S*H))) +
  Fintype.card (ud2 E S (J+S) T H (fun e=>missed uc0 f e.val)) +
  Fintype.card (uwS 857 J S (T+S*H) rho.natDegree) +
  Fintype.card (GradedSlots wY (W-f.WF) (S-1) q (T-H) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY W S q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary uc0 f i-f.k i) (S-1) q (T-H))) +
  Fintype.card (ud7 E S (J+S) T H (fun e=>missed uc0 f e.val) (fun e=>tailDegree f e.val))
def u3b {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (d:K[X][X]) (rho:K[X]):Prop:=
 ∀ u:Global K wY (ulZ f+2*857*rho.natDegree) uc0.s q (q*uc0.seed),
  (changedOrdinate (shearRatio d) (source q (q*uc0.seed) u)).natDegree<=uc0.J->
  u0J f.F rho 857 uc0.J (q*uc0.seed+uc0.s*mixed q f.F) u=0->
  umZ (rho^(2*857))∣resultant f.F (source q (q*uc0.seed) u) 1 uc0.s
private theorem xDi (q H h:ℕ) (hq:q=1\/q=2) (hi:H<=42*q)
 (room:h+5*q<=H) (a:Profile) (r:ℤ)
 (positive: ∀ c:Fin 3,0<uf6 q (uiF q c) (uiG q c) a r):
 0<uf6 q H h a r:=by
 have p₀:0<uf6 q (5*q) 0 a r:=positive 0
 have p₁:0<uf6 q (42*q) 0 a r:=positive 1
 have p₂:0<uf6 q (42*q) (37*q) a r:=positive 2
 have debtLine:37*(q:ℤ)*uie q H a.counts=
  (42*(q:ℤ)-H)*uie q (5*q) a.counts +
  ((H:ℤ)-5*q-h)*uie q (42*q) a.counts +
  h*uie q (42*q) a.counts:=by
  unfold uie
  push_cast
  simp only[Finset.mul_sum,<- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _;ring
 have eq:37*(q:ℤ)*ukX q H h a=
  (42*(q:ℤ)-H)*ukX q (5*q) 0 a +
  ((H:ℤ)-5*q-h)*ukX q (42*q) 0 a +
  h*ukX q (42*q) (37*q) a:=by
  unfold ukX
  push_cast
  have lhs:=xpz umw q H h (unW a.counts)
   (q*uc0.seed) a.tau 1 0
  have rhs:=xpz umg q H h (unW a.counts-a.wf)
   (q*uc0.seed) a.tau 2 1
  simp only[zero_mul,sub_zero,one_mul] at lhs rhs
  linear_combination lhs-rhs-2*debtLine
 have delta:37*(q:ℤ)*ukQ q H h=
  (42*(q:ℤ)-H)*ukQ q (5*q) 0 +
  ((H:ℤ)-5*q-h)*ukQ q (42*q) 0 +
  h*ukQ q (42*q) (37*q):=by
  unfold ukQ umU
  push_cast;ring
 have eq':37*(q:ℤ)*uf6 q H h a r=
  (42*(q:ℤ)-H)*uf6 q (5*q) 0 a r +
  ((H:ℤ)-5*q-h)*uf6 q (42*q) 0 a r +
  h*uf6 q (42*q) (37*q) a r:=by
  unfold uf6
  linear_combination eq+r*delta
 have qp:0<q:=by omega
 have z₀:0<=42*(q:ℤ)-H:=by omega
 have z₁:0<=(H:ℤ)-5*q-h:=by omega
 have z₂:0<=(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 ·have:=mul_pos e p₀;have:=mul_nonneg z₁ p₁.le;have:=mul_nonneg z₂ p₂.le;omega
 ·have:=mul_nonneg z₀ p₀.le;have:=mul_pos e p₁;have:=mul_nonneg z₂ p₂.le;omega
 ·have:=mul_nonneg z₀ p₀.le;have:=mul_nonneg z₁ p₁.le;have:=mul_pos e p₂;omega
private theorem xx7 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (cap: ∀ i,f.k i<=3):
 (ulZ f:ℤ)=unW (fun c=>wfC f c):=by
 exact Xhk uc0 (by decide) (missed uc0 f) (wfb f) (wfC f) (three f)
  (fun i=>(xO5 uc0 f i (cap i)).2.1) (zgR f (wfL uc0))
  (jXl f cap).2.2.2.2.2.symm
theorem xw1 {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (height:mixed q f.F<=42*q)
 {z:K} {P:K[X]} {Az:Finset I} (native:NativeAt f z P Az)
 (cap: ∀ i,f.k i<=3) (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (rho:K[X]) (pass:uxV (wcQ native d.natDegree) rho.natDegree):
 u3c f d rho:=by
 let p:=uc0
 let H:=mixed q f.F
 let h:=seedDegree d
 let tau:=d.natDegree
 let r:=rho.natDegree
 let W:=ulZ f+1714*r
 let T:=q*p.seed
 let a:=wcQ native tau
 have wEq:(W:ℤ)=unW a.counts+1714*(r:ℤ):=by
  dsimp only[W]
  push_cast
  rw[<- xrg native cap tau,xx7 f cap]
 have aW:a.wf=(f.WF:ℤ):=by simp only[a,wcQ,native.weight]
 have aT:a.tau=(tau:ℤ):=rfl
 have hrooms:f.WF<=W/\1048575*(p.J+p.s)+tau*p.s<=W/\
  1048575*(p.J-4+(p.s-1))+tau*(p.s-1)<=W-f.WF:=by
  have sr:=pass.1
  have cr:=pass.2.1
  rw[<- wEq,aT] at sr
  rw[<- wEq,aW,aT] at cr
  dsimp only[p,uc0] at sr cr ⊢
  omega
 obtain ⟨wle,sr,cr⟩:=hrooms
 have hshape:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hseedRooms:H<=T/\q*(p.J+p.s)+h*p.s<=T+1/\
  q*(p.J-4+(p.s-1))+h*(p.s-1)<=T-H+1:=by
  dsimp only[T,p,uc0,H,h] at *
  rcases hq with rfl | rfl<;>omega
 obtain ⟨hT,ss,cs⟩:=hseedRooms
 have pos:=xDi q H h hq height hshape a r (pass.2.2 q hq)
 have src:=(ufl 1048575 W p.s q T p.J tau h (by decide) sr ss).1
 have cof:=(ufl 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h (by decide) cr cs).2
 have hsrcEq:rectangleDimension 1048575 W p.s q T p.J tau h 1=
  wcR umw W ((q:ℤ)*p.seed) q h tau 1:=by
  change rectangleDimension 1048575 W 1714 q (q*521813217) 11399 tau h 1=
   wcR umw W ((q:ℤ)*521813217) q h tau 1
  have ht:((q*521813217:ℕ):ℤ)=(q:ℤ)*521813217:=by push_cast;rfl
  rw[<- ht]
  exact (ufm 1048575 W 1714 q (q*521813217) 11399 tau h 1 (by decide) (by decide)).trans
   (congrArg (fun m=>wcR m W (q*521813217:ℕ) q h tau 1) jwk)
 have hcofEq:rectangleDimension 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h 2=
  wcR umg ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2:=by
  change rectangleDimension 1048575 (W-f.WF) 1713 q (q*521813217-H) 11395 tau h 2=
   wcR umg ((W:ℤ)-f.WF) ((q:ℤ)*521813217-H) q h tau 2
  have ht:((q*521813217-H:ℕ):ℤ)=(q:ℤ)*521813217-H:=by
   rw[Nat.cast_sub hT,Nat.cast_mul,Nat.cast_ofNat]
  rw[<- Nat.cast_sub wle,<- ht]
  exact (ufm 1048575 (W-f.WF) 1713 q (q*521813217-H) 11395 tau h 2 (by decide) (by decide)).trans
   (congrArg (fun m=>wcR m (W-f.WF:ℕ) (q*521813217-H:ℕ) q h tau 2) xW3)
 rw[hsrcEq] at src
 rw[hcofEq] at cof
 have hprim: ∀ i:I,primary p f i<=5500:=by
  intro i;have hi0:=cap i;unfold uoj.primary missed;dsimp only[p,uc0,Plan.base];interval_cases e0:f.k i<;>split_ifs<;>decide
 have debt:=FnE p f cap H hT (by decide)
  (fun i=>by have:=hprim i;dsimp only[p,uc0] at *;rcases hq with rfl | rfl<;>omega)
  (fun i=>by have:=hprim i;have:=Nat.sub_le (primary p f i) (f.k i);dsimp only[p,uc0] at *;rcases hq with rfl | rfl<;>omega)
 have de:uxv p q H (wfC f)<=uie q H a.counts:=
  le_of_eq ((xB8 q H (wfC f)).trans
   (congrArg (uie q H) (xrg native cap tau)))
 have debt':=le_trans debt de
 let extRows:=Fintype.card (uwS 857 p.J p.s (T+p.s*H) r)
 have eRows:(extRows:ℤ)=(umj:ℤ)*((q:ℤ)*p.seed+(p.s:ℤ)*H+1)*r:=by
  dsimp only[extRows,T,p]
  rw[Fn1,xFN]
  push_cast;rfl
 have hwfEq:wcR umw W ((q:ℤ)*p.seed) q h tau 1 -
  wcR umg ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2 -
  2*uie q H a.counts-2*(extRows:ℤ)=uf6 q H h a r:=by
  unfold uf6 ukX ukQ umU wcR
  rw[wEq,<- aW,<- aT,eRows]
  ring
 have hpos':0 < wcR umw W ((q:ℤ)*p.seed) q h tau 1 -
  wcR umg ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2 -
  2*uie q H a.counts-2*(extRows:ℤ):=hwfEq.symm ▸ pos
 dsimp only[u3c]
 rw[uf2 wY (ulZ f+1714*rho.natDegree-f.WF) (uc0.s-1) q
  (q*uc0.seed-mixed q f.F) (uc0.J-4) d.natDegree (seedDegree d) (by decide:1<wY),
  uf2 wY (ulZ f+1714*rho.natDegree) uc0.s q
   (q*uc0.seed) uc0.J d.natDegree (seedDegree d) (by decide:1<wY)]
 dsimp only[p,T,H,h,tau,r,W,extRows,uc0] at src cof debt' hpos' ⊢
 dsimp only[wY]
 apply Int.ofNat_lt.mp
 simp only[Nat.cast_add]
 linarith only[src,cof,debt',hpos']
end
section
def u3a (u₀ u₁:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=18255/\
  E.card<=2097152*(42*q)+0x2386f26fc10000*q/\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=521885205*q)/\
  ubm Q wY<=19759030559/\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(3942:ℤ)*((Az z).card-(A6430:ℤ))<=289340119)
private theorem jBu {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
 {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (agreement:A6430<=Az.card):
 ulZ f < ∑ i,if i∈Az then 2*primary uc0 f i else 2*missed uc0 f i:=by
 exact VGV f.k (missed uc0 f) Az uc0.base (uc0.b+uc0.boost) A6430
  (uld.upI d) (by decide) agreement
private theorem xX5 (w reg ex3 ex2 ex1 wf c lineSum ordSum gap:ℤ)
 (hwt:w+1324*reg<=
  2*(3942*(A6430:ℤ)+662*reg+105*ex1+130*ex2 +
   662*ex3)-1+1714*(wf-1048574))
 (hord:(2*3942)*c+2*662*ex3+1714*ordSum<=lineSum)
 (charge:gap=wf-1048574-ordSum)
 (hg:gap<=85000) (he:ex2<=285962) (hu:ex1<=330000):
 w-lineSum+2*3942*(c-(A6430:ℤ))<=289340119:=by
 linarith only[hwt,hord,charge,hg,he,hu]
private theorem xFF (a r u e:ℕ)
 (z:a=uc0.b*r+uc0.u*u+uc0.v*e):a=662*r+105*u+130*e:=by
 dsimp only[uc0] at z
 simpa only [Nat.zero_mul,Nat.add_zero] using z
private theorem jin (w reg ex3 ex2 ex1 wf:ℕ) (hwf:wf<=5669874)
 (hev:ex2+3*ex3<=285962) (hv:ex3<=95320) (hu:ex1<=330000)
 (h:w+2*662*reg<=
  2*(3942*1476740+(662*reg+105*ex1+130*ex2)+(662+0)*ex3)-1 +
  1714*(wf-1048574)):w<=19759030559:=by
 have h1:wf-1048574<=4621300:=by omega
 have hx:1<=2*(3942*1476740+(662*reg+105*ex1+130*ex2)+(662+0)*ex3):=by
  exact Nat.succ_le_of_lt (Nat.mul_pos (by decide)
   (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _))
 have hw:=h.trans (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left _ h1))
 have h6:=Nat.add_le_add_right hw 1
 rw[add_right_comm (_-1) _ 1,Nat.sub_add_cancel hx] at h6
 norm_num at h6
 linarith only[h6,hev,hv,hu]
private theorem jrN (w reg ex3 ex2 ex1 wf:ℕ) (hwf:1048574<=wf)
 (h:w+2*662*reg<=
  2*(3942*1476740+(662*reg+105*ex1+130*ex2)+(662+0)*ex3)-1 +
  1714*(wf-1048574)):
 (w:ℤ)+1324*(reg:ℤ)<=
  2*(3942*(1476740:ℤ)+662*(reg:ℤ)+105*(ex1:ℤ)+130*(ex2:ℤ)+662*(ex3:ℤ))-1 +
  1714*((wf:ℤ)-1048574):=by
 have hx:1<=2*(3942*1476740+(662*reg+105*ex1+130*ex2)+(662+0)*ex3):=by
  exact Nat.succ_le_of_lt (Nat.mul_pos (by decide)
   (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _))
 zify [hwf,hx] at h
 linarith only[h]
theorem xA9 {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5669874)
 (height:mixed q f.F<=42*q) (kcap: ∀ i,f.k i<=3)
 (plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)<=529398)
 (deriv:ujF.DerivativeGate f)
 (evCap:ucu.exceptionalCount f+3*(three f).card<=285962)
 (vCap:(three f).card<=95320)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
 (agreement: ∀ t∈S,A6430<=(Az t).card)
 (gap: ∀ t∈S,G_val f.WF f.k (Az t)<85001)
 {z:K} (hz:z∈S) (d:NativeAt f z (P z) (Az z))
 (s:ubh d.D) (mid:d.D.gj 1=0) (mzero:(f.F.coeff 1).coeff 2=0)
 (R T:FractionRing K[X])
 (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2)=
  (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
 (band:(20971520+690*(d.D.n3:ℤ)<=110*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+85*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)))
 (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (stable:tax d.D=den.natDegree)
 (rho:K[X]) (pn:rho≠0) (away: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0)
 (supply:u9X d.D rho.natDegree)
 (bad:Finset K) (badCard:bad.card<=0x2386f26fc10000*q)
 (units: ∀ t∈S,t ∉ bad->IsCoprime rho (((ubu f.F t).coeff 1).eval (P t)))
 (side:100000<=d.D.n1)
 (geo:∀ B:Finset (AlgebraicClosure K),
  (∀ x∈B,(∀ i:I,ucP.ι (BinaryIRSProfile.domain i)≠x)/\
   ((d.D.gj 2).map ucP.ι).eval x=0/\((d.D.gj 0).map ucP.ι).eval x=0)->
  Geo ((d.D.W_F:ℤ)-5242874) d.D.n0 d.D.n1 d.D.n3 (exceptional d.D) B.card)
 (jetFactor:u3b f den rho):
 u3a u₀ u₁ q S P Az:=by
 have dcap: ∀ i,d.D.k i<=3:=fun i=>d.orders.symm ▸ kcap i
 obtain ⟨c0,c1,_,c3⟩:=ueQ d kcap
 have hExEq:ucu.exceptionalCount f=exceptional d.D:=ucu.uss d
 have h3eq:(three f).card=count f.k 3:=rfl
 have hPlaneD:(d.D.W_F-5242874)+2*(d.D.n0+d.D.n1)<=529398:=by
  rw[d.weight,c0,c1];exact plane
 have hEvD:exceptional d.D+3*d.D.n3<=285962:=by
  rw[<- hExEq,c3,<- h3eq];exact evCap
 obtain ⟨B,_,countB,common⟩:=supply
 have hZ:=uqc.uAYB s mid dcap R T normal B common
 have hwD:5242874<=d.D.W_F:=by rw[d.weight];exact wfLo
 have taxB:tax d.D<=rho.natDegree+d.D.n0+finiteOnes d.D+exceptional d.D+d.D.n3+B.card:=countB
 have hDegG2:(d.D.gj 2).natDegree<=d.D.W_F-5242874:=by
  have h:=d.D.uh3 2
  have hw5:(2*((2:Fin 3):ℕ)+1)*wY=5242875:=by decide
  rw[hw5] at h
  have hsub:d.D.W_F+1-5242875=d.D.W_F-5242874:=Nat.succ_sub_succ d.D.W_F 5242874
  exact hsub ▸ h
 have hzt:tax d.D<=d.D.W_F-5242874:=by
  have hden:(denominator (d.D.gj 2)).natDegree<=(d.D.gj 2).natDegree:=by
   obtain ⟨g,gn,_,fact⟩:=udk.u6m (d.D.gj 2) d.D.ucc
   have hdn:denominator (d.D.gj 2)≠0:=fun h=>d.D.ucc (by simpa [h] using fact.symm)
   have hd:=congrArg Polynomial.natDegree fact
   rw[Polynomial.natDegree_mul gn hdn] at hd
   omega
  exact hden.trans hDegG2
 have hpass:uxV (wcQ d den.natDegree) rho.natDegree:=by
  apply xEA (wcQ d den.natDegree) rho.natDegree B.card
  ·exact Int.natCast_nonneg _
  ·simp only[wcQ,d.weight];omega
  ·simp only[wcQ];rw[d.weight];omega
  ·simp only[wcQ];exact Int.natCast_nonneg _
  ·simp only[wcQ];exact Int.natCast_nonneg _
  ·simp only[wcQ];exact Int.natCast_nonneg _
  ·simp only[wcQ];exact Int.natCast_nonneg _
  ·simp only[wcQ];exact Int.natCast_nonneg _
  ·exact Int.natCast_nonneg _
  ·simp only[wcQ];exact_mod_cast u0L d.D
  ·simp only[wcQ];omega
  ·simp only[wcQ,<- stable];rw[d.weight] at hzt ⊢;omega
  ·simp only[wcQ,<- stable];unfold exceptional finiteOnes at taxB;omega
  ·simp only[wcQ]
   have hw:5242874<=d.D.W_F:=by rw[d.weight];exact wfLo
   have h1:((d.D.W_F-5242874:ℕ):ℤ)+2*((d.D.n0:ℤ)+d.D.n1)<=529398:=by
    exact_mod_cast hPlaneD
   rwa [Nat.cast_sub hw] at h1
  ·unfold ujF.DerivativeGate at deriv
   simp only[wcQ,d.weight,c0,c1]
   omega
  ·exact band
  ·simp only[wcQ];unfold exceptional at hEvD;exact_mod_cast hEvD
  ·simpa only [wcQ] using (show 100000<=(d.D.n1:ℤ) from by exact_mod_cast side)
  ·exact geo B common
 have hsurp:=xw1 hq f height d kcap den red rho hpass
 have hH:mixed q f.F<=q*uc0.seed:=
  height.trans (by simpa only [Nat.mul_comm 42 q] using Nat.mul_le_mul_left q (by decide:42<=uc0.seed))
 have hwf:wY-1<=f.WF:=(by decide:wY-1<=5242874).trans wfLo
 obtain ⟨Q,Eold,qn,qd,lossOld,seed,wt,ord,capture⟩:=
  VBn uc0 rfl (by decide) (by decide) (ulZ f) 857
   f mzero den red hH hwf rho pn away jetFactor
   (by rw[show 2*857=1714 by decide];exact hsurp)
 have qd':Q.natDegree<=18255:=qd.trans (by decide:uc0.J+4*uc0.s<=18255)
 let E:=Eold ∪ bad
 have hLoss:E.card<=2097152*(42*q)+0x2386f26fc10000*q:=
  (Finset.card_union_le Eold bad).trans
   (Nat.add_le_add (lossOld.trans (Nat.mul_le_mul_left 2097152 height)) badCard)
 have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree<=521885205*q:=by
  intro j a
  have h2:q*uc0.seed+uc0.s*mixed q f.F<=521885205*q:=by
   change q*521813217+1714*mixed q f.F<=521885205*q;omega
  exact (seed j a).trans h2
 have hEx2Eq:(ex2 f).card=ucu.exceptionalCount f:=by
  have same:ujU d.D=ex2 f:=(uAVg d).2
  rw[<- same,urY]
  exact (ucu.uss d).symm
 have hU:(ex1 f).card<=330000:=by
  have cnt:(ex1 f).card<=count f.k 1:=by
   apply Finset.card_le_card
   intro i hi
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
  rw[<-c1] at cnt
  have space:=(geo B common).1
  have hm:d.D.n1<=320995:=by
   clear*-space hZ hwD
   omega
  exact cnt.trans (hm.trans (by decide))
 have hms:(∑ i,missed uc0 f i)=662*(regular f).card+105*(ex1 f).card+130*(ex2 f).card:=by
  exact xFF _ _ _ _ (Vok uc0 rfl f kcap)
 have hbase3000:uc0.base=3942:=by decide
 have hw1:wY-1=1048574:=by decide
 have hWmax:ubm Q wY<=19759030559:=by
  unfold ulZ at wt
  rw[hms,hbase3000,hw1] at wt
  dsimp only[uc0,A6430] at wt
  have hev':(ex2 f).card+3*(three f).card<=285962:=by rw[hEx2Eq];exact evCap
  exact jin _ _ _ _ _ _ wfHi hev' vCap hU wt
 have hRoot: ∀ t∈S,t ∉ E->BCHKSSubstitutionVanish.triEval Q t (P t)=0:=by
  intro t ht he
  obtain ⟨b⟩:=native t ht
  have pd:(P t).natDegree<=wY:=b.message ▸ b.D.hPdeg
  have eq:evalContact (ubu f.F t) (P t)=0:=by
   rw[<- b.message,<- b.contact]
   unfold ubY.ubN.F
   exact b.D.hFvan
  have fit (i:I):i∈Az t↔(P t).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval t:=by
   rw[udz,<- b.fitSet,b.fullFits,b.message,b.received]
  exact capture t (fun h=>he (Finset.mem_union_left _ h)) (P t) (Az t) pd eq fit
   (units t ht (fun h=>he (Finset.mem_union_right _ h))) (jBu b (agreement t ht))
 have hDef: ∀ t∈S,(ubm Q wY:ℤ) -
  (∑ i∈Az t,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
  2*(3942:ℤ)*((Az t).card-(A6430:ℤ))<=289340119:=by
  intro t ht
  obtain ⟨b⟩:=native t ht
  have hg:G_val f.WF f.k (Az t)<=85000:=by have:=gap t ht;omega
  have hcharge:=uld.uz9 b kcap
  have hord:=Fha uc0 rfl rfl b kcap
   (fun i=>lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) ord
  unfold ulZ at wt
  rw[hms,hbase3000,hw1] at wt
  dsimp only[uc0,A6430] at wt
  have hfl:1048574<=f.WF:=by omega
  have hwtZ:(ubm Q wY:ℤ)+1324*((regular f).card:ℤ)<=
   2*(3942*(A6430:ℤ)+662*((regular f).card:ℤ)+105*((ex1 f).card:ℤ)+130*((ex2 f).card:ℤ) +
    662*((three f).card:ℤ))-1+1714*((f.WF:ℤ)-1048574):=
   jrN _ _ _ _ _ _ hfl wt
  have hE2le:((ex2 f).card:ℤ)<=285962:=by rw[hEx2Eq];omega
  change (2*(3942:ℤ))*((Az t).card:ℤ)+2*(662:ℤ)*((three f).card:ℤ) +
   (1714:ℤ)*_<=_ at hord
  exact xX5 _ _ _ _ _ _ _ _ _ _ hwtZ hord hcharge hg hE2le (by exact_mod_cast hU)
 exact ⟨Q,E,qn,qd',hLoss,hSeed,hWmax,hRoot,hDef⟩
theorem xEg {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5669874)
 (height:mixed q f.F<=42*q)
 (plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)<=529398)
 (deriv:ujF.DerivativeGate f)
 (evCap:ucu.exceptionalCount f+3*(three f).card<=285962)
 (vCap:(three f).card<=95320)
 (geom:ujF.Geometry f)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
 (agreement: ∀ t∈S,A6430<=(Az t).card)
 (gap: ∀ t∈S,G_val f.WF f.k (Az t)<85001)
 {z:K} (hz:z∈S) (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
 (s:ubh d.D) (mid:d.D.gj 1=0) (clean:wjh f z)
 (R T:FractionRing K[X])
 (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2)=
  (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
 (band:(20971520+690*(d.D.n3:ℤ)<=110*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+85*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)))
 (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (stable:tax d.D=den.natDegree)
 (large:1000000<S.card)
 (side:100000<=d.D.n1)
 (geo:∀ B:Finset (AlgebraicClosure K),
  (∀ x∈B,(∀ i:I,ucP.ι (BinaryIRSProfile.domain i)≠x)/\
   ((d.D.gj 2).map ucP.ι).eval x=0/\((d.D.gj 0).map ucP.ι).eval x=0)->
  Geo ((d.D.W_F:ℤ)-5242874) d.D.n0 d.D.n1 d.D.n3 (exceptional d.D) B.card):
 u3a u₀ u₁ q S P Az:=by
 let use (t:K) (ht:t∈S):NativeAt f t (P t) (Az t):=
  if eq:t=z then eq ▸ d else (native t ht).some
 have anchor:use z hz=d:=by simp[use]
 have low':LowRepresentative (use z hz):=anchor.symm ▸ low
 have mid':(use z hz).D.gj 1=0:=anchor.symm ▸ mid
 obtain ⟨z₁,h₁,sep⟩:=Finset.exists_mem_ne (s:=S) (by omega) z
 have big:2*(f.WF-5242874)<S.card:=by omega
 have many:mixed q f.F+(f.WF-5242874)/3<S.card:=by rcases hq with rfl | rfl<;>omega
 obtain ⟨rho,mon,degree,simple,countSup,points⟩:=
  FDs hq S P Az use hz h₁ sep.symm low' geom clean mid' big many den red
 rw[anchor] at degree countSup points
 have mzero:=d.wi3 clean mid
 obtain ⟨bad,price,units⟩:=VdO S P Az use z d mzero rho mon
  (fun x hx=>⟨(points x hx).2.1,(points x hx).2.2.2.1⟩)
 have dmax:=d.D.uh3 2
 change (d.D.gj 2).natDegree<=d.D.W_F+1-5242875 at dmax
 rw[d.weight] at dmax
 have dr:rho.natDegree<=427000:=by omega
 have cm:rho.natDegree*mixed q f.F<=427000*(42*q):=Nat.mul_le_mul dr height
 have reserve:427000*(42*q)<=0x2386f26fc10000*q:=by
  rw[<- Nat.mul_assoc];exact Nat.mul_le_mul_right q (by decide)
 have away: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0:=by
  intro i zeros
  have mapped:(rho.map (algebraMap K (AlgebraicClosure K))).eval
   (algebraMap K (AlgebraicClosure K) (BinaryIRSProfile.domain i))=0:=by
   rw[eval_map_apply,zeros,map_zero]
  exact (points _ mapped).1 i rfl
 have jfac:u3b f den rho:=by
  intro u capU tests
  exact FpO f den red mzero
   (ulZ f+2*857*rho.natDegree) uc0.s (q*uc0.seed) uc0.J 857
   rho mon simple (fun x hx=>(points x hx).2.2) u capU tests
 have kcap: ∀ i,f.k i<=3:=fun i=>d.orders ▸ low.orderCap i
 exact xA9 hq f wfLo wfHi height kcap plane deriv evCap vCap S P Az
  native agreement gap hz d s mid mzero R T normal band den red stable rho mon.ne_zero away
  countSup bad (price.trans (cm.trans reserve)) units side geo jfac
end
end
end
end ProximityPrize.SubmissionBinaryLower.uAQcHigh
end UnitZ45OuterExteriorJetCap1_6430
