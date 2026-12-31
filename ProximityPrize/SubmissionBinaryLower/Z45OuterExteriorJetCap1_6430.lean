import ProximityPrize.SubmissionBinaryLower.P6Bill74x9
import ProximityPrize.Benchmark.BinaryTargetLower
import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.GatePlane41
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
private theorem uvr{R:Type} [Fintype R](m s b J T:ℕ)
  (lo:2*m<=J+s)(hi:b<=m)(n:ℕ)(g:R→ℕ)
  (cnt:Fintype.card R=n)(eq: ∀j,g j=m):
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
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem u2C:
  affineMoments 1048575 1328 43336 43335 =
   ![56688756,1246991164708,0,1307563723101914188,37786620355224312118420,0,0,0]:=by
 apply udB 1048575 1328 43336 1329 21003 0 1328 0 1329 0 0 (by decide) _ _ uow
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uox:
  affineMoments 1048575 1328 43336 43336 =
   ![56690084,1247048713588,0,1307624067417879060,37789235376156649846540,0,0,0]:=by
 rw[show (43336:ℕ)=43335+1 by decide,momentsNext,u2C]
 decide+kernel
private theorem uoy:
  moments 1048575 1328 43336 =
   (56690084,1247048713588,1307624067417879060,37789235376156649846540):=by
 rw[uj1,uox];rfl
private theorem uot:
  affineMoments 1048575 1327 43331 1328 =
   ![882456,780679408,0,818600519903896,814916817564328468,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem u2B:
  affineMoments 1048575 1327 43331 43330 =
   ![56640111,1245765489576,0,1306278510860544567,37745109524956553011828,0,0,0]:=by
 apply udB 1048575 1327 43331 1328 21001 0 1327 0 1328 0 0 (by decide) _ _ uot
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uou:
  affineMoments 1048575 1327 43331 43331 =
   ![56641438,1245822988486,0,1306338802779218016,37747721973792673556998,0,0,0]:=by
 rw[show (43331:ℕ)=43330+1 by decide,momentsNext,u2B]
 decide+kernel
private theorem uov:
  moments 1048575 1327 43331 =
   (56641438,1245822988486,1306338802779218016,37747721973792673556998):=by
 rw[uj1,uou];rfl
private theorem uuX:
  rankKerD 14816 1328=278959712360/\localMoment 14816 1328=2880611472573892:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uuW:
  rankKerD 14816 1327=278758978208/\localMoment 14816 1327=2878442851922548:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem u4Y:
  rankKerD 14814 1328=278882747705/\localMoment 14814 1328=2879445131637330:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uuT:
  rankKerD 14813 1327=278643620117/\localMoment 14813 1327=2876694775423204:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uuS:
  rankKerD 15359 1328=300248765840/\localMoment 15359 1328=3209064643178060:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uuR:
  rankKerD 15357 1327=299952575845/\localMoment 15357 1327=3205396324344356:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem u4X:
  rankKerD 14812 1328=278805793678/\localMoment 14812 1328=2878279105587152:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uuQ:
  rankKerD 14810 1327=278528285921/\localMoment 14810 1327=2874947406837130:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uuV:
  rankKerD 21004 1328=567974846950/\localMoment 21004 1328=8206994754923840:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uuU:
  rankKerD 21001 1327=567396024603/\localMoment 21001 1327=8197303404892428:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
noncomputable def ufJ {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):ℕ:=
 29624*A6430+1094*(regular f).card+2*235203+12388*(three f).card -
  2*(f.WF-5242874)-1
noncomputable def ucC {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ:=
 if f.k i=0 then 14816
 else if f.k i=1 then 14814
 else if f.k i=2 then (if i∈regular f then 15359 else 14812)
 else 21004
noncomputable def ufg {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ:=
 if i∈regular f then 547 else 0
def uc6(q T H m k:ℕ):ℤ:=
 (rankKerD m 1328:ℤ)*(T+1)-q*localMoment m 1328 -
  ((rankKerD (m-k) 1327:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 1327)
def uhE(q T H:ℕ)(n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 14816 0 +
 (n₁:ℤ)*uc6 q T H 14814 1 +
 (nₑ:ℤ)*uc6 q T H 14812 2 +
 (nᵣ:ℤ)*uc6 q T H 15359 2 +
 (n₃:ℤ)*uc6 q T H 21004 3
def ueB(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 let T:=1427583173*q
 ((W+1)*(((T:ℤ)+1)*56690084-q*1247048713588) -
  (((T:ℤ)+1)*1307624067417879060-q*37789235376156649846540)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*56641438-q*1245822988486) -
  (((T:ℤ)-H+1)*1306338802779218016-q*37747721973792673556998)) -
 2*(uhE q T H n₀ n₁ n₃ nᵣ nₑ +
  (nᵣ:ℤ)*(feeRows 15359 1328 547 43335:ℤ)*((T:ℤ)+1328*H+1))
def ug6(q:ℕ)(upper:Bool)(t n₀ n₁ n₃ nₑ:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -34925144178938529697888+80720228046261122*t+219199754957541408*n₀+109581271977375244*n₁ -5411917503140*n₃+667703094224*nₑ
  else
   -34925203622651533531396+80720220909439934*t+219199816945486140*n₀+109581343655399620*n₁ -125127829940*n₃+749069191064*nₑ
 else
  if upper=false then
   -69850288333416778005358+161440456035978098*t+438399509761535606*n₀+219162543877990150*n₁ -10823835003748*n₃+1335406188448*nₑ
  else
   -69850407220842785672374+161440441762335722*t+438399633737425070*n₀+219162687234038902*n₁ -250255657348*n₃+1498138382128*nₑ
theorem unk(q:ℕ)(hq:q=1\/q=2)(upper:Bool)
  (t:ℤ)(n₀ n₁ n₃ nᵣ nₑ:ℕ)(partition:n₀+n₁+n₃+nᵣ+nₑ=2097152):
  ueB q (29624*A6430-1+1094*(nᵣ:ℤ)+2*(235203-t)+12388*(n₃:ℤ))
   (t+5242874) ((if upper then 42 else 0)*q) n₀ n₁ n₃ nᵣ nₑ =
  ug6 q upper t n₀ n₁ n₃ nₑ:=by
 have part:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases hq with rfl | rfl<;>cases upper<;>
  norm_num[ueB,ug6,uhE,uc6,feeRows,A6430,
   uuX.1,uuX.2,uuW.1,uuW.2,
   u4Y.1,u4Y.2,uuT.1,uuT.2,
   uuS.1,uuS.2,uuR.1,uuR.2,
   u4X.1,u4X.2,uuQ.1,uuQ.2,
   uuV.1,uuV.2,uuU.1,uuU.2,part]<;>
  ring
private theorem usC(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ nᵣ nₑ:ℕ)
  (hp:0<q)(hi:H<=42*q)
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
 rcases(show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with a | a
 ·have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
def ulO(q:ℕ)(t n₀ n₁ n₃ nₑ:ℤ):Prop:=
 0<ug6 q false t n₀ n₁ n₃ nₑ /\
 0<ug6 q true t n₀ n₁ n₃ nₑ
theorem usD(q:ℕ)(hq:q=1\/q=2)
  (t n₀ n₁ n₃ nₑ:ℕ)(h3:n₃<=t)(hv:n₃<=98755)(hfail: ¬ulO q t n₀ n₁ n₃ nₑ):
  1000*t+1334*(n₀+n₁)<=432678000:=by
 have result:1000*t+1334*(n₀+n₁)<=432678000:=by
  unfold ulO at hfail
  push Not at hfail
  by_cases h0:0<ug6 q false t n₀ n₁ n₃ nₑ
  ·have h1:=hfail h0
   rcases hq with rfl | rfl<;>unfold ug6 at h1<;>omega
  ·have h1:ug6 q false t n₀ n₁ n₃ nₑ<=0:=le_of_not_gt h0
   rcases hq with rfl | rfl<;>unfold ug6 at h1<;>omega
 exact result
def uj2(u₀ u₁:I->K)(q:ℕ)(S:Finset K)(P:K->K[X])(Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K))(E:Finset K),Q≠0/\Q.natDegree<=48647 /\
  E.card<=2097152*(42*q) /\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=1427638949*q) /\
  ubm Q wY<=51136935465 /\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0) /\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(14815:ℤ)*((Az z).card-(A6430:ℤ))<=127428600)
private theorem un8(W q T:ℕ)(h:1048575*43335<=W)(r:q*43335<=T+1):
  (linearDimension 1048575 W 1328 q T 43335 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*56690084-q*1247048713588) -
    (((T:ℤ)+1)*1307624067417879060-q*37789235376156649846540):=by
 have ss:=ulF 1048575 W 1328 q T 43335 1 (by decide) (by decide) h r
 dsimp only at ss
 rw[uoy] at ss
 dsimp only at ss
 zify at ss
 linear_combination ss
private theorem un5(W WF q T H:ℕ)(hW:WF<=W)(hT:H<=T)
  (h:1048575*43330<=W-WF)(r:q*43330<=T-H+1):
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
  {w W WF s q T H J:ℕ}(hw:1<w)(hs:1<=s)(hH:H<=T)
  (x:I' ↪ K')(y:I'->K'[X])(hy: ∀ i,(y i).natDegree<=q)
  (k m b:I'→ℕ)(reg:R'->I')(br:R'→ℕ)
  (R₀:Finset I')(extra:ℕ)
  (cover: ∀ i∈R₀,∃ r,reg r=i/\br r=extra)
  (marks: ∀ i,b i≠0 -> ∃ r,reg r=i/\br r=b i)
  (fc:KerDIdx w WF 1->K'[X])(F:ContactPoly (Polynomial K'))
  (heq:F = ∑ e,cC (fc e)*ucS e.1)(height:mixed q F<=H)
  (hirr:Irreducible F)(slope:F.natDegree=1)(inv:contactDeriv F=0)
  (fweight:wdeg w F<=WF)(hwf:w-1<=WF)
  (hirrK:Irreducible (liftCRat F))(total:totalDegree F=5)
  (quartic:(F.coeff 1).natDegree=4)(fdeg: ∀ j,(F.coeff j).natDegree<=5)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (exactOrd: ∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) fc) a b≠0)
  (kreg: ∀ r,k (reg r)=2)(regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (surplus:(∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:BiPoly (Polynomial K'))(E:Finset K'),Q≠0/\Q.natDegree<=J+4*s /\
   E.card<=Fintype.card R'*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H) /\
   ubm Q w+2*extra*R₀.card<=W+s*(WF-(w-1)) /\
   (∀ i,resultantOrder (m i) (k i) s<=lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0)) /\
   ∀ z ∉ E,∀ (P:K'[X])(Az:Finset I'),P.natDegree<=w->evalContact (ubu F z) P=0 ->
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
 obtain⟨u,v,n,td,pr,re,_⟩:=interpolate hw hs hH (le_refl JB) x y hy k m reg
  (Empty.elim:Empty->I') br Empty.elim fc F heq height hirr slope inv hirrK total fdeg ord exactOrd
  Empty.elim Empty.elim Empty.elim (fun x=>x.elim) (fun x=>x.elim)
  (fun x=>x.elim) (fun x=>x.elim) hae
 have deg:=udj.uq4 F (source q T u) s J (fdeg 0) quartic.le td
 exact urR hw hs x y reg (Empty.elim:Empty->I')
  R₀ extra k m b br Empty.elim Empty.elim cover (fun i hi=>Or.inl (marks i hi))
  fc F heq height hirr slope inv fweight hwf quartic ord kreg regF
  u v n deg pr re Empty.elim (fun x=>x.elim) (fun x=>x.elim)
private theorem un7{u₀ u₁:I->K}{q:ℕ}
  (f:Model u₀ u₁ q)(T H:ℕ)(kcap: ∀ i,f.k i<=3):
  let exc2:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
  (∑ i:I,uc6 q T H (ucC f i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card:=by
 dsimp only
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have hpart: ∀ i:I,
   uc6 q T H (ucC f i) (f.k i) =
   (if i∈s0 then uc6 q T H 14816 0 else 0) +
   (if i∈s1 then uc6 q T H 14814 1 else 0) +
   (if i∈s2e then uc6 q T H 14812 2 else 0) +
   (if i∈s2r then uc6 q T H 15359 2 else 0) +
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
private theorem un6{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i<=3)(wfLo:5242874<=f.WF)(wfHi:f.WF<=5697770)
  (Az:Finset I)(many:A6430<=Az.card)(forced:three f⊆Az)
  (gapLo:0<=G_val f.WF f.k Az):
  ufJ f < ∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:=by
 have hsplit (i:I):
   ((if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ) =
    (if i∈regular f then (1094:ℤ) else 0) +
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
 have hsum:((∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ) =
   1094*((regular f).card:ℤ)+12384*((three f).card:ℤ)+29624*(Az.card:ℤ) +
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
   ·intro h;exact⟨forced (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),by omega⟩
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
 have hG:G_val f.WF f.k Az =
   (f.WF:ℤ)-1048574+((Az.filter fun i=>f.k i=0).card:ℤ) -
    ((Az.filter fun i=>f.k i=1).card:ℤ)-3*((Az.filter fun i=>f.k i=2).card:ℤ) -
    5*((three f).card:ℤ):=by
  unfold G_val
  rw[ha3,show ((wY-1:ℕ):ℤ)=1048574 by decide]
  push_cast
  ring
 have hW:(ufJ f:ℤ) =
   29624*A6430-1+1094*((regular f).card:ℤ) +
    2*(235203-((f.WF-5242874:ℕ):ℤ))+12388*((three f).card:ℤ):=by
  unfold ufJ A6430
  omega
 apply Int.ofNat_lt.mp
 rw[hsum,hW]
 rw[hG] at gapLo
 change (A6430:ℕ)<=Az.card at many
 have hA:(1476501:ℤ)<=(Az.card:ℤ):=by exact_mod_cast many
 have hpartZ:((Az.filter fun i=>f.k i=0).card:ℤ) +
   ((Az.filter fun i=>f.k i=1).card:ℤ)+((Az.filter fun i=>f.k i=2).card:ℤ) +
   ((three f).card:ℤ)=(Az.card:ℤ):=by
  rw[<- ha3];exact_mod_cast hapart
 have hA6430:(A6430:ℤ)=1476501:=rfl
 rw[hA6430]
 have hwfZ:((f.WF-5242874:ℕ):ℤ)=(f.WF:ℤ)-5242874:=by omega
 rw[hwfZ]
 linarith only[gapLo,hA,hpartZ]
private theorem usE(wf nr n₃:ℕ)(hwfLo:5242874<=wf)(hwfHi:wf<=5697770)
  (hnr:2097152-244500-296264<=nr):
  let W:=29624*1476501+1094*nr+2*235203+12388*n₃-2*(wf-5242874)-1
  1048575*43335<=W/\1048575*43330<=W-wf/\wf<=W:=by
 dsimp only;omega
private theorem usF(wf nr n₃ Wq:ℕ)(hwfLo:5242874<=wf)(hwfHi:wf<=5697770)
  (hn₃:n₃<=98755)
  (hwt:Wq+1094*nr <=
   (29624*1476501+1094*nr+2*235203+12388*n₃-2*(wf-5242874)-1) +
    1328*(wf-1048574)):
  Wq<=51136935465:=by
 omega
theorem usB{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(wfLo:5242874<=f.WF)(wfHi:f.WF<=5697770)
  (height:mixed q f.F<=42*q)(kcap: ∀ i,f.k i<=3)
  (h3:count f.k 3<=f.WF-5242874)
  (pCap:count f.k 0+count f.k 1<=244500+2*count f.k 3)
  (evCap:(Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card +
   3*(three f).card<=296264)
  (vCap:(three f).card<=98755)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<=wY)
  (van: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (many: ∀ z∈S,A6430<=(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced: ∀ z∈S,three f⊆Az z)
  (gapLo: ∀ z∈S,0<=G_val f.WF f.k (Az z))
  (gapHi: ∀ z∈S,G_val f.WF f.k (Az z)<=96100):
  uj2 u₀ u₁ q S P Az \/
   (1000*(f.WF-5242874)+1334*(count f.k 0+count f.k 1)<=432678000):=by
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
  let T:=1427583173*q
  let W:=ufJ f
  have hWint:(W:ℤ) =
    29624*A6430-1+1094*((regular f).card:ℤ) +
    2*(235203-((f.WF-5242874:ℕ):ℤ))+12388*(count f.k 3:ℤ):=by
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
  have hEvCap':exc2.card+3*count f.k 3<=296264:=by rw[<- h3eq];exact evCap
  have hRegLo:2097152-244500-296264<=(regular f).card:=by omega
  obtain⟨hsr,hcr,hWle⟩:=usE f.WF (regular f).card (three f).card wfLo wfHi hRegLo
  have hrt:q*43335<=T+1:=by rcases hq with rfl | rfl<;>decide
  have hrc:q*43330<=T-H+1:=by rcases hq with rfl | rfl<;>omega
  have hloc (i:I):
    uc6 q T H (ucC f i) (f.k i) =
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
  let R:= ↥(regular f)
  have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):ucC f r.val=15359:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[ucC,hr,r.property]
  have hTestsSum:
    (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 1328 547 43335 (T+1328*H))) =
     (regular f).card*(feeRows 15359 1328 547 43335*(T+1328*H+1)):=by
   exact uvr 15359 1328 547 43335 (T+1328*H) (by decide)
    (by decide) _ (fun r:R=>ucC f r.val) hRcard hRdepth
  have hsurp:
    (∑ i,Fintype.card (Seeds (ucC f i) 1328 q T)) +
     (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 1328 547 43335 (T+1328*H))) +
     Fintype.card (TotalSlots wY (W-wdeg wY f.F) 1327 q (T-H) 43330) <
    Fintype.card (TotalSlots wY W 1328 q T 43335) +
     ∑ i,Fintype.card (Seeds (ucC f i-f.k i) 1327 q (T-H)):=by
   rw[f.fw,hTestsSum]
   have hlin:(linearDimension wY (W-f.WF) 1327 q (T-H) 43330 2:ℤ) +
     2*((∑ i,uc6 q T H (ucC f i) (f.k i)) +
      ((regular f).card:ℤ)*(feeRows 15359 1328 547 43335:ℤ)*((T:ℤ)+1328*H+1)) <
     (linearDimension wY W 1328 q T 43335 1:ℤ):=by
    rw[un7 f T H kcap]
    change (linearDimension 1048575 (W-f.WF) 1327 q (T-H) 43330 2:ℤ)+_ <
     (linearDimension 1048575 W 1328 q T 43335 1:ℤ)
    rw[hse,hce]
    unfold ueB at hpos
    dsimp only[T,H,W,exc2] at hpos ⊢
    linarith only[hpos]
   simp only[hloc,Finset.sum_sub_distrib,<- Nat.cast_sum] at hlin
   have hcast:(((regular f).card*(feeRows 15359 1328 547 43335*(T+1328*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(feeRows 15359 1328 547 43335:ℤ)*((T:ℤ)+1328*H+1):=by
    push_cast;ring
   omega
  obtain⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=usG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=1328) (q:=q) (T:=T) (H:=H) (J:=43335)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (ucC f) (ufg f)
   (Subtype.val:R->I) (fun _=>547) (regular f) 547
   (fun i hi=>⟨⟨i,hi⟩,rfl,rfl⟩)
   (fun i hi=>by
    by_cases hr:i∈regular f
    ·exact⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
    ·exact(hi (by simp[ufg,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=>(Finset.mem_filter.mp r.property).2.1)
   (fun r=>(Finset.mem_filter.mp r.property).2.2) hsurp
  have hEcard:E.card<=2097152*(42*q):=by
   have hRle:Fintype.card R<=2097152:=by
    rw[hRcard];exact(Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
   exact exc.trans (Nat.mul_le_mul hRle height)
  have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree<=1427638949*q:=by
   intro j a
   have:T+1328*H<=1427638949*q:=by dsimp only[T,H];omega
   exact(zcap j a).trans this
  have hWmax:ubm Q wY<=51136935465:=by
   have h1:ubm Q wY+1094*(regular f).card <=
     W+1328*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   exact usF f.WF (regular f).card (three f).card (ubm Q wY) wfLo wfHi vCap h1
  have hRoot: ∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (van z hz)
    (fun i=>by rw[udz];exact agree z hz i)
    (un6 f kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (gapLo z hz))
  have hDef: ∀ z∈S,(ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(14815:ℤ)*((Az z).card-(A6430:ℤ))<=127428600:=by
   intro z hz
   have hsite (i:I):
     (29630:ℤ)+1326*ucU.charge (f.k i) +
      (if i∈three f then (12388:ℤ) else 0) <=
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
   have hintW:(ubm Q wY:ℤ)+1094*((regular f).card:ℤ) <=
     (29624*A6430-1+1094*((regular f).card:ℤ) +
      2*(235203-((f.WF-5242874:ℕ):ℤ))+12388*((three f).card:ℤ)) +
     1328*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub hfl] at this
    rw[hWint,<- h3eq,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   push_cast at hsumL ⊢
   change _<=(127428600:ℤ)
   dsimp only[A6430] at hintW ⊢
   omega
  exact⟨Q,E,qn,qd.trans (by decide),hEcard,hSeed,hWmax,hRoot,hDef⟩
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
def umw:Fin 8→ℕ:= ![15298484,81353514835,839965411,85305248711132414,563997510209197424115,8613237550932429116,8214232296787,720060899845]
private theorem uAPq:
  affineMoments 1048575 1714 8922 1715 = ![1471470,1681399720,0,1763072870699140,2266870943501419255,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uAPr:
  affineMoments 1048575 1714 8922 8923 = ![13829586,67408041468,0,70682375653791456,424918999240668967723,0,0,0]:=by
 apply udB 1048575 1714 8922 1715 3604 0 1714 0 1715 0 0 (by decide) _ _ uAPq
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem uAl8:
  affineMoments 1048575 1714 8922 10637=umw:=by
 apply udB 1048575 1714 8922 8923 857 1 1713 2 1713 2 (-2) (by decide) _ _ uAPr
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
def umg:Fin 8→ℕ:= ![15282707,81231409925,838496513,85177212576287463,562890001191625293177,8594218546307989796,8196094340855,718382437921]
private theorem uAEA:
  affineMoments 1048575 1713 8918 1714 = ![1469755,1678460210,0,1759990575470645,2261587889479778825,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uAEB:
  affineMoments 1048575 1713 8918 8918 = ![13813809,67293281048,0,70562040766079357,423957680441881414073,0,0,0]:=by
 apply udB 1048575 1713 8918 1714 3602 0 1713 0 1714 0 0 (by decide) _ _ uAEA
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uAEC:
  affineMoments 1048575 1713 8918 8919 = ![13815522,67308557582,0,70578059356252079,424100534229041748869,0,0,0]:=by
 rw[show (8919:ℕ)=8918+1 by decide,momentsNext,uAEB]
 decide+kernel
private theorem uAED:
  affineMoments 1048575 1713 8918 10631 = ![15282706,81231399294,838494800,85177201428888351,562889882683625333505,8594199450813310940,8196076129952,718379503552]:=by
 apply udB 1048575 1713 8918 8919 856 1 1713 2 1711 2 (-2) (by decide) _ _ uAEC
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem uAau:
  affineMoments 1048575 1713 8918 10632=umg:=by
 rw[show (10632:ℕ)=10631+1 by decide,momentsNext,uAED]
 decide+kernel
def Geo(t n₀ n₁ v E B:ℤ):Prop:=
 let h:=8*t+12*n₀+7*n₁-2097176
 12*t+20*n₀+21*(n₁+h)<8388608+160*v /\
 (424000<n₁+h\/41943040+1320*v<=160*n₀+350*n₁+110*h \/
  3*n₁+2*E+16*v+2*B<=1536+h\/93*n₁+32*(2*E+16*v+4*B)<=35*h)
theorem uAeH(t n₀ n₁ v E z r B F:ℤ)(hf:0<=F)(hle:F<=n₁)
  (h₀:0<=n₀)(h₁:0<=n₁)(hv:0<=v)(hE:0<=E)(hr:0<=r)(hb:0<=B)
  (upper:t<=432678)(hzt:z<=t)(supply:z<=r+n₀+v+E+F+B)
  (hplane:t+2*(n₀+n₁)<=535572)
  (hderiv:1000*t+1360*(n₀+n₁)<336766001+1053*v)
  (hEv:E+3*v<=296265)
  (hMode:50000<=n₁ /\ n₁<=95000)
  (geo:Geo t n₀ n₁ v E B)
  (band:(20971520+690*v<=110*n₀+175*n₁+85*(8*t+12*n₀+7*n₁-2097176)))
  (cost:2097176+16*v+E+4*B<=8*t+12*n₀+7*n₁):
  0 < -2547294323354059519813+8816810434393868*t+20554836986711998*n₀+10275446254872534*n₁-9916983977851086*v+620348740356442*E-847421960113225*z+846149576269406*r+76106608337592*F /\
  0 < -2547436777258609723447+8816809868933709*t+20554915666345976*n₀+10275525593766222*n₁-9916624684655342*v+620167080505912*E-847452984484206*z+845496885379640*r+75994041385224*F /\
  0 < -2547549253382505631116+8816778844562728*t+20554995559708196*n₀+10275605487128442*n₁-9916624684655342*v+620222842811788*E-847390881393018*z+845403730806276*r+75982301952408*F /\
  0 < -5094588642292924553142+17633620853505029*t+41109673937795190*n₀+20550892491934092*n₁-19833967938512510*v+1240697479637516*E-1694843918757552*z+1692299151071628*r+152213216543208*F /\
  0 < -5094873550102024960410+17633619722584711*t+41109831297063146*n₀+20551051169721468*n₁-19833249352121022*v+1240334159936456*E-1694905967499514*z+1690993769292096*r+151988082638472*F /\
  0 < -5095098502349816775748+17633557673842749*t+41109991083787586*n₀+20551210956445908*n₁-19833249352121022*v+1240445684548208*E-1694781761317138*z+1690807460145368*r+151964603772840*F:=by
 obtain⟨sp,alt⟩:=geo
 rcases alt with g|g|g|g<;>refine⟨?_,?_,?_,?_,?_,?_⟩<;>linarith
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
abbrev uc0:Plan:=⟨3763,1714,735,8922,0,576919503,0,108,222,0⟩
def u7Y(q:ℕ):CapWitness:=
 ⟨true,999,10103146269,108,123,427803,10274795817,(if q=1 then 20375844934 else 35615373054),0,0⟩
theorem uAhd(q:ℕ)(hq:q=1\/q=2):
  uhe.allowance 3028 15778 17049259247 324332899 q (576991491*q)
   (5929000000000000000*q) (u7Y q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
def uiF(q:ℕ)(c:Fin 3):ℕ:= ![5*q,42*q,42*q] c
def uiG(q:ℕ)(c:Fin 3):ℕ:= ![0,0,37*q] c
private theorem uA3e:
  rankKerD 3027 1713=12099524863/\localMoment 3027 1713=32046071358687:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uA3f:
  rankKerD 3028 1713=12108433778/\localMoment 3028 1713=32077483872540:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uA3g:
  rankKerD 3028 1714=12113883639/\localMoment 3028 1714=32096835541212:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uA3m:
  rankKerD 3135 1713=13081488889/\localMoment 3135 1713=35559938243571:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uA3n:
  rankKerD 3136 1714=13096698489/\localMoment 3136 1714=35615035570380:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uA3q:
  rankKerD 3248 1713=14151705448/\localMoment 3248 1713=39504927834940:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uA3r:
  rankKerD 3250 1714=14177504730/\localMoment 3250 1714=39601010348940:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uA3v:
  rankKerD 3760 1713=19549148264/\localMoment 3760 1713=61087310779196:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uA3w:
  rankKerD 3761 1713=19560569170/\localMoment 3761 1713=61135774687957:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uA3x:
  rankKerD 3763 1714=19592603454/\localMoment 3763 1714=61269147199317:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
def ukW(c:Fin 6):ℤ×ℤ×ℤ:= ![(5449861,12108433778,-19351668672),(14358776,12099524863,-50764182525),(15209600,13081488889,-55097326809),(32034284,19560569170,-133372511360),(25799282,14151705448,-96082514000),(43455190,19549148264,-181836420121)] c
def ukY:Fin 6→ℤ:= ![0,0,0,2826075,0,0]
def ukw:Fin 6→ℤ:= ![0,0,787104,0,429792,0]
def ukx:Fin 6→ℤ:= ![0,0,2189743362,0,4867590426,0]
def umj:ℕ:=12787297
theorem uAEy:
  (∑ i:Fin 857,(uc0.J+3*uc0.s+2*i.val+1))=umj:=by
 have total (a:ℕ):(∑ i:Fin 857,(a+2*i.val+1))=857*(a+1)+2*(857*856/2):=by
  have eq (i:Fin 857):a+2*i.val+1=(a+1)+2*i.val:=by omega
  simp only[eq,Finset.sum_add_distrib,<- Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul]
  rw[Finset.sum_fin_eq_sum_range]
  have cutEq:(∑ i∈Finset.range 857,if h:i<857 then (⟨i,h⟩:Fin 857).val else 0) =
    ∑ i∈Finset.range 857,i:=by
   apply Finset.sum_congr rfl
   intro i hi
   simp[Finset.mem_range.mp hi]
  rw[cutEq,Finset.sum_range_id]
  omega
 rw[total]
 decide
private theorem uxM(n:ℕ)(a b c:ℤ):
  6*(∑ i∈Finset.range n,(a+b*(i:ℤ)+c*(i:ℤ)*(i:ℤ))) =
   6*(n:ℤ)*a+3*(n:ℤ)*((n:ℤ)-1)*b +
    (n:ℤ)*((n:ℤ)-1)*(2*(n:ℤ)-1)*c:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Finset.sum_range_succ,mul_add,ih]
  push_cast
  ring
private theorem u81(s J T H depth d:ℕ):
  usa s J T H depth d =
   (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*d))*((T:ℤ)+1) +
   (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*(d*i+J+5*i+1)))*(H:ℤ):=by
 unfold usa
 rw[Finset.sum_mul,Finset.sum_mul,<- Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i _
 ring
private theorem uAmg:
  (∑ i∈Finset.range 222,(((((1714:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ))))=429792:=by
 have h:=uxM 222 1715 2 0
 have eq:(∑ i∈Finset.range 222,(((((1714:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ)))) =
   ∑ i∈Finset.range 222,((1715:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw[eq]
 generalize (∑ i∈Finset.range 222,((1715:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem uAmi:
  (∑ i∈Finset.range 222,
   (((((1714:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((8922+1714:ℕ):ℤ)+5*i+1)))) =
   4867590426:=by
 have h:=uxM 222 18242455 31564 12
 have eq:(∑ i∈Finset.range 222,
   (((((1714:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((8922+1714:ℕ):ℤ)+5*i+1)))) =
   ∑ i∈Finset.range 222,((18242455:ℤ)+(31564:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw[eq]
 generalize (∑ i∈Finset.range 222,((18242455:ℤ)+(31564:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem uAmh:
  (∑ i∈Finset.range 108,(((((1714:ℕ):ℤ)+2*i+1)*((4:ℕ):ℤ))))=787104:=by
 have h:=uxM 108 6860 8 0
 have eq:(∑ i∈Finset.range 108,(((((1714:ℕ):ℤ)+2*i+1)*((4:ℕ):ℤ)))) =
   ∑ i∈Finset.range 108,((6860:ℤ)+8*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw[eq]
 generalize (∑ i∈Finset.range 108,((6860:ℤ)+8*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem uAmj:
  (∑ i∈Finset.range 108,
   (((((1714:ℕ):ℤ)+2*i+1)*(((4:ℕ):ℤ)*i+((8922+1714:ℕ):ℤ)+5*i+1)))) =
   2189743362:=by
 have h:=uxM 108 18242455 36709 18
 have eq:(∑ i∈Finset.range 108,
   (((((1714:ℕ):ℤ)+2*i+1)*(((4:ℕ):ℤ)*i+((8922+1714:ℕ):ℤ)+5*i+1)))) =
   ∑ i∈Finset.range 108,((18242455:ℤ)+(36709:ℤ)*(i:ℤ)+18*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw[eq]
 generalize (∑ i∈Finset.range 108,((18242455:ℤ)+(36709:ℤ)*(i:ℤ)+18*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
def rebate75:Fin 6→ℤ:= ![0,0,0,39091917760,0,0]
def uie(q H:ℕ)(n:Fin 6→ℤ):ℤ:=
 let T:ℤ:=q*uc0.seed
 ∑ c,n c*((ukW c).1*(T+1)+(ukW c).2.1*H+(ukW c).2.2*q +
  ukY c*(T+(uc0.s:ℤ)*H+1)-rebate75 c*q +
  ukw c*(T+1)+ukx c*H)
theorem uAEc(q H:ℕ)(n:Fin 6→ℕ):
  uxv uc0 q H n=uie q H (fun c=>n c):=by
 unfold uxv uie
 apply Finset.sum_congr rfl
 intro c _
 have hp:primaryDebt uc0 q H c =
   (ukW c).1*(q*uc0.seed+1) +
   (ukW c).2.1*H+(ukW c).2.2*q:=by
  fin_cases c<;>
   norm_num[primaryDebt,ukW,uc0,Plan.base,classOrder,classPrimary,classMiss,
    uA3e.1,uA3e.2,
    uA3f.1,uA3f.2,
    uA3g.1,uA3g.2,
    uA3m.1,uA3m.2,
    uA3n.1,uA3n.2,
    uA3q.1,uA3q.2,
    uA3r.1,uA3r.2,
    uA3v.1,uA3v.2,
    uA3w.1,uA3w.2,
    uA3x.1,uA3x.2]<;>
   ring
 have hr:regularDebt uc0 q H c =
   ukY c*(q*uc0.seed+(uc0.s:ℤ)*H+1)-rebate75 c*q:=by
  fin_cases c
  ·simp[regularDebt,rebate75,ukY,ubo.TightTests,ubo.Slice]
  ·simp[regularDebt,rebate75,ukY,ubo.TightTests,ubo.Slice,Plan.base,classPrimary,classMiss]
   exact Fintype.card_eq_zero_iff.mpr ⟨fun a=>Fin.elim0 a.1.1⟩
  ·simp[regularDebt,rebate75,ukY,ubo.TightTests,ubo.Slice]
  ·change (Fintype.card (ubo.TightTests 3763 1714 735 8922 q
    (q*576919503+1714*H)):ℤ)=2826075*((q:ℤ)*576919503+1714*H+1)-39091917760*q
   have ct:=ubo.uvV 3763 1714 735 8922 q (q*576919503+1714*H) (by decide) (by decide) (by omega)
   rw[show ubo.usd 3763 1714 735 8922=234551506560 by decide] at ct
   generalize Fintype.card (ubo.TightTests 3763 1714 735 8922 q (q*576919503+1714*H))=nn at ct ⊢
   clear*-ct
   zify at ct
   norm_num at ct ⊢
   linarith only[ct]
  ·simp[regularDebt,rebate75,ukY,ubo.TightTests,ubo.Slice]
  ·simp[regularDebt,rebate75,ukY,ubo.TightTests,ubo.Slice]
 have ht:unv uc0 q H c =
   ukw c*(q*uc0.seed+1)+ukx c*H:=by
  fin_cases c
  ·simp[unv,ukw,ukx]
  ·simp[unv,ukw,ukx]
  ·change usa 1714 (8922+1714) (q*576919503) H 108 4 =
    787104*((q:ℤ)*576919503+1)+2189743362*H
   rw[u81,uAmh,uAmj]
   push_cast;ring
  ·simp[unv,ukw,ukx]
  ·change usa 1714 (8922+1714) (q*576919503) H 222 1 =
    429792*((q:ℤ)*576919503+1)+4867590426*H
   rw[u81,uAmg,uAmi]
   push_cast;ring
  ·simp[unv,ukw,ukx]
 rw[hp,hr,ht]
 ring
def unW(n:Fin 6→ℤ):ℤ:=
 2*((uc0.base:ℤ)*A6430+(∑ c,n c*classMiss uc0 c) +
  ((uc0.b:ℤ)+uc0.boost)*n 5)-1
def ukX(q H h:ℕ)(a:Profile):ℤ:=
 let W:=unW a.counts
 let T:ℤ:=q*uc0.seed
 momentFormula umw W T q h a.tau 1 -
  momentFormula umg (W-a.wf) (T-H) q h a.tau 2 -
  2*uie q H a.counts
def ukQ(q H h:ℕ):ℤ:=
 let T:ℤ:=q*uc0.seed
 1714*(umU umw T q h -
     umU umg (T-H) q h) -
 2*(umj:ℤ)*(T+(uc0.s:ℤ)*H+1)
def uf6(q H h:ℕ)(a:Profile)(r:ℤ):ℤ:=
 ukX q H h a+ukQ q H h*r
def uxV(a:Profile)(r:ℤ):Prop:=
 let W:=unW a.counts+1714*r
 1048575*((uc0.J:ℤ)+uc0.s)+a.tau*uc0.s<=W /\
 1048575*((uc0.J:ℤ)+uc0.s-5)+a.tau*(uc0.s-1)<=W-a.wf /\
 ∀ q:ℕ,q=1\/q=2 -> ∀ c:Fin 3,
  0<uf6 q (uiF q c) (uiG q c) a r
theorem uAE0(a:Profile)(r B:ℤ)(hb:0<=B)(upper:a.wf<=5675552)
  (ht:0<=a.wf-5242874)(hn0:0<=a.n0)(hn1:0<=a.n1)(hv:0<=a.n3)
  (hE:0<=a.e2)(_hf:0<=a.e1)(hr:0<=r)(hfle:a.e1<=a.n1)
  (hZ:2097176+16*a.n3+a.e2+4*B<=8*(a.wf-5242874)+12*a.n0+7*a.n1)
  (hzt:a.tau<=a.wf-5242874)
  (hzsup:a.tau<=r+a.n0+a.n3+a.e2+a.e1+B)
  (hplane:(a.wf-5242874)+2*(a.n0+a.n1)<=535572)
  (hderiv:1000*(a.wf-5242874)+1360*(a.n0+a.n1)<336766001+1053*a.n3)
  (band:(20971520+690*a.n3<=110*a.n0+175*a.n1+85*(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176)))
  (hEv:a.e2+3*a.n3<=296265)
  (hMode:50000<=a.n1/\a.n1<=95000)
  (geo:Geo (a.wf-5242874) a.n0 a.n1 a.n3 a.e2 B):
  uxV a r:=by
 set t:ℤ:=a.wf-5242874
 have hwf:a.wf=t+5242874:=by dsimp[t];omega
 have hWexp:unW a.counts =
   12024503495-1470*(a.n0+a.n1)-1026*a.e2+216*a.e1:=by
  unfold unW Profile.counts uc0 Plan.base classMiss A6430
  rw[Fin.sum_univ_six]
  simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
  ring
 refine⟨?_, ?_, ?_⟩
 ·dsimp only
  rw[hWexp]
  change 1048575*((8922:ℤ)+1714)+a.tau*1714<=_
  obtain⟨sp,alt⟩:=geo
  rcases alt with g|g|g|g<;>linarith
 ·dsimp only
  rw[hWexp,hwf]
  change 1048575*((8922:ℤ)+1714-5)+a.tau*(1714-1)<=_
  obtain⟨sp,alt⟩:=geo
  rcases alt with g|g|g|g<;>linarith
 ·have all:=uAeH t a.n0 a.n1 a.n3 a.e2 a.tau r B a.e1 _hf hfle hn0 hn1 hv hE hr hb
   (by omega) hzt (by omega) hplane hderiv hEv hMode geo band hZ
  obtain⟨c0,c1,c2,c3,c4,c5⟩:=all
  intro q hq c
  rcases hq with rfl | rfl<;>fin_cases c
  ·have hval:uf6 1 (uiF 1 0) (uiG 1 0) a r =
     -2547294323354059519813+8816810434393868*t+20554836986711998*a.n0+10275446254872534*a.n1-9916983977851086*a.n3+620348740356442*a.e2-847421960113225*a.tau+846149576269406*r+76106608337592*a.e1:=by
    unfold uf6 ukX ukQ umU
     momentFormula uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,rebate75,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 0) (uiG 1 0) a r
   rw[hval];exact c0
  ·have hval:uf6 1 (uiF 1 1) (uiG 1 1) a r =
     -2547436777258609723447+8816809868933709*t+20554915666345976*a.n0+10275525593766222*a.n1-9916624684655342*a.n3+620167080505912*a.e2-847452984484206*a.tau+845496885379640*r+75994041385224*a.e1:=by
    unfold uf6 ukX ukQ umU
     momentFormula uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,rebate75,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 1) (uiG 1 1) a r
   rw[hval];exact c1
  ·have hval:uf6 1 (uiF 1 2) (uiG 1 2) a r =
     -2547549253382505631116+8816778844562728*t+20554995559708196*a.n0+10275605487128442*a.n1-9916624684655342*a.n3+620222842811788*a.e2-847390881393018*a.tau+845403730806276*r+75982301952408*a.e1:=by
    unfold uf6 ukX ukQ umU
     momentFormula uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,rebate75,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 2) (uiG 1 2) a r
   rw[hval];exact c2
  ·have hval:uf6 2 (uiF 2 0) (uiG 2 0) a r =
     -5094588642292924553142+17633620853505029*t+41109673937795190*a.n0+20550892491934092*a.n1-19833967938512510*a.n3+1240697479637516*a.e2-1694843918757552*a.tau+1692299151071628*r+152213216543208*a.e1:=by
    unfold uf6 ukX ukQ umU
     momentFormula uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,rebate75,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 0) (uiG 2 0) a r
   rw[hval];exact c3
  ·have hval:uf6 2 (uiF 2 1) (uiG 2 1) a r =
     -5094873550102024960410+17633619722584711*t+41109831297063146*a.n0+20551051169721468*a.n1-19833249352121022*a.n3+1240334159936456*a.e2-1694905967499514*a.tau+1690993769292096*r+151988082638472*a.e1:=by
    unfold uf6 ukX ukQ umU
     momentFormula uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,rebate75,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 1) (uiG 2 1) a r
   rw[hval];exact c4
  ·have hval:uf6 2 (uiF 2 2) (uiG 2 2) a r =
     -5095098502349816775748+17633557673842749*t+41109991083787586*a.n0+20551210956445908*a.n1-19833249352121022*a.n3+1240445684548208*a.e2-1694781761317138*a.tau+1690807460145368*r+151964603772840*a.e1:=by
    unfold uf6 ukX ukQ umU
     momentFormula uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,rebate75,ukW,ukY,ukw,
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
attribute [local irreducible] rankKerD localMoment
section
noncomputable def ulZ {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):ℕ:=
 2*(uc0.base*A6430+(∑ i,missed uc0 f i) +
  (uc0.b+uc0.boost)*(three f).card)-1
def u3c{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
  (d:K[X][X])(rho:K[X]):Prop:=
 let S:=uc0.s
 let J:=uc0.J
 let T:=q*uc0.seed
 let H:=mixed q f.F
 let W:=ulZ f+1714*rho.natDegree
 let R:= ↥(regularSites f)
 let E:= ↥(exceptionalSites f)
 (∑ i,Fintype.card (Seeds (primary uc0 f i) S q T)) +
  (∑ i:R,Fintype.card (ubo.TightTests (primaryTest uc0 f i.val) S (missed uc0 f i.val) J q (T+S*H))) +
  Fintype.card (ud2 E S (J+S) T H (fun e=>missed uc0 f e.val)) +
  Fintype.card (uwS 857 J S (T+S*H) rho.natDegree) +
  Fintype.card (GradedSlots wY (W-f.WF) (S-1) q (T-H) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY W S q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary uc0 f i-f.k i) (S-1) q (T-H))) +
  Fintype.card (ud7 E S (J+S) T H (fun e=>missed uc0 f e.val) (fun e=>tailDegree f e.val))
def u3b{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
  (d:K[X][X])(rho:K[X]):Prop:=
 ∀ u:Global K wY (ulZ f+2*857*rho.natDegree) uc0.s q (q*uc0.seed),
  (changedOrdinate (shearRatio d) (source q (q*uc0.seed) u)).natDegree<=uc0.J ->
  u0J f.F rho 857 uc0.J (q*uc0.seed+uc0.s*mixed q f.F) u=0 ->
  umZ (rho^(2*857))∣resultant f.F (source q (q*uc0.seed) u) 1 uc0.s
private theorem uAE1(q H h:ℕ)(hq:q=1\/q=2)(hi:H<=42*q)
  (room:h+5*q<=H)(a:Profile)(r:ℤ)
  (positive: ∀ c:Fin 3,0<uf6 q (uiF q c) (uiG q c) a r):
  0<uf6 q H h a r:=by
 have p₀:0<uf6 q (5*q) 0 a r:=positive 0
 have p₁:0<uf6 q (42*q) 0 a r:=positive 1
 have p₂:0<uf6 q (42*q) (37*q) a r:=positive 2
 have debtLine:37*(q:ℤ)*uie q H a.counts =
   (42*(q:ℤ)-H)*uie q (5*q) a.counts +
   ((H:ℤ)-5*q-h)*uie q (42*q) a.counts +
   h*uie q (42*q) a.counts:=by
  unfold uie
  push_cast
  simp only[Finset.mul_sum,<- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _;ring
 have eq:37*(q:ℤ)*ukX q H h a =
   (42*(q:ℤ)-H)*ukX q (5*q) 0 a +
   ((H:ℤ)-5*q-h)*ukX q (42*q) 0 a +
   h*ukX q (42*q) (37*q) a:=by
  unfold ukX
  push_cast
  have lhs:=uABE umw q H h (unW a.counts)
   (q*uc0.seed) a.tau 1 0
  have rhs:=uABE umg q H h (unW a.counts-a.wf)
   (q*uc0.seed) a.tau 2 1
  simp only[zero_mul,sub_zero,one_mul] at lhs rhs
  linear_combination lhs-rhs-2*debtLine
 have delta:37*(q:ℤ)*ukQ q H h =
   (42*(q:ℤ)-H)*ukQ q (5*q) 0 +
   ((H:ℤ)-5*q-h)*ukQ q (42*q) 0 +
   h*ukQ q (42*q) (37*q):=by
  unfold ukQ umU
  push_cast;ring
 have eq':37*(q:ℤ)*uf6 q H h a r =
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
 rcases(show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 ·have:=mul_pos e p₀;have:=mul_nonneg z₁ p₁.le;have:=mul_nonneg z₂ p₂.le;omega
 ·have:=mul_nonneg z₀ p₀.le;have:=mul_pos e p₁;have:=mul_nonneg z₂ p₂.le;omega
 ·have:=mul_nonneg z₀ p₀.le;have:=mul_nonneg z₁ p₁.le;have:=mul_pos e p₂;omega
private theorem uAQE{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
  (cap: ∀ i,f.k i<=3):
  (ulZ f:ℤ)=unW (fun c=>classCount f c):=by
 exact uBQM uc0 (by decide) (missed uc0 f) (pointClass f) (classCount f) (three f)
  (fun i=>(uAAB uc0 f i (cap i)).2.1) (sum_class f (classMiss uc0))
  (uASf f cap).2.2.2.2.2.symm
theorem uAPv{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(height:mixed q f.F<=42*q)
  {z:K}{P:K[X]}{Az:Finset I}(native:NativeAt f z P Az)
  (cap: ∀ i,f.k i<=3)(d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (rho:K[X])(pass:uxV (nativeProfile native d.natDegree) rho.natDegree):
  u3c f d rho:=by
 let p:=uc0
 let H:=mixed q f.F
 let h:=seedDegree d
 let tau:=d.natDegree
 let r:=rho.natDegree
 let W:=ulZ f+1714*r
 let T:=q*p.seed
 let a:=nativeProfile native tau
 have wEq:(W:ℤ)=unW a.counts+1714*(r:ℤ):=by
  dsimp only[W]
  push_cast
  rw[<- uAAQ native cap tau,uAQE f cap]
 have aW:a.wf=(f.WF:ℤ):=by simp only[a,nativeProfile,native.weight]
 have aT:a.tau=(tau:ℤ):=rfl
 have hrooms:f.WF<=W/\1048575*(p.J+p.s)+tau*p.s<=W /\
   1048575*(p.J-4+(p.s-1))+tau*(p.s-1)<=W-f.WF:=by
  have sr:=pass.1
  have cr:=pass.2.1
  rw[<- wEq,aT] at sr
  rw[<- wEq,aW,aT] at cr
  dsimp only[p,uc0] at sr cr ⊢
  omega
 obtain⟨wle,sr,cr⟩:=hrooms
 have hshape:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hseedRooms:H<=T/\q*(p.J+p.s)+h*p.s<=T+1 /\
   q*(p.J-4+(p.s-1))+h*(p.s-1)<=T-H+1:=by
  dsimp only[T,p,uc0,H,h] at *
  rcases hq with rfl | rfl<;>omega
 obtain⟨hT,ss,cs⟩:=hseedRooms
 have pos:=uAE1 q H h hq height hshape a r (pass.2.2 q hq)
 have src:=(ufl 1048575 W p.s q T p.J tau h (by decide) sr ss).1
 have cof:=(ufl 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h (by decide) cr cs).2
 have hsrcEq:rectangleDimension 1048575 W p.s q T p.J tau h 1 =
   momentFormula umw W ((q:ℤ)*p.seed) q h tau 1:=by
  change rectangleDimension 1048575 W 1714 q (q*576919503) 8922 tau h 1 =
   momentFormula umw W ((q:ℤ)*576919503) q h tau 1
  have ht:((q*576919503:ℕ):ℤ)=(q:ℤ)*576919503:=by push_cast;rfl
  rw[<- ht]
  exact(ufm 1048575 W 1714 q (q*576919503) 8922 tau h 1 (by decide) (by decide)).trans
   (congrArg (fun m=>momentFormula m W (q*576919503:ℕ) q h tau 1) uAl8)
 have hcofEq:rectangleDimension 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h 2 =
   momentFormula umg ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2:=by
  change rectangleDimension 1048575 (W-f.WF) 1713 q (q*576919503-H) 8918 tau h 2 =
   momentFormula umg ((W:ℤ)-f.WF) ((q:ℤ)*576919503-H) q h tau 2
  have ht:((q*576919503-H:ℕ):ℤ)=(q:ℤ)*576919503-H:=by
   rw[Nat.cast_sub hT,Nat.cast_mul,Nat.cast_ofNat]
  rw[<- Nat.cast_sub wle,<- ht]
  exact(ufm 1048575 (W-f.WF) 1713 q (q*576919503-H) 8918 tau h 2 (by decide) (by decide)).trans
   (congrArg (fun m=>momentFormula m (W-f.WF:ℕ) (q*576919503-H:ℕ) q h tau 2) uAau)
 rw[hsrcEq] at src
 rw[hcofEq] at cof
 have hprim: ∀ i:I,primary p f i<=5500:=by
  intro i;have hi0:=cap i;unfold uoj.primary missed;dsimp only[p,uc0,Plan.base];interval_cases e0:f.k i<;>split_ifs<;>decide
 have debt:=uAin p f cap H hT (by decide)
  (fun i=>by have:=hprim i;dsimp only[p,uc0] at *;rcases hq with rfl | rfl<;>omega)
  (fun i=>by have:=hprim i;have:=Nat.sub_le (primary p f i) (f.k i);dsimp only[p,uc0] at *;rcases hq with rfl | rfl<;>omega)
 have de:uxv p q H (classCount f)<=uie q H a.counts:=
  le_of_eq ((uAEc q H (classCount f)).trans
   (congrArg (uie q H) (uAAQ native cap tau)))
 have debt':=le_trans debt de
 let extRows:=Fintype.card (uwS 857 p.J p.s (T+p.s*H) r)
 have eRows:(extRows:ℤ)=(umj:ℤ)*((q:ℤ)*p.seed+(p.s:ℤ)*H+1)*r:=by
  dsimp only[extRows,T,p]
  rw[uAeG,uAEy]
  push_cast;rfl
 have hwfEq:momentFormula umw W ((q:ℤ)*p.seed) q h tau 1 -
   momentFormula umg ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2 -
   2*uie q H a.counts-2*(extRows:ℤ)=uf6 q H h a r:=by
  unfold uf6 ukX ukQ umU momentFormula
  rw[wEq,<- aW,<- aT,eRows]
  ring
 have hpos':0 < momentFormula umw W ((q:ℤ)*p.seed) q h tau 1 -
   momentFormula umg ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2 -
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
def u3a(u₀ u₁:I->K)(q:ℕ)(S:Finset K)(P:K->K[X])(Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K))(E:Finset K),Q≠0/\Q.natDegree<=15778 /\
  E.card<=2097152*(42*q)+10000000000000000*q /\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=576991491*q) /\
  ubm Q wY<=17049259247 /\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0) /\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(3028:ℤ)*((Az z).card-(A6430:ℤ))<=324332899)
private theorem uAiv{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {z:K}{P:K[X]}{Az:Finset I}(d:NativeAt f z P Az)(agreement:A6430<=Az.card):
  ulZ f < ∑ i,if i∈Az then 2*primary uc0 f i else 2*missed uc0 f i:=by
 exact uA3S f.k (missed uc0 f) Az uc0.base (uc0.b+uc0.boost) A6430
  (uld.upI d) (by decide) agreement
private theorem uAeR(w reg ex3 ex2 ex1 wf c lineSum ordSum gap:ℤ)
  (hwt:w+1470*reg <=
    2*(3028*(A6430:ℤ)+735*reg+108*ex1+222*ex2 +
     735*ex3)-1+1714*(wf-1048574))
  (hord:(2*3028)*c+2*735*ex3+1714*ordSum<=lineSum)
  (charge:gap=wf-1048574-ordSum)
  (hg:gap<=86000)(he:ex2<=296265)(hu:ex2+9*ex1+16*ex3<=2187400)(hv:0<=ex3):
  w-lineSum+2*3028*(c-(A6430:ℤ))<=324332899:=by
 linarith only[hwt,hord,charge,hg,he,hu,hv]
private theorem uAGW(a r u e:ℕ)
  (z:a=uc0.b*r+uc0.u*u+uc0.v*e):a=735*r+108*u+222*e:=by
 dsimp only[uc0] at z
 simpa only [Nat.zero_mul,Nat.add_zero] using z
private theorem uAhe(w reg ex3 ex2 ex1 wf:ℕ)(hwf:wf<=5675552)
  (hev:ex2+3*ex3<=296265)(hv:ex3<=98755)(hu:ex2+9*ex1+16*ex3<=2187400)
  (h:w+2*735*reg <=
   2*(3028*1476501+(735*reg+108*ex1+222*ex2)+(735+0)*ex3)-1 +
   1714*(wf-1048574)):w<=17049259247:=by
 have h1:wf-1048574<=4626978:=by omega
 have hx:1<=2*(3028*1476501+(735*reg+108*ex1+222*ex2)+(735+0)*ex3):=by
  exact Nat.succ_le_of_lt (Nat.mul_pos (by decide)
   (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _))
 have hw:=h.trans (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left _ h1))
 have h6:=Nat.add_le_add_right hw 1
 rw[add_right_comm (_-1) _ 1,Nat.sub_add_cancel hx] at h6
 norm_num at h6
 linarith only[h6,hev,hv,hu,Nat.zero_le ex3]
private theorem uAhf(w reg ex3 ex2 ex1 wf:ℕ)(hwf:1048574<=wf)
  (h:w+2*735*reg <=
   2*(3028*1476501+(735*reg+108*ex1+222*ex2)+(735+0)*ex3)-1 +
   1714*(wf-1048574)):
  (w:ℤ)+1470*(reg:ℤ) <=
   2*(3028*(1476501:ℤ)+735*(reg:ℤ)+108*(ex1:ℤ)+222*(ex2:ℤ)+735*(ex3:ℤ))-1 +
   1714*((wf:ℤ)-1048574):=by
 have hx:1<=2*(3028*1476501+(735*reg+108*ex1+222*ex2)+(735+0)*ex3):=by
  exact Nat.succ_le_of_lt (Nat.mul_pos (by decide)
   (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _))
 zify [hwf,hx] at h
 linarith only[h]
theorem uAEz{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(wfLo:5242874<=f.WF)(wfHi:f.WF<=5675552)
  (height:mixed q f.F<=42*q)(kcap: ∀ i,f.k i<=3)
  (plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)<=535572)
  (deriv:ujF.DerivativeGate f)
  (evCap:ucu.exceptionalCount f+3*(three f).card<=296265)
  (vCap:(three f).card<=98755)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
  (agreement: ∀ t∈S,A6430<=(Az t).card)
  (gap: ∀ t∈S,G_val f.WF f.k (Az t)<86001)
  {z:K}(hz:z∈S)(d:NativeAt f z (P z) (Az z))
  (s:ubh d.D)(mid:d.D.gj 1=0)(mzero:(f.F.coeff 1).coeff 2=0)
  (R T:FractionRing K[X])
  (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (band:(20971520+690*(d.D.n3:ℤ)<=110*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+85*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)))
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)(stable:tax d.D=den.natDegree)
  (rho:K[X])(pn:rho≠0)(away: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0)
  (supply:u9X d.D rho.natDegree)
  (bad:Finset K)(badCard:bad.card<=10000000000000000*q)
  (units: ∀ t∈S,t ∉ bad->IsCoprime rho (((ubu f.F t).coeff 1).eval (P t)))
  (side:50000<=d.D.n1/\d.D.n1<=95000)
  (geo:∀ B:Finset (AlgebraicClosure K),
    (∀ x∈B,(∀ i:I,ucP.ι (BinaryIRSProfile.domain i)≠x) /\
     ((d.D.gj 2).map ucP.ι).eval x=0/\((d.D.gj 0).map ucP.ι).eval x=0) ->
    Geo ((d.D.W_F:ℤ)-5242874) d.D.n0 d.D.n1 d.D.n3 (exceptional d.D) B.card)
  (jetFactor:u3b f den rho):
  u3a u₀ u₁ q S P Az:=by
 have dcap: ∀ i,d.D.k i<=3:=fun i=>d.orders.symm ▸ kcap i
 obtain⟨c0,c1,_,c3⟩:=ueQ d kcap
 have hExEq:ucu.exceptionalCount f=exceptional d.D:=ucu.uss d
 have h3eq:(three f).card=count f.k 3:=rfl
 have hPlaneD:(d.D.W_F-5242874)+2*(d.D.n0+d.D.n1)<=535572:=by
  rw[d.weight,c0,c1];exact plane
 have hEvD:exceptional d.D+3*d.D.n3<=296265:=by
  rw[<- hExEq,c3,<- h3eq];exact evCap
 obtain⟨B,_,countB,common⟩:=supply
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
   obtain⟨g,gn,_,fact⟩:=udk.u6m (d.D.gj 2) d.D.ucc
   have hdn:denominator (d.D.gj 2)≠0:=fun h=>d.D.ucc (by simpa [h] using fact.symm)
   have hd:=congrArg Polynomial.natDegree fact
   rw[Polynomial.natDegree_mul gn hdn] at hd
   omega
  exact hden.trans hDegG2
 have hpass:uxV (nativeProfile d den.natDegree) rho.natDegree:=by
  apply uAE0 (nativeProfile d den.natDegree) rho.natDegree B.card
  ·exact Int.natCast_nonneg _
  ·simp only[nativeProfile,d.weight];omega
  ·simp only[nativeProfile];rw[d.weight];omega
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact_mod_cast u0L d.D
  ·simp only[nativeProfile];omega
  ·simp only[nativeProfile,<- stable];rw[d.weight] at hzt ⊢;omega
  ·simp only[nativeProfile,<- stable];unfold exceptional finiteOnes at taxB;omega
  ·simp only[nativeProfile]
   have hw:5242874<=d.D.W_F:=by rw[d.weight];exact wfLo
   have h1:((d.D.W_F-5242874:ℕ):ℤ)+2*((d.D.n0:ℤ)+d.D.n1)<=535572:=by
    exact_mod_cast hPlaneD
   rwa [Nat.cast_sub hw] at h1
  ·unfold ujF.DerivativeGate at deriv
   simp only[nativeProfile,d.weight,c0,c1]
   omega
  ·exact band
  ·simp only[nativeProfile];unfold exceptional at hEvD;exact_mod_cast hEvD
  ·simpa only [nativeProfile] using (show 50000<=(d.D.n1:ℤ)/\(d.D.n1:ℤ)<=95000 from by exact_mod_cast side)
  ·exact geo B common
 have hsurp:=uAPv hq f height d kcap den red rho hpass
 have hH:mixed q f.F<=q*uc0.seed:=
  height.trans (by simpa only [Nat.mul_comm 42 q] using Nat.mul_le_mul_left q (by decide:42<=uc0.seed))
 have hwf:wY-1<=f.WF:=(by decide:wY-1<=5242874).trans wfLo
 obtain⟨Q,Eold,qn,qd,lossOld,seed,wt,ord,capture⟩:=
  uAiX uc0 rfl (by decide) (by decide) (ulZ f) 857
   f mzero den red hH hwf rho pn away jetFactor
   (by rw[show 2*857=1714 by decide];exact hsurp)
 have qd':Q.natDegree<=15778:=qd.trans (by decide:uc0.J+4*uc0.s<=15778)
 let E:=Eold∪bad
 have hLoss:E.card<=2097152*(42*q)+10000000000000000*q:=
  (Finset.card_union_le Eold bad).trans
   (Nat.add_le_add (lossOld.trans (Nat.mul_le_mul_left 2097152 height)) badCard)
 have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree<=576991491*q:=by
  intro j a
  have h2:q*uc0.seed+uc0.s*mixed q f.F<=576991491*q:=by
   change q*576919503+1714*mixed q f.F<=576991491*q;omega
  exact(seed j a).trans h2
 have hEx2Eq:(ex2 f).card=ucu.exceptionalCount f:=by
  have same:ujU d.D=ex2 f:=(uAVg d).2
  rw[<- same,urY]
  exact(ucu.uss d).symm
 have hMix:(ex2 f).card+9*(ex1 f).card+16*(three f).card<=2187400:=by
  have cnt:(ex1 f).card<=count f.k 1:=by
   apply Finset.card_le_card
   intro i hi
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
  rw [hEx2Eq,hExEq,h3eq,<-c3]
  unfold exceptional
  rw [<-c1] at cnt
  clear*-cnt hPlaneD hZ
  omega
 have hms:(∑ i,missed uc0 f i)=735*(regular f).card+108*(ex1 f).card+222*(ex2 f).card:=by
  exact uAGW _ _ _ _ (uAiT uc0 rfl f kcap)
 have hbase3000:uc0.base=3028:=by decide
 have hw1:wY-1=1048574:=by decide
 have hWmax:ubm Q wY<=17049259247:=by
  unfold ulZ at wt
  rw[hms,hbase3000,hw1] at wt
  dsimp only[uc0,A6430] at wt
  have hev':(ex2 f).card+3*(three f).card<=296265:=by rw[hEx2Eq];exact evCap
  exact uAhe _ _ _ _ _ _ wfHi hev' vCap hMix wt
 have hRoot: ∀ t∈S,t ∉ E->BCHKSSubstitutionVanish.triEval Q t (P t)=0:=by
  intro t ht he
  obtain⟨b⟩:=native t ht
  have pd:(P t).natDegree<=wY:=b.message ▸ b.D.hPdeg
  have eq:evalContact (ubu f.F t) (P t)=0:=by
   rw[<- b.message,<- b.contact]
   unfold ubY.ubN.F
   exact b.D.hFvan
  have fit (i:I):i∈Az t↔(P t).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval t:=by
   rw[udz,<- b.fitSet,b.fullFits,b.message,b.received]
  exact capture t (fun h=>he (Finset.mem_union_left _ h)) (P t) (Az t) pd eq fit
   (units t ht (fun h=>he (Finset.mem_union_right _ h))) (uAiv b (agreement t ht))
 have hDef: ∀ t∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az t,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(3028:ℤ)*((Az t).card-(A6430:ℤ))<=324332899:=by
  intro t ht
  obtain⟨b⟩:=native t ht
  have hg:G_val f.WF f.k (Az t)<=86000:=by have:=gap t ht;omega
  have hcharge:=uld.uz9 b kcap
  have hord:=uAjL uc0 rfl rfl b kcap
   (fun i=>lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) ord
  unfold ulZ at wt
  rw[hms,hbase3000,hw1] at wt
  dsimp only[uc0,A6430] at wt
  have hfl:1048574<=f.WF:=by omega
  have hwtZ:(ubm Q wY:ℤ)+1470*((regular f).card:ℤ) <=
    2*(3028*(A6430:ℤ)+735*((regular f).card:ℤ)+108*((ex1 f).card:ℤ)+222*((ex2 f).card:ℤ) +
     735*((three f).card:ℤ))-1+1714*((f.WF:ℤ)-1048574):=
   uAhf _ _ _ _ _ _ hfl wt
  have hE2le:((ex2 f).card:ℤ)<=296265:=by rw[hEx2Eq];omega
  change (2*(3028:ℤ))*((Az t).card:ℤ)+2*(735:ℤ)*((three f).card:ℤ) +
   (1714:ℤ)*_<=_ at hord
  exact uAeR _ _ _ _ _ _ _ _ _ _ hwtZ hord hcharge hg hE2le (by exact_mod_cast hMix) (by positivity)
 exact⟨Q,E,qn,qd',hLoss,hSeed,hWmax,hRoot,hDef⟩
theorem uAGi{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(wfLo:5242874<=f.WF)(wfHi:f.WF<=5675552)
  (height:mixed q f.F<=42*q)
  (plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)<=535572)
  (deriv:ujF.DerivativeGate f)
  (evCap:ucu.exceptionalCount f+3*(three f).card<=296265)
  (vCap:(three f).card<=98755)
  (geom:ujF.Geometry f)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
  (agreement: ∀ t∈S,A6430<=(Az t).card)
  (gap: ∀ t∈S,G_val f.WF f.k (Az t)<86001)
  {z:K}(hz:z∈S)(d:NativeAt f z (P z) (Az z))(low:LowRepresentative d)
  (s:ubh d.D)(mid:d.D.gj 1=0)(clean:MiddleStable f z)
  (R T:FractionRing K[X])
  (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (band:(20971520+690*(d.D.n3:ℤ)<=110*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+85*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)))
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)(stable:tax d.D=den.natDegree)
  (large:1000000<S.card)
  (side:50000<=d.D.n1/\d.D.n1<=95000)
  (geo:∀ B:Finset (AlgebraicClosure K),
    (∀ x∈B,(∀ i:I,ucP.ι (BinaryIRSProfile.domain i)≠x) /\
     ((d.D.gj 2).map ucP.ι).eval x=0/\((d.D.gj 0).map ucP.ι).eval x=0) ->
    Geo ((d.D.W_F:ℤ)-5242874) d.D.n0 d.D.n1 d.D.n3 (exceptional d.D) B.card):
  u3a u₀ u₁ q S P Az:=by
 let use(t:K)(ht:t∈S):NativeAt f t (P t) (Az t):=
  if eq:t=z then eq ▸ d else (native t ht).some
 have anchor:use z hz=d:=by simp[use]
 have low':LowRepresentative (use z hz):=anchor.symm ▸ low
 have mid':(use z hz).D.gj 1=0:=anchor.symm ▸ mid
 obtain⟨z₁,h₁,sep⟩:=Finset.exists_mem_ne (s:=S) (by omega) z
 have big:2*(f.WF-5242874)<S.card:=by omega
 have many:mixed q f.F+(f.WF-5242874)/3<S.card:=by rcases hq with rfl | rfl<;>omega
 obtain⟨rho,mon,degree,simple,countSup,points⟩:=
  uAip hq S P Az use hz h₁ sep.symm low' geom clean mid' big many den red
 rw[anchor] at degree countSup points
 have mzero:=d.generic_middle_zero clean mid
 obtain⟨bad,price,units⟩:=uAiq S P Az use z d mzero rho mon
  (fun x hx=>⟨(points x hx).2.1,(points x hx).2.2.2.1⟩)
 have dmax:=d.D.uh3 2
 change (d.D.gj 2).natDegree<=d.D.W_F+1-5242875 at dmax
 rw[d.weight] at dmax
 have dr:rho.natDegree<=432678:=by omega
 have cm:rho.natDegree*mixed q f.F<=432678*(42*q):=Nat.mul_le_mul dr height
 have reserve:432678*(42*q)<=10000000000000000*q:=by
  rw[<- Nat.mul_assoc];exact Nat.mul_le_mul_right q (by decide)
 have away: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0:=by
  intro i zeros
  have mapped:(rho.map (algebraMap K (AlgebraicClosure K))).eval
    (algebraMap K (AlgebraicClosure K) (BinaryIRSProfile.domain i))=0:=by
   rw[eval_map_apply,zeros,map_zero]
  exact(points _ mapped).1 i rfl
 have jfac:u3b f den rho:=by
  intro u capU tests
  exact uAio f den red mzero
   (ulZ f+2*857*rho.natDegree) uc0.s (q*uc0.seed) uc0.J 857
   rho mon simple (fun x hx=>(points x hx).2.2) u capU tests
 have kcap: ∀ i,f.k i<=3:=fun i=>d.orders ▸ low.orderCap i
 exact uAEz hq f wfLo wfHi height kcap plane deriv evCap vCap S P Az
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
def umw:Fin 8→ℕ:= ![21448004,121132966305,2346013311,127016974260884834,876171194866580506485,24819258378499564291,23669515891247,2832225662945]
private theorem uAPq:
  affineMoments 1048575 2414 8882 2415 = ![2917320,4694940320,0,4922994698573840,8914312650442580780,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uAPr:
  affineMoments 1048575 2414 8882 8883 = ![18534306,92907487358,0,97420447363146026,588475584582364849538,0,0,0]:=by
 apply udB 1048575 2414 8882 2415 3234 0 2414 0 2415 0 0 (by decide) _ _ uAPq
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem uAl8:
  affineMoments 1048575 2414 8882 11297=umw:=by
 apply udB 1048575 2414 8882 8883 1207 1 2413 2 2413 2 (-2) (by decide) _ _ uAPr
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
def umg:Fin 8→ℕ:= ![21429467,120974700295,2343099613,126851020512533343,874637465040923455767,24777377275561417721,23629574914235,2827536550021]
private theorem uAEA:
  affineMoments 1048575 2413 8878 2414 = ![2914905,4689110510,0,4916881708467995,8899555892327070950,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uAEB:
  affineMoments 1048575 2413 8878 8878 = ![18515769,92763789838,0,97269769766282587,587237743640147826278,0,0,0]:=by
 apply udB 1048575 2413 8878 2414 3232 0 2413 0 2414 0 0 (by decide) _ _ uAEA
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uAEC:
  affineMoments 1048575 2413 8878 8879 = ![18518182,92785212452,0,97292232980847559,587437172059055647694,0,0,0]:=by
 rw[show (8879:ℕ)=8878+1 by decide,momentsNext,uAEB]
 decide+kernel
private theorem uAED:
  affineMoments 1048575 2413 8878 11291 = ![21429466,120974689004,2343097200,126851008673075431,874637331361604171375,24777348706949476065,23629547669052,2827530727452]:=by
 apply udB 1048575 2413 8878 8879 1206 1 2413 2 2411 2 (-2) (by decide) _ _ uAEC
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem uAau:
  affineMoments 1048575 2413 8878 11292=umg:=by
 rw[show (11292:ℕ)=11291+1 by decide,momentsNext,uAED]
 decide+kernel
theorem uAeH(t n₀ n₁ v E z r B F:ℤ)(hf:0<=F)(hle:F<=n₁)
  (h₀:0<=n₀)(h₁:0<=n₁)(hv:0<=v)(hE:0<=E)(hr:0<=r)(hb:0<=B)
  (upper:t<=432678)(hzt:z<=t)(supply:z<=r+n₀+v+E+F+B)
  (hplane:t+2*(n₀+n₁)<=535572)
  (hderiv:1000*t+1360*(n₀+n₁)<336766001+1053*v)
  (hEv:E+3*v<=296265)
  (hMode:n₁<=50000)
  (geo:Geo t n₀ n₁ v E B)
  (band:(20971520+690*v<=110*n₀+175*n₁+85*(8*t+12*n₀+7*n₁-2097176)))
  (cost:2097176+16*v+E+4*B<=8*t+12*n₀+7*n₁):
  0 < -3019510642013418167615+10827706001655530*t+22810362201789646*n₀+11402752731158766*n₁-11804417644700454*v+589834512949818*E-1472197757442093*z+1470377869602490*r+17036339590158*F /\
  0 < -3020041423774800384053+10827705208765251*t+22810574366639752*n₀+11402965731361054*n₁-11803633814071254*v+589671431132880*E-1472284452127774*z+1468555106533184*r+16949214190104*F /\
  0 < -3020331054022547834724+10827618514079570*t+22810788039768884*n₀+11403179404490186*n₁-11803633814071254*v+589835513122052*E-1472110954949586*z+1468294860855220*r+16935630530028*F /\
  0 < -6039021278051088179466+21655411981881593*t+45620724358434774*n₀+22805505439750100*n₁-23608835266038438*v+1179669024732156*E-2944395511970488*z+2940755736293696*r+34072679146548*F /\
  0 < -6040082841573852612342+21655410396101035*t+45621148688134986*n₀+22805931440154676*n₁-23607267604780038*v+1179342861098280*E-2944568901341850*z+2937110210155084*r+33898428346440*F /\
  0 < -6040662102069347513684+21655237006729673*t+45621576034393250*n₀+22806358786412940*n₁-23607267604780038*v+1179671025076624*E-2944221906985474*z+2936589718799156*r+33871261026288*F:=by
 obtain⟨sp,alt⟩:=geo
 rcases alt with g|g|g|g<;>refine⟨?_,?_,?_,?_,?_,?_⟩<;>linarith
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
abbrev uc0:Plan:=⟨3933,2414,991,8882,0,505277479,0,63,230,0⟩
def u7Y(q:ℕ):CapWitness:=
 ⟨true,1137,10189895128,126,112,427814,11730463132,(if q=1 then 21918261108 else 37972377490),0,0⟩
theorem uAhd(q:ℕ)(hq:q=1\/q=2):
  uhe.allowance 2942 18538 20061491665 370361789 q (505378867*q)
   (5929000000000000000*q) (u7Y q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
def uiF(q:ℕ)(c:Fin 3):ℕ:= ![5*q,42*q,42*q] c
def uiG(q:ℕ)(c:Fin 3):ℕ:= ![0,0,37*q] c
private theorem uA3e:
  rankKerD 2941 2413=14658627230/\localMoment 2941 2413=42349926986152:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uA3f:
  rankKerD 2942 2413=14669915773/\localMoment 2942 2413=42391695139637:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uA3g:
  rankKerD 2942 2414=14674384582/\localMoment 2942 2414=42411019936353:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uA3m:
  rankKerD 3004 2413=15379232570/\localMoment 3004 2413=45037173264505:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uA3n:
  rankKerD 3005 2414=15395516665/\localMoment 3005 2414=45101188647450:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uA3q:
  rankKerD 3170 2413=17369717239/\localMoment 3170 2413=52675368588941:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uA3r:
  rankKerD 3172 2414=17399829957/\localMoment 3172 2414=52796073904693:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uA3v:
  rankKerD 3930 2413=28181304339/\localMoment 3930 2413=99086682255261:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uA3w:
  rankKerD 3931 2413=28197366785/\localMoment 3931 2413=99161256670162:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uA3x:
  rankKerD 3933 2414=28238396809/\localMoment 3933 2414=99353428871802:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
def ukW(c:Fin 6):ℤ×ℤ×ℤ:= ![(4468809,14669915773,-19324796716),(15757352,14658627230,-61092950201),(16284095,15379232570,-64015382945),(41030024,28197366785,-192172201640),(30112718,17369717239,-120705315752),(57092470,28181304339,-266746616541)] c
def ukY:Fin 6→ℤ:= ![0,0,0,4381211,0,0]
def ukw:Fin 6→ℤ:= ![0,0,624204,0,608120,0]
def ukx:Fin 6→ℤ:= ![0,0,1806821352,0,7299876850,0]
def umj:ℕ:=20918517
theorem uAEy:
  (∑ i:Fin 1207,(uc0.J+3*uc0.s+2*i.val+1))=umj:=by
 have total (a:ℕ):(∑ i:Fin 1207,(a+2*i.val+1))=1207*(a+1)+2*(1207*1206/2):=by
  have eq (i:Fin 1207):a+2*i.val+1=(a+1)+2*i.val:=by omega
  simp only[eq,Finset.sum_add_distrib,<- Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul]
  rw[Finset.sum_fin_eq_sum_range]
  have cutEq:(∑ i∈Finset.range 1207,if h:i<1207 then (⟨i,h⟩:Fin 1207).val else 0) =
    ∑ i∈Finset.range 1207,i:=by
   apply Finset.sum_congr rfl
   intro i hi
   simp[Finset.mem_range.mp hi]
  rw[cutEq,Finset.sum_range_id]
  omega
 rw[total]
 decide
private theorem uxM(n:ℕ)(a b c:ℤ):
  6*(∑ i∈Finset.range n,(a+b*(i:ℤ)+c*(i:ℤ)*(i:ℤ))) =
   6*(n:ℤ)*a+3*(n:ℤ)*((n:ℤ)-1)*b +
    (n:ℤ)*((n:ℤ)-1)*(2*(n:ℤ)-1)*c:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Finset.sum_range_succ,mul_add,ih]
  push_cast
  ring
private theorem u81(s J T H depth d:ℕ):
  usa s J T H depth d =
   (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*d))*((T:ℤ)+1) +
   (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*(d*i+J+5*i+1)))*(H:ℤ):=by
 unfold usa
 rw[Finset.sum_mul,Finset.sum_mul,<- Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i _
 ring
private theorem uAmg:
  (∑ i∈Finset.range 230,(((((2414:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ))))=608120:=by
 have h:=uxM 230 2415 2 0
 have eq:(∑ i∈Finset.range 230,(((((2414:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ)))) =
   ∑ i∈Finset.range 230,((2415:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw[eq]
 generalize (∑ i∈Finset.range 230,((2415:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem uAmi:
  (∑ i∈Finset.range 230,
   (((((2414:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((8882+2414:ℕ):ℤ)+5*i+1)))) =
   7299876850:=by
 have h:=uxM 230 27282255 37084 12
 have eq:(∑ i∈Finset.range 230,
   (((((2414:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((8882+2414:ℕ):ℤ)+5*i+1)))) =
   ∑ i∈Finset.range 230,((27282255:ℤ)+(37084:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw[eq]
 generalize (∑ i∈Finset.range 230,((27282255:ℤ)+(37084:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem uAmh:
  (∑ i∈Finset.range 63,(((((2414:ℕ):ℤ)+2*i+1)*((4:ℕ):ℤ))))=624204:=by
 have h:=uxM 63 9660 8 0
 have eq:(∑ i∈Finset.range 63,(((((2414:ℕ):ℤ)+2*i+1)*((4:ℕ):ℤ)))) =
   ∑ i∈Finset.range 63,((9660:ℤ)+8*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw[eq]
 generalize (∑ i∈Finset.range 63,((9660:ℤ)+8*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem uAmj:
  (∑ i∈Finset.range 63,
   (((((2414:ℕ):ℤ)+2*i+1)*(((4:ℕ):ℤ)*i+((8882+2414:ℕ):ℤ)+5*i+1)))) =
   1806821352:=by
 have h:=uxM 63 27282255 44329 18
 have eq:(∑ i∈Finset.range 63,
   (((((2414:ℕ):ℤ)+2*i+1)*(((4:ℕ):ℤ)*i+((8882+2414:ℕ):ℤ)+5*i+1)))) =
   ∑ i∈Finset.range 63,((27282255:ℤ)+(44329:ℤ)*(i:ℤ)+18*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw[eq]
 generalize (∑ i∈Finset.range 63,((27282255:ℤ)+(44329:ℤ)*(i:ℤ)+18*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
def rebate75:Fin 6→ℤ:= ![0,0,0,71374206328,0,0]
def uie(q H:ℕ)(n:Fin 6→ℤ):ℤ:=
 let T:ℤ:=q*uc0.seed
 ∑ c,n c*((ukW c).1*(T+1)+(ukW c).2.1*H+(ukW c).2.2*q +
  ukY c*(T+(uc0.s:ℤ)*H+1)-rebate75 c*q +
  ukw c*(T+1)+ukx c*H)
theorem uAEc(q H:ℕ)(n:Fin 6→ℕ):
  uxv uc0 q H n=uie q H (fun c=>n c):=by
 unfold uxv uie
 apply Finset.sum_congr rfl
 intro c _
 have hp:primaryDebt uc0 q H c =
   (ukW c).1*(q*uc0.seed+1) +
   (ukW c).2.1*H+(ukW c).2.2*q:=by
  fin_cases c<;>
   norm_num[primaryDebt,ukW,uc0,Plan.base,classOrder,classPrimary,classMiss,
    uA3e.1,uA3e.2,
    uA3f.1,uA3f.2,
    uA3g.1,uA3g.2,
    uA3m.1,uA3m.2,
    uA3n.1,uA3n.2,
    uA3q.1,uA3q.2,
    uA3r.1,uA3r.2,
    uA3v.1,uA3v.2,
    uA3w.1,uA3w.2,
    uA3x.1,uA3x.2]<;>
   ring
 have hr:regularDebt uc0 q H c =
   ukY c*(q*uc0.seed+(uc0.s:ℤ)*H+1)-rebate75 c*q:=by
  fin_cases c
  ·simp[regularDebt,rebate75,ukY,ubo.TightTests,ubo.Slice]
  ·simp[regularDebt,rebate75,ukY,ubo.TightTests,ubo.Slice,Plan.base,classPrimary,classMiss]
   exact Fintype.card_eq_zero_iff.mpr ⟨fun a=>Fin.elim0 a.1.1⟩
  ·simp[regularDebt,rebate75,ukY,ubo.TightTests,ubo.Slice]
  ·change (Fintype.card (ubo.TightTests 3933 2414 991 8882 q
    (q*505277479+2414*H)):ℤ)=4381211*((q:ℤ)*505277479+2414*H+1)-71374206328*q
   have ct:=ubo.uvV 3933 2414 991 8882 q (q*505277479+2414*H) (by decide) (by decide) (by omega)
   rw[show ubo.usd 3933 2414 991 8882=428245237968 by decide] at ct
   generalize Fintype.card (ubo.TightTests 3933 2414 991 8882 q (q*505277479+2414*H))=nn at ct ⊢
   clear*-ct
   zify at ct
   norm_num at ct ⊢
   linarith only[ct]
  ·simp[regularDebt,rebate75,ukY,ubo.TightTests,ubo.Slice]
  ·simp[regularDebt,rebate75,ukY,ubo.TightTests,ubo.Slice]
 have ht:unv uc0 q H c =
   ukw c*(q*uc0.seed+1)+ukx c*H:=by
  fin_cases c
  ·simp[unv,ukw,ukx]
  ·simp[unv,ukw,ukx]
  ·change usa 2414 (8882+2414) (q*505277479) H 63 4 =
    624204*((q:ℤ)*505277479+1)+1806821352*H
   rw[u81,uAmh,uAmj]
   push_cast;ring
  ·simp[unv,ukw,ukx]
  ·change usa 2414 (8882+2414) (q*505277479) H 230 1 =
    608120*((q:ℤ)*505277479+1)+7299876850*H
   rw[u81,uAmg,uAmi]
   push_cast;ring
  ·simp[unv,ukw,ukx]
 rw[hp,hr,ht]
 ring
def unW(n:Fin 6→ℤ):ℤ:=
 2*((uc0.base:ℤ)*A6430+(∑ c,n c*classMiss uc0 c) +
  ((uc0.b:ℤ)+uc0.boost)*n 5)-1
def ukX(q H h:ℕ)(a:Profile):ℤ:=
 let W:=unW a.counts
 let T:ℤ:=q*uc0.seed
 momentFormula umw W T q h a.tau 1 -
  momentFormula umg (W-a.wf) (T-H) q h a.tau 2 -
  2*uie q H a.counts
def ukQ(q H h:ℕ):ℤ:=
 let T:ℤ:=q*uc0.seed
 2414*(umU umw T q h -
     umU umg (T-H) q h) -
 2*(umj:ℤ)*(T+(uc0.s:ℤ)*H+1)
def uf6(q H h:ℕ)(a:Profile)(r:ℤ):ℤ:=
 ukX q H h a+ukQ q H h*r
def uxV(a:Profile)(r:ℤ):Prop:=
 let W:=unW a.counts+2414*r
 1048575*((uc0.J:ℤ)+uc0.s)+a.tau*uc0.s<=W /\
 1048575*((uc0.J:ℤ)+uc0.s-5)+a.tau*(uc0.s-1)<=W-a.wf /\
 ∀ q:ℕ,q=1\/q=2 -> ∀ c:Fin 3,
  0<uf6 q (uiF q c) (uiG q c) a r
theorem uAE0(a:Profile)(r B:ℤ)(hb:0<=B)(upper:a.wf<=5675552)
  (ht:0<=a.wf-5242874)(hn0:0<=a.n0)(hn1:0<=a.n1)(hv:0<=a.n3)
  (hE:0<=a.e2)(_hf:0<=a.e1)(hr:0<=r)(hfle:a.e1<=a.n1)
  (hZ:2097176+16*a.n3+a.e2+4*B<=8*(a.wf-5242874)+12*a.n0+7*a.n1)
  (hzt:a.tau<=a.wf-5242874)
  (hzsup:a.tau<=r+a.n0+a.n3+a.e2+a.e1+B)
  (hplane:(a.wf-5242874)+2*(a.n0+a.n1)<=535572)
  (hderiv:1000*(a.wf-5242874)+1360*(a.n0+a.n1)<336766001+1053*a.n3)
  (band:(20971520+690*a.n3<=110*a.n0+175*a.n1+85*(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176)))
  (hEv:a.e2+3*a.n3<=296265)
  (hMode:a.n1<=50000)
  (geo:Geo (a.wf-5242874) a.n0 a.n1 a.n3 a.e2 B):
  uxV a r:=by
 set t:ℤ:=a.wf-5242874
 have hwf:a.wf=t+5242874:=by dsimp[t];omega
 have hWexp:unW a.counts =
   12844287147-1982*(a.n0+a.n1)-1522*a.e2+126*a.e1:=by
  unfold unW Profile.counts uc0 Plan.base classMiss A6430
  rw[Fin.sum_univ_six]
  simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
  ring
 refine⟨?_, ?_, ?_⟩
 ·dsimp only
  rw[hWexp]
  change 1048575*((8882:ℤ)+2414)+a.tau*2414<=_
  obtain⟨sp,alt⟩:=geo
  rcases alt with g|g|g|g<;>linarith
 ·dsimp only
  rw[hWexp,hwf]
  change 1048575*((8882:ℤ)+2414-5)+a.tau*(2414-1)<=_
  obtain⟨sp,alt⟩:=geo
  rcases alt with g|g|g|g<;>linarith
 ·have all:=uAeH t a.n0 a.n1 a.n3 a.e2 a.tau r B a.e1 _hf hfle hn0 hn1 hv hE hr hb
   (by omega) hzt (by omega) hplane hderiv hEv hMode geo band hZ
  obtain⟨c0,c1,c2,c3,c4,c5⟩:=all
  intro q hq c
  rcases hq with rfl | rfl<;>fin_cases c
  ·have hval:uf6 1 (uiF 1 0) (uiG 1 0) a r =
     -3019510642013418167615+10827706001655530*t+22810362201789646*a.n0+11402752731158766*a.n1-11804417644700454*a.n3+589834512949818*a.e2-1472197757442093*a.tau+1470377869602490*r+17036339590158*a.e1:=by
    unfold uf6 ukX ukQ umU
     momentFormula uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,rebate75,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 0) (uiG 1 0) a r
   rw[hval];exact c0
  ·have hval:uf6 1 (uiF 1 1) (uiG 1 1) a r =
     -3020041423774800384053+10827705208765251*t+22810574366639752*a.n0+11402965731361054*a.n1-11803633814071254*a.n3+589671431132880*a.e2-1472284452127774*a.tau+1468555106533184*r+16949214190104*a.e1:=by
    unfold uf6 ukX ukQ umU
     momentFormula uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,rebate75,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 1) (uiG 1 1) a r
   rw[hval];exact c1
  ·have hval:uf6 1 (uiF 1 2) (uiG 1 2) a r =
     -3020331054022547834724+10827618514079570*t+22810788039768884*a.n0+11403179404490186*a.n1-11803633814071254*a.n3+589835513122052*a.e2-1472110954949586*a.tau+1468294860855220*r+16935630530028*a.e1:=by
    unfold uf6 ukX ukQ umU
     momentFormula uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,rebate75,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 2) (uiG 1 2) a r
   rw[hval];exact c2
  ·have hval:uf6 2 (uiF 2 0) (uiG 2 0) a r =
     -6039021278051088179466+21655411981881593*t+45620724358434774*a.n0+22805505439750100*a.n1-23608835266038438*a.n3+1179669024732156*a.e2-2944395511970488*a.tau+2940755736293696*r+34072679146548*a.e1:=by
    unfold uf6 ukX ukQ umU
     momentFormula uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,rebate75,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 0) (uiG 2 0) a r
   rw[hval];exact c3
  ·have hval:uf6 2 (uiF 2 1) (uiG 2 1) a r =
     -6040082841573852612342+21655410396101035*t+45621148688134986*a.n0+22805931440154676*a.n1-23607267604780038*a.n3+1179342861098280*a.e2-2944568901341850*a.tau+2937110210155084*r+33898428346440*a.e1:=by
    unfold uf6 ukX ukQ umU
     momentFormula uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,rebate75,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 1) (uiG 2 1) a r
   rw[hval];exact c4
  ·have hval:uf6 2 (uiF 2 2) (uiG 2 2) a r =
     -6040662102069347513684+21655237006729673*t+45621576034393250*a.n0+22806358786412940*a.n1-23607267604780038*a.n3+1179671025076624*a.e2-2944221906985474*a.tau+2936589718799156*r+33871261026288*a.e1:=by
    unfold uf6 ukX ukQ umU
     momentFormula uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,rebate75,ukW,ukY,ukw,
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
attribute [local irreducible] rankKerD localMoment
section
noncomputable def ulZ {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):ℕ:=
 2*(uc0.base*A6430+(∑ i,missed uc0 f i) +
  (uc0.b+uc0.boost)*(three f).card)-1
def u3c{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
  (d:K[X][X])(rho:K[X]):Prop:=
 let S:=uc0.s
 let J:=uc0.J
 let T:=q*uc0.seed
 let H:=mixed q f.F
 let W:=ulZ f+2414*rho.natDegree
 let R:= ↥(regularSites f)
 let E:= ↥(exceptionalSites f)
 (∑ i,Fintype.card (Seeds (primary uc0 f i) S q T)) +
  (∑ i:R,Fintype.card (ubo.TightTests (primaryTest uc0 f i.val) S (missed uc0 f i.val) J q (T+S*H))) +
  Fintype.card (ud2 E S (J+S) T H (fun e=>missed uc0 f e.val)) +
  Fintype.card (uwS 1207 J S (T+S*H) rho.natDegree) +
  Fintype.card (GradedSlots wY (W-f.WF) (S-1) q (T-H) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY W S q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary uc0 f i-f.k i) (S-1) q (T-H))) +
  Fintype.card (ud7 E S (J+S) T H (fun e=>missed uc0 f e.val) (fun e=>tailDegree f e.val))
def u3b{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
  (d:K[X][X])(rho:K[X]):Prop:=
 ∀ u:Global K wY (ulZ f+2*1207*rho.natDegree) uc0.s q (q*uc0.seed),
  (changedOrdinate (shearRatio d) (source q (q*uc0.seed) u)).natDegree<=uc0.J ->
  u0J f.F rho 1207 uc0.J (q*uc0.seed+uc0.s*mixed q f.F) u=0 ->
  umZ (rho^(2*1207))∣resultant f.F (source q (q*uc0.seed) u) 1 uc0.s
private theorem uAE1(q H h:ℕ)(hq:q=1\/q=2)(hi:H<=42*q)
  (room:h+5*q<=H)(a:Profile)(r:ℤ)
  (positive: ∀ c:Fin 3,0<uf6 q (uiF q c) (uiG q c) a r):
  0<uf6 q H h a r:=by
 have p₀:0<uf6 q (5*q) 0 a r:=positive 0
 have p₁:0<uf6 q (42*q) 0 a r:=positive 1
 have p₂:0<uf6 q (42*q) (37*q) a r:=positive 2
 have debtLine:37*(q:ℤ)*uie q H a.counts =
   (42*(q:ℤ)-H)*uie q (5*q) a.counts +
   ((H:ℤ)-5*q-h)*uie q (42*q) a.counts +
   h*uie q (42*q) a.counts:=by
  unfold uie
  push_cast
  simp only[Finset.mul_sum,<- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _;ring
 have eq:37*(q:ℤ)*ukX q H h a =
   (42*(q:ℤ)-H)*ukX q (5*q) 0 a +
   ((H:ℤ)-5*q-h)*ukX q (42*q) 0 a +
   h*ukX q (42*q) (37*q) a:=by
  unfold ukX
  push_cast
  have lhs:=uABE umw q H h (unW a.counts)
   (q*uc0.seed) a.tau 1 0
  have rhs:=uABE umg q H h (unW a.counts-a.wf)
   (q*uc0.seed) a.tau 2 1
  simp only[zero_mul,sub_zero,one_mul] at lhs rhs
  linear_combination lhs-rhs-2*debtLine
 have delta:37*(q:ℤ)*ukQ q H h =
   (42*(q:ℤ)-H)*ukQ q (5*q) 0 +
   ((H:ℤ)-5*q-h)*ukQ q (42*q) 0 +
   h*ukQ q (42*q) (37*q):=by
  unfold ukQ umU
  push_cast;ring
 have eq':37*(q:ℤ)*uf6 q H h a r =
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
 rcases(show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 ·have:=mul_pos e p₀;have:=mul_nonneg z₁ p₁.le;have:=mul_nonneg z₂ p₂.le;omega
 ·have:=mul_nonneg z₀ p₀.le;have:=mul_pos e p₁;have:=mul_nonneg z₂ p₂.le;omega
 ·have:=mul_nonneg z₀ p₀.le;have:=mul_nonneg z₁ p₁.le;have:=mul_pos e p₂;omega
private theorem uAQE{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
  (cap: ∀ i,f.k i<=3):
  (ulZ f:ℤ)=unW (fun c=>classCount f c):=by
 exact uBQM uc0 (by decide) (missed uc0 f) (pointClass f) (classCount f) (three f)
  (fun i=>(uAAB uc0 f i (cap i)).2.1) (sum_class f (classMiss uc0))
  (uASf f cap).2.2.2.2.2.symm
theorem uAPv{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(height:mixed q f.F<=42*q)
  {z:K}{P:K[X]}{Az:Finset I}(native:NativeAt f z P Az)
  (cap: ∀ i,f.k i<=3)(d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (rho:K[X])(pass:uxV (nativeProfile native d.natDegree) rho.natDegree):
  u3c f d rho:=by
 let p:=uc0
 let H:=mixed q f.F
 let h:=seedDegree d
 let tau:=d.natDegree
 let r:=rho.natDegree
 let W:=ulZ f+2414*r
 let T:=q*p.seed
 let a:=nativeProfile native tau
 have wEq:(W:ℤ)=unW a.counts+2414*(r:ℤ):=by
  dsimp only[W]
  push_cast
  rw[<- uAAQ native cap tau,uAQE f cap]
 have aW:a.wf=(f.WF:ℤ):=by simp only[a,nativeProfile,native.weight]
 have aT:a.tau=(tau:ℤ):=rfl
 have hrooms:f.WF<=W/\1048575*(p.J+p.s)+tau*p.s<=W /\
   1048575*(p.J-4+(p.s-1))+tau*(p.s-1)<=W-f.WF:=by
  have sr:=pass.1
  have cr:=pass.2.1
  rw[<- wEq,aT] at sr
  rw[<- wEq,aW,aT] at cr
  dsimp only[p,uc0] at sr cr ⊢
  omega
 obtain⟨wle,sr,cr⟩:=hrooms
 have hshape:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hseedRooms:H<=T/\q*(p.J+p.s)+h*p.s<=T+1 /\
   q*(p.J-4+(p.s-1))+h*(p.s-1)<=T-H+1:=by
  dsimp only[T,p,uc0,H,h] at *
  rcases hq with rfl | rfl<;>omega
 obtain⟨hT,ss,cs⟩:=hseedRooms
 have pos:=uAE1 q H h hq height hshape a r (pass.2.2 q hq)
 have src:=(ufl 1048575 W p.s q T p.J tau h (by decide) sr ss).1
 have cof:=(ufl 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h (by decide) cr cs).2
 have hsrcEq:rectangleDimension 1048575 W p.s q T p.J tau h 1 =
   momentFormula umw W ((q:ℤ)*p.seed) q h tau 1:=by
  change rectangleDimension 1048575 W 2414 q (q*505277479) 8882 tau h 1 =
   momentFormula umw W ((q:ℤ)*505277479) q h tau 1
  have ht:((q*505277479:ℕ):ℤ)=(q:ℤ)*505277479:=by push_cast;rfl
  rw[<- ht]
  exact(ufm 1048575 W 2414 q (q*505277479) 8882 tau h 1 (by decide) (by decide)).trans
   (congrArg (fun m=>momentFormula m W (q*505277479:ℕ) q h tau 1) uAl8)
 have hcofEq:rectangleDimension 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h 2 =
   momentFormula umg ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2:=by
  change rectangleDimension 1048575 (W-f.WF) 2413 q (q*505277479-H) 8878 tau h 2 =
   momentFormula umg ((W:ℤ)-f.WF) ((q:ℤ)*505277479-H) q h tau 2
  have ht:((q*505277479-H:ℕ):ℤ)=(q:ℤ)*505277479-H:=by
   rw[Nat.cast_sub hT,Nat.cast_mul,Nat.cast_ofNat]
  rw[<- Nat.cast_sub wle,<- ht]
  exact(ufm 1048575 (W-f.WF) 2413 q (q*505277479-H) 8878 tau h 2 (by decide) (by decide)).trans
   (congrArg (fun m=>momentFormula m (W-f.WF:ℕ) (q*505277479-H:ℕ) q h tau 2) uAau)
 rw[hsrcEq] at src
 rw[hcofEq] at cof
 have hprim: ∀ i:I,primary p f i<=5500:=by
  intro i;have hi0:=cap i;unfold uoj.primary missed;dsimp only[p,uc0,Plan.base];interval_cases e0:f.k i<;>split_ifs<;>decide
 have debt:=uAin p f cap H hT (by decide)
  (fun i=>by have:=hprim i;dsimp only[p,uc0] at *;rcases hq with rfl | rfl<;>omega)
  (fun i=>by have:=hprim i;have:=Nat.sub_le (primary p f i) (f.k i);dsimp only[p,uc0] at *;rcases hq with rfl | rfl<;>omega)
 have de:uxv p q H (classCount f)<=uie q H a.counts:=
  le_of_eq ((uAEc q H (classCount f)).trans
   (congrArg (uie q H) (uAAQ native cap tau)))
 have debt':=le_trans debt de
 let extRows:=Fintype.card (uwS 1207 p.J p.s (T+p.s*H) r)
 have eRows:(extRows:ℤ)=(umj:ℤ)*((q:ℤ)*p.seed+(p.s:ℤ)*H+1)*r:=by
  dsimp only[extRows,T,p]
  rw[uAeG,uAEy]
  push_cast;rfl
 have hwfEq:momentFormula umw W ((q:ℤ)*p.seed) q h tau 1 -
   momentFormula umg ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2 -
   2*uie q H a.counts-2*(extRows:ℤ)=uf6 q H h a r:=by
  unfold uf6 ukX ukQ umU momentFormula
  rw[wEq,<- aW,<- aT,eRows]
  ring
 have hpos':0 < momentFormula umw W ((q:ℤ)*p.seed) q h tau 1 -
   momentFormula umg ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2 -
   2*uie q H a.counts-2*(extRows:ℤ):=hwfEq.symm ▸ pos
 dsimp only[u3c]
 rw[uf2 wY (ulZ f+2414*rho.natDegree-f.WF) (uc0.s-1) q
   (q*uc0.seed-mixed q f.F) (uc0.J-4) d.natDegree (seedDegree d) (by decide:1<wY),
  uf2 wY (ulZ f+2414*rho.natDegree) uc0.s q
   (q*uc0.seed) uc0.J d.natDegree (seedDegree d) (by decide:1<wY)]
 dsimp only[p,T,H,h,tau,r,W,extRows,uc0] at src cof debt' hpos' ⊢
 dsimp only[wY]
 apply Int.ofNat_lt.mp
 simp only[Nat.cast_add]
 linarith only[src,cof,debt',hpos']
end
section
def u3a(u₀ u₁:I->K)(q:ℕ)(S:Finset K)(P:K->K[X])(Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K))(E:Finset K),Q≠0/\Q.natDegree<=18538 /\
  E.card<=2097152*(42*q)+10000000000000000*q /\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=505378867*q) /\
  ubm Q wY<=20061491665 /\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0) /\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(2942:ℤ)*((Az z).card-(A6430:ℤ))<=370361789)
private theorem uAiv{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {z:K}{P:K[X]}{Az:Finset I}(d:NativeAt f z P Az)(agreement:A6430<=Az.card):
  ulZ f < ∑ i,if i∈Az then 2*primary uc0 f i else 2*missed uc0 f i:=by
 exact uA3S f.k (missed uc0 f) Az uc0.base (uc0.b+uc0.boost) A6430
  (uld.upI d) (by decide) agreement
private theorem uAeR(w reg ex3 ex2 ex1 wf c lineSum ordSum gap:ℤ)
  (hwt:w+1982*reg <=
    2*(2942*(A6430:ℤ)+991*reg+63*ex1+230*ex2 +
     991*ex3)-1+2414*(wf-1048574))
  (hord:(2*2942)*c+2*991*ex3+2414*ordSum<=lineSum)
  (charge:gap=wf-1048574-ordSum)
  (hg:gap<=86000)(he:ex2<=296265)(hu:ex2+9*ex1+16*ex3<=2187400)(hv:0<=ex3):
  w-lineSum+2*2942*(c-(A6430:ℤ))<=370361789:=by
 linarith only[hwt,hord,charge,hg,he,hu,hv]
private theorem uAGW(a r u e:ℕ)
  (z:a=uc0.b*r+uc0.u*u+uc0.v*e):a=991*r+63*u+230*e:=by
 dsimp only[uc0] at z
 simpa only [Nat.zero_mul,Nat.add_zero] using z
private theorem uAhe(w reg ex3 ex2 ex1 wf:ℕ)(hwf:wf<=5675552)
  (hev:ex2+3*ex3<=296265)(hv:ex3<=98755)(hu:ex2+9*ex1+16*ex3<=2187400)
  (h:w+2*991*reg <=
   2*(2942*1476501+(991*reg+63*ex1+230*ex2)+(991+0)*ex3)-1 +
   2414*(wf-1048574)):w<=20061491665:=by
 have h1:wf-1048574<=4626978:=by omega
 have hx:1<=2*(2942*1476501+(991*reg+63*ex1+230*ex2)+(991+0)*ex3):=by
  exact Nat.succ_le_of_lt (Nat.mul_pos (by decide)
   (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _))
 have hw:=h.trans (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left _ h1))
 have h6:=Nat.add_le_add_right hw 1
 rw[add_right_comm (_-1) _ 1,Nat.sub_add_cancel hx] at h6
 norm_num at h6
 linarith only[h6,hev,hv,hu,Nat.zero_le ex3]
private theorem uAhf(w reg ex3 ex2 ex1 wf:ℕ)(hwf:1048574<=wf)
  (h:w+2*991*reg <=
   2*(2942*1476501+(991*reg+63*ex1+230*ex2)+(991+0)*ex3)-1 +
   2414*(wf-1048574)):
  (w:ℤ)+1982*(reg:ℤ) <=
   2*(2942*(1476501:ℤ)+991*(reg:ℤ)+63*(ex1:ℤ)+230*(ex2:ℤ)+991*(ex3:ℤ))-1 +
   2414*((wf:ℤ)-1048574):=by
 have hx:1<=2*(2942*1476501+(991*reg+63*ex1+230*ex2)+(991+0)*ex3):=by
  exact Nat.succ_le_of_lt (Nat.mul_pos (by decide)
   (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _))
 zify [hwf,hx] at h
 linarith only[h]
theorem uAEz{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(wfLo:5242874<=f.WF)(wfHi:f.WF<=5675552)
  (height:mixed q f.F<=42*q)(kcap: ∀ i,f.k i<=3)
  (plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)<=535572)
  (deriv:ujF.DerivativeGate f)
  (evCap:ucu.exceptionalCount f+3*(three f).card<=296265)
  (vCap:(three f).card<=98755)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
  (agreement: ∀ t∈S,A6430<=(Az t).card)
  (gap: ∀ t∈S,G_val f.WF f.k (Az t)<86001)
  {z:K}(hz:z∈S)(d:NativeAt f z (P z) (Az z))
  (s:ubh d.D)(mid:d.D.gj 1=0)(mzero:(f.F.coeff 1).coeff 2=0)
  (R T:FractionRing K[X])
  (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (band:(20971520+690*(d.D.n3:ℤ)<=110*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+85*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)))
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)(stable:tax d.D=den.natDegree)
  (rho:K[X])(pn:rho≠0)(away: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0)
  (supply:u9X d.D rho.natDegree)
  (bad:Finset K)(badCard:bad.card<=10000000000000000*q)
  (units: ∀ t∈S,t ∉ bad->IsCoprime rho (((ubu f.F t).coeff 1).eval (P t)))
  (side:d.D.n1<=50000)
  (geo:∀ B:Finset (AlgebraicClosure K),
    (∀ x∈B,(∀ i:I,ucP.ι (BinaryIRSProfile.domain i)≠x) /\
     ((d.D.gj 2).map ucP.ι).eval x=0/\((d.D.gj 0).map ucP.ι).eval x=0) ->
    Geo ((d.D.W_F:ℤ)-5242874) d.D.n0 d.D.n1 d.D.n3 (exceptional d.D) B.card)
  (jetFactor:u3b f den rho):
  u3a u₀ u₁ q S P Az:=by
 have dcap: ∀ i,d.D.k i<=3:=fun i=>d.orders.symm ▸ kcap i
 obtain⟨c0,c1,_,c3⟩:=ueQ d kcap
 have hExEq:ucu.exceptionalCount f=exceptional d.D:=ucu.uss d
 have h3eq:(three f).card=count f.k 3:=rfl
 have hPlaneD:(d.D.W_F-5242874)+2*(d.D.n0+d.D.n1)<=535572:=by
  rw[d.weight,c0,c1];exact plane
 have hEvD:exceptional d.D+3*d.D.n3<=296265:=by
  rw[<- hExEq,c3,<- h3eq];exact evCap
 obtain⟨B,_,countB,common⟩:=supply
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
   obtain⟨g,gn,_,fact⟩:=udk.u6m (d.D.gj 2) d.D.ucc
   have hdn:denominator (d.D.gj 2)≠0:=fun h=>d.D.ucc (by simpa [h] using fact.symm)
   have hd:=congrArg Polynomial.natDegree fact
   rw[Polynomial.natDegree_mul gn hdn] at hd
   omega
  exact hden.trans hDegG2
 have hpass:uxV (nativeProfile d den.natDegree) rho.natDegree:=by
  apply uAE0 (nativeProfile d den.natDegree) rho.natDegree B.card
  ·exact Int.natCast_nonneg _
  ·simp only[nativeProfile,d.weight];omega
  ·simp only[nativeProfile];rw[d.weight];omega
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact_mod_cast u0L d.D
  ·simp only[nativeProfile];omega
  ·simp only[nativeProfile,<- stable];rw[d.weight] at hzt ⊢;omega
  ·simp only[nativeProfile,<- stable];unfold exceptional finiteOnes at taxB;omega
  ·simp only[nativeProfile]
   have hw:5242874<=d.D.W_F:=by rw[d.weight];exact wfLo
   have h1:((d.D.W_F-5242874:ℕ):ℤ)+2*((d.D.n0:ℤ)+d.D.n1)<=535572:=by
    exact_mod_cast hPlaneD
   rwa [Nat.cast_sub hw] at h1
  ·unfold ujF.DerivativeGate at deriv
   simp only[nativeProfile,d.weight,c0,c1]
   omega
  ·exact band
  ·simp only[nativeProfile];unfold exceptional at hEvD;exact_mod_cast hEvD
  ·simpa only [nativeProfile] using (show (d.D.n1:ℤ)<=50000 from by exact_mod_cast side)
  ·exact geo B common
 have hsurp:=uAPv hq f height d kcap den red rho hpass
 have hH:mixed q f.F<=q*uc0.seed:=
  height.trans (by simpa only [Nat.mul_comm 42 q] using Nat.mul_le_mul_left q (by decide:42<=uc0.seed))
 have hwf:wY-1<=f.WF:=(by decide:wY-1<=5242874).trans wfLo
 obtain⟨Q,Eold,qn,qd,lossOld,seed,wt,ord,capture⟩:=
  uAiX uc0 rfl (by decide) (by decide) (ulZ f) 1207
   f mzero den red hH hwf rho pn away jetFactor
   (by rw[show 2*1207=2414 by decide];exact hsurp)
 have qd':Q.natDegree<=18538:=qd.trans (by decide:uc0.J+4*uc0.s<=18538)
 let E:=Eold∪bad
 have hLoss:E.card<=2097152*(42*q)+10000000000000000*q:=
  (Finset.card_union_le Eold bad).trans
   (Nat.add_le_add (lossOld.trans (Nat.mul_le_mul_left 2097152 height)) badCard)
 have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree<=505378867*q:=by
  intro j a
  have h2:q*uc0.seed+uc0.s*mixed q f.F<=505378867*q:=by
   change q*505277479+2414*mixed q f.F<=505378867*q;omega
  exact(seed j a).trans h2
 have hEx2Eq:(ex2 f).card=ucu.exceptionalCount f:=by
  have same:ujU d.D=ex2 f:=(uAVg d).2
  rw[<- same,urY]
  exact(ucu.uss d).symm
 have hMix:(ex2 f).card+9*(ex1 f).card+16*(three f).card<=2187400:=by
  have cnt:(ex1 f).card<=count f.k 1:=by
   apply Finset.card_le_card
   intro i hi
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
  rw [hEx2Eq,hExEq,h3eq,<-c3]
  unfold exceptional
  rw [<-c1] at cnt
  clear*-cnt hPlaneD hZ
  omega
 have hms:(∑ i,missed uc0 f i)=991*(regular f).card+63*(ex1 f).card+230*(ex2 f).card:=by
  exact uAGW _ _ _ _ (uAiT uc0 rfl f kcap)
 have hbase3000:uc0.base=2942:=by decide
 have hw1:wY-1=1048574:=by decide
 have hWmax:ubm Q wY<=20061491665:=by
  unfold ulZ at wt
  rw[hms,hbase3000,hw1] at wt
  dsimp only[uc0,A6430] at wt
  have hev':(ex2 f).card+3*(three f).card<=296265:=by rw[hEx2Eq];exact evCap
  exact uAhe _ _ _ _ _ _ wfHi hev' vCap hMix wt
 have hRoot: ∀ t∈S,t ∉ E->BCHKSSubstitutionVanish.triEval Q t (P t)=0:=by
  intro t ht he
  obtain⟨b⟩:=native t ht
  have pd:(P t).natDegree<=wY:=b.message ▸ b.D.hPdeg
  have eq:evalContact (ubu f.F t) (P t)=0:=by
   rw[<- b.message,<- b.contact]
   unfold ubY.ubN.F
   exact b.D.hFvan
  have fit (i:I):i∈Az t↔(P t).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval t:=by
   rw[udz,<- b.fitSet,b.fullFits,b.message,b.received]
  exact capture t (fun h=>he (Finset.mem_union_left _ h)) (P t) (Az t) pd eq fit
   (units t ht (fun h=>he (Finset.mem_union_right _ h))) (uAiv b (agreement t ht))
 have hDef: ∀ t∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az t,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(2942:ℤ)*((Az t).card-(A6430:ℤ))<=370361789:=by
  intro t ht
  obtain⟨b⟩:=native t ht
  have hg:G_val f.WF f.k (Az t)<=86000:=by have:=gap t ht;omega
  have hcharge:=uld.uz9 b kcap
  have hord:=uAjL uc0 rfl rfl b kcap
   (fun i=>lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) ord
  unfold ulZ at wt
  rw[hms,hbase3000,hw1] at wt
  dsimp only[uc0,A6430] at wt
  have hfl:1048574<=f.WF:=by omega
  have hwtZ:(ubm Q wY:ℤ)+1982*((regular f).card:ℤ) <=
    2*(2942*(A6430:ℤ)+991*((regular f).card:ℤ)+63*((ex1 f).card:ℤ)+230*((ex2 f).card:ℤ) +
     991*((three f).card:ℤ))-1+2414*((f.WF:ℤ)-1048574):=
   uAhf _ _ _ _ _ _ hfl wt
  have hE2le:((ex2 f).card:ℤ)<=296265:=by rw[hEx2Eq];omega
  change (2*(2942:ℤ))*((Az t).card:ℤ)+2*(991:ℤ)*((three f).card:ℤ) +
   (2414:ℤ)*_<=_ at hord
  exact uAeR _ _ _ _ _ _ _ _ _ _ hwtZ hord hcharge hg hE2le (by exact_mod_cast hMix) (by positivity)
 exact⟨Q,E,qn,qd',hLoss,hSeed,hWmax,hRoot,hDef⟩
theorem uAGi{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(wfLo:5242874<=f.WF)(wfHi:f.WF<=5675552)
  (height:mixed q f.F<=42*q)
  (plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)<=535572)
  (deriv:ujF.DerivativeGate f)
  (evCap:ucu.exceptionalCount f+3*(three f).card<=296265)
  (vCap:(three f).card<=98755)
  (geom:ujF.Geometry f)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
  (agreement: ∀ t∈S,A6430<=(Az t).card)
  (gap: ∀ t∈S,G_val f.WF f.k (Az t)<86001)
  {z:K}(hz:z∈S)(d:NativeAt f z (P z) (Az z))(low:LowRepresentative d)
  (s:ubh d.D)(mid:d.D.gj 1=0)(clean:MiddleStable f z)
  (R T:FractionRing K[X])
  (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (band:(20971520+690*(d.D.n3:ℤ)<=110*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+85*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)))
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)(stable:tax d.D=den.natDegree)
  (large:1000000<S.card)
  (side:d.D.n1<=50000)
  (geo:∀ B:Finset (AlgebraicClosure K),
    (∀ x∈B,(∀ i:I,ucP.ι (BinaryIRSProfile.domain i)≠x) /\
     ((d.D.gj 2).map ucP.ι).eval x=0/\((d.D.gj 0).map ucP.ι).eval x=0) ->
    Geo ((d.D.W_F:ℤ)-5242874) d.D.n0 d.D.n1 d.D.n3 (exceptional d.D) B.card):
  u3a u₀ u₁ q S P Az:=by
 let use(t:K)(ht:t∈S):NativeAt f t (P t) (Az t):=
  if eq:t=z then eq ▸ d else (native t ht).some
 have anchor:use z hz=d:=by simp[use]
 have low':LowRepresentative (use z hz):=anchor.symm ▸ low
 have mid':(use z hz).D.gj 1=0:=anchor.symm ▸ mid
 obtain⟨z₁,h₁,sep⟩:=Finset.exists_mem_ne (s:=S) (by omega) z
 have big:2*(f.WF-5242874)<S.card:=by omega
 have many:mixed q f.F+(f.WF-5242874)/3<S.card:=by rcases hq with rfl | rfl<;>omega
 obtain⟨rho,mon,degree,simple,countSup,points⟩:=
  uAip hq S P Az use hz h₁ sep.symm low' geom clean mid' big many den red
 rw[anchor] at degree countSup points
 have mzero:=d.generic_middle_zero clean mid
 obtain⟨bad,price,units⟩:=uAiq S P Az use z d mzero rho mon
  (fun x hx=>⟨(points x hx).2.1,(points x hx).2.2.2.1⟩)
 have dmax:=d.D.uh3 2
 change (d.D.gj 2).natDegree<=d.D.W_F+1-5242875 at dmax
 rw[d.weight] at dmax
 have dr:rho.natDegree<=432678:=by omega
 have cm:rho.natDegree*mixed q f.F<=432678*(42*q):=Nat.mul_le_mul dr height
 have reserve:432678*(42*q)<=10000000000000000*q:=by
  rw[<- Nat.mul_assoc];exact Nat.mul_le_mul_right q (by decide)
 have away: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0:=by
  intro i zeros
  have mapped:(rho.map (algebraMap K (AlgebraicClosure K))).eval
    (algebraMap K (AlgebraicClosure K) (BinaryIRSProfile.domain i))=0:=by
   rw[eval_map_apply,zeros,map_zero]
  exact(points _ mapped).1 i rfl
 have jfac:u3b f den rho:=by
  intro u capU tests
  exact uAio f den red mzero
   (ulZ f+2*1207*rho.natDegree) uc0.s (q*uc0.seed) uc0.J 1207
   rho mon simple (fun x hx=>(points x hx).2.2) u capU tests
 have kcap: ∀ i,f.k i<=3:=fun i=>d.orders ▸ low.orderCap i
 exact uAEz hq f wfLo wfHi height kcap plane deriv evCap vCap S P Az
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
def umw:Fin 8→ℕ:= ![14623538,83789218471,521358703,87859269072076816,633901553818048819415,5865505958680916765,5593788265299,381243952705]
private theorem uAPq:
  affineMoments 1048575 1462 9998 1463 = ![1070916,1043786128,0,1094487517274536,1200379184570847358,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uAPr:
  affineMoments 1048575 1462 9998 9999 = ![13554816,72582777212,0,76108475970568844,510551618430491198594,0,0,0]:=by
 apply udB 1048575 1462 9998 1463 4268 0 1462 0 1463 0 0 (by decide) _ _ uAPq
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem uAl8:
  affineMoments 1048575 1462 9998 11461=umw:=by
 apply udB 1048575 1462 9998 9999 731 1 1461 2 1461 2 (-2) (by decide) _ _ uAPr
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
def umg:Fin 8→ℕ:= ![14607693,83661911349,520289981,87725778025508247,632670162954338043251,5851027350765563399,5579980374135,380202304021]
private theorem uAEA:
  affineMoments 1048575 1461 9994 1462 = ![1069453,1041647222,0,1092244714985039,1197100207623602744,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uAEB:
  affineMoments 1048575 1461 9994 9994 = ![13538971,72460813700,0,75980588098787303,509437707475923365516,0,0,0]:=by
 apply udB 1048575 1461 9994 1462 4266 0 1461 0 1462 0 0 (by decide) _ _ uAEA
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uAEC:
  affineMoments 1048575 1461 9994 9995 = ![13540432,72475414934,0,75995898586662323,509590720491746315396,0,0,0]:=by
 rw[show (9995:ℕ)=9994+1 by decide,momentsNext,uAEB]
 decide+kernel
private theorem uAED:
  affineMoments 1048575 1461 9994 11455 = ![14607692,83661899894,520288520,87725766014083083,632670025363462789631,5851009802073398795,5579963638380,380200169500]:=by
 apply udB 1048575 1461 9994 9995 730 1 1461 2 1459 2 (-2) (by decide) _ _ uAEC
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem uAau:
  affineMoments 1048575 1461 9994 11456=umg:=by
 rw[show (11456:ℕ)=11455+1 by decide,momentsNext,uAED]
 decide+kernel
theorem uAeH(t n₀ n₁ v E z r B F:ℤ)(hf:0<=F)(hle:F<=n₁)
  (h₀:0<=n₀)(h₁:0<=n₁)(hv:0<=v)(hE:0<=E)(hr:0<=r)(hb:0<=B)
  (upper:t<=432678)(hzt:z<=t)(supply:z<=r+n₀+v+E+F+B)
  (hplane:t+2*(n₀+n₁)<=535572)
  (hderiv:1000*t+1360*(n₀+n₁)<336766001+1053*v)
  (hEv:E+3*v<=296265)
  (hMode:95000<=n₁)
  (geo:Geo t n₀ n₁ v E B)
  (band:(20971520+690*v<=110*n₀+175*n₁+85*(8*t+12*n₀+7*n₁-2097176)))
  (cost:2097176+16*v+E+4*B<=8*t+12*n₀+7*n₁):
  0 < -3027801760692267935769+10126550278146963*t+25078862659858040*n₀+12537408298714910*n₁-11708584154800128*v+507896027626626*E-740869407338399*z+739626219101306*r+180264801151038*F /\
  0 < -3027842598317282539869+10126549737662322*t+25078906166881984*n₀+12537452475112440*n₁-11708340017894822*v+507810979886610*E-740888658067696*z+739221031402228*r+180102790905456*F /\
  0 < -3027905715618622514184+10126530486933025*t+25078950929234232*n₀+12537497237464688*n₁-11708340017894822*v+507845461133218*E-740850117066388*z+739163219954360*r+180090690834972*F /\
  0 < -6055603517017073661414+20253100541686233*t+50157725283539570*n₀+25074816579344488*n₁-23417168292710502*v+1015792054520572*E-1481738813608076*z+1479252437135352*r+360529602041976*F /\
  0 < -6055685192267102869614+20253099460716951*t+50157812297587458*n₀+25074904932139548*n₁-23416680018899890*v+1015621959040540*E-1481777315066670*z+1478442061737196*r+360205581550812*F /\
  0 < -6055811426869782818244+20253060959258357*t+50157901822291954*n₀+25074994456844044*n₁-23416680018899890*v+1015690921533756*E-1481700233064054*z+1478326438841460*r+360181381409844*F:=by
 obtain⟨sp,alt⟩:=geo
 rcases alt with g|g|g|g<;>refine⟨?_,?_,?_,?_,?_,?_⟩<;>linarith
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
abbrev uc0:Plan:=⟨4026,1462,566,9998,0,693239788,0,153,130,0⟩
def u7Y(q:ℕ):CapWitness:=
 ⟨true,832,10147108789,108,145,427781,8551134816,(if q=1 then 18696146453 else 33117806733),0,0⟩
theorem uAhd(q:ℕ)(hq:q=1\/q=2):
  uhe.allowance 3460 15846 17123356245 267059489 q (693301192*q)
   (5929000000000000000*q) (u7Y q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
def uiF(q:ℕ)(c:Fin 3):ℕ:= ![5*q,42*q,42*q] c
def uiG(q:ℕ)(c:Fin 3):ℕ:= ![0,0,37*q] c
private theorem uA3e:
  rankKerD 3459 1461=14317011361/\localMoment 3459 1461=40516866908184:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uA3f:
  rankKerD 3460 1461=14326056950/\localMoment 3460 1461=40551850849395:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uA3g:
  rankKerD 3460 1462=14334041481/\localMoment 3460 1462=40579990151895:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uA3m:
  rankKerD 3612 1461=15734975122/\localMoment 3612 1461=46108032853443:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uA3n:
  rankKerD 3613 1462=15753311097/\localMoment 3613 1462=46178146741104:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uA3q:
  rankKerD 3588 1461=15508024630/\localMoment 3588 1461=45198833957747:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uA3r:
  rankKerD 3590 1462=15535583966/\localMoment 3590 1462=45305508479035:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uA3v:
  rankKerD 4023 1461=19882796575/\localMoment 4023 1461=63633067726492:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uA3w:
  rankKerD 4024 1461=19893490736/\localMoment 4024 1461=63680387931979:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
private theorem uA3x:
  rankKerD 4026 1462=19926282508/\localMoment 4026 1462=63819128647043:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
def ukW(c:Fin 6):ℤ×ℤ×ℤ:= ![(7984531,14326056950,-28139302500),(17030120,14317011361,-63123243711),(18335975,15734975122,-70113887661),(32791772,19893490736,-138740715064),(27559336,15508024630,-106674521288),(43485933,19882796575,-186060920551)] c
def ukY:Fin 6→ℤ:= ![0,0,0,2249284,0,0]
def ukw:Fin 6→ℤ:= ![0,0,988380,0,206960,0]
def ukx:Fin 6→ℤ:= ![0,0,3006340911,0,2454258950,0]
def umj:ℕ:=11049065
theorem uAEy:
  (∑ i:Fin 731,(uc0.J+3*uc0.s+2*i.val+1))=umj:=by
 have total (a:ℕ):(∑ i:Fin 731,(a+2*i.val+1))=731*(a+1)+2*(731*730/2):=by
  have eq (i:Fin 731):a+2*i.val+1=(a+1)+2*i.val:=by omega
  simp only[eq,Finset.sum_add_distrib,<- Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul]
  rw[Finset.sum_fin_eq_sum_range]
  have cutEq:(∑ i∈Finset.range 731,if h:i<731 then (⟨i,h⟩:Fin 731).val else 0) =
    ∑ i∈Finset.range 731,i:=by
   apply Finset.sum_congr rfl
   intro i hi
   simp[Finset.mem_range.mp hi]
  rw[cutEq,Finset.sum_range_id]
  omega
 rw[total]
 decide
private theorem uxM(n:ℕ)(a b c:ℤ):
  6*(∑ i∈Finset.range n,(a+b*(i:ℤ)+c*(i:ℤ)*(i:ℤ))) =
   6*(n:ℤ)*a+3*(n:ℤ)*((n:ℤ)-1)*b +
    (n:ℤ)*((n:ℤ)-1)*(2*(n:ℤ)-1)*c:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Finset.sum_range_succ,mul_add,ih]
  push_cast
  ring
private theorem u81(s J T H depth d:ℕ):
  usa s J T H depth d =
   (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*d))*((T:ℤ)+1) +
   (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*(d*i+J+5*i+1)))*(H:ℤ):=by
 unfold usa
 rw[Finset.sum_mul,Finset.sum_mul,<- Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i _
 ring
private theorem uAmg:
  (∑ i∈Finset.range 130,(((((1462:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ))))=206960:=by
 have h:=uxM 130 1463 2 0
 have eq:(∑ i∈Finset.range 130,(((((1462:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ)))) =
   ∑ i∈Finset.range 130,((1463:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw[eq]
 generalize (∑ i∈Finset.range 130,((1463:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem uAmi:
  (∑ i∈Finset.range 130,
   (((((1462:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((9998+1462:ℕ):ℤ)+5*i+1)))) =
   2454258950:=by
 have h:=uxM 130 16767443 31700 12
 have eq:(∑ i∈Finset.range 130,
   (((((1462:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((9998+1462:ℕ):ℤ)+5*i+1)))) =
   ∑ i∈Finset.range 130,((16767443:ℤ)+(31700:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw[eq]
 generalize (∑ i∈Finset.range 130,((16767443:ℤ)+(31700:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem uAmh:
  (∑ i∈Finset.range 153,(((((1462:ℕ):ℤ)+2*i+1)*((4:ℕ):ℤ))))=988380:=by
 have h:=uxM 153 5852 8 0
 have eq:(∑ i∈Finset.range 153,(((((1462:ℕ):ℤ)+2*i+1)*((4:ℕ):ℤ)))) =
   ∑ i∈Finset.range 153,((5852:ℤ)+8*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw[eq]
 generalize (∑ i∈Finset.range 153,((5852:ℤ)+8*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem uAmj:
  (∑ i∈Finset.range 153,
   (((((1462:ℕ):ℤ)+2*i+1)*(((4:ℕ):ℤ)*i+((9998+1462:ℕ):ℤ)+5*i+1)))) =
   3006340911:=by
 have h:=uxM 153 16767443 36089 18
 have eq:(∑ i∈Finset.range 153,
   (((((1462:ℕ):ℤ)+2*i+1)*(((4:ℕ):ℤ)*i+((9998+1462:ℕ):ℤ)+5*i+1)))) =
   ∑ i∈Finset.range 153,((16767443:ℤ)+(36089:ℤ)*(i:ℤ)+18*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw[eq]
 generalize (∑ i∈Finset.range 153,((16767443:ℤ)+(36089:ℤ)*(i:ℤ)+18*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
def rebate75:Fin 6→ℤ:= ![0,0,0,31143731443,0,0]
def uie(q H:ℕ)(n:Fin 6→ℤ):ℤ:=
 let T:ℤ:=q*uc0.seed
 ∑ c,n c*((ukW c).1*(T+1)+(ukW c).2.1*H+(ukW c).2.2*q +
  ukY c*(T+(uc0.s:ℤ)*H+1)-rebate75 c*q +
  ukw c*(T+1)+ukx c*H)
theorem uAEc(q H:ℕ)(n:Fin 6→ℕ):
  uxv uc0 q H n=uie q H (fun c=>n c):=by
 unfold uxv uie
 apply Finset.sum_congr rfl
 intro c _
 have hp:primaryDebt uc0 q H c =
   (ukW c).1*(q*uc0.seed+1) +
   (ukW c).2.1*H+(ukW c).2.2*q:=by
  fin_cases c<;>
   norm_num[primaryDebt,ukW,uc0,Plan.base,classOrder,classPrimary,classMiss,
    uA3e.1,uA3e.2,
    uA3f.1,uA3f.2,
    uA3g.1,uA3g.2,
    uA3m.1,uA3m.2,
    uA3n.1,uA3n.2,
    uA3q.1,uA3q.2,
    uA3r.1,uA3r.2,
    uA3v.1,uA3v.2,
    uA3w.1,uA3w.2,
    uA3x.1,uA3x.2]<;>
   ring
 have hr:regularDebt uc0 q H c =
   ukY c*(q*uc0.seed+(uc0.s:ℤ)*H+1)-rebate75 c*q:=by
  fin_cases c
  ·simp[regularDebt,rebate75,ukY,ubo.TightTests,ubo.Slice]
  ·simp[regularDebt,rebate75,ukY,ubo.TightTests,ubo.Slice,Plan.base,classPrimary,classMiss]
   exact Fintype.card_eq_zero_iff.mpr ⟨fun a=>Fin.elim0 a.1.1⟩
  ·simp[regularDebt,rebate75,ukY,ubo.TightTests,ubo.Slice]
  ·change (Fintype.card (ubo.TightTests 4026 1462 566 9998 q
    (q*693239788+1462*H)):ℤ)=2249284*((q:ℤ)*693239788+1462*H+1)-31143731443*q
   have ct:=ubo.uvV 4026 1462 566 9998 q (q*693239788+1462*H) (by decide) (by decide) (by omega)
   rw[show ubo.usd 4026 1462 566 9998=186862388658 by decide] at ct
   generalize Fintype.card (ubo.TightTests 4026 1462 566 9998 q (q*693239788+1462*H))=nn at ct ⊢
   clear*-ct
   zify at ct
   norm_num at ct ⊢
   linarith only[ct]
  ·simp[regularDebt,rebate75,ukY,ubo.TightTests,ubo.Slice]
  ·simp[regularDebt,rebate75,ukY,ubo.TightTests,ubo.Slice]
 have ht:unv uc0 q H c =
   ukw c*(q*uc0.seed+1)+ukx c*H:=by
  fin_cases c
  ·simp[unv,ukw,ukx]
  ·simp[unv,ukw,ukx]
  ·change usa 1462 (9998+1462) (q*693239788) H 153 4 =
    988380*((q:ℤ)*693239788+1)+3006340911*H
   rw[u81,uAmh,uAmj]
   push_cast;ring
  ·simp[unv,ukw,ukx]
  ·change usa 1462 (9998+1462) (q*693239788) H 130 1 =
    206960*((q:ℤ)*693239788+1)+2454258950*H
   rw[u81,uAmg,uAmi]
   push_cast;ring
  ·simp[unv,ukw,ukx]
 rw[hp,hr,ht]
 ring
def unW(n:Fin 6→ℤ):ℤ:=
 2*((uc0.base:ℤ)*A6430+(∑ c,n c*classMiss uc0 c) +
  ((uc0.b:ℤ)+uc0.boost)*n 5)-1
def ukX(q H h:ℕ)(a:Profile):ℤ:=
 let W:=unW a.counts
 let T:ℤ:=q*uc0.seed
 momentFormula umw W T q h a.tau 1 -
  momentFormula umg (W-a.wf) (T-H) q h a.tau 2 -
  2*uie q H a.counts
def ukQ(q H h:ℕ):ℤ:=
 let T:ℤ:=q*uc0.seed
 1462*(umU umw T q h -
     umU umg (T-H) q h) -
 2*(umj:ℤ)*(T+(uc0.s:ℤ)*H+1)
def uf6(q H h:ℕ)(a:Profile)(r:ℤ):ℤ:=
 ukX q H h a+ukQ q H h*r
def uxV(a:Profile)(r:ℤ):Prop:=
 let W:=unW a.counts+1462*r
 1048575*((uc0.J:ℤ)+uc0.s)+a.tau*uc0.s<=W /\
 1048575*((uc0.J:ℤ)+uc0.s-5)+a.tau*(uc0.s-1)<=W-a.wf /\
 ∀ q:ℕ,q=1\/q=2 -> ∀ c:Fin 3,
  0<uf6 q (uiF q c) (uiG q c) a r
theorem uAE0(a:Profile)(r B:ℤ)(hb:0<=B)(upper:a.wf<=5675552)
  (ht:0<=a.wf-5242874)(hn0:0<=a.n0)(hn1:0<=a.n1)(hv:0<=a.n3)
  (hE:0<=a.e2)(_hf:0<=a.e1)(hr:0<=r)(hfle:a.e1<=a.n1)
  (hZ:2097176+16*a.n3+a.e2+4*B<=8*(a.wf-5242874)+12*a.n0+7*a.n1)
  (hzt:a.tau<=a.wf-5242874)
  (hzsup:a.tau<=r+a.n0+a.n3+a.e2+a.e1+B)
  (hplane:(a.wf-5242874)+2*(a.n0+a.n1)<=535572)
  (hderiv:1000*(a.wf-5242874)+1360*(a.n0+a.n1)<336766001+1053*a.n3)
  (band:(20971520+690*a.n3<=110*a.n0+175*a.n1+85*(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176)))
  (hEv:a.e2+3*a.n3<=296265)
  (hMode:95000<=a.n1)
  (geo:Geo (a.wf-5242874) a.n0 a.n1 a.n3 a.e2 B):
  uxV a r:=by
 set t:ℤ:=a.wf-5242874
 have hwf:a.wf=t+5242874:=by dsimp[t];omega
 have hWexp:unW a.counts =
   12591362983-1132*(a.n0+a.n1)-872*a.e2+306*a.e1:=by
  unfold unW Profile.counts uc0 Plan.base classMiss A6430
  rw[Fin.sum_univ_six]
  simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
  ring
 refine⟨?_, ?_, ?_⟩
 ·dsimp only
  rw[hWexp]
  change 1048575*((9998:ℤ)+1462)+a.tau*1462<=_
  obtain⟨sp,alt⟩:=geo
  rcases alt with g|g|g|g<;>linarith
 ·dsimp only
  rw[hWexp,hwf]
  change 1048575*((9998:ℤ)+1462-5)+a.tau*(1462-1)<=_
  obtain⟨sp,alt⟩:=geo
  rcases alt with g|g|g|g<;>linarith
 ·have all:=uAeH t a.n0 a.n1 a.n3 a.e2 a.tau r B a.e1 _hf hfle hn0 hn1 hv hE hr hb
   (by omega) hzt (by omega) hplane hderiv hEv hMode geo band hZ
  obtain⟨c0,c1,c2,c3,c4,c5⟩:=all
  intro q hq c
  rcases hq with rfl | rfl<;>fin_cases c
  ·have hval:uf6 1 (uiF 1 0) (uiG 1 0) a r =
     -3027801760692267935769+10126550278146963*t+25078862659858040*a.n0+12537408298714910*a.n1-11708584154800128*a.n3+507896027626626*a.e2-740869407338399*a.tau+739626219101306*r+180264801151038*a.e1:=by
    unfold uf6 ukX ukQ umU
     momentFormula uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,rebate75,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 0) (uiG 1 0) a r
   rw[hval];exact c0
  ·have hval:uf6 1 (uiF 1 1) (uiG 1 1) a r =
     -3027842598317282539869+10126549737662322*t+25078906166881984*a.n0+12537452475112440*a.n1-11708340017894822*a.n3+507810979886610*a.e2-740888658067696*a.tau+739221031402228*r+180102790905456*a.e1:=by
    unfold uf6 ukX ukQ umU
     momentFormula uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,rebate75,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 1) (uiG 1 1) a r
   rw[hval];exact c1
  ·have hval:uf6 1 (uiF 1 2) (uiG 1 2) a r =
     -3027905715618622514184+10126530486933025*t+25078950929234232*a.n0+12537497237464688*a.n1-11708340017894822*a.n3+507845461133218*a.e2-740850117066388*a.tau+739163219954360*r+180090690834972*a.e1:=by
    unfold uf6 ukX ukQ umU
     momentFormula uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,rebate75,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 2) (uiG 1 2) a r
   rw[hval];exact c2
  ·have hval:uf6 2 (uiF 2 0) (uiG 2 0) a r =
     -6055603517017073661414+20253100541686233*t+50157725283539570*a.n0+25074816579344488*a.n1-23417168292710502*a.n3+1015792054520572*a.e2-1481738813608076*a.tau+1479252437135352*r+360529602041976*a.e1:=by
    unfold uf6 ukX ukQ umU
     momentFormula uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,rebate75,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 0) (uiG 2 0) a r
   rw[hval];exact c3
  ·have hval:uf6 2 (uiF 2 1) (uiG 2 1) a r =
     -6055685192267102869614+20253099460716951*t+50157812297587458*a.n0+25074904932139548*a.n1-23416680018899890*a.n3+1015621959040540*a.e2-1481777315066670*a.tau+1478442061737196*r+360205581550812*a.e1:=by
    unfold uf6 ukX ukQ umU
     momentFormula uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,rebate75,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 1) (uiG 2 1) a r
   rw[hval];exact c4
  ·have hval:uf6 2 (uiF 2 2) (uiG 2 2) a r =
     -6055811426869782818244+20253060959258357*t+50157901822291954*a.n0+25074994456844044*a.n1-23416680018899890*a.n3+1015690921533756*a.e2-1481700233064054*a.tau+1478326438841460*r+360181381409844*a.e1:=by
    unfold uf6 ukX ukQ umU
     momentFormula uie uiF uiG
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,rebate75,ukW,ukY,ukw,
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
attribute [local irreducible] rankKerD localMoment
section
noncomputable def ulZ {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):ℕ:=
 2*(uc0.base*A6430+(∑ i,missed uc0 f i) +
  (uc0.b+uc0.boost)*(three f).card)-1
def u3c{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
  (d:K[X][X])(rho:K[X]):Prop:=
 let S:=uc0.s
 let J:=uc0.J
 let T:=q*uc0.seed
 let H:=mixed q f.F
 let W:=ulZ f+1462*rho.natDegree
 let R:= ↥(regularSites f)
 let E:= ↥(exceptionalSites f)
 (∑ i,Fintype.card (Seeds (primary uc0 f i) S q T)) +
  (∑ i:R,Fintype.card (ubo.TightTests (primaryTest uc0 f i.val) S (missed uc0 f i.val) J q (T+S*H))) +
  Fintype.card (ud2 E S (J+S) T H (fun e=>missed uc0 f e.val)) +
  Fintype.card (uwS 731 J S (T+S*H) rho.natDegree) +
  Fintype.card (GradedSlots wY (W-f.WF) (S-1) q (T-H) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY W S q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary uc0 f i-f.k i) (S-1) q (T-H))) +
  Fintype.card (ud7 E S (J+S) T H (fun e=>missed uc0 f e.val) (fun e=>tailDegree f e.val))
def u3b{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
  (d:K[X][X])(rho:K[X]):Prop:=
 ∀ u:Global K wY (ulZ f+2*731*rho.natDegree) uc0.s q (q*uc0.seed),
  (changedOrdinate (shearRatio d) (source q (q*uc0.seed) u)).natDegree<=uc0.J ->
  u0J f.F rho 731 uc0.J (q*uc0.seed+uc0.s*mixed q f.F) u=0 ->
  umZ (rho^(2*731))∣resultant f.F (source q (q*uc0.seed) u) 1 uc0.s
private theorem uAE1(q H h:ℕ)(hq:q=1\/q=2)(hi:H<=42*q)
  (room:h+5*q<=H)(a:Profile)(r:ℤ)
  (positive: ∀ c:Fin 3,0<uf6 q (uiF q c) (uiG q c) a r):
  0<uf6 q H h a r:=by
 have p₀:0<uf6 q (5*q) 0 a r:=positive 0
 have p₁:0<uf6 q (42*q) 0 a r:=positive 1
 have p₂:0<uf6 q (42*q) (37*q) a r:=positive 2
 have debtLine:37*(q:ℤ)*uie q H a.counts =
   (42*(q:ℤ)-H)*uie q (5*q) a.counts +
   ((H:ℤ)-5*q-h)*uie q (42*q) a.counts +
   h*uie q (42*q) a.counts:=by
  unfold uie
  push_cast
  simp only[Finset.mul_sum,<- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _;ring
 have eq:37*(q:ℤ)*ukX q H h a =
   (42*(q:ℤ)-H)*ukX q (5*q) 0 a +
   ((H:ℤ)-5*q-h)*ukX q (42*q) 0 a +
   h*ukX q (42*q) (37*q) a:=by
  unfold ukX
  push_cast
  have lhs:=uABE umw q H h (unW a.counts)
   (q*uc0.seed) a.tau 1 0
  have rhs:=uABE umg q H h (unW a.counts-a.wf)
   (q*uc0.seed) a.tau 2 1
  simp only[zero_mul,sub_zero,one_mul] at lhs rhs
  linear_combination lhs-rhs-2*debtLine
 have delta:37*(q:ℤ)*ukQ q H h =
   (42*(q:ℤ)-H)*ukQ q (5*q) 0 +
   ((H:ℤ)-5*q-h)*ukQ q (42*q) 0 +
   h*ukQ q (42*q) (37*q):=by
  unfold ukQ umU
  push_cast;ring
 have eq':37*(q:ℤ)*uf6 q H h a r =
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
 rcases(show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 ·have:=mul_pos e p₀;have:=mul_nonneg z₁ p₁.le;have:=mul_nonneg z₂ p₂.le;omega
 ·have:=mul_nonneg z₀ p₀.le;have:=mul_pos e p₁;have:=mul_nonneg z₂ p₂.le;omega
 ·have:=mul_nonneg z₀ p₀.le;have:=mul_nonneg z₁ p₁.le;have:=mul_pos e p₂;omega
private theorem uAQE{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
  (cap: ∀ i,f.k i<=3):
  (ulZ f:ℤ)=unW (fun c=>classCount f c):=by
 exact uBQM uc0 (by decide) (missed uc0 f) (pointClass f) (classCount f) (three f)
  (fun i=>(uAAB uc0 f i (cap i)).2.1) (sum_class f (classMiss uc0))
  (uASf f cap).2.2.2.2.2.symm
theorem uAPv{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(height:mixed q f.F<=42*q)
  {z:K}{P:K[X]}{Az:Finset I}(native:NativeAt f z P Az)
  (cap: ∀ i,f.k i<=3)(d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (rho:K[X])(pass:uxV (nativeProfile native d.natDegree) rho.natDegree):
  u3c f d rho:=by
 let p:=uc0
 let H:=mixed q f.F
 let h:=seedDegree d
 let tau:=d.natDegree
 let r:=rho.natDegree
 let W:=ulZ f+1462*r
 let T:=q*p.seed
 let a:=nativeProfile native tau
 have wEq:(W:ℤ)=unW a.counts+1462*(r:ℤ):=by
  dsimp only[W]
  push_cast
  rw[<- uAAQ native cap tau,uAQE f cap]
 have aW:a.wf=(f.WF:ℤ):=by simp only[a,nativeProfile,native.weight]
 have aT:a.tau=(tau:ℤ):=rfl
 have hrooms:f.WF<=W/\1048575*(p.J+p.s)+tau*p.s<=W /\
   1048575*(p.J-4+(p.s-1))+tau*(p.s-1)<=W-f.WF:=by
  have sr:=pass.1
  have cr:=pass.2.1
  rw[<- wEq,aT] at sr
  rw[<- wEq,aW,aT] at cr
  dsimp only[p,uc0] at sr cr ⊢
  omega
 obtain⟨wle,sr,cr⟩:=hrooms
 have hshape:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hseedRooms:H<=T/\q*(p.J+p.s)+h*p.s<=T+1 /\
   q*(p.J-4+(p.s-1))+h*(p.s-1)<=T-H+1:=by
  dsimp only[T,p,uc0,H,h] at *
  rcases hq with rfl | rfl<;>omega
 obtain⟨hT,ss,cs⟩:=hseedRooms
 have pos:=uAE1 q H h hq height hshape a r (pass.2.2 q hq)
 have src:=(ufl 1048575 W p.s q T p.J tau h (by decide) sr ss).1
 have cof:=(ufl 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h (by decide) cr cs).2
 have hsrcEq:rectangleDimension 1048575 W p.s q T p.J tau h 1 =
   momentFormula umw W ((q:ℤ)*p.seed) q h tau 1:=by
  change rectangleDimension 1048575 W 1462 q (q*693239788) 9998 tau h 1 =
   momentFormula umw W ((q:ℤ)*693239788) q h tau 1
  have ht:((q*693239788:ℕ):ℤ)=(q:ℤ)*693239788:=by push_cast;rfl
  rw[<- ht]
  exact(ufm 1048575 W 1462 q (q*693239788) 9998 tau h 1 (by decide) (by decide)).trans
   (congrArg (fun m=>momentFormula m W (q*693239788:ℕ) q h tau 1) uAl8)
 have hcofEq:rectangleDimension 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h 2 =
   momentFormula umg ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2:=by
  change rectangleDimension 1048575 (W-f.WF) 1461 q (q*693239788-H) 9994 tau h 2 =
   momentFormula umg ((W:ℤ)-f.WF) ((q:ℤ)*693239788-H) q h tau 2
  have ht:((q*693239788-H:ℕ):ℤ)=(q:ℤ)*693239788-H:=by
   rw[Nat.cast_sub hT,Nat.cast_mul,Nat.cast_ofNat]
  rw[<- Nat.cast_sub wle,<- ht]
  exact(ufm 1048575 (W-f.WF) 1461 q (q*693239788-H) 9994 tau h 2 (by decide) (by decide)).trans
   (congrArg (fun m=>momentFormula m (W-f.WF:ℕ) (q*693239788-H:ℕ) q h tau 2) uAau)
 rw[hsrcEq] at src
 rw[hcofEq] at cof
 have hprim: ∀ i:I,primary p f i<=5500:=by
  intro i;have hi0:=cap i;unfold uoj.primary missed;dsimp only[p,uc0,Plan.base];interval_cases e0:f.k i<;>split_ifs<;>decide
 have debt:=uAin p f cap H hT (by decide)
  (fun i=>by have:=hprim i;dsimp only[p,uc0] at *;rcases hq with rfl | rfl<;>omega)
  (fun i=>by have:=hprim i;have:=Nat.sub_le (primary p f i) (f.k i);dsimp only[p,uc0] at *;rcases hq with rfl | rfl<;>omega)
 have de:uxv p q H (classCount f)<=uie q H a.counts:=
  le_of_eq ((uAEc q H (classCount f)).trans
   (congrArg (uie q H) (uAAQ native cap tau)))
 have debt':=le_trans debt de
 let extRows:=Fintype.card (uwS 731 p.J p.s (T+p.s*H) r)
 have eRows:(extRows:ℤ)=(umj:ℤ)*((q:ℤ)*p.seed+(p.s:ℤ)*H+1)*r:=by
  dsimp only[extRows,T,p]
  rw[uAeG,uAEy]
  push_cast;rfl
 have hwfEq:momentFormula umw W ((q:ℤ)*p.seed) q h tau 1 -
   momentFormula umg ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2 -
   2*uie q H a.counts-2*(extRows:ℤ)=uf6 q H h a r:=by
  unfold uf6 ukX ukQ umU momentFormula
  rw[wEq,<- aW,<- aT,eRows]
  ring
 have hpos':0 < momentFormula umw W ((q:ℤ)*p.seed) q h tau 1 -
   momentFormula umg ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2 -
   2*uie q H a.counts-2*(extRows:ℤ):=hwfEq.symm ▸ pos
 dsimp only[u3c]
 rw[uf2 wY (ulZ f+1462*rho.natDegree-f.WF) (uc0.s-1) q
   (q*uc0.seed-mixed q f.F) (uc0.J-4) d.natDegree (seedDegree d) (by decide:1<wY),
  uf2 wY (ulZ f+1462*rho.natDegree) uc0.s q
   (q*uc0.seed) uc0.J d.natDegree (seedDegree d) (by decide:1<wY)]
 dsimp only[p,T,H,h,tau,r,W,extRows,uc0] at src cof debt' hpos' ⊢
 dsimp only[wY]
 apply Int.ofNat_lt.mp
 simp only[Nat.cast_add]
 linarith only[src,cof,debt',hpos']
end
section
def u3a(u₀ u₁:I->K)(q:ℕ)(S:Finset K)(P:K->K[X])(Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K))(E:Finset K),Q≠0/\Q.natDegree<=15846 /\
  E.card<=2097152*(42*q)+10000000000000000*q /\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=693301192*q) /\
  ubm Q wY<=17123356245 /\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0) /\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(3460:ℤ)*((Az z).card-(A6430:ℤ))<=267059489)
private theorem uAiv{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {z:K}{P:K[X]}{Az:Finset I}(d:NativeAt f z P Az)(agreement:A6430<=Az.card):
  ulZ f < ∑ i,if i∈Az then 2*primary uc0 f i else 2*missed uc0 f i:=by
 exact uA3S f.k (missed uc0 f) Az uc0.base (uc0.b+uc0.boost) A6430
  (uld.upI d) (by decide) agreement
private theorem uAeR(w reg ex3 ex2 ex1 wf c lineSum ordSum gap:ℤ)
  (hwt:w+1132*reg <=
    2*(3460*(A6430:ℤ)+566*reg+153*ex1+130*ex2 +
     566*ex3)-1+1462*(wf-1048574))
  (hord:(2*3460)*c+2*566*ex3+1462*ordSum<=lineSum)
  (charge:gap=wf-1048574-ordSum)
  (hg:gap<=86000)(he:ex2<=296265)(hu:ex2+9*ex1+16*ex3<=2187400)(hv:0<=ex3):
  w-lineSum+2*3460*(c-(A6430:ℤ))<=267059489:=by
 linarith only[hwt,hord,charge,hg,he,hu,hv]
private theorem uAGW(a r u e:ℕ)
  (z:a=uc0.b*r+uc0.u*u+uc0.v*e):a=566*r+153*u+130*e:=by
 dsimp only[uc0] at z
 simpa only [Nat.zero_mul,Nat.add_zero] using z
private theorem uAhe(w reg ex3 ex2 ex1 wf:ℕ)(hwf:wf<=5675552)
  (hev:ex2+3*ex3<=296265)(hv:ex3<=98755)(hu:ex2+9*ex1+16*ex3<=2187400)
  (h:w+2*566*reg <=
   2*(3460*1476501+(566*reg+153*ex1+130*ex2)+(566+0)*ex3)-1 +
   1462*(wf-1048574)):w<=17123356245:=by
 have h1:wf-1048574<=4626978:=by omega
 have hx:1<=2*(3460*1476501+(566*reg+153*ex1+130*ex2)+(566+0)*ex3):=by
  exact Nat.succ_le_of_lt (Nat.mul_pos (by decide)
   (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _))
 have hw:=h.trans (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left _ h1))
 have h6:=Nat.add_le_add_right hw 1
 rw[add_right_comm (_-1) _ 1,Nat.sub_add_cancel hx] at h6
 norm_num at h6
 linarith only[h6,hev,hv,hu,Nat.zero_le ex3]
private theorem uAhf(w reg ex3 ex2 ex1 wf:ℕ)(hwf:1048574<=wf)
  (h:w+2*566*reg <=
   2*(3460*1476501+(566*reg+153*ex1+130*ex2)+(566+0)*ex3)-1 +
   1462*(wf-1048574)):
  (w:ℤ)+1132*(reg:ℤ) <=
   2*(3460*(1476501:ℤ)+566*(reg:ℤ)+153*(ex1:ℤ)+130*(ex2:ℤ)+566*(ex3:ℤ))-1 +
   1462*((wf:ℤ)-1048574):=by
 have hx:1<=2*(3460*1476501+(566*reg+153*ex1+130*ex2)+(566+0)*ex3):=by
  exact Nat.succ_le_of_lt (Nat.mul_pos (by decide)
   (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _))
 zify [hwf,hx] at h
 linarith only[h]
theorem uAEz{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(wfLo:5242874<=f.WF)(wfHi:f.WF<=5675552)
  (height:mixed q f.F<=42*q)(kcap: ∀ i,f.k i<=3)
  (plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)<=535572)
  (deriv:ujF.DerivativeGate f)
  (evCap:ucu.exceptionalCount f+3*(three f).card<=296265)
  (vCap:(three f).card<=98755)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
  (agreement: ∀ t∈S,A6430<=(Az t).card)
  (gap: ∀ t∈S,G_val f.WF f.k (Az t)<86001)
  {z:K}(hz:z∈S)(d:NativeAt f z (P z) (Az z))
  (s:ubh d.D)(mid:d.D.gj 1=0)(mzero:(f.F.coeff 1).coeff 2=0)
  (R T:FractionRing K[X])
  (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (band:(20971520+690*(d.D.n3:ℤ)<=110*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+85*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)))
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)(stable:tax d.D=den.natDegree)
  (rho:K[X])(pn:rho≠0)(away: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0)
  (supply:u9X d.D rho.natDegree)
  (bad:Finset K)(badCard:bad.card<=10000000000000000*q)
  (units: ∀ t∈S,t ∉ bad->IsCoprime rho (((ubu f.F t).coeff 1).eval (P t)))
  (side:95000<=d.D.n1)
  (geo:∀ B:Finset (AlgebraicClosure K),
    (∀ x∈B,(∀ i:I,ucP.ι (BinaryIRSProfile.domain i)≠x) /\
     ((d.D.gj 2).map ucP.ι).eval x=0/\((d.D.gj 0).map ucP.ι).eval x=0) ->
    Geo ((d.D.W_F:ℤ)-5242874) d.D.n0 d.D.n1 d.D.n3 (exceptional d.D) B.card)
  (jetFactor:u3b f den rho):
  u3a u₀ u₁ q S P Az:=by
 have dcap: ∀ i,d.D.k i<=3:=fun i=>d.orders.symm ▸ kcap i
 obtain⟨c0,c1,_,c3⟩:=ueQ d kcap
 have hExEq:ucu.exceptionalCount f=exceptional d.D:=ucu.uss d
 have h3eq:(three f).card=count f.k 3:=rfl
 have hPlaneD:(d.D.W_F-5242874)+2*(d.D.n0+d.D.n1)<=535572:=by
  rw[d.weight,c0,c1];exact plane
 have hEvD:exceptional d.D+3*d.D.n3<=296265:=by
  rw[<- hExEq,c3,<- h3eq];exact evCap
 obtain⟨B,_,countB,common⟩:=supply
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
   obtain⟨g,gn,_,fact⟩:=udk.u6m (d.D.gj 2) d.D.ucc
   have hdn:denominator (d.D.gj 2)≠0:=fun h=>d.D.ucc (by simpa [h] using fact.symm)
   have hd:=congrArg Polynomial.natDegree fact
   rw[Polynomial.natDegree_mul gn hdn] at hd
   omega
  exact hden.trans hDegG2
 have hpass:uxV (nativeProfile d den.natDegree) rho.natDegree:=by
  apply uAE0 (nativeProfile d den.natDegree) rho.natDegree B.card
  ·exact Int.natCast_nonneg _
  ·simp only[nativeProfile,d.weight];omega
  ·simp only[nativeProfile];rw[d.weight];omega
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact_mod_cast u0L d.D
  ·simp only[nativeProfile];omega
  ·simp only[nativeProfile,<- stable];rw[d.weight] at hzt ⊢;omega
  ·simp only[nativeProfile,<- stable];unfold exceptional finiteOnes at taxB;omega
  ·simp only[nativeProfile]
   have hw:5242874<=d.D.W_F:=by rw[d.weight];exact wfLo
   have h1:((d.D.W_F-5242874:ℕ):ℤ)+2*((d.D.n0:ℤ)+d.D.n1)<=535572:=by
    exact_mod_cast hPlaneD
   rwa [Nat.cast_sub hw] at h1
  ·unfold ujF.DerivativeGate at deriv
   simp only[nativeProfile,d.weight,c0,c1]
   omega
  ·exact band
  ·simp only[nativeProfile];unfold exceptional at hEvD;exact_mod_cast hEvD
  ·simpa only [nativeProfile] using (show 95000<=(d.D.n1:ℤ) from by exact_mod_cast side)
  ·exact geo B common
 have hsurp:=uAPv hq f height d kcap den red rho hpass
 have hH:mixed q f.F<=q*uc0.seed:=
  height.trans (by simpa only [Nat.mul_comm 42 q] using Nat.mul_le_mul_left q (by decide:42<=uc0.seed))
 have hwf:wY-1<=f.WF:=(by decide:wY-1<=5242874).trans wfLo
 obtain⟨Q,Eold,qn,qd,lossOld,seed,wt,ord,capture⟩:=
  uAiX uc0 rfl (by decide) (by decide) (ulZ f) 731
   f mzero den red hH hwf rho pn away jetFactor
   (by rw[show 2*731=1462 by decide];exact hsurp)
 have qd':Q.natDegree<=15846:=qd.trans (by decide:uc0.J+4*uc0.s<=15846)
 let E:=Eold∪bad
 have hLoss:E.card<=2097152*(42*q)+10000000000000000*q:=
  (Finset.card_union_le Eold bad).trans
   (Nat.add_le_add (lossOld.trans (Nat.mul_le_mul_left 2097152 height)) badCard)
 have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree<=693301192*q:=by
  intro j a
  have h2:q*uc0.seed+uc0.s*mixed q f.F<=693301192*q:=by
   change q*693239788+1462*mixed q f.F<=693301192*q;omega
  exact(seed j a).trans h2
 have hEx2Eq:(ex2 f).card=ucu.exceptionalCount f:=by
  have same:ujU d.D=ex2 f:=(uAVg d).2
  rw[<- same,urY]
  exact(ucu.uss d).symm
 have hMix:(ex2 f).card+9*(ex1 f).card+16*(three f).card<=2187400:=by
  have cnt:(ex1 f).card<=count f.k 1:=by
   apply Finset.card_le_card
   intro i hi
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
  rw [hEx2Eq,hExEq,h3eq,<-c3]
  unfold exceptional
  rw [<-c1] at cnt
  clear*-cnt hPlaneD hZ
  omega
 have hms:(∑ i,missed uc0 f i)=566*(regular f).card+153*(ex1 f).card+130*(ex2 f).card:=by
  exact uAGW _ _ _ _ (uAiT uc0 rfl f kcap)
 have hbase3000:uc0.base=3460:=by decide
 have hw1:wY-1=1048574:=by decide
 have hWmax:ubm Q wY<=17123356245:=by
  unfold ulZ at wt
  rw[hms,hbase3000,hw1] at wt
  dsimp only[uc0,A6430] at wt
  have hev':(ex2 f).card+3*(three f).card<=296265:=by rw[hEx2Eq];exact evCap
  exact uAhe _ _ _ _ _ _ wfHi hev' vCap hMix wt
 have hRoot: ∀ t∈S,t ∉ E->BCHKSSubstitutionVanish.triEval Q t (P t)=0:=by
  intro t ht he
  obtain⟨b⟩:=native t ht
  have pd:(P t).natDegree<=wY:=b.message ▸ b.D.hPdeg
  have eq:evalContact (ubu f.F t) (P t)=0:=by
   rw[<- b.message,<- b.contact]
   unfold ubY.ubN.F
   exact b.D.hFvan
  have fit (i:I):i∈Az t↔(P t).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval t:=by
   rw[udz,<- b.fitSet,b.fullFits,b.message,b.received]
  exact capture t (fun h=>he (Finset.mem_union_left _ h)) (P t) (Az t) pd eq fit
   (units t ht (fun h=>he (Finset.mem_union_right _ h))) (uAiv b (agreement t ht))
 have hDef: ∀ t∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az t,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(3460:ℤ)*((Az t).card-(A6430:ℤ))<=267059489:=by
  intro t ht
  obtain⟨b⟩:=native t ht
  have hg:G_val f.WF f.k (Az t)<=86000:=by have:=gap t ht;omega
  have hcharge:=uld.uz9 b kcap
  have hord:=uAjL uc0 rfl rfl b kcap
   (fun i=>lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) ord
  unfold ulZ at wt
  rw[hms,hbase3000,hw1] at wt
  dsimp only[uc0,A6430] at wt
  have hfl:1048574<=f.WF:=by omega
  have hwtZ:(ubm Q wY:ℤ)+1132*((regular f).card:ℤ) <=
    2*(3460*(A6430:ℤ)+566*((regular f).card:ℤ)+153*((ex1 f).card:ℤ)+130*((ex2 f).card:ℤ) +
     566*((three f).card:ℤ))-1+1462*((f.WF:ℤ)-1048574):=
   uAhf _ _ _ _ _ _ hfl wt
  have hE2le:((ex2 f).card:ℤ)<=296265:=by rw[hEx2Eq];omega
  change (2*(3460:ℤ))*((Az t).card:ℤ)+2*(566:ℤ)*((three f).card:ℤ) +
   (1462:ℤ)*_<=_ at hord
  exact uAeR _ _ _ _ _ _ _ _ _ _ hwtZ hord hcharge hg hE2le (by exact_mod_cast hMix) (by positivity)
 exact⟨Q,E,qn,qd',hLoss,hSeed,hWmax,hRoot,hDef⟩
theorem uAGi{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(wfLo:5242874<=f.WF)(wfHi:f.WF<=5675552)
  (height:mixed q f.F<=42*q)
  (plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)<=535572)
  (deriv:ujF.DerivativeGate f)
  (evCap:ucu.exceptionalCount f+3*(three f).card<=296265)
  (vCap:(three f).card<=98755)
  (geom:ujF.Geometry f)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
  (agreement: ∀ t∈S,A6430<=(Az t).card)
  (gap: ∀ t∈S,G_val f.WF f.k (Az t)<86001)
  {z:K}(hz:z∈S)(d:NativeAt f z (P z) (Az z))(low:LowRepresentative d)
  (s:ubh d.D)(mid:d.D.gj 1=0)(clean:MiddleStable f z)
  (R T:FractionRing K[X])
  (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (band:(20971520+690*(d.D.n3:ℤ)<=110*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+85*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)))
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)(stable:tax d.D=den.natDegree)
  (large:1000000<S.card)
  (side:95000<=d.D.n1)
  (geo:∀ B:Finset (AlgebraicClosure K),
    (∀ x∈B,(∀ i:I,ucP.ι (BinaryIRSProfile.domain i)≠x) /\
     ((d.D.gj 2).map ucP.ι).eval x=0/\((d.D.gj 0).map ucP.ι).eval x=0) ->
    Geo ((d.D.W_F:ℤ)-5242874) d.D.n0 d.D.n1 d.D.n3 (exceptional d.D) B.card):
  u3a u₀ u₁ q S P Az:=by
 let use(t:K)(ht:t∈S):NativeAt f t (P t) (Az t):=
  if eq:t=z then eq ▸ d else (native t ht).some
 have anchor:use z hz=d:=by simp[use]
 have low':LowRepresentative (use z hz):=anchor.symm ▸ low
 have mid':(use z hz).D.gj 1=0:=anchor.symm ▸ mid
 obtain⟨z₁,h₁,sep⟩:=Finset.exists_mem_ne (s:=S) (by omega) z
 have big:2*(f.WF-5242874)<S.card:=by omega
 have many:mixed q f.F+(f.WF-5242874)/3<S.card:=by rcases hq with rfl | rfl<;>omega
 obtain⟨rho,mon,degree,simple,countSup,points⟩:=
  uAip hq S P Az use hz h₁ sep.symm low' geom clean mid' big many den red
 rw[anchor] at degree countSup points
 have mzero:=d.generic_middle_zero clean mid
 obtain⟨bad,price,units⟩:=uAiq S P Az use z d mzero rho mon
  (fun x hx=>⟨(points x hx).2.1,(points x hx).2.2.2.1⟩)
 have dmax:=d.D.uh3 2
 change (d.D.gj 2).natDegree<=d.D.W_F+1-5242875 at dmax
 rw[d.weight] at dmax
 have dr:rho.natDegree<=432678:=by omega
 have cm:rho.natDegree*mixed q f.F<=432678*(42*q):=Nat.mul_le_mul dr height
 have reserve:432678*(42*q)<=10000000000000000*q:=by
  rw[<- Nat.mul_assoc];exact Nat.mul_le_mul_right q (by decide)
 have away: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0:=by
  intro i zeros
  have mapped:(rho.map (algebraMap K (AlgebraicClosure K))).eval
    (algebraMap K (AlgebraicClosure K) (BinaryIRSProfile.domain i))=0:=by
   rw[eval_map_apply,zeros,map_zero]
  exact(points _ mapped).1 i rfl
 have jfac:u3b f den rho:=by
  intro u capU tests
  exact uAio f den red mzero
   (ulZ f+2*731*rho.natDegree) uc0.s (q*uc0.seed) uc0.J 731
   rho mon simple (fun x hx=>(points x hx).2.2) u capU tests
 have kcap: ∀ i,f.k i<=3:=fun i=>d.orders ▸ low.orderCap i
 exact uAEz hq f wfLo wfHi height kcap plane deriv evCap vCap S P Az
  native agreement gap hz d s mid mzero R T normal band den red stable rho mon.ne_zero away
  countSup bad (price.trans (cm.trans reserve)) units side geo jfac
end
end
end
end ProximityPrize.SubmissionBinaryLower.uAQcHigh
end UnitZ45OuterExteriorJetCap1_6430
