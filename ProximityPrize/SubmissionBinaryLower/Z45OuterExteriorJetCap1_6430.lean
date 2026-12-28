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
private theorem uvr {R:Type} [Fintype R] (m s b J T:ℕ)
  (lo:2*m<=J+s) (hi:b<=m) (n:ℕ) (g:R->ℕ)
  (cnt:Fintype.card R=n) (eq: ∀j,g j=m):
  (∑j,Fintype.card (ubo.Tests (g j) s b J T)) =
  n*(feeRows m s b J*(T+1)):=by
 simp only[eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,cnt,
  ubo.card_tests m s b J T lo hi]
 rfl
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] Jcl JQS
namespace uAY8
private theorem uow:
  JrG 1048575 1324 43122 1325 =
   ![878475,775400600,0,813065296444700,0xb351719519c68e3,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem u2C:
  JrG 1048575 1324 43122 43121 =
   ![56237277,1230986388494,0,0x11e9c6f305b8bc86,0x7dc2472d45e1b1f2ebb,0,0,0]:=by
 apply udB 1048575 1324 43122 1325 20898 0 1324 0 1325 0 0 (by decide) _ _ uow
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uox:
  JrG 1048575 1324 43122 43122 =
   ![56238601,1231043480698,0,0x11e9fd65890436e8,0x7dc4846031397c083fd,0,0,0]:=by
 rw[show (43122:ℕ)=43121+1 by decide,JrM,u2C]
 decide +kernel
private theorem uoy:
  moments 1048575 1324 43122 =
   (56238601,1231043480698,0x11e9fd65890436e8,0x7dc4846031397c083fd):=by
 rw[uj1,uox];rfl
private theorem uot:
  JrG 1048575 1323 43117 1324 =
   ![877150,773646300,0,811225782199350,0xb2c70025c46a35b,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem u2B:
  JrG 1048575 1323 43117 43116 =
   ![56188862,1229772241532,0,0x11e5410cb88604f6,0x7d9ec845ca9123ecf7b,0,0,0]:=by
 apply udB 1048575 1323 43117 1324 20896 0 1323 0 1324 0 0 (by decide) _ _ uot
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uou:
  JrG 1048575 1323 43117 43117 =
   ![56190185,1229829284000,0,0x11e57773175246cb,0x7da104e7e0f1b9e5d57,0,0,0]:=by
 rw[show (43117:ℕ)=43116+1 by decide,JrM,u2B]
 decide +kernel
private theorem uov:
  moments 1048575 1323 43117 =
   (56190185,1229829284000,0x11e57773175246cb,0x7da104e7e0f1b9e5d57):=by
 rw[uj1,uou];rfl
private theorem uuX:
  Jcl 14737 1324=275133592097/\JQS 14737 1324=0xa0a741ae46061:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuW:
  Jcl 14737 1323=274935034153/\JQS 14737 1323=0xa0883378600f9:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem u4Y:
  Jcl 14735 1324=275057272420/\JQS 14735 1324=0xa09683e1509a5:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuT:
  Jcl 14734 1323=274820643055/\JQS 14734 1323=0xa06f1c0f12f85:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuS:
  Jcl 15280 1324=296246350310/\JQS 15280 1324=0xb312b8bc3a553:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuR:
  Jcl 15278 1323=295953073503/\JQS 15278 1323=0xb2de1f1fd0fa5:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem u4X:
  Jcl 14733 1324=274980963339/\JQS 14733 1324=0xa085c73e278a1:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuQ:
  Jcl 14731 1323=274706275780/\JQS 14731 1323=0xa0560743448b5:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuV:
  Jcl 20899 1324=560582428250/\JQS 20899 1324=8060186610828325:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuU:
  Jcl 20896 1323=560009110060/\JQS 20896 1323=8050632970413607:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
noncomputable def ufJ {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 29466*A6430+1094*(regular f).card+2*236400+12336*(three f).card -
  2*(f.WF-5242874)-1
noncomputable def ucC {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if f.k i=0 then 14737
 else if f.k i=1 then 14735
 else if f.k i=2 then (if i∈regular f then 15280 else 14733)
 else 20899
noncomputable def ufg {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 547 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (Jcl m 1324:ℤ)*(T+1)-q*JQS m 1324 -
  ((Jcl (m-k) 1323:ℤ)*((T:ℤ)-H+1)-q*JQS (m-k) 1323)
def uhE (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 14737 0 +
 (n₁:ℤ)*uc6 q T H 14735 1 +
 (nₑ:ℤ)*uc6 q T H 14733 2 +
 (nᵣ:ℤ)*uc6 q T H 15280 2 +
 (n₃:ℤ)*uc6 q T H 20899 3
def ueB (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 let T:=1267419804*q
 ((W+1)*(((T:ℤ)+1)*56238601-q*1231043480698) -
  (((T:ℤ)+1)*0x11e9fd65890436e8-q*0x7dc4846031397c083fd)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*56190185-q*1229829284000) -
  (((T:ℤ)-H+1)*0x11e57773175246cb-q*0x7da104e7e0f1b9e5d57)) -
 2*(uhE q T H n₀ n₁ n₃ nᵣ nₑ +
  (nᵣ:ℤ)*(feeRows 15280 1324 547 43121:ℤ)*((T:ℤ)+1324*H+1))
def ug6 (q:ℕ) (upper:Bool) (t n₀ n₁ n₃ nₑ:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -0x65c519e2e85934bf9d6+0xfc92579cb77ab9*t+0x2ad957ecc1567f6*n₀+96470932530399252*n₁ -3655399128570*n₃+661735643672*nₑ
  else
   -0x65c5211838a0bbc04be+0xfc9255f6b7d00b*t+0x2ad958d2766bbd2*n₀+96471003800850168*n₁ +1572849224646*n₃+742612945688*nₑ
 else
  if upper=false then
   -0xcb8a33c477e4982ba30+0x1f924af36170ac9*t+0x55b2afd8f17854e*n₀+0x2ad779a9cb69e84*n₁ -7310798255654*n₃+1323471287344*nₑ
  else
   -0xcb8a422f1873a62d000+0x1f924abea17b56d*t+0x55b2b1a45ba2d06*n₀+0x2ad77bbccd02c4c*n₁ +3145698450778*n₃+1485225891376*nₑ
theorem unk (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
  (t:ℤ) (n₀ n₁ n₃ nᵣ nₑ:ℕ) (partition:n₀+n₁+n₃+nᵣ+nₑ=2097152):
  ueB q (29466*A6430-1+1094*(nᵣ:ℤ)+2*(236400-t)+12336*(n₃:ℤ))
   (t+5242874) ((if upper then 42 else 0)*q) n₀ n₁ n₃ nᵣ nₑ =
  ug6 q upper t n₀ n₁ n₃ nₑ:=by
 have part:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases hq with rfl|rfl<;>cases upper <;>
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
 rcases (show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with a|a
 ·have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
def ulO (q:ℕ) (t n₀ n₁ n₃ nₑ:ℤ):Prop:=
 0<ug6 q false t n₀ n₁ n₃ nₑ /\
 0<ug6 q true t n₀ n₁ n₃ nₑ
theorem usD (q:ℕ) (hq:q=1\/q=2)
  (t n₀ n₁ n₃ nₑ:ℕ) (h3:n₃<=t) (hv:n₃<=93013) (aF: ¬ulO q t n₀ n₁ n₃ nₑ):
  1000*t+1334*(n₀+n₁)<=423126000:=by
 have result:1000*t+1334*(n₀+n₁)<=423126000:=by
  unfold ulO at aF
  push Not at aF
  by_cases h0:0<ug6 q false t n₀ n₁ n₃ nₑ
  ·have h1:=aF h0
   rcases hq with rfl|rfl<;>unfold ug6 at h1<;>omega
  ·have h1:ug6 q false t n₀ n₁ n₃ nₑ<=0:=le_of_not_gt h0
   rcases hq with rfl|rfl<;>unfold ug6 at h1<;>omega
 exact result
def uj2 (u₀ u₁:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:Jas (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=48417/\
  E.card<=2097152*(42*q)/\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=1267475412*q)/\
  ubm Q wY<=50805943339/\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(14736:ℤ)*((Az z).card-(A6430:ℤ))<=118980000)
private theorem un8 (W q T:ℕ) (h:1048575*43121<=W) (r:q*43121<=T+1):
  (YQd 1048575 W 1324 q T 43121 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*56238601-q*1231043480698) -
    (((T:ℤ)+1)*0x11e9fd65890436e8-q*0x7dc4846031397c083fd):=by
 have ss:=ulF 1048575 W 1324 q T 43121 1 (by decide) (by decide) h r
 dsimp only at ss
 rw[uoy] at ss
 dsimp only at ss
 zify at ss
 linear_combination ss
private theorem un5 (W WF q T H:ℕ) (hW:WF<=W) (hT:H<=T)
  (h:1048575*43116<=W-WF) (r:q*43116<=T-H+1):
  (YQd 1048575 (W-WF) 1323 q (T-H) 43116 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*56190185-q*1229829284000) -
    (((T:ℤ)-H+1)*0x11e57773175246cb-q*0x7da104e7e0f1b9e5d57):=by
 have cs:=ulF 1048575 (W-WF) 1323 q (T-H) 43116 2 (by decide) (by decide) h r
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
  (marks: ∀ i,b i≠0-> ∃ r,reg r=i/\br r=b i)
  (fc:Jsx w WF 1->K'[X]) (F:Jf9 (Polynomial K'))
  (aH:F = ∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
  (aF:Irreducible F) (slope:F.natDegree=1) (inv:JfU F=0)
  (fweight:wdeg w F<=WF) (aI:w-1<=WF)
  (aG:Irreducible (kd2 F)) (total:JXy F=5)
  (quartic:(F.coeff 1).natDegree=4) (fdeg: ∀ j,(F.coeff j).natDegree<=5)
  (ord: ∀ i,JsG (localized (x i) (y i) fc) (k i))
  (exactOrd: ∀ i,∃ a b,a+b=k i/\JQK (localized (x i) (y i) fc) a b≠0)
  (kreg: ∀ r,k (reg r)=2) (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (surplus:(∑ i,Fintype.card (YMB (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (JR4 w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (JR4 w W s q T J) +
    (∑ i,Fintype.card (YMB (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:Jas (Polynomial K')) (E:Finset K'),Q≠0/\Q.natDegree<=J+4*s/\
   E.card<=Fintype.card R'*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H)/\
   ubm Q w+2*extra*R₀.card<=W+s*(WF-(w-1))/\
   (∀ i,resultantOrder (m i) (k i) s<=lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0))/\
   ∀ z ∉ E,∀ (P:K'[X]) (Az:Finset I'),P.natDegree<=w->Jsy (ubu F z) P=0 →
    (∀ i,i∈Az↔P.eval (x i)=(y i).eval z) →
    W<(∑ i,if i∈Az then 2*m i else 2*b i) →
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 let JB:=W/(w-1)
 have exRows:Fintype.card (yRD Empty s JB T H Empty.elim)=0:=by
  simp only[yRD,Fintype.card_sigma,Fintype.sum_empty]
 have exCols:Fintype.card (yR7 Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[yR7,Fintype.card_sigma,Fintype.sum_empty]
 have aJ:
   (∑ i,Fintype.card (YMB (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (yRD Empty s JB T H Empty.elim) +
    Fintype.card (JR4 w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (JR4 w W s q T J) +
    (∑ i,Fintype.card (YMB (m i-k i) (s-1) q (T-H))) +
    Fintype.card (yR7 Empty s JB T H Empty.elim Empty.elim):=by
  rw[exRows,exCols,add_zero,add_zero]
  exact surplus
 obtain ⟨u,v,n,td,pr,re,_⟩:=interpolate hw hs hH (le_refl JB) x y hy k m reg
  (Empty.elim:Empty->I') br Empty.elim fc F aH height aF slope inv aG total fdeg ord exactOrd
  Empty.elim Empty.elim Empty.elim (fun x=> x.elim) (fun x=> x.elim)
  (fun x=> x.elim) (fun x=> x.elim) aJ
 have deg:=udj.uq4 F (source q T u) s J (fdeg 0) quartic.le td
 exact urR hw hs x y reg (Empty.elim:Empty->I')
  R₀ extra k m b br Empty.elim Empty.elim cover (fun i hi=> Or.inl (marks i hi))
  fc F aH height aF slope inv fweight aI quartic ord kreg regF
  u v n deg pr re Empty.elim (fun x=> x.elim) (fun x=> x.elim)
private theorem un7 {u₀ u₁:I->K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
  let aI:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
  (∑ i:I,uc6 q T H (ucC f i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card aI.card:=by
 dsimp only
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let aF:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
 let aG:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have aH: ∀ i:I,
   uc6 q T H (ucC f i) (f.k i) =
   (if i∈s0 then uc6 q T H 14737 0 else 0) +
   (if i∈s1 then uc6 q T H 14735 1 else 0) +
   (if i∈aF then uc6 q T H 14733 2 else 0) +
   (if i∈aG then uc6 q T H 15280 2 else 0) +
   (if i∈s3 then uc6 q T H 20899 3 else 0):=by
  intro i
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);simp[s0,s1,aF,aG,s3,hki,nr,ucC]
  ·have nr:=notreg (by decide);simp[s0,s1,aF,aG,s3,hki,nr,ucC]
  ·by_cases hr:i∈regular f<;>simp[s0,s1,aF,aG,s3,hki,hr,ucC]
  ·have nr:=notreg (by decide);simp[s0,s1,aF,aG,s3,hki,nr,ucC]
 simp only[aH,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private theorem un6 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i<=3) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5686500)
  (Az:Finset I) (many:A6430<=Az.card) (forced:three f ⊆ Az)
  (gapLo:0<=G_val f.WF f.k Az):
  ufJ f < ∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:=by
 have hsplit (i:I):
   ((if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ) =
    (if i∈regular f then (1094:ℤ) else 0) +
    (if i∈three f then (12332:ℤ) else 0) +
    (if i∈Az then (29466:ℤ)+(if f.k i=0 then 8 else 0)+(if f.k i=1 then 4 else 0) else 0):=by
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  by_cases hA:i∈Az
  ·interval_cases hki:f.k i
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,ucC]
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,ucC]
   ·by_cases hr:i∈regular f<;>simp[hA,hr,three,hki,ucC]
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,ucC]
  ·have n3:i ∉ three f:=fun h3=> hA (forced h3)
   by_cases hr:i∈regular f<;>simp[hA,hr,n3,ufg]
 have aJ:((∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ) =
   1094*((regular f).card:ℤ)+12332*((three f).card:ℤ)+29466*(Az.card:ℤ) +
   8*((Az.filter fun i=> f.k i=0).card:ℤ) +
   4*((Az.filter fun i=> f.k i=1).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[hsplit,Finset.sum_add_distrib,← Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 have aK:(Az.filter fun i=> 3<=f.k i).card=(three f).card:=by
  have aL:(Az.filter fun i=> 3<=f.k i)=three f:=by
   ext i
   simp only[Finset.mem_filter,three,Finset.mem_univ,true_and]
   have hk:=kcap i
   constructor
   ·intro h;omega
   ·intro h;exact ⟨forced (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),by omega⟩
  rw[aL]
 have aH:(Az.filter fun i=> f.k i=0).card+(Az.filter fun i=> f.k i=1).card +
   (Az.filter fun i=> f.k i=2).card+(Az.filter fun i=> 3<=f.k i).card=Az.card:=by
  have hp: ∀ i∈Az,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=2 then 1 else 0)+(if 3<=f.k i then 1 else 0)=1:=by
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
  rw[aK,show ((wY-1:ℕ):ℤ)=1048574 by decide]
  push_cast
  ring
 have hW:(ufJ f:ℤ) =
   29466*A6430-1+1094*((regular f).card:ℤ) +
    2*(236400-((f.WF-5242874:ℕ):ℤ))+12336*((three f).card:ℤ):=by
  unfold ufJ A6430
  omega
 apply Int.ofNat_lt.mp
 rw[aJ,hW]
 rw[hG] at gapLo
 change (A6430:ℕ)<=Az.card at many
 have hA:(1476900:ℤ)<=(Az.card:ℤ):=by exact_mod_cast many
 have aG:((Az.filter fun i=> f.k i=0).card:ℤ) +
   ((Az.filter fun i=> f.k i=1).card:ℤ)+((Az.filter fun i=> f.k i=2).card:ℤ) +
   ((three f).card:ℤ)=(Az.card:ℤ):=by
  rw[← aK];exact_mod_cast aH
 have aF:(A6430:ℤ)=1476900:=rfl
 rw[aF]
 have aI:((f.WF-5242874:ℕ):ℤ)=(f.WF:ℤ)-5242874:=by omega
 rw[aI]
 linarith only[gapLo,hA,aG]
private theorem usE (wf nr n₃:ℕ) (hwfLo:5242874<=wf) (hwfHi:wf<=5686500)
  (hnr:2097152-265000-279038<=nr):
  let W:=29466*1476900+1094*nr+2*236400+12336*n₃-2*(wf-5242874)-1
  1048575*43121<=W/\1048575*43116<=W-wf/\wf<=W:=by
 dsimp only;omega
private theorem usF (wf nr n₃ Wq:ℕ) (hwfLo:5242874<=wf) (hwfHi:wf<=5686500)
  (hn₃:n₃<=93013)
  (hwt:Wq+1094*nr<=
   (29466*1476900+1094*nr+2*236400+12336*n₃-2*(wf-5242874)-1) +
    1324*(wf-1048574)):
  Wq<=50805943339:=by
 omega
theorem usB {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5686500)
  (height:mixed q f.F<=42*q) (kcap: ∀ i,f.k i<=3)
  (h3:count f.k 3<=f.WF-5242874)
  (pCap:count f.k 0+count f.k 1<=265000)
  (evCap:(Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f).card +
   3*(three f).card<=279038)
  (vCap:(three f).card<=93013)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<=wY)
  (van: ∀ z∈S,Jsy (ubu f.F z) (P z)=0)
  (many: ∀ z∈S,A6430<=(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (forced: ∀ z∈S,three f ⊆ Az z)
  (gapLo: ∀ z∈S,0<=G_val f.WF f.k (Az z))
  (gapHi: ∀ z∈S,G_val f.WF f.k (Az z)<=90000):
  uj2 u₀ u₁ q S P Az\/
   (1000*(f.WF-5242874)+1334*(count f.k 0+count f.k 1)<=423126000):=by
 let aF:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
 have aL:(three f).card=count f.k 3:=rfl
 have aN:count f.k 0+count f.k 1+count f.k 3+(regular f).card+aF.card=2097152:=by
  have hp: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
   intro i
   have hk:=kcap i
   have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   ·simp[notreg (by decide)]
   ·simp[notreg (by decide)]
   ·by_cases hr:i∈regular f<;>simp[hr]
   ·simp[notreg (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=> hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at hs
  have aX:(Finset.univ.filter fun i:I=> i∈regular f)=regular f:=by ext i;simp
  rw[aX] at hs
  exact hs
 by_cases hpass:ulO q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) aF.card
 ·left
  let H:=mixed q f.F
  let T:=1267419804*q
  let W:=ufJ f
  have aG:(W:ℤ) =
    29466*A6430-1+1094*((regular f).card:ℤ) +
    2*(236400-((f.WF-5242874:ℕ):ℤ))+12336*(count f.k 3:ℤ):=by
   dsimp only[W,ufJ,A6430]
   rw[aL]
   omega
  have aJ:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have be:0<ueB q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card aF.card:=by
   have he:=unk q hq false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card aF.card aN
   rw[ite_eq_right Bool.false_ne_true,zero_mul,← aG,aJ] at he
   exact he.symm ▸ hpass.1
  have bf:0<ueB q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card aF.card:=by
   have he:=unk q hq true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card aF.card aN
   rw[ite_eq_left rfl,← aG,aJ] at he
   exact he.symm ▸ hpass.2
  have aM:0<ueB q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card aF.card:=
   usC q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card aF.card
    (by rcases hq with rfl|rfl<;>decide) height be bf
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have hEvCap':aF.card+3*count f.k 3<=279038:=by rw[← aL];exact evCap
  have aO:2097152-265000-279038<=(regular f).card:=by omega
  obtain ⟨a_,aY,b9⟩:=usE f.WF (regular f).card (three f).card wfLo wfHi aO
  have bt:q*43121<=T+1:=by rcases hq with rfl|rfl<;>decide
  have hrc:q*43116<=T-H+1:=by rcases hq with rfl|rfl<;>omega
  have hloc (i:I):
    uc6 q T H (ucC f i) (f.k i) =
     (Fintype.card (YMB (ucC f i) 1324 q T):ℤ) -
      Fintype.card (YMB (ucC f i-f.k i) 1323 q (T-H)):=by
   have hd:ucC f i<=20899:=by unfold ucC;split_ifs<;>omega
   have bj:q*(1324+2*ucC f i)<=T+1:=by rcases hq with rfl|rfl<;>omega
   have ba:q*(1323+2*(ucC f i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (ucC f i) (f.k i)
    rcases hq with rfl|rfl<;>omega
   have a:=udb (ucC f i) 1324 q T bj
   have b:=udb (ucC f i-f.k i) 1323 q (T-H) ba
   unfold uc6
   zify [hT] at a b
   linarith only[a,b]
  have hlow:=(uki wY W 1324 q T 43121 (by decide) a_).1
  have hhigh:=(uki wY (W-f.WF) 1323 q (T-H) 43116 (by decide) aY).2
  have bm:=un8 W q T a_ bt
  have bx:=un5 W f.WF q T H b9 hT aY hrc
  let R:= ↥(regular f)
  have aK:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):ucC f r.val=15280:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[ucC,hr,r.property]
  have aH:
    (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 1324 547 43121 (T+1324*H))) =
     (regular f).card*(feeRows 15280 1324 547 43121*(T+1324*H+1)):=by
   exact uvr 15280 1324 547 43121 (T+1324*H) (by decide)
    (by decide) _ (fun r:R=> ucC f r.val) aK hRdepth
  have aU:
    (∑ i,Fintype.card (YMB (ucC f i) 1324 q T)) +
     (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 1324 547 43121 (T+1324*H))) +
     Fintype.card (JR4 wY (W-wdeg wY f.F) 1323 q (T-H) 43116) <
    Fintype.card (JR4 wY W 1324 q T 43121) +
     ∑ i,Fintype.card (YMB (ucC f i-f.k i) 1323 q (T-H)):=by
   rw[f.fw,aH]
   have hlin:(YQd wY (W-f.WF) 1323 q (T-H) 43116 2:ℤ) +
     2*((∑ i,uc6 q T H (ucC f i) (f.k i)) +
      ((regular f).card:ℤ)*(feeRows 15280 1324 547 43121:ℤ)*((T:ℤ)+1324*H+1)) <
     (YQd wY W 1324 q T 43121 1:ℤ):=by
    rw[un7 f T H kcap]
    change (YQd 1048575 (W-f.WF) 1323 q (T-H) 43116 2:ℤ)+_ <
     (YQd 1048575 W 1324 q T 43121 1:ℤ)
    rw[bm,bx]
    unfold ueB at aM
    dsimp only[T,H,W,aF] at aM ⊢
    linarith only[aM]
   simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
   have hcast:(((regular f).card*(feeRows 15280 1324 547 43121*(T+1324*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(feeRows 15280 1324 547 43121:ℤ)*((T:ℤ)+1324*H+1):=by
    push_cast;ring
   omega
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=usG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=1324) (q:=q) (T:=T) (H:=H) (J:=43121)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (ucC f) (ufg f)
   (Subtype.val:R->I) (fun _=> 547) (regular f) 547
   (fun i hi=> ⟨⟨i,hi⟩,rfl,rfl⟩)
   (fun i hi=> by
    by_cases hr:i∈regular f
    ·exact ⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
    ·exact (hi (by simp[ufg,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=> (Finset.mem_filter.mp r.property).2.1)
   (fun r=> (Finset.mem_filter.mp r.property).2.2) aU
  have aP:E.card<=2097152*(42*q):=by
   have b7:Fintype.card R<=2097152:=by
    rw[aK];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
   exact exc.trans (Nat.mul_le_mul b7 height)
  have aR: ∀ j a,((Q.coeff j).coeff a).natDegree<=1267475412*q:=by
   intro j a
   have:T+1324*H<=1267475412*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have aS:ubm Q wY<=50805943339:=by
   have h1:ubm Q wY+1094*(regular f).card<=
     W+1324*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   exact usF f.WF (regular f).card (three f).card (ubm Q wY) wfLo wfHi vCap h1
  have aQ: ∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (van z hz)
    (fun i=> by rw[udz];exact agree z hz i)
    (un6 f kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (gapLo z hz))
  have aZ: ∀ z∈S,(ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(14736:ℤ)*((Az z).card-(A6430:ℤ))<=118980000:=by
   intro z hz
   have hsite (i:I):
     (29472:ℤ)+1322*ucU.charge (f.k i) +
      (if i∈three f then (12336:ℤ) else 0)<=
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have o:=ord i
    have hk:=kcap i
    have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
    unfold resultantOrder ucC at o
    unfold ucU.charge
    rw[min_eq_left hk]
    interval_cases h:f.k i
    ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
    ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
    ·by_cases hr:i∈regular f<;>simp[h,hr,three] at o ⊢<;>omega
    ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
   have aI:=Finset.sum_le_sum (fun i (_:i∈Az z)=> hsite i)
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (forced z hz),
    Finset.sum_const,Finset.sum_const,← Finset.mul_sum] at aI
   simp only[nsmul_eq_mul] at aI
   have bo:=urQ f kcap (Az z)
   have bl:=gapHi z hz
   rw[← bo] at bl
   have bA:wY-1<=f.WF:=f.lower
   have aV:(ubm Q wY:ℤ)+1094*((regular f).card:ℤ)<=
     (29466*A6430-1+1094*((regular f).card:ℤ) +
      2*(236400-((f.WF-5242874:ℕ):ℤ))+12336*((three f).card:ℤ)) +
     1324*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub bA] at this
    rw[aG,← aL,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   push_cast at aI ⊢
   change _<=(118980000:ℤ)
   dsimp only[A6430] at aV ⊢
   omega
  exact ⟨Q,E,qn,qd.trans (by decide),aP,aR,aS,aQ,aZ⟩
 ·right
  exact usD q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) aF.card h3 vCap hpass
end uAY8
end ProximityPrize.SubmissionBinaryLower.ueX
end
section
end
end UnitGroupOfStrongFourthGates6430
section UnitZ45OuterExteriorJetCap1_6430
namespace ProximityPrize.SubmissionBinaryLower.uAQc
section
open udR ucF
open udH (diagonalTop)
set_option maxHeartbeats 1500000
def umw:Fin 8->ℕ:= ![19406496,116337093636,1195385064,0x1b163934f3b8258,0x314b47cbe009c228fc,0xbfcd90b00a4152fa,0xbfcd9e3f4f8,1152650745416]
private theorem uAPq:
  JrG 1048575 1928 10062 1929 = ![1861485,2392628720,0,0x8e9c909151318,0x325abffb8f4f1e56,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAPr:
  JrG 1048575 1928 10062 10063 = ![17547904,96440555868,0,0x16744c7550c76ec,0x252a33c5ec9a6de71a,0,0,0]:=by
 apply udB 1048575 1928 10062 1929 4067 0 1928 0 1929 0 0 (by decide) _ _ uAPq
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem uAl8:
  JrG 1048575 1928 10062 11991=umw:=by
 apply udB 1048575 1928 10062 10063 964 1 1927 2 1927 2 (-2) (by decide) _ _ uAPr
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
def umg:Fin 8->ℕ:= ![19388723,116182077136,1193526472,0x1b0cfbd86d2293f,0x313549010f81f73e60,0xbf6d36b83c68e43e,0xbf6d4440a68,1150261833880]
private theorem uAEA:
  JrG 1048575 1927 10058 1928 = ![1859556,2388909608,0,0x8e63d0cea32c4,0x324009b86c65a5b6,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAEB:
  JrG 1048575 1927 10058 10058 = ![17530131,96294832328,0,0x166b9ce55f8f513,0x25171a02c20fd2916a,0,0,0]:=by
 apply udB 1048575 1927 10058 1928 4065 0 1927 0 1928 0 0 (by decide) _ _ uAEA
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uAEC:
  JrG 1048575 1927 10058 10059 = ![17532058,96314214094,0,0x166cc4a3514e638,0x2519f0398dcfa2e91c,0,0,0]:=by
 rw[show (10059:ℕ)=10058+1 by decide,JrM,uAEB]
 decide +kernel
private theorem uAED:
  JrG 1048575 1927 10058 11985 = ![19388722,116182065151,1193524545,0x1b0cfba99c25f97,0x313548781321d76c38,0xbf6d20b1ca91f4a6,0xbf6d2e3a331,1150258120551]:=by
 apply udB 1048575 1927 10058 10059 963 1 1927 2 1925 2 (-2) (by decide) _ _ uAEC
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem uAau:
  JrG 1048575 1927 10058 11986=umg:=by
 rw[show (11986:ℕ)=11985+1 by decide,JrM,uAED]
 decide +kernel
theorem uAeH (t n₀ n₁ v E z r B F:ℤ) (hf:0<=F) (hle:F<=n₁)
  (h₀:0<=n₀) (h₁:0<=n₁) (hv:0<=v) (hE:0<=E) (hr:0<=r) (hb:0<=B)
  (upper:t<=423126) (hzt:z<=t) (supply:z<=r+n₀+v+E+F+B)
  (ht:0<=t) (hplane:t+2*(n₀+n₁)<=525066) (hderiv:1000*t+1360*(n₀+n₁)<332187001+1053*v) (hEv:E+3*v<=279039)
  (nb2:12*t+20*n₀+21*(n₁+(8*t+12*n₀+7*n₁-2097176))<=8388608+160*v)
  (band:(20971520+690*v<=110*n₀+175*n₁+85*(8*t+12*n₀+7*n₁-2097176)))
  (cost:2097176+16*v+E+4*B<=8*t+12*n₀+7*n₁):
  0 < -0x7c17c22bad0c16ff02+7990611217292823*t+0x42307f47c35040*n₀+9313807065374640*n₁-8972208054801354*v+594237876350986*E-765966713247128*z+764767624028552*r+69686492842640*F/\
  0 < -0x7c1a5dfadfd458b0b4+7990610499910072*t+0x423097fe7bde1c*n₀+9313914046585304*n₁-8971717807939472*v+593939338406212*E-766010873726592*z+763838761040000*r+69528252468080*F/\
  0 < -0x7c1c6999fba6ff3730+7990566339430608*t+0x4230b1115710dc*n₀+9314021737122968*n₁-8971717807939472*v+594010306883140*E-765922483999760*z+763706176521088*r+69511748171120*F/\
  0 < -0xf82f84524d137a94f6+0x38c6d64d2262fb*t+0x8460fe8cd4d7e6*n₀+0x422db761edea22*n₁-0x3fc059f29df5dc*v+0x438e992fa600c*E-0x571490b984f10*z+0x56f1aad056e78*r+0x7ec24d4b0030*F/\
  0 < -0xf834bbf0b2a3fdf85a+0x38c6d5f79d9a3d*t+0x84612ffa45f39e*n₀+0x422de933155e72*n₁-0x3fbf75a8a30d68*v+0x4385e8e7b5280*E-0x5715d9bef30e0*z+0x56d6a23ec9c68*r+0x7e789d9201f0*F/\
  0 < -0xf838d32eea494b0552+0x38c6c16746b86d*t+0x8461621ffc591e*n₀+0x422e1b58cbc3f2*n₁-0x3fbf75a8a30d68*v+0x4387f9a955c80*E-0x57134730ecc00*z+0x56d2c669e3268*r+0x7e70ee1ad5f0*F:=by
 refine ⟨?_,?_,?_,?_,?_,?_⟩<;>linarith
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
abbrev uc0:Plan:=⟨4197,1928,783,10062,0,412132737,0,120,267,0⟩
def u7Y (q:ℕ):CapWitness:=
 ⟨true,1403,11069486200,111,92,428233,14405764473,(if q=1 then 25473153521 else 43744510000),0,0⟩
theorem uAhd (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 3414 17774 19198685273 367218745 q (412213713*q)
   (0x526b9108a90b8000*q) (u7Y q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
def uiF (q:ℕ) (c:Fin 3):ℕ:= ![5*q,42*q,42*q] c
def uiG (q:ℕ) (c:Fin 3):ℕ:= ![0,0,37*q] c
private theorem a7:
  Jcl 3413 1927=17311708117/\JQS 3413 1927=51667460395754:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem a8:
  Jcl 3414 1927=17323011459/\JQS 3414 1927=51712380643992:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem a9:
  Jcl 3414 1928=17329945705/\JQS 3414 1928=51740107502380:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ab:
  Jcl 3533 1927=18695633857/\JQS 3533 1927=57247994112314:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ai:
  Jcl 3534 1928=18714936565/\JQS 3534 1928=57326751902660:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem aj:
  Jcl 3679 1927=20454266564/\JQS 3679 1927=64567876229962:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ak:
  Jcl 3681 1928=20487242065/\JQS 3681 1928=64706742654402:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem al:
  Jcl 4194 1927=27313812669/\JQS 4194 1927=95377372291932:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem am:
  Jcl 4195 1927=27328126766/\JQS 4195 1927=95445198364210:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ao:
  Jcl 4197 1928=27368151343/\JQS 4197 1928=95631434468602:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def ukW (c:Fin 6):ℤ × ℤ × ℤ:=
 ![(6934246,17323011459,-27726858388),
  (18237588,17311708117,-72647106626),
  (19302708,18695633857,-78757790346),
  (40024577,27328126766,-186236104392),
  (32975501,20454266564,-138866424440),
  (54338674,27313812669,-254062176670)] c
def ukY:Fin 6->ℤ:= ![0,0,0,3428757,0,0]
def ukw:Fin 6->ℤ:= ![0,0,983040,0,586065,0]
def ukx:Fin 6->ℤ:= ![0,0,3081104460,0,7514219181,0]
def umj:ℕ:=16204840
theorem uAEy:
  (∑ i:Fin 964,(uc0.J+3*uc0.s+2*i.val+1))=umj:=by
 have total (a:ℕ):(∑ i:Fin 964,(a+2*i.val+1))=964*(a+1)+2*(964*963/2):=by
  have eq (i:Fin 964):a+2*i.val+1=(a+1)+2*i.val:=by omega
  simp only[eq,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul]
  rw[Finset.sum_fin_eq_sum_range]
  have cutEq:(∑ i∈Finset.range 964,if h:i<964 then (⟨i,h⟩:Fin 964).val else 0) =
    ∑ i∈Finset.range 964,i:=by
   apply Finset.sum_congr rfl
   intro i hi
   simp[Finset.mem_range.mp hi]
  rw[cutEq,Finset.sum_range_id]
  omega
 rw[total]
 decide
private theorem uxM (n:ℕ) (a b c:ℤ):
  6*(∑ i∈Finset.range n,(a+b*(i:ℤ)+c*(i:ℤ)*(i:ℤ))) =
   6*(n:ℤ)*a+3*(n:ℤ)*((n:ℤ)-1)*b +
    (n:ℤ)*((n:ℤ)-1)*(2*(n:ℤ)-1)*c:=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw[Finset.sum_range_succ,mul_add,ih]
  push_cast
  ring
private theorem u81 (s J T H depth d:ℕ):
  usa s J T H depth d =
   (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*d))*((T:ℤ)+1) +
   (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*(d*i+J+5*i+1)))*(H:ℤ):=by
 unfold usa
 rw[Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i _
 ring
private theorem ap:
  (∑ i∈Finset.range 267,(((((1928:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ))))=586065:=by
 have h:=uxM 267 1929 2 0
 have eq:(∑ i∈Finset.range 267,(((((1928:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ)))) =
   ∑ i∈Finset.range 267,((1929:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw[eq]
 generalize (∑ i∈Finset.range 267,((1929:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem aq:
  (∑ i∈Finset.range 267,
   (((((1928:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((10062+1928:ℕ):ℤ)+5*i+1)))) =
   7514219181:=by
 have h:=uxM 267 23130639 35556 12
 have eq:(∑ i∈Finset.range 267,
   (((((1928:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((10062+1928:ℕ):ℤ)+5*i+1)))) =
   ∑ i∈Finset.range 267,((23130639:ℤ)+(35556:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw[eq]
 generalize (∑ i∈Finset.range 267,((23130639:ℤ)+(35556:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem av:
  (∑ i∈Finset.range 120,(((((1928:ℕ):ℤ)+2*i+1)*((4:ℕ):ℤ))))=983040:=by
 have h:=uxM 120 7716 8 0
 have eq:(∑ i∈Finset.range 120,(((((1928:ℕ):ℤ)+2*i+1)*((4:ℕ):ℤ)))) =
   ∑ i∈Finset.range 120,((7716:ℤ)+8*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw[eq]
 generalize (∑ i∈Finset.range 120,((7716:ℤ)+8*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem aw:
  (∑ i∈Finset.range 120,
   (((((1928:ℕ):ℤ)+2*i+1)*(((4:ℕ):ℤ)*i+((10062+1928:ℕ):ℤ)+5*i+1)))) =
   3081104460:=by
 have h:=uxM 120 23130639 41343 18
 have eq:(∑ i∈Finset.range 120,
   (((((1928:ℕ):ℤ)+2*i+1)*(((4:ℕ):ℤ)*i+((10062+1928:ℕ):ℤ)+5*i+1)))) =
   ∑ i∈Finset.range 120,((23130639:ℤ)+(41343:ℤ)*(i:ℤ)+18*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw[eq]
 generalize (∑ i∈Finset.range 120,((23130639:ℤ)+(41343:ℤ)*(i:ℤ)+18*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
def uie (q H:ℕ) (n:Fin 6->ℤ):ℤ:=
 let T:ℤ:=q*uc0.seed
 ∑ c,n c*((ukW c).1*(T+1)+(ukW c).2.1*H+(ukW c).2.2*q +
  ukY c*(T+(uc0.s:ℤ)*H+1) +
  ukw c*(T+1)+ukx c*H)
theorem uAEc (q H:ℕ) (n:Fin 6->ℕ):
  uxv uc0 q H n=uie q H (fun c=> n c):=by
 unfold uxv uie
 apply Finset.sum_congr rfl
 intro c _
 have hp:k47 uc0 q H c =
   (ukW c).1*(q*uc0.seed+1) +
   (ukW c).2.1*H+(ukW c).2.2*q:=by
  fin_cases c <;>
   norm_num[k47,ukW,uc0,Plan.base,k48,k46,k45,
    a7.1,a7.2,
    a8.1,a8.2,
    a9.1,a9.2,
    ab.1,ab.2,
    ai.1,ai.2,
    aj.1,aj.2,
    ak.1,ak.2,
    al.1,al.2,
    am.1,am.2,
    ao.1,ao.2] <;>
   ring
 have hr:k3U uc0 q H c =
   ukY c*(q*uc0.seed+(uc0.s:ℤ)*H+1):=by
  fin_cases c
  ·simp[k3U,ukY]
  ·simp[k3U,ukY,Plan.base,k46,k45]
  ·simp[k3U,ukY]
  ·change (Fintype.card (ubo.Tests 4197 1928 783 10062
    (q*412132737+1928*H)):ℤ)=3428757*((q:ℤ)*412132737+1928*H+1)
   rw[ubo.card_tests 4197 1928 783 10062 _ (by decide) (by decide)]
   push_cast;ring
  ·simp[k3U,ukY]
  ·simp[k3U,ukY]
 have ht:unv uc0 q H c =
   ukw c*(q*uc0.seed+1)+ukx c*H:=by
  fin_cases c
  ·simp[unv,ukw,ukx]
  ·simp[unv,ukw,ukx]
  ·change usa 1928 (10062+1928) (q*412132737) H 120 4 =
    983040*((q:ℤ)*412132737+1)+3081104460*H
   rw[u81,av,aw]
   push_cast;ring
  ·simp[unv,ukw,ukx]
  ·change usa 1928 (10062+1928) (q*412132737) H 267 1 =
    586065*((q:ℤ)*412132737+1)+7514219181*H
   rw[u81,ap,aq]
   push_cast;ring
  ·simp[unv,ukw,ukx]
 rw[hp,hr,ht]
 ring
def unW (n:Fin 6->ℤ):ℤ:=
 2*((uc0.base:ℤ)*A6430+(∑ c,n c*k45 uc0 c) +
  ((uc0.b:ℤ)+uc0.boost)*n 5)-1
def ukX (q H h:ℕ) (a:Profile):ℤ:=
 let W:=unW a.counts
 let T:ℤ:=q*uc0.seed
 YTD umw W T q h a.tau 1 -
  YTD umg (W-a.wf) (T-H) q h a.tau 2 -
  2*uie q H a.counts
def ukQ (q H h:ℕ):ℤ:=
 let T:ℤ:=q*uc0.seed
 1928*(umU umw T q h -
  umU umg (T-H) q h) -
 2*(umj:ℤ)*(T+(uc0.s:ℤ)*H+1)
def uf6 (q H h:ℕ) (a:Profile) (r:ℤ):ℤ:=
 ukX q H h a+ukQ q H h*r
def uxV (a:Profile) (r:ℤ):Prop:=
 let W:=unW a.counts+1928*r
 1048575*((uc0.J:ℤ)+uc0.s)+a.tau*uc0.s<=W/\
 1048575*((uc0.J:ℤ)+uc0.s-5)+a.tau*(uc0.s-1)<=W-a.wf/\
 ∀ q:ℕ,q=1\/q=2-> ∀ c:Fin 3,
  0<uf6 q (uiF q c) (uiG q c) a r
theorem uAE0 (a:Profile) (r B:ℤ) (hb:0<=B) (upper:a.wf<=5666000)
  (ht:0<=a.wf-5242874) (aO:0<=a.n0) (aM:0<=a.n1) (hv:0<=a.n3)
  (hE:0<=a.e2) (_hf:0<=a.e1) (hr:0<=r) (aJ:a.e1<=a.n1)
  (hZ:2097176+16*a.n3+a.e2+4*B<=8*(a.wf-5242874)+12*a.n0+7*a.n1)
  (aK:a.tau<=a.wf-5242874)
  (hzsup:a.tau<=r+a.n0+a.n3+a.e2+a.e1+B)
  (aH:(a.wf-5242874)+2*(a.n0+a.n1)<=525066)
  (aI:1000*(a.wf-5242874)+1360*(a.n0+a.n1)<332187001+1053*a.n3)
  (aP:12*(a.wf-5242874)+20*a.n0+21*(a.n1+(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176))<=8388608+160*a.n3)
  (band:(20971520+690*a.n3<=110*a.n0+175*a.n1+85*(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176)))
  (aN:a.e2+3*a.n3<=279039):
  uxV a r:=by
 set t:ℤ:=a.wf-5242874
 have aG:a.wf=t+5242874:=by dsimp[t];omega
 have aF:unW a.counts =
   13368413231-1566*(a.n0+a.n1)-1032*a.e2+240*a.e1:=by
  unfold unW Profile.counts uc0 Plan.base k45 A6430
  rw[Fin.sum_univ_six]
  simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
  ring
 refine ⟨?_,?_,?_⟩
 ·
  dsimp only
  rw[aF]
  change 1048575*((10062:ℤ)+1928)+a.tau*1928<=_
  omega
 ·
  dsimp only
  rw[aF,aG]
  change 1048575*((10062:ℤ)+1928-5)+a.tau*(1928-1)<=_
  omega
 ·have all:=uAeH t a.n0 a.n1 a.n3 a.e2 a.tau r B a.e1 _hf aJ aO aM hv hE hr hb
   (by omega) aK (by omega) ht aH aI aN aP band hZ
  obtain ⟨c0,c1,c2,c3,c4,c5⟩:=all
  intro q hq c
  rcases hq with rfl|rfl<;>fin_cases c
  ·have hval:uf6 1 (uiF 1 0) (uiG 1 0) a r =
     -0x7c17c22bad0c16ff02+7990611217292823*t+0x42307f47c35040*a.n0+9313807065374640*a.n1-8972208054801354*a.n3+594237876350986*a.e2-765966713247128*a.tau+764767624028552*r+69686492842640*a.e1:=by
    unfold uf6 ukX ukQ umU
     YTD uie uiF uiG
    rw[aF,aG,Fin.sum_univ_six]
    simp only[Profile.counts,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 0) (uiG 1 0) a r
   rw[hval];exact c0
  ·have hval:uf6 1 (uiF 1 1) (uiG 1 1) a r =
     -0x7c1a5dfadfd458b0b4+7990610499910072*t+0x423097fe7bde1c*a.n0+9313914046585304*a.n1-8971717807939472*a.n3+593939338406212*a.e2-766010873726592*a.tau+763838761040000*r+69528252468080*a.e1:=by
    unfold uf6 ukX ukQ umU
     YTD uie uiF uiG
    rw[aF,aG,Fin.sum_univ_six]
    simp only[Profile.counts,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 1) (uiG 1 1) a r
   rw[hval];exact c1
  ·have hval:uf6 1 (uiF 1 2) (uiG 1 2) a r =
     -0x7c1c6999fba6ff3730+7990566339430608*t+0x4230b1115710dc*a.n0+9314021737122968*a.n1-8971717807939472*a.n3+594010306883140*a.e2-765922483999760*a.tau+763706176521088*r+69511748171120*a.e1:=by
    unfold uf6 ukX ukQ umU
     YTD uie uiF uiG
    rw[aF,aG,Fin.sum_univ_six]
    simp only[Profile.counts,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 1 (uiF 1 2) (uiG 1 2) a r
   rw[hval];exact c2
  ·have hval:uf6 2 (uiF 2 0) (uiG 2 0) a r =
     -0xf82f84524d137a94f6+0x38c6d64d2262fb*t+0x8460fe8cd4d7e6*a.n0+0x422db761edea22*a.n1-0x3fc059f29df5dc*a.n3+0x438e992fa600c*a.e2-0x571490b984f10*a.tau+0x56f1aad056e78*r+0x7ec24d4b0030*a.e1:=by
    unfold uf6 ukX ukQ umU
     YTD uie uiF uiG
    rw[aF,aG,Fin.sum_univ_six]
    simp only[Profile.counts,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 0) (uiG 2 0) a r
   rw[hval];exact c3
  ·have hval:uf6 2 (uiF 2 1) (uiG 2 1) a r =
     -0xf834bbf0b2a3fdf85a+0x38c6d5f79d9a3d*t+0x84612ffa45f39e*a.n0+0x422de933155e72*a.n1-0x3fbf75a8a30d68*a.n3+0x4385e8e7b5280*a.e2-0x5715d9bef30e0*a.tau+0x56d6a23ec9c68*r+0x7e789d9201f0*a.e1:=by
    unfold uf6 ukX ukQ umU
     YTD uie uiF uiG
    rw[aF,aG,Fin.sum_univ_six]
    simp only[Profile.counts,ukW,ukY,ukw,
     ukx,umw,umg,umj,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<uf6 2 (uiF 2 1) (uiG 2 1) a r
   rw[hval];exact c4
  ·have hval:uf6 2 (uiF 2 2) (uiG 2 2) a r =
     -0xf838d32eea494b0552+0x38c6c16746b86d*t+0x8461621ffc591e*a.n0+0x422e1b58cbc3f2*a.n1-0x3fbf75a8a30d68*a.n3+0x4387f9a955c80*a.e2-0x57134730ecc00*a.tau+0x56d2c669e3268*r+0x7e70ee1ad5f0*a.e1:=by
    unfold uf6 ukX ukQ umU
     YTD uie uiF uiG
    rw[aF,aG,Fin.sum_univ_six]
    simp only[Profile.counts,ukW,ukY,ukw,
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
attribute [local irreducible] Jcl JQS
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
 let W:=ulZ f+1928*rho.natDegree
 let R:= ↥(regularSites f)
 let E:= ↥(YQI f)
 (∑ i,Fintype.card (YMB (primary uc0 f i) S q T)) +
  (∑ i:R,Fintype.card (ubo.Tests (YQQ uc0 f i.val) S (missed uc0 f i.val) J (T+S*H))) +
  Fintype.card (ud2 E S (J+S) T H (fun e=> missed uc0 f e.val)) +
  Fintype.card (uwS 964 J S (T+S*H) rho.natDegree) +
  Fintype.card (yR4 wY (W-f.WF) (S-1) q (T-H) (J-4) d.natDegree (YPr d)) <
 Fintype.card (yR4 wY W S q T J d.natDegree (YPr d)) +
  (∑ i,Fintype.card (YMB (primary uc0 f i-f.k i) (S-1) q (T-H))) +
  Fintype.card (ud7 E S (J+S) T H (fun e=> missed uc0 f e.val) (fun e=> YQN f e.val))
def u3b {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (d:K[X][X]) (rho:K[X]):Prop:=
 ∀ u:YMW K wY (ulZ f+2*964*rho.natDegree) uc0.s q (q*uc0.seed),
  (kkV (YNP d) (source q (q*uc0.seed) u)).natDegree<=uc0.J →
  u0J f.F rho 964 uc0.J (q*uc0.seed+uc0.s*mixed q f.F) u=0 →
  umZ (rho^(2*964))∣resultant f.F (source q (q*uc0.seed) u) 1 uc0.s
private theorem uAE1 (q H h:ℕ) (hq:q=1\/q=2) (hi:H<=42*q)
  (room:h+5*q<=H) (a:Profile) (r:ℤ)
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
  simp only[Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _;ring
 have eq:37*(q:ℤ)*ukX q H h a =
   (42*(q:ℤ)-H)*ukX q (5*q) 0 a +
   ((H:ℤ)-5*q-h)*ukX q (42*q) 0 a +
   h*ukX q (42*q) (37*q) a:=by
  unfold ukX
  push_cast
  have lhs:=YTH umw q H h (unW a.counts)
   (q*uc0.seed) a.tau 1 0
  have rhs:=YTH umg q H h (unW a.counts-a.wf)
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
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e|e | e
 ·have:=mul_pos e p₀;have:=mul_nonneg z₁ p₁.le;have:=mul_nonneg z₂ p₂.le;omega
 ·have:=mul_nonneg z₀ p₀.le;have:=mul_pos e p₁;have:=mul_nonneg z₂ p₂.le;omega
 ·have:=mul_nonneg z₀ p₀.le;have:=mul_nonneg z₁ p₁.le;have:=mul_pos e p₂;omega
private theorem uAQE {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (cap: ∀ i,f.k i<=3):
  (ulZ f:ℤ)=unW (fun c=> k44 f c):=by
 exact YTW uc0 (by decide) (missed uc0 f) (k3J f) (k44 f) (three f)
  (fun i=> (k49 uc0 f i (cap i)).2.1) (sum_class f (k45 uc0))
  (k4c f cap).2.2.2.2.2.symm
theorem uAPv {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (height:mixed q f.F<=42*q)
  {z:K} {P:K[X]} {Az:Finset I} (native:NativeAt f z P Az)
  (cap: ∀ i,f.k i<=3) (d:K[X][X]) (red:YNG ((f.F.coeff 1).coeff 4) d)
  (rho:K[X]) (pass:uxV (YTE native d.natDegree) rho.natDegree):
  u3c f d rho:=by
 let p:=uc0
 let H:=mixed q f.F
 let h:=YPr d
 let tau:=d.natDegree
 let r:=rho.natDegree
 let W:=ulZ f+1928*r
 let T:=q*p.seed
 let a:=YTE native tau
 have wEq:(W:ℤ)=unW a.counts+1928*(r:ℤ):=by
  dsimp only[W]
  push_cast
  rw[← YTK native cap tau,uAQE f cap]
 have aW:a.wf=(f.WF:ℤ):=by simp only[a,YTE,native.weight]
 have aT:a.tau=(tau:ℤ):=rfl
 have aK:f.WF<=W/\1048575*(p.J+p.s)+tau*p.s<=W/\
   1048575*(p.J-4+(p.s-1))+tau*(p.s-1)<=W-f.WF:=by
  have sr:=pass.1
  have cr:=pass.2.1
  rw[← wEq,aT] at sr
  rw[← wEq,aW,aT] at cr
  dsimp only[p,uc0] at sr cr ⊢
  omega
 obtain ⟨wle,sr,cr⟩:=aK
 have aI:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have aF:H<=T/\q*(p.J+p.s)+h*p.s<=T+1/\
   q*(p.J-4+(p.s-1))+h*(p.s-1)<=T-H+1:=by
  dsimp only[T,p,uc0,H,h] at *
  rcases hq with rfl|rfl<;>omega
 obtain ⟨hT,ss,cs⟩:=aF
 have pos:=uAE1 q H h hq height aI a r (pass.2.2 q hq)
 have src:=(ufl 1048575 W p.s q T p.J tau h (by decide) sr ss).1
 have cof:=(ufl 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h (by decide) cr cs).2
 have aH:JrJ 1048575 W p.s q T p.J tau h 1 =
   YTD umw W ((q:ℤ)*p.seed) q h tau 1:=by
  change JrJ 1048575 W 1928 q (q*412132737) 10062 tau h 1 =
   YTD umw W ((q:ℤ)*412132737) q h tau 1
  have ht:((q*412132737:ℕ):ℤ)=(q:ℤ)*412132737:=by push_cast;rfl
  rw[← ht]
  exact (ufm 1048575 W 1928 q (q*412132737) 10062 tau h 1 (by decide) (by decide)).trans
   (congrArg (fun m=> YTD m W (q*412132737:ℕ) q h tau 1) uAl8)
 have aJ:JrJ 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h 2 =
   YTD umg ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2:=by
  change JrJ 1048575 (W-f.WF) 1927 q (q*412132737-H) 10058 tau h 2 =
   YTD umg ((W:ℤ)-f.WF) ((q:ℤ)*412132737-H) q h tau 2
  have ht:((q*412132737-H:ℕ):ℤ)=(q:ℤ)*412132737-H:=by
   rw[Nat.cast_sub hT,Nat.cast_mul,Nat.cast_ofNat]
  rw[← Nat.cast_sub wle,← ht]
  exact (ufm 1048575 (W-f.WF) 1927 q (q*412132737-H) 10058 tau h 2 (by decide) (by decide)).trans
   (congrArg (fun m=> YTD m (W-f.WF:ℕ) (q*412132737-H:ℕ) q h tau 2) uAau)
 rw[aH] at src
 rw[aJ] at cof
 have aG: ∀ i:I,primary p f i<=5500:=by
  intro i;have hi0:=cap i;unfold uoj.primary missed;dsimp only[p,uc0,Plan.base];interval_cases e0:f.k i<;>split_ifs<;>decide
 have debt:=k4h p f cap H hT (by decide)
  (fun i=> by have:=aG i;dsimp only[p,uc0] at *;rcases hq with rfl|rfl<;>omega)
  (fun i=> by have:=aG i;have:=Nat.sub_le (primary p f i) (f.k i);dsimp only[p,uc0] at *;rcases hq with rfl|rfl<;>omega)
 have de:uxv p q H (k44 f)<=uie q H a.counts:=
  le_of_eq ((uAEc q H (k44 f)).trans
   (congrArg (uie q H) (YTK native cap tau)))
 have debt':=le_trans debt de
 let extRows:=Fintype.card (uwS 964 p.J p.s (T+p.s*H) r)
 have eRows:(extRows:ℤ)=(umj:ℤ)*((q:ℤ)*p.seed+(p.s:ℤ)*H+1)*r:=by
  dsimp only[extRows,T,p]
  rw[k4f,uAEy]
  push_cast;rfl
 have aL:YTD umw W ((q:ℤ)*p.seed) q h tau 1 -
   YTD umg ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2 -
   2*uie q H a.counts-2*(extRows:ℤ)=uf6 q H h a r:=by
  unfold uf6 ukX ukQ umU YTD
  rw[wEq,← aW,← aT,eRows]
  ring
 have hpos':0 < YTD umw W ((q:ℤ)*p.seed) q h tau 1 -
   YTD umg ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2 -
   2*uie q H a.counts-2*(extRows:ℤ):=aL.symm ▸ pos
 dsimp only[u3c]
 rw[uf2 wY (ulZ f+1928*rho.natDegree-f.WF) (uc0.s-1) q
   (q*uc0.seed-mixed q f.F) (uc0.J-4) d.natDegree (YPr d) (by decide:1<wY),
  uf2 wY (ulZ f+1928*rho.natDegree) uc0.s q
   (q*uc0.seed) uc0.J d.natDegree (YPr d) (by decide:1<wY)]
 dsimp only[p,T,H,h,tau,r,W,extRows,uc0] at src cof debt' hpos' ⊢
 dsimp only[wY]
 apply Int.ofNat_lt.mp
 simp only[Nat.cast_add]
 linarith only[src,cof,debt',hpos']
end
section
def u3a (u₀ u₁:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:Jas (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=17774/\
  E.card<=2097152*(42*q)+0x5af3107a4000*q/\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=412213713*q)/\
  ubm Q wY<=19198685273/\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(3414:ℤ)*((Az z).card-(A6430:ℤ))<=367218745)
private theorem aA {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az) (agreement:A6430<=Az.card):
  ulZ f < ∑ i,if i∈Az then 2*primary uc0 f i else 2*missed uc0 f i:=by
 exact YTS f.k (missed uc0 f) Az uc0.base (uc0.b+uc0.boost) A6430
  (uld.upI d) (by decide) agreement
private theorem aB (w reg ex3 ex2 ex1 wf c lineSum ordSum gap:ℤ)
  (aG:w+1566*reg<=
   2*(3414*(A6430:ℤ)+783*reg+120*ex1+267*ex2 +
    783*ex3)-1+1928*(wf-1048574))
  (aF:(2*3414)*c+2*783*ex3+1928*ordSum<=lineSum)
  (charge:gap=wf-1048574-ordSum)
  (hg:gap<=80500) (he:ex2<=279039) (hu:ex1<=262533):
  w-lineSum+2*3414*(c-(A6430:ℤ))<=367218745:=by
 linarith only[aG,aF,charge,hg,he,hu]
private theorem uAGW (a r u e:ℕ)
  (z:a=uc0.b*r+uc0.u*u+uc0.v*e):a=783*r+120*u+267*e:=by
 dsimp only[uc0] at z
 simpa only [Nat.zero_mul,Nat.add_zero] using z
private theorem aC (w reg ex3 ex2 ex1 wf:ℕ) (hwf:wf<=5666000)
  (aF:ex2+3*ex3<=279039) (hv:ex3<=93013) (hu:ex1<=262533)
  (h:w+2*783*reg<=
   2*(3414*1476900+(783*reg+120*ex1+267*ex2)+(783+0)*ex3)-1 +
   1928*(wf-1048574)):w<=19198685273:=by
 have h1:wf-1048574<=4617426:=by omega
 have hx:1<=2*(3414*1476900+(783*reg+120*ex1+267*ex2)+(783+0)*ex3):=by
  exact Nat.succ_le_of_lt (Nat.mul_pos (by decide)
   (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _))
 have hw:=h.trans (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left _ h1))
 have h6:=Nat.add_le_add_right hw 1
 rw[add_right_comm (_-1) _ 1,Nat.sub_add_cancel hx] at h6
 norm_num at h6
 linarith only[h6,aF,hv,hu,Nat.zero_le ex3]
private theorem aD (w reg aF ex2 ex1 wf:ℕ) (aG:1048574<=wf)
  (h:w+2*783*reg<=
   2*(3414*1476900+(783*reg+120*ex1+267*ex2)+(783+0)*aF)-1 +
   1928*(wf-1048574)):
  (w:ℤ)+1566*(reg:ℤ)<=
   2*(3414*(1476900:ℤ)+783*(reg:ℤ)+120*(ex1:ℤ)+267*(ex2:ℤ)+783*(aF:ℤ))-1 +
   1928*((wf:ℤ)-1048574):=by
 have hx:1<=2*(3414*1476900+(783*reg+120*ex1+267*ex2)+(783+0)*aF):=by
  exact Nat.succ_le_of_lt (Nat.mul_pos (by decide)
   (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _))
 zify [aG,hx] at h
 linarith only[h]
theorem uAEz {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5666000)
  (height:mixed q f.F<=42*q) (kcap: ∀ i,f.k i<=3)
  (plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)<=525066)
  (deriv:ujF.DerivativeGate f)
  (evCap:ucu.exceptionalCount f+3*(three f).card<=279039)
  (vCap:(three f).card<=93013)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
  (agreement: ∀ t∈S,A6430<=(Az t).card)
  (gap: ∀ t∈S,G_val f.WF f.k (Az t)<80501)
  {z:K} (hz:z∈S) (d:NativeAt f z (P z) (Az z))
  (s:ubh d.D) (mid:d.D.gj 1=0) (mzero:(f.F.coeff 1).coeff 2=0)
  (R T:FractionRing K[X])
  (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (be:12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))<=8388608+160*(d.D.n3:ℤ))
  (band:(20971520+690*(d.D.n3:ℤ)<=110*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+85*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)))
  (den:K[X][X]) (red:YNG ((f.F.coeff 1).coeff 4) den) (stable:tax d.D=den.natDegree)
  (rho:K[X]) (pn:rho≠0) (away: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0)
  (supply:u9X d.D rho.natDegree)
  (bad:Finset K) (aI:bad.card<=0x5af3107a4000*q)
  (units: ∀ t∈S,t ∉ bad->IsCoprime rho (((ubu f.F t).coeff 1).eval (P t)))
  (jetFactor:u3b f den rho):
  u3a u₀ u₁ q S P Az:=by
 have dcap: ∀ i,d.D.k i<=3:=fun i=> d.orders.symm ▸ kcap i
 obtain ⟨c0,c1,_,c3⟩:=ueQ d kcap
 have aS:ucu.exceptionalCount f=exceptional d.D:=ucu.uss d
 have aV:(three f).card=count f.k 3:=rfl
 have aH:(d.D.W_F-5242874)+2*(d.D.n0+d.D.n1)<=525066:=by
  rw[d.weight,c0,c1];exact plane
 have aL:exceptional d.D+3*d.D.n3<=279039:=by
  rw[← aS,c3,← aV];exact evCap
 obtain ⟨B,_,countB,common⟩:=supply
 have hZ:=uqc.kzl s mid dcap R T normal B common
 have hwD:5242874<=d.D.W_F:=by rw[d.weight];exact wfLo
 have taxB:tax d.D<=rho.natDegree+d.D.n0+finiteOnes d.D+exceptional d.D+d.D.n3+B.card:=countB
 have aJ:(d.D.gj 2).natDegree<=d.D.W_F-5242874:=by
  have h:=d.D.uh3 2
  have ba:(2*((2:Fin 3):ℕ)+1)*wY=5242875:=by decide
  rw[ba] at h
  have hsub:d.D.W_F+1-5242875=d.D.W_F-5242874:=Nat.succ_sub_succ d.D.W_F 5242874
  exact hsub ▸ h
 have b7:tax d.D<=d.D.W_F-5242874:=by
  have a_:(denominator (d.D.gj 2)).natDegree<=(d.D.gj 2).natDegree:=by
   obtain ⟨g,gn,_,fact⟩:=udk.u6m (d.D.gj 2) d.D.ucc
   have bj:denominator (d.D.gj 2)≠0:=fun h=> d.D.ucc (by simpa [h] using fact.symm)
   have hd:=congrArg Polynomial.natDegree fact
   rw[Polynomial.natDegree_mul gn bj] at hd
   omega
  exact a_.trans aJ
 have hpass:uxV (YTE d den.natDegree) rho.natDegree:=by
  apply uAE0 (YTE d den.natDegree) rho.natDegree B.card
  ·exact Int.natCast_nonneg _
  ·simp only[YTE,d.weight];omega
  ·simp only[YTE];rw[d.weight];omega
  ·simp only[YTE];exact Int.natCast_nonneg _
  ·simp only[YTE];exact Int.natCast_nonneg _
  ·simp only[YTE];exact Int.natCast_nonneg _
  ·simp only[YTE];exact Int.natCast_nonneg _
  ·simp only[YTE];exact Int.natCast_nonneg _
  ·exact Int.natCast_nonneg _
  ·simp only[YTE];exact_mod_cast u0L d.D
  ·simp only[YTE];omega
  ·simp only[YTE,← stable];rw[d.weight] at b7 ⊢;omega
  ·simp only[YTE,← stable];unfold exceptional finiteOnes at taxB;omega
  ·simp only[YTE]
   have hw:5242874<=d.D.W_F:=by rw[d.weight];exact wfLo
   have h1:((d.D.W_F-5242874:ℕ):ℤ)+2*((d.D.n0:ℤ)+d.D.n1)<=525066:=by
    exact_mod_cast aH
   rwa [Nat.cast_sub hw] at h1
  ·unfold ujF.DerivativeGate at deriv
   simp only[YTE,d.weight,c0,c1]
   omega
  ·exact be
  ·exact band
  ·simp only[YTE];unfold exceptional at aL;exact_mod_cast aL
 have aR:=uAPv hq f height d kcap den red rho hpass
 have hH:mixed q f.F<=q*uc0.seed:=
  height.trans (by simpa only [Nat.mul_comm 42 q] using Nat.mul_le_mul_left q (by decide:42<=uc0.seed))
 have b9:wY-1<=f.WF:=(by decide:wY-1<=5242874).trans wfLo
 obtain ⟨Q,Eold,qn,qd,lossOld,seed,wt,ord,capture⟩:=
  YTP uc0 rfl (by decide) (by decide) (ulZ f) 964
   f mzero den red hH b9 rho pn away jetFactor
   (by rw[show 2*964=1928 by decide];exact aR)
 have qd':Q.natDegree<=17774:=qd.trans (by decide:uc0.J+4*uc0.s<=17774)
 let E:=Eold ∪ bad
 have aO:E.card<=2097152*(42*q)+0x5af3107a4000*q:=
  (Finset.card_union_le Eold bad).trans
   (Nat.add_le_add (lossOld.trans (Nat.mul_le_mul_left 2097152 height)) aI)
 have aN: ∀ j a,((Q.coeff j).coeff a).natDegree<=412213713*q:=by
  intro j a
  have h2:q*uc0.seed+uc0.s*mixed q f.F<=412213713*q:=by
   change q*412132737+1928*mixed q f.F<=412213713*q;omega
  exact (seed j a).trans h2
 have aG:(ex2 f).card=ucu.exceptionalCount f:=by
  have same:ujU d.D=ex2 f:=(kHL d).2
  rw[← same,urY]
  exact (ucu.uss d).symm
 have hU:(ex1 f).card<=262533:=by
  have cnt:(ex1 f).card<=count f.k 1:=by
   apply Finset.card_le_card
   intro i hi
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
  clear * - cnt plane
  omega
 have aX:(∑ i,missed uc0 f i)=783*(regular f).card+120*(ex1 f).card+267*(ex2 f).card:=by
  exact uAGW _ _ _ _ (YRi uc0 rfl f kcap)
 have aF:uc0.base=3414:=by decide
 have aY:wY-1=1048574:=by decide
 have aP:ubm Q wY<=19198685273:=by
  unfold ulZ at wt
  rw[aX,aF,aY] at wt
  dsimp only[uc0,A6430] at wt
  have hev':(ex2 f).card+3*(three f).card<=279039:=by rw[aG];exact evCap
  exact aC _ _ _ _ _ _ wfHi hev' vCap hU wt
 have aM: ∀ t∈S,t ∉ E->BCHKSSubstitutionVanish.triEval Q t (P t)=0:=by
  intro t ht he
  obtain ⟨b⟩:=native t ht
  have pd:(P t).natDegree<=wY:=b.message ▸ b.D.hPdeg
  have eq:Jsy (ubu f.F t) (P t)=0:=by
   rw[← b.message,← b.contact]
   unfold ubY.ubN.F
   exact b.D.hFvan
  have fit (i:I):i∈Az t↔(P t).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval t:=by
   rw[udz,← b.fitSet,b.fullFits,b.message,b.received]
  exact capture t (fun h=> he (Finset.mem_union_left _ h)) (P t) (Az t) pd eq fit
   (units t ht (fun h=> he (Finset.mem_union_right _ h))) (aA b (agreement t ht))
 have aZ: ∀ t∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az t,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(3414:ℤ)*((Az t).card-(A6430:ℤ))<=367218745:=by
  intro t ht
  obtain ⟨b⟩:=native t ht
  have hg:G_val f.WF f.k (Az t)<=80500:=by have:=gap t ht;omega
  have hcharge:=uld.uz9 b kcap
  have aK:=YRj uc0 rfl rfl b kcap
   (fun i=> lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) ord
  unfold ulZ at wt
  rw[aX,aF,aY] at wt
  dsimp only[uc0,A6430] at wt
  have bf:1048574<=f.WF:=by omega
  have aU:(ubm Q wY:ℤ)+1566*((regular f).card:ℤ)<=
    2*(3414*(A6430:ℤ)+783*((regular f).card:ℤ)+120*((ex1 f).card:ℤ)+267*((ex2 f).card:ℤ) +
     783*((three f).card:ℤ))-1+1928*((f.WF:ℤ)-1048574):=
   aD _ _ _ _ _ _ bf wt
  have aQ:((ex2 f).card:ℤ)<=279039:=by rw[aG];omega
  change (2*(3414:ℤ))*((Az t).card:ℤ)+2*(783:ℤ)*((three f).card:ℤ) +
   (1928:ℤ)*_<=_ at aK
  exact aB _ _ _ _ _ _ _ _ _ _ aU aK hcharge hg aQ (by exact_mod_cast hU)
 exact ⟨Q,E,qn,qd',aO,aN,aP,aM,aZ⟩
theorem uAGi {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5666000)
  (height:mixed q f.F<=42*q)
  (plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)<=525066)
  (deriv:ujF.DerivativeGate f)
  (evCap:ucu.exceptionalCount f+3*(three f).card<=279039)
  (vCap:(three f).card<=93013)
  (geom:ujF.Geometry f)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
  (agreement: ∀ t∈S,A6430<=(Az t).card)
  (gap: ∀ t∈S,G_val f.WF f.k (Az t)<80501)
  {z:K} (hz:z∈S) (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (s:ubh d.D) (mid:d.D.gj 1=0) (clean:YQT f z)
  (R T:FractionRing K[X])
  (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (aF:12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))<=8388608+160*(d.D.n3:ℤ))
  (band:(20971520+690*(d.D.n3:ℤ)<=110*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+85*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)))
  (den:K[X][X]) (red:YNG ((f.F.coeff 1).coeff 4) den) (stable:tax d.D=den.natDegree)
  (large:1000000<S.card):
  u3a u₀ u₁ q S P Az:=by
 let use (t:K) (ht:t∈S):NativeAt f t (P t) (Az t):=
  if eq:t=z then eq ▸ d else (native t ht).some
 have anchor:use z hz=d:=by simp[use]
 have low':LowRepresentative (use z hz):=anchor.symm ▸ low
 have mid':(use z hz).D.gj 1=0:=anchor.symm ▸ mid
 obtain ⟨z₁,h₁,sep⟩:=Finset.exists_mem_ne (s:=S) (by omega) z
 have big:2*(f.WF-5242874)<S.card:=by omega
 have many:mixed q f.F+(f.WF-5242874)/3<S.card:=by rcases hq with rfl|rfl<;>omega
 obtain ⟨rho,mon,degree,simple,countSup,points⟩:=
  k4d hq S P Az use hz h₁ sep.symm low' geom clean mid' big many den red
 rw[anchor] at degree countSup points
 have mzero:=d.generic_middle_zero clean mid
 obtain ⟨bad,price,units⟩:=k4e S P Az use z d mzero rho mon
  (fun x hx=> ⟨(points x hx).2.1,(points x hx).2.2.2.1⟩)
 have dmax:=d.D.uh3 2
 change (d.D.gj 2).natDegree<=d.D.W_F+1-5242875 at dmax
 rw[d.weight] at dmax
 have dr:rho.natDegree<=423126:=by omega
 have cm:rho.natDegree*mixed q f.F<=423126*(42*q):=Nat.mul_le_mul dr height
 have reserve:423126*(42*q)<=0x5af3107a4000*q:=by
  rw[← Nat.mul_assoc];exact Nat.mul_le_mul_right q (by decide)
 have away: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0:=by
  intro i zeros
  have mapped:(rho.map (algebraMap K (AlgebraicClosure K))).eval
    (algebraMap K (AlgebraicClosure K) (BinaryIRSProfile.domain i))=0:=by
   rw[eval_map_apply,zeros,map_zero]
  exact (points _ mapped).1 i rfl
 have jfac:u3b f den rho:=by
  intro u kJO tests
  exact k4g f den red mzero
   (ulZ f+2*964*rho.natDegree) uc0.s (q*uc0.seed) uc0.J 964
   rho mon simple (fun x hx=> (points x hx).2.2) u kJO tests
 have kcap: ∀ i,f.k i<=3:=fun i=> d.orders ▸ low.orderCap i
 exact uAEz hq f wfLo wfHi height kcap plane deriv evCap vCap S P Az
  native agreement gap hz d s mid mzero R T normal aF band den red stable rho mon.ne_zero away
  countSup bad (price.trans (cm.trans reserve)) units jfac
end
end
end
end ProximityPrize.SubmissionBinaryLower.uAQc
end UnitZ45OuterExteriorJetCap1_6430
