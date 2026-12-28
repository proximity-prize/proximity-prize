import ProximityPrize.SubmissionBinaryLower.GateFourth41
set_option Elab.async false
set_option linter.all false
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
private theorem uow:
  JrG 1048575 4780 23808 4781 =
   ![11431371,36427968920,0,0x87b45e6095f59c,0x76c86cabe2c29fb03,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem u2C:
  JrG 1048575 4780 23808 23807 =
   ![102385164,1336476013922,0,0x1372c16b50d50fc2,0x4c3a938b7f03772fe55,0,0,0]:=by
 apply udB 1048575 4780 23808 4781 9513 0 4780 0 4781 0 0 (by decide) _ _ uow
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uox:
  JrG 1048575 4780 23808 23808 =
   ![102389944,1336589811382,0,0x13732df1de9e5dfc,0x4c3d0a52cebcb14c21b,0,0,0]:=by
 rw[show (23808:ℕ)=23807+1 by decide,JrM,u2C]
 decide +kernel
private theorem uoy:
  moments 1048575 4780 23808 =
   (102389944,1336589811382,0x13732df1de9e5dfc,0x4c3d0a52cebcb14c21b):=by
 rw[uj1,uox];rfl
private theorem uot:
  JrG 1048575 4779 23803 4780 =
   ![11426590,36405115740,0,0x879e92fee106f6,0x76aefd939cdd1f77b,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem u2B:
  JrG 1048575 4779 23803 23802 =
   ![102342239,1335635202530,0,0x136f9f8f53c5b8c1,0x4c2a341b64f01fbd977,0,0,0]:=by
 apply udB 1048575 4779 23803 4780 9511 0 4779 0 4780 0 0 (by decide) _ _ uot
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uou:
  JrG 1048575 4779 23803 23803 =
   ![102347018,1335748952288,0,0x13700c0a3c2fd3fc,0x4c2caa7d1dc1b63a515,0,0,0]:=by
 rw[show (23803:ℕ)=23802+1 by decide,JrM,u2B]
 decide +kernel
private theorem uov:
  moments 1048575 4779 23803 =
   (102347018,1335748952288,0x13700c0a3c2fd3fc,0x4c2caa7d1dc1b63a515):=by
 rw[uj1,uou];rfl
private theorem uuX:
  Jcl 11142 4780=484411932423/\JQS 11142 4780=0xfbd384b5401ed:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuW:
  Jcl 11142 4779=484329614067/\JQS 11142 4779=0xfbc5d57e1831d:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem u4Y:
  Jcl 9682 4780=355746041573/\JQS 9682 4780=0xa5a9ce8f1d681:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuT:
  Jcl 9681 4779=355606020489/\JQS 9681 4779=0xa593b2be1e659:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuS:
  Jcl 8524 4780=268187376260/\JQS 8524 4780=0x71710007e6e67:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuR:
  Jcl 8522 4779=268003923417/\JQS 8522 4779=0x7156845689301:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem u4X:
  Jcl 8222 4780=247460378323/\JQS 8222 4780=0x65eee7221c555:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuQ:
  Jcl 8220 4779=247286313150/\JQS 8220 4779=0x65d67158d7333:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuV:
  Jcl 9559 4780=345837187280/\JQS 9559 4780=0x9f79e10762465:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuU:
  Jcl 9556 4779=345540244114/\JQS 9556 4779=0x9f4b053e8a64b:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
noncomputable def ufJ {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 16444*A6430+604*(regular f).card+1460*236400+5594*(three f).card -
  1460*(f.WF-5242874)-1
noncomputable def ucC {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if f.k i=0 then 11142
 else if f.k i=1 then 9682
 else if f.k i=2 then (if i∈regular f then 8524 else 8222)
 else 9559
noncomputable def ufg {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 302 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (Jcl m 4780:ℤ)*(T+1)-q*JQS m 4780 -
  ((Jcl (m-k) 4779:ℤ)*((T:ℤ)-H+1)-q*JQS (m-k) 4779)
def uhE (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 11142 0 +
 (n₁:ℤ)*uc6 q T H 9682 1 +
 (nₑ:ℤ)*uc6 q T H 8222 2 +
 (nᵣ:ℤ)*uc6 q T H 8524 2 +
 (n₃:ℤ)*uc6 q T H 9559 3
def ueB (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 let T:=505888203*q
 ((W+1)*(((T:ℤ)+1)*102389944-q*1336589811382) -
  (((T:ℤ)+1)*0x13732df1de9e5dfc-q*0x4c3d0a52cebcb14c21b)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*102347018-q*1335748952288) -
  (((T:ℤ)-H+1)*0x13700c0a3c2fd3fc-q*0x4c2caa7d1dc1b63a515)) -
 2*(uhE q T H n₀ n₁ n₃ nᵣ nₑ +
  (nᵣ:ℤ)*(feeRows 8524 4780 302 23807:ℤ)*((T:ℤ)+4780*H+1))
def ug6 (q:ℕ) (upper:Bool) (t n₀ n₁ n₃ nₑ:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -0x1ea37cadef302b8d942+0x474e802b96cf70*t+92826013783185236*n₀+0x7a5f7733b39f44*n₁ -0xa1eb3400b3834*n₃+229829890656*nₑ
  else
   -0x1ea18890e6c4ed7445e+0x4748c9f171607c*t+92806681914310652*n₀+0x7a57b7b28bdeb4*n₁ -0xa0fcf3123b210*n₃+809598293100*nₑ
 else
  if upper=false then
   -0x3d46f95ada5233dd3de+0x8e9d0054d03a2e*t+0x293918907fccaa6*n₀+0xf4beee63584d16*n₁ -5697009973497922*n₃+459659781312*nₑ
  else
   -0x3d431120c97bb7aaa16+0x8e9193e0855c46*t+0x2936e5eeda21bf6*n₀+0xf4af6f6108cbf6*n₁ -5664264642724858*n₃+1619196586200*nₑ
theorem unk (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
  (t:ℤ) (n₀ n₁ n₃ nᵣ nₑ:ℕ) (partition:n₀+n₁+n₃+nᵣ+nₑ=2097152):
  ueB q (16444*A6430-1+604*(nᵣ:ℤ)+1460*(236400-t)+5594*(n₃:ℤ))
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
  (t n₀ n₁ n₃ nₑ:ℕ) (h3:n₃<=t) (hv:n₃<=93013) (a7: ¬ulO q t n₀ n₁ n₃ nₑ):
  1000*t+5000*n₀+2000*n₁<=525066000:=by
 have result:1000*t+5000*n₀+2000*n₁<=525066000:=by
  unfold ulO at a7
  push Not at a7
  by_cases h0:0<ug6 q false t n₀ n₁ n₃ nₑ
  ·have h1:=a7 h0
   rcases hq with rfl|rfl<;>unfold ug6 at h1<;>omega
  ·have h1:ug6 q false t n₀ n₁ n₃ nₑ<=0:=le_of_not_gt h0
   rcases hq with rfl|rfl<;>unfold ug6 at h1<;>omega
 exact result
def uj2 (u₀ u₁:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:Jas (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=42927/\
  E.card<=2097152*(42*q)/\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=506088963*q)/\
  ubm Q wY<=46605134641/\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(10412:ℤ)*((Az z).card-(A6430:ℤ))<=298800000)
private theorem un8 (W q T:ℕ) (h:1048575*23807<=W) (r:q*23807<=T+1):
  (YQd 1048575 W 4780 q T 23807 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*102389944-q*1336589811382) -
    (((T:ℤ)+1)*0x13732df1de9e5dfc-q*0x4c3d0a52cebcb14c21b):=by
 have ss:=ulF 1048575 W 4780 q T 23807 1 (by decide) (by decide) h r
 dsimp only at ss
 rw[uoy] at ss
 dsimp only at ss
 zify at ss
 linear_combination ss
private theorem un5 (W WF q T H:ℕ) (hW:WF<=W) (hT:H<=T)
  (h:1048575*23802<=W-WF) (r:q*23802<=T-H+1):
  (YQd 1048575 (W-WF) 4779 q (T-H) 23802 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*102347018-q*1335748952288) -
    (((T:ℤ)-H+1)*0x13700c0a3c2fd3fc-q*0x4c2caa7d1dc1b63a515):=by
 have cs:=ulF 1048575 (W-WF) 4779 q (T-H) 23802 2 (by decide) (by decide) h r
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
  (a9:F = ∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
  (a7:Irreducible F) (slope:F.natDegree=1) (inv:JfU F=0)
  (fweight:wdeg w F<=WF) (ab:w-1<=WF)
  (a8:Irreducible (kd2 F)) (total:JXy F=5)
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
 have ai:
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
  (Empty.elim:Empty->I') br Empty.elim fc F a9 height a7 slope inv a8 total fdeg ord exactOrd
  Empty.elim Empty.elim Empty.elim (fun x=> x.elim) (fun x=> x.elim)
  (fun x=> x.elim) (fun x=> x.elim) ai
 have deg:=udj.uq4 F (source q T u) s J (fdeg 0) quartic.le td
 exact urR hw hs x y reg (Empty.elim:Empty->I')
  R₀ extra k m b br Empty.elim Empty.elim cover (fun i hi=> Or.inl (marks i hi))
  fc F a9 height a7 slope inv fweight ab quartic ord kreg regF
  u v n deg pr re Empty.elim (fun x=> x.elim) (fun x=> x.elim)
private theorem un7 {u₀ u₁:I->K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
  let ab:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
  (∑ i:I,uc6 q T H (ucC f i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card ab.card:=by
 dsimp only
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let a7:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
 let a8:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have a9: ∀ i:I,
   uc6 q T H (ucC f i) (f.k i) =
   (if i∈s0 then uc6 q T H 11142 0 else 0) +
   (if i∈s1 then uc6 q T H 9682 1 else 0) +
   (if i∈a7 then uc6 q T H 8222 2 else 0) +
   (if i∈a8 then uc6 q T H 8524 2 else 0) +
   (if i∈s3 then uc6 q T H 9559 3 else 0):=by
  intro i
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);simp[s0,s1,a7,a8,s3,hki,nr,ucC]
  ·have nr:=notreg (by decide);simp[s0,s1,a7,a8,s3,hki,nr,ucC]
  ·by_cases hr:i∈regular f<;>simp[s0,s1,a7,a8,s3,hki,hr,ucC]
  ·have nr:=notreg (by decide);simp[s0,s1,a7,a8,s3,hki,nr,ucC]
 simp only[a9,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private theorem un6 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i<=3) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5666000)
  (Az:Finset I) (many:A6430<=Az.card) (forced:three f ⊆ Az)
  (gapLo:0<=G_val f.WF f.k Az):
  ufJ f < ∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:=by
 have hsplit (i:I):
   ((if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ) =
    (if i∈regular f then (604:ℤ) else 0) +
    (if i∈three f then (2674:ℤ) else 0) +
    (if i∈Az then (16444:ℤ)+(if f.k i=0 then 5840 else 0)+(if f.k i=1 then 2920 else 0) else 0):=by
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
 have ai:((∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ) =
   604*((regular f).card:ℤ)+2674*((three f).card:ℤ)+16444*(Az.card:ℤ) +
   5840*((Az.filter fun i=> f.k i=0).card:ℤ) +
   2920*((Az.filter fun i=> f.k i=1).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[hsplit,Finset.sum_add_distrib,← Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 have aj:(Az.filter fun i=> 3<=f.k i).card=(three f).card:=by
  have ak:(Az.filter fun i=> 3<=f.k i)=three f:=by
   ext i
   simp only[Finset.mem_filter,three,Finset.mem_univ,true_and]
   have hk:=kcap i
   constructor
   ·intro h;omega
   ·intro h;exact ⟨forced (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),by omega⟩
  rw[ak]
 have a9:(Az.filter fun i=> f.k i=0).card+(Az.filter fun i=> f.k i=1).card +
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
  rw[aj,show ((wY-1:ℕ):ℤ)=1048574 by decide]
  push_cast
  ring
 have hW:(ufJ f:ℤ) =
   16444*A6430-1+604*((regular f).card:ℤ) +
    1460*(236400-((f.WF-5242874:ℕ):ℤ))+5594*((three f).card:ℤ):=by
  unfold ufJ A6430
  omega
 apply Int.ofNat_lt.mp
 rw[ai,hW]
 rw[hG] at gapLo
 change (A6430:ℕ)<=Az.card at many
 have hA:(1476900:ℤ)<=(Az.card:ℤ):=by exact_mod_cast many
 have a8:((Az.filter fun i=> f.k i=0).card:ℤ) +
   ((Az.filter fun i=> f.k i=1).card:ℤ)+((Az.filter fun i=> f.k i=2).card:ℤ) +
   ((three f).card:ℤ)=(Az.card:ℤ):=by
  rw[← aj];exact_mod_cast a9
 have a7:(A6430:ℤ)=1476900:=rfl
 rw[a7]
 have ab:((f.WF-5242874:ℕ):ℤ)=(f.WF:ℤ)-5242874:=by omega
 rw[ab]
 linarith only[gapLo,hA,a8]
private theorem usE (wf nr n₃:ℕ) (hwfLo:5242874<=wf) (hwfHi:wf<=5666000)
  (hnr:2097152-244500-279038<=nr):
  let W:=16444*1476900+604*nr+1460*236400+5594*n₃-1460*(wf-5242874)-1
  1048575*23807<=W/\1048575*23802<=W-wf/\wf<=W:=by
 dsimp only;omega
private theorem usF (wf nr n₃ Wq:ℕ) (hwfLo:5242874<=wf) (hwfHi:wf<=5666000)
  (hn₃:n₃<=93013)
  (hwt:Wq+604*nr<=
   (16444*1476900+604*nr+1460*236400+5594*n₃-1460*(wf-5242874)-1) +
    4780*(wf-1048574)):
  Wq<=46605134641:=by
 omega
theorem usB {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5666000)
  (height:mixed q f.F<=42*q) (kcap: ∀ i,f.k i<=3)
  (h3:count f.k 3<=f.WF-5242874)
  (pCap:count f.k 0+count f.k 1<=244500+2*count f.k 3)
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
   (1000*(f.WF-5242874)+5000*count f.k 0+2000*count f.k 1<=525066000):=by
 let a7:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
 have ak:(three f).card=count f.k 3:=rfl
 have am:count f.k 0+count f.k 1+count f.k 3+(regular f).card+a7.card=2097152:=by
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
  have aC:(Finset.univ.filter fun i:I=> i∈regular f)=regular f:=by ext i;simp
  rw[aC] at hs
  exact hs
 by_cases hpass:ulO q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) a7.card
 ·left
  let H:=mixed q f.F
  let T:=505888203*q
  let W:=ufJ f
  have a8:(W:ℤ) =
    16444*A6430-1+604*((regular f).card:ℤ) +
    1460*(236400-((f.WF-5242874:ℕ):ℤ))+5594*(count f.k 3:ℤ):=by
   dsimp only[W,ufJ,A6430]
   rw[ak]
   omega
  have ai:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have aK:0<ueB q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card a7.card:=by
   have he:=unk q hq false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card a7.card am
   rw[ite_eq_right Bool.false_ne_true,zero_mul,← a8,ai] at he
   exact he.symm ▸ hpass.1
  have aL:0<ueB q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card a7.card:=by
   have he:=unk q hq true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card a7.card am
   rw[ite_eq_left rfl,← a8,ai] at he
   exact he.symm ▸ hpass.2
  have al:0<ueB q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card a7.card:=
   usC q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card a7.card
    (by rcases hq with rfl|rfl<;>decide) height aK aL
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have hEvCap':a7.card+3*count f.k 3<=279038:=by rw[← ak];exact evCap
  have ao:2097152-244500-279038<=(regular f).card:=by omega
  obtain ⟨aG,aD,aI⟩:=usE f.WF (regular f).card (three f).card wfLo wfHi ao
  have aR:q*23807<=T+1:=by rcases hq with rfl|rfl<;>decide
  have hrc:q*23802<=T-H+1:=by rcases hq with rfl|rfl<;>omega
  have hloc (i:I):
    uc6 q T H (ucC f i) (f.k i) =
     (Fintype.card (YMB (ucC f i) 4780 q T):ℤ) -
      Fintype.card (YMB (ucC f i-f.k i) 4779 q (T-H)):=by
   have hd:ucC f i<=11142:=by unfold ucC;split_ifs<;>omega
   have aM:q*(4780+2*ucC f i)<=T+1:=by rcases hq with rfl|rfl<;>omega
   have aJ:q*(4779+2*(ucC f i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (ucC f i) (f.k i)
    rcases hq with rfl|rfl<;>omega
   have a:=udb (ucC f i) 4780 q T aM
   have b:=udb (ucC f i-f.k i) 4779 q (T-H) aJ
   unfold uc6
   zify [hT] at a b
   linarith only[a,b]
  have hlow:=(uki wY W 4780 q T 23807 (by decide) aG).1
  have hhigh:=(uki wY (W-f.WF) 4779 q (T-H) 23802 (by decide) aD).2
  have aO:=un8 W q T aG aR
  have aT:=un5 W f.WF q T H aI hT aD hrc
  let R:= ↥(regular f)
  have aj:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):ucC f r.val=8524:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[ucC,hr,r.property]
  have a9:
    (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 4780 302 23807 (T+4780*H))) =
     (regular f).card*(feeRows 8524 4780 302 23807*(T+4780*H+1)):=by
   exact uvr 8524 4780 302 23807 (T+4780*H) (by decide)
    (by decide) _ (fun r:R=> ucC f r.val) aj hRdepth
  have aA:
    (∑ i,Fintype.card (YMB (ucC f i) 4780 q T)) +
     (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 4780 302 23807 (T+4780*H))) +
     Fintype.card (JR4 wY (W-wdeg wY f.F) 4779 q (T-H) 23802) <
    Fintype.card (JR4 wY W 4780 q T 23807) +
     ∑ i,Fintype.card (YMB (ucC f i-f.k i) 4779 q (T-H)):=by
   rw[f.fw,a9]
   have hlin:(YQd wY (W-f.WF) 4779 q (T-H) 23802 2:ℤ) +
     2*((∑ i,uc6 q T H (ucC f i) (f.k i)) +
      ((regular f).card:ℤ)*(feeRows 8524 4780 302 23807:ℤ)*((T:ℤ)+4780*H+1)) <
     (YQd wY W 4780 q T 23807 1:ℤ):=by
    rw[un7 f T H kcap]
    change (YQd 1048575 (W-f.WF) 4779 q (T-H) 23802 2:ℤ)+_ <
     (YQd 1048575 W 4780 q T 23807 1:ℤ)
    rw[aO,aT]
    unfold ueB at al
    dsimp only[T,H,W,a7] at al ⊢
    linarith only[al]
   simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
   have hcast:(((regular f).card*(feeRows 8524 4780 302 23807*(T+4780*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(feeRows 8524 4780 302 23807:ℤ)*((T:ℤ)+4780*H+1):=by
    push_cast;ring
   omega
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=usG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=4780) (q:=q) (T:=T) (H:=H) (J:=23807)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (ucC f) (ufg f)
   (Subtype.val:R->I) (fun _=> 302) (regular f) 302
   (fun i hi=> ⟨⟨i,hi⟩,rfl,rfl⟩)
   (fun i hi=> by
    by_cases hr:i∈regular f
    ·exact ⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
    ·exact (hi (by simp[ufg,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=> (Finset.mem_filter.mp r.property).2.1)
   (fun r=> (Finset.mem_filter.mp r.property).2.2) aA
  have ap:E.card<=2097152*(42*q):=by
   have aH:Fintype.card R<=2097152:=by
    rw[aj];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
   exact exc.trans (Nat.mul_le_mul aH height)
  have av: ∀ j a,((Q.coeff j).coeff a).natDegree<=506088963*q:=by
   intro j a
   have:T+4780*H<=506088963*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have aw:ubm Q wY<=46605134641:=by
   have h1:ubm Q wY+604*(regular f).card<=
     W+4780*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   exact usF f.WF (regular f).card (three f).card (ubm Q wY) wfLo wfHi vCap h1
  have aq: ∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (van z hz)
    (fun i=> by rw[udz];exact agree z hz i)
    (un6 f kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (gapLo z hz))
  have aF: ∀ z∈S,(ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(10412:ℤ)*((Az z).card-(A6430:ℤ))<=298800000:=by
   intro z hz
   have hsite (i:I):
     (20824:ℤ)+3320*ucU.charge (f.k i) +
      (if i∈three f then (5594:ℤ) else 0)<=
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
   have ab:=Finset.sum_le_sum (fun i (_:i∈Az z)=> hsite i)
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (forced z hz),
    Finset.sum_const,Finset.sum_const,← Finset.mul_sum] at ab
   simp only[nsmul_eq_mul] at ab
   have aP:=urQ f kcap (Az z)
   have aN:=gapHi z hz
   rw[← aP] at aN
   have aU:wY-1<=f.WF:=f.lower
   have aB:(ubm Q wY:ℤ)+604*((regular f).card:ℤ)<=
     (16444*A6430-1+604*((regular f).card:ℤ) +
      1460*(236400-((f.WF-5242874:ℕ):ℤ))+5594*((three f).card:ℤ)) +
     4780*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub aU] at this
    rw[a8,← ak,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   push_cast at ab ⊢
   change _<=(298800000:ℤ)
   dsimp only[A6430] at aB ⊢
   omega
  exact ⟨Q,E,qn,qd.trans (by decide),ap,av,aw,aq,aF⟩
 ·right
  exact usD q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) a7.card h3 vCap hpass
