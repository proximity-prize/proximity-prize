import ProximityPrize.SubmissionBinaryLower.GateShort41B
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
private theorem a7 {R:Type} [Fintype R] (m s b J T:ℕ)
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
namespace uAZG
private theorem uow:
  JrG 1048575 3970 22703 3971 =
   ![7886406,20872687880,0,0x4dc1b7c6561674,0x388740b6343dbabcb,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uox:
  JrG 1048575 3970 22703 22703 =
   ![82261812,0xebce68e21a,0,0xebce57d8686bf0a,0x36f1c9e7015baa390f9,0,0,0]:=by
 apply udB 1048575 3970 22703 3971 9366 0 3970 0 3971 0 0 (by decide) _ _ uow
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uoy:
  moments 1048575 3970 22703 =
   (82261812,0xebce68e21a,0xebce57d8686bf0a,0x36f1c9e7015baa390f9):=by
 rw[uj1,uox];rfl
private theorem uot:
  JrG 1048575 3969 22698 3970 =
   ![7882435,20856923010,0,0x4db2aeef5eeabd,0x3878ae44d9ec7bfdd,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uou:
  JrG 1048575 3969 22698 22698 =
   ![82223231,0xeba4aa2f16,0,0xeba499286cd0e95,0x36e4f56f799ab8a3ee5,0,0,0]:=by
 apply udB 1048575 3969 22698 3970 9364 0 3969 0 3970 0 0 (by decide) _ _ uot
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uov:
  moments 1048575 3969 22698 =
   (82223231,0xeba4aa2f16,0xeba499286cd0e95,0x36e4f56f799ab8a3ee5):=by
 rw[uj1,uou];rfl
private theorem uym:
  Jcl 7551 3970=177326560836/\JQS 7551 3970=0x415f56802ca9d:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uyn:
  Jcl 7551 3969=177291634689/\JQS 7551 3969=0x415b024fd929f:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uyo:
  Jcl 7550 3969=177239565765/\JQS 7550 3969=0x41546c34ae6d8:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uyp:
  Jcl 7549 3969=177187504780/\JQS 7549 3969=0x414dd68bd7005:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uyq:
  Jcl 8028 3970=203074045371/\JQS 8028 3970=0x4e70f36537ef0:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uyr:
  Jcl 8026 3969=202921877539/\JQS 8026 3969=0x4e5ce43a65788:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uyk:
  Jcl 9411 3970=287939191926/\JQS 9411 3970=0x7e0143fa13f11:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uyl:
  Jcl 9408 3969=287679616224/\JQS 9408 3969=0x7dda574920160:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1221,10838012209,242,120,428205,12540483248,(if q=1 then 23376398305 else 40483681728),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 7551 38582 40981333379 319585000 q (473245080*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
noncomputable def ufJ {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 15102*A6430+954*(regular f).card+0*236400+3720*(three f).card -
  0*(f.WF-5242874)-1
noncomputable def ucC {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if f.k i=0 then 7551
 else if f.k i=1 then 7551
 else if f.k i=2 then (if i∈regular f then 8028 else 7551)
 else 9411
noncomputable def ufg {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 477 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (Jcl m 3970:ℤ)*(T+1)-q*JQS m 3970 -
  ((Jcl (m-k) 3969:ℤ)*((T:ℤ)-H+1)-q*JQS (m-k) 3969)
def uhE (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 7551 0 +
 (n₁:ℤ)*uc6 q T H 7551 1 +
 (nₑ:ℤ)*uc6 q T H 7551 2 +
 (nᵣ:ℤ)*uc6 q T H 8028 2 +
 (n₃:ℤ)*uc6 q T H 9411 3
def ueB (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 let T:=473078340*q
 ((W+1)*(((T:ℤ)+1)*82261812-q*0xebce68e21a) -
  (((T:ℤ)+1)*0xebce57d8686bf0a-q*0x36f1c9e7015baa390f9)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*82223231-q*0xeba4aa2f16) -
  (((T:ℤ)-H+1)*0xeba499286cd0e95-q*0x36e4f56f799ab8a3ee5)) -
 2*(uhE q T H n₀ n₁ n₃ nᵣ nₑ +
  (nᵣ:ℤ)*(feeRows 8028 3970 477 22702:ℤ)*((T:ℤ)+3970*H+1))
def ug6 (q:ℕ) (upper:Bool) (t n₀ n₁ n₃ nₑ:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -0x29b848b0d9b2aab2ce0+0x8a30a1a6d97925*t+98521715375584038*n₀+0xaeff379a9aa65c*n₁ -0xa3e5b48a997d8a*n₃+316382085960*nₑ
  else
   -0x29b85fc79ee8a6e9fa8+0x8a30a0d903244f*t+98522338358630010*n₀+0xaeffc9abfc4560*n₁ -0xa3e1e35cdf8db2*n₃+948112044288*nₑ
 else
  if upper=false then
   -0x5370916038af5bee4ea+77794035184193995*t+0x2bc09f4c2d59b62*n₀+98514520355407430*n₁ -92265969474533760*n₃+632764171920*nₑ
  else
   -0x5370bf8dc31b545ca7a+77794028277442591*t+0x2bc0b16dc33620a*n₀+98515775069078606*n₁ -92257575574116816*n₃+1896224088576*nₑ
theorem unk (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
  (t:ℤ) (n₀ n₁ n₃ nᵣ nₑ:ℕ) (partition:n₀+n₁+n₃+nᵣ+nₑ=2097152):
  ueB q (15102*A6430-1+954*(nᵣ:ℤ)+0*(236400-t)+3720*(n₃:ℤ))
   (t+5242874) ((if upper then 42 else 0)*q) n₀ n₁ n₃ nᵣ nₑ =
  ug6 q upper t n₀ n₁ n₃ nₑ:=by
 have part:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases hq with rfl|rfl<;>cases upper <;>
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
 rcases (show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with a|a
 ·have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
def ulO (q:ℕ) (t n₀ n₁ n₃ nₑ:ℤ):Prop:=
 0<ug6 q false t n₀ n₁ n₃ nₑ /\
 0<ug6 q true t n₀ n₁ n₃ nₑ
theorem usD (q:ℕ) (hq:q=1\/q=2)
  (t n₀ n₁ n₃ nₑ:ℕ) (h3:n₃<=t) (hv:n₃<=93013) (a8: ¬ulO q t n₀ n₁ n₃ nₑ):
  1000*t+1266*(2*n₀+n₁)<=316571000+1186*n₃:=by
 unfold ulO at a8
 push Not at a8
 by_cases h0:0<ug6 q false t n₀ n₁ n₃ nₑ
 ·have h1:=a8 h0
  rcases hq with rfl|rfl<;>unfold ug6 at h1<;>omega
 ·have h1:ug6 q false t n₀ n₁ n₃ nₑ<=0:=le_of_not_gt h0
  rcases hq with rfl|rfl<;>unfold ug6 at h1<;>omega
def uj2 (u₀ u₁:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:Jas (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=38582/\
  E.card<=2097152*(42*q)/\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=473245080*q)/\
  ubm Q wY<=40981333379/\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(7551:ℤ)*((Az z).card-(A6430:ℤ))<=319585000)
private theorem un8 (W q T:ℕ) (h:1048575*22702<=W) (r:q*22702<=T+1):
  (YQd 1048575 W 3970 q T 22702 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*82261812-q*0xebce68e21a) -
    (((T:ℤ)+1)*0xebce57d8686bf0a-q*0x36f1c9e7015baa390f9):=by
 have ss:=ulF 1048575 W 3970 q T 22702 1 (by decide) (by decide) h r
 dsimp only at ss;rw[uoy] at ss;dsimp only at ss;zify at ss;linear_combination ss
private theorem un5 (W WF q T H:ℕ) (hW:WF<=W) (hT:H<=T)
  (h:1048575*22697<=W-WF) (r:q*22697<=T-H+1):
  (YQd 1048575 (W-WF) 3969 q (T-H) 22697 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*82223231-q*0xeba4aa2f16) -
    (((T:ℤ)-H+1)*0xeba499286cd0e95-q*0x36e4f56f799ab8a3ee5):=by
 have cs:=ulF 1048575 (W-WF) 3969 q (T-H) 22697 2 (by decide) (by decide) h r
 dsimp only at cs;rw[uov] at cs;dsimp only at cs;zify [hW,hT] at cs;linear_combination cs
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
  (ab:F = ∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
  (a8:Irreducible F) (slope:F.natDegree=1) (inv:JfU F=0)
  (fweight:wdeg w F<=WF) (ai:w-1<=WF)
  (a9:Irreducible (kd2 F)) (total:JXy F=5)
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
 have aj:
   (∑ i,Fintype.card (YMB (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (yRD Empty s JB T H Empty.elim) +
    Fintype.card (JR4 w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (JR4 w W s q T J) +
    (∑ i,Fintype.card (YMB (m i-k i) (s-1) q (T-H))) +
    Fintype.card (yR7 Empty s JB T H Empty.elim Empty.elim):=by
  rw[exRows,exCols,add_zero,add_zero];exact surplus
 obtain ⟨u,v,n,td,pr,re,_⟩:=interpolate hw hs hH (le_refl JB) x y hy k m reg
  (Empty.elim:Empty->I') br Empty.elim fc F ab height a8 slope inv a9 total fdeg ord exactOrd
  Empty.elim Empty.elim Empty.elim (fun x=> x.elim) (fun x=> x.elim)
  (fun x=> x.elim) (fun x=> x.elim) aj
 have deg:=udj.uq4 F (source q T u) s J (fdeg 0) quartic.le td
 exact urR hw hs x y reg (Empty.elim:Empty->I')
  R₀ extra k m b br Empty.elim Empty.elim cover (fun i hi=> Or.inl (marks i hi))
  fc F ab height a8 slope inv fweight ai quartic ord kreg regF
  u v n deg pr re Empty.elim (fun x=> x.elim) (fun x=> x.elim)
private theorem un7 {u₀ u₁:I->K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
  (∑ i:I,uc6 q T H (ucC f i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card
    (Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f).card:=by
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let a8:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
 let a9:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have ab: ∀ i:I,
   uc6 q T H (ucC f i) (f.k i) =
    (if i∈s0 then uc6 q T H 7551 0 else 0) +
    (if i∈s1 then uc6 q T H 7551 1 else 0) +
    (if i∈a8 then uc6 q T H 7551 2 else 0) +
    (if i∈a9 then uc6 q T H 8028 2 else 0) +
    (if i∈s3 then uc6 q T H 9411 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);simp[s0,s1,a8,a9,s3,hki,nr,ucC]
  ·have nr:=notreg (by decide);simp[s0,s1,a8,a9,s3,hki,nr,ucC]
  ·by_cases hr:i∈regular f<;>simp[s0,s1,a8,a9,s3,hki,hr,ucC]
  ·have nr:=notreg (by decide);simp[s0,s1,a8,a9,s3,hki,nr,ucC]
 simp only[ab,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private theorem urQ {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i<=3) (Az:Finset I):
  (f.WF:ℤ)-1048574 - ∑ i∈Az,(2*(f.k i:ℤ)-1)=G_val f.WF f.k Az:=by
 have a8:(∑ i∈Az,(2*(f.k i:ℤ)-1)) =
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
 unfold G_val;rw[a8,show ((wY-1:ℕ):ℤ)=1048574 by decide];ring
private theorem un6 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i<=3) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5666000)
  (Az:Finset I) (many:A6430<=Az.card) (forced:three f ⊆ Az)
  (gapLo:0<=G_val f.WF f.k Az):
  ufJ f < ∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:=by
 have hsite (i:I):
   (if i∈Az then 2*ucC f i else 2*ufg f i) =
    (if i∈Az then 15102 else 0)+(if i∈regular f then 954 else 0) +
    (if i∈three f then 3720 else 0):=by
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  by_cases hA:i∈Az
  ·interval_cases hki:f.k i
   ·have nr:=notreg (by decide);simp[hA,hki,nr,three,ucC]
   ·have nr:=notreg (by decide);simp[hA,hki,nr,three,ucC]
   ·by_cases hr:i∈regular f<;>simp[hA,hki,hr,three,ucC]
   ·have nr:=notreg (by decide);simp[hA,hki,nr,three,ucC]
  ·have nt:i ∉ three f:=fun ht=> hA (forced ht)
   by_cases hr:i∈regular f<;>simp[hA,hr,nt,ufg]
 have a9:((∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ) =
   15102*(Az.card:ℤ)+954*((regular f).card:ℤ)+3720*((three f).card:ℤ):=by
  simp only[hsite,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,
   Finset.sum_const,smul_eq_mul];push_cast;ring
 have hW:(ufJ f:ℤ) =
   15102*A6430-1+954*((regular f).card:ℤ)+3720*((three f).card:ℤ):=by
  unfold ufJ A6430;omega
 apply Int.ofNat_lt.mp;rw[a9,hW]
 have hA:(1476900:ℤ)<=(Az.card:ℤ):=by exact_mod_cast many
 have a8:(A6430:ℤ)=1476900:=rfl
 rw[a8];omega
private theorem usE (wf nr n₃:ℕ) (hwfLo:5242874<=wf) (hwfHi:wf<=5666000)
  (hnr:2097152-244500-279038<=nr):
  let W:=15102*1476900+954*nr+0*236400+3720*n₃-0*(wf-5242874)-1
  1048575*22702<=W/\1048575*22697<=W-wf/\wf<=W:=by
 dsimp only;omega
private theorem usF (wf nr n₃ Wq:ℕ) (hwfLo:5242874<=wf) (hwfHi:wf<=5666000)
  (hn₃:n₃<=93013)
  (hwt:Wq+954*nr<=
   (15102*1476900+954*nr+0*236400+3720*n₃-0*(wf-5242874)-1) +
    3970*(wf-1048574)):
  Wq<=40981333379:=by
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
  (gapHi: ∀ z∈S,G_val f.WF f.k (Az z)<=80500):
  uj2 u₀ u₁ q S P Az\/
   (1000*(f.WF-5242874)+1266*(2*count f.k 0+count f.k 1)<=316571000+1186*count f.k 3):=by
 let a8:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
 have al:(three f).card=count f.k 3:=rfl
 have ap:count f.k 0+count f.k 1+count f.k 3+(regular f).card+a8.card=2097152:=by
  have hp: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
   intro i;have hk:=kcap i
   have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   ·simp[notreg (by decide)]
   ·simp[notreg (by decide)]
   ·by_cases hr:i∈regular f<;>simp[hr]
   ·simp[notreg (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=> hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at hs
  have aJ:(Finset.univ.filter fun i:I=> i∈regular f)=regular f:=by ext i;simp
  rw[aJ] at hs;exact hs
 by_cases hpass:ulO q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) a8.card
 ·left
  let H:=mixed q f.F
  let T:=473078340*q
  let W:=ufJ f
  have ab:(W:ℤ) =
    15102*A6430-1+954*((regular f).card:ℤ) +
    0*(236400-((f.WF-5242874:ℕ):ℤ))+3720*(count f.k 3:ℤ):=by
   dsimp only[W,ufJ,A6430];rw[al];omega
  have aj:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have aQ:0<ueB q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card a8.card:=by
   have he:=unk q hq false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card a8.card ap
   rw[ite_eq_right Bool.false_ne_true,← ab,zero_mul,aj] at he
   exact he.symm ▸ hpass.1
  have aR:0<ueB q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card a8.card:=by
   have he:=unk q hq true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card a8.card ap
   rw[ite_eq_left rfl,← ab,aj] at he
   exact he.symm ▸ hpass.2
  have am:0<ueB q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card a8.card:=
   usC q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card a8.card
    (by rcases hq with rfl|rfl<;>decide) height aQ aR
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have hEvCap':a8.card+3*count f.k 3<=279038:=by rw[← al];exact evCap
  have aq:2097152-244500-279038<=(regular f).card:=by omega
  obtain ⟨aM,aK,aO⟩:=usE f.WF (regular f).card (three f).card wfLo wfHi aq
  have aV:q*22702<=T+1:=by rcases hq with rfl|rfl<;>decide
  have hrc:q*22697<=T-H+1:=by rcases hq with rfl|rfl<;>omega
  have hloc (i:I):
    uc6 q T H (ucC f i) (f.k i) =
     (Fintype.card (YMB (ucC f i) 3970 q T):ℤ) -
      Fintype.card (YMB (ucC f i-f.k i) 3969 q (T-H)):=by
   have hd:ucC f i<=9411:=by unfold ucC;split_ifs<;>omega
   have aS:q*(3970+2*ucC f i)<=T+1:=by rcases hq with rfl|rfl<;>omega
   have aP:q*(3969+2*(ucC f i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (ucC f i) (f.k i)
    rcases hq with rfl|rfl<;>omega
   have a:=udb (ucC f i) 3970 q T aS
   have b:=udb (ucC f i-f.k i) 3969 q (T-H) aP
   unfold uc6;zify [hT] at a b;linarith only[a,b]
  have aI:=(uki wY W 3970 q T 22702 (by decide) aM).1
  have aG:=(uki wY (W-f.WF) 3969 q (T-H) 22697 (by decide) aK).2
  have aT:=un8 W q T aM aV
  have aH:=un5 W f.WF q T H aO hT aK hrc
  let R:= ↥(regular f)
  have ak:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):ucC f r.val=8028:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[ucC,hr,r.property]
  have ai:
    (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 3970 477 22702 (T+3970*H))) =
     (regular f).card*(feeRows 8028 3970 477 22702*(T+3970*H+1)):=by
   exact a7 8028 3970 477 22702 (T+3970*H) (by decide)
    (by decide) _ (fun r:R=> ucC f r.val) ak hRdepth
  have aD:
    (∑ i:I,Fintype.card (YMB (ucC f i) 3970 q T)) +
     (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 3970 477 22702 (T+3970*H))) +
     Fintype.card (JR4 wY (W-wdeg wY f.F) 3969 q (T-mixed q f.F) (22702-5)) <
    Fintype.card (JR4 wY W 3970 q T 22702) +
     (∑ i:I,Fintype.card (YMB (ucC f i-f.k i) 3969 q (T-H))):=by
   rw[ai,f.fw]
   have hlin:
     (YQd wY (W-f.WF) 3969 q (T-H) 22697 2:ℤ) +
      2*((∑ i:I,uc6 q T H (ucC f i) (f.k i)) +
      ((regular f).card:ℤ)*(feeRows 8028 3970 477 22702:ℤ)*((T:ℤ)+3970*H+1)) <
     (YQd wY W 3970 q T 22702 1:ℤ):=by
    rw[un7 f T H kcap]
    change (YQd 1048575 (W-f.WF) 3969 q (T-H) 22697 2:ℤ)+_ <
     (YQd 1048575 W 3970 q T 22702 1:ℤ)
    rw[aT,aH]
    unfold ueB at am
    dsimp only[T,H,W,a8] at am ⊢
    linarith only[am]
   simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
   have aF:(((regular f).card*(feeRows 8028 3970 477 22702*(T+3970*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(feeRows 8028 3970 477 22702:ℤ)*((T:ℤ)+3970*H+1):=by
    push_cast;ring
   have h1:2*(Fintype.card (JR4 wY (W-f.WF) 3969 q (T-H) 22697):ℤ)<=
     (YQd wY (W-f.WF) 3969 q (T-H) 22697 2:ℤ):=by exact_mod_cast aG
   have h2:(YQd wY W 3970 q T 22702 1:ℤ)<=
     2*(Fintype.card (JR4 wY W 3970 q T 22702):ℤ):=by exact_mod_cast aI
   zify at *;linarith only[hlin,aF,h1,h2]
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=usG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=3970) (q:=q) (T:=T) (H:=H) (J:=22702)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (ucC f) (ufg f)
   (Subtype.val:R->I) (fun _=> 477) (regular f) 477
   (fun i hi=> ⟨⟨i,hi⟩,rfl,rfl⟩)
   (fun i hi=> by
    by_cases hr:i∈regular f
    ·exact ⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
    ·exact (hi (by simp[ufg,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=> (Finset.mem_filter.mp r.property).2.1)
   (fun r=> (Finset.mem_filter.mp r.property).2.2) aD
  have av:E.card<=2097152*(42*q):=by
   have aN:Fintype.card R<=2097152:=by
    rw[ak];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
   exact exc.trans (Nat.mul_le_mul aN height)
  have aA: ∀ j a,((Q.coeff j).coeff a).natDegree<=473245080*q:=by
   intro j a
   have:T+3970*H<=473245080*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have aB:ubm Q wY<=40981333379:=by
   have h1:ubm Q wY+954*(regular f).card<=
     W+3970*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   exact usF f.WF (regular f).card (three f).card (ubm Q wY) wfLo wfHi vCap h1
  have aw: ∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (van z hz)
    (fun i=> by rw[udz];exact agree z hz i)
    (un6 f kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (gapLo z hz))
  have aL: ∀ z∈S,(ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(7551:ℤ)*((Az z).card-(A6430:ℤ))<=319585000:=by
   intro z hz
   have hsite (i:I):
     (15102:ℤ)+3970*ucU.charge (f.k i) +
      (if i∈three f then (3720:ℤ) else 0)<=
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have o:=ord i;have hk:=kcap i
    have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
    unfold resultantOrder ucC at o;unfold ucU.charge
    rw[min_eq_left hk]
    interval_cases h:f.k i
    ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
    ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
    ·by_cases hr:i∈regular f<;>simp[h,hr,three] at o ⊢<;>omega
    ·have nr:=notreg (by decide);simp[h,nr,three] at o ⊢;omega
   have a9:=Finset.sum_le_sum (fun i (_:i∈Az z)=> hsite i)
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (forced z hz),
    Finset.sum_const,Finset.sum_const,← Finset.mul_sum] at a9
   simp only[nsmul_eq_mul] at a9
   have aU:=urQ f kcap (Az z)
   have aC:=gapHi z hz
   rw[← aU] at aC
   have aW:wY-1<=f.WF:=f.lower
   have ao:(ubm Q wY:ℤ)+954*((regular f).card:ℤ)<=
     (15102*A6430-1+954*((regular f).card:ℤ) +
      0*(236400-((f.WF-5242874:ℕ):ℤ))+3720*((three f).card:ℤ)) +
     3970*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub aW] at this
    rw[ab,← al,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   have aH:(∑ i∈Az z,ucU.charge (f.k i)) = ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
    Finset.sum_congr rfl fun i _=>by unfold ucU.charge;rw[min_eq_left (kcap i)]
   rw[aH] at a9
   push_cast at a9 aC ⊢
   change _<=(319585000:ℤ)
   dsimp only[A6430] at ao ⊢
   linarith only[ao,a9,aC]
  exact ⟨Q,E,qn,qd.trans (by decide),av,aA,aB,aw,aL⟩
 ·right
  exact usD q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) a8.card h3 vCap hpass
end uAZG
end ProximityPrize.SubmissionBinaryLower.ueX
