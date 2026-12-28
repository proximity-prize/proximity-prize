import ProximityPrize.SubmissionBinaryLower.GateShort41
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
namespace uAn5
private theorem uow:
  JrG 1048575 3142 25720 3143 =
   ![4940796,10349320688,0,0x268dde01b2d918,0x162ee898e233c13b2,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem u2C:
  JrG 1048575 3142 25720 25719 =
   ![75885876,0xf0c67e1728,0,0xf0c66d585696080,0x3f472be554ae7abc0fa,0,0,0]:=by
 apply udB 1048575 3142 25720 3143 11288 0 3142 0 3143 0 0 (by decide) _ _ uow
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uox:
  JrG 1048575 3142 25720 25720 =
   ![75889018,0xf0cb4f23b2,0,0xf0cb3e648ed0887,0x3f490fcb4753781983b,0,0,0]:=by
 rw[show (25720:ℕ)=25719+1 by decide,JrM,u2C]
 decide +kernel
private theorem uoy:
  moments 1048575 3142 25720 =
   (75889018,0xf0cb4f23b2,0xf0cb3e648ed0887,0x3f490fcb4753781983b):=by
 rw[uj1,uox];rfl
private theorem uot:
  JrG 1048575 3141 25715 3142 =
   ![4937653,10339445382,0,0x2684730bf4e037,0x1627af2ca099f7a2c,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem u2B:
  JrG 1048575 3141 25715 25714 =
   ![75847591,0xf09aff6b90,0,0xf09aeeafd1aaa07,0x3f389382fd63f3e06f0,0,0,0]:=by
 apply udB 1048575 3141 25715 3142 11286 0 3141 0 3142 0 0 (by decide) _ _ uot
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uou:
  JrG 1048575 3141 25715 25715 =
   ![75850732,0xf09fcfd64a,0,0xf09fbf1a39f0023,0x3f3a77115d817cf4f68,0,0,0]:=by
 rw[show (25715:ℕ)=25714+1 by decide,JrM,u2B]
 decide +kernel
private theorem uov:
  moments 1048575 3141 25715 =
   (75850732,0xf09fcfd64a,0xf09fbf1a39f0023,0x3f3a77115d817cf4f68):=by
 rw[uj1,uou];rfl
private theorem uuX:
  Jcl 8736 3142=201890198643/\JQS 8736 3142=0x4fa1388f80f33:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuW:
  Jcl 8736 3141=201836386212/\JQS 8736 3141=0x4f9aad6c1e75f:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuT:
  Jcl 8735 3141=201786432435/\JQS 8735 3141=0x4f93b35107750:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuS:
  Jcl 9106 3142=220809769208/\JQS 9106 3142=0x5a26be96d8397:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuR:
  Jcl 9104 3141=220645966716/\JQS 9104 3141=0x5a102f398ceff:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuQ:
  Jcl 8734 3141=201736484941/\JQS 8734 3141=0x4f8cb99e9e4eb:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuV:
  Jcl 11297 3142=350477349355/\JQS 11297 3142=0xabed608e32488:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuU:
  Jcl 11294 3141=350182161741/\JQS 11294 3141=0xabbc5182e78eb:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
noncomputable def ufJ {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 17472*A6430+740*(regular f).card+0*236400+5122*(three f).card -
  0*(f.WF-5242874)-1
noncomputable def ucC {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if f.k i=0 then 8736
 else if f.k i=1 then 8736
 else if f.k i=2 then (if i∈regular f then 9106 else 8736)
 else 11297
noncomputable def ufg {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 370 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (Jcl m 3142:ℤ)*(T+1)-q*JQS m 3142 -
  ((Jcl (m-k) 3141:ℤ)*((T:ℤ)-H+1)-q*JQS (m-k) 3141)
def uhE (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 8736 0 +
 (n₁:ℤ)*uc6 q T H 8736 1 +
 (nₑ:ℤ)*uc6 q T H 8736 2 +
 (nᵣ:ℤ)*uc6 q T H 9106 2 +
 (n₃:ℤ)*uc6 q T H 11297 3
def ueB (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 let T:=534597855*q
 ((W+1)*(((T:ℤ)+1)*75889018-q*0xf0cb4f23b2) -
  (((T:ℤ)+1)*0xf0cb3e648ed0887-q*0x3f490fcb4753781983b)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*75850732-q*0xf09fcfd64a) -
  (((T:ℤ)-H+1)*0xf09fbf1a39f0023-q*0x3f3a77115d817cf4f68)) -
 2*(uhE q T H n₀ n₁ n₃ nᵣ nₑ +
  (nᵣ:ℤ)*(feeRows 9106 3142 370 25719:ℤ)*((T:ℤ)+3142*H+1))
def ug6 (q:ℕ) (upper:Bool) (t n₀ n₁ n₃ nₑ:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -0x2c0a46a15856498a027+0x900ebddadd5836*t+0x17b79440a31df58*n₀+0xbdb9b1d61b39b6*n₁ -0xa4f1c8792d65a6*n₃+256329559040*nₑ
  else
   -0x2c09d92b7e5bad5ecdd+0x900ebd1cfaf37e*t+0x17b79899085b928*n₀+0xbdb9f8568abe9a*n₁ -0xa4ee011761bdda*n₃+563327651420*nₑ
 else
  if upper=false then
   -0x58148d414ee9294da76+81097210383912064*t+0x2f6f288087b0002*n₀+0x17b7363a6422ca0*n₁ -92855478931791224*n₃+512659118080*nₑ
  else
   -0x5813b2559af3f0f73e2+81097204012450576*t+0x2f6f3131522b3a2*n₀+0x17b73f0a7213668*n₁ -92847169183567328*n₃+1126655302840*nₑ
theorem unk (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
  (t:ℤ) (n₀ n₁ n₃ nᵣ nₑ:ℕ) (partition:n₀+n₁+n₃+nᵣ+nₑ=2097152):
  ueB q (17472*A6430-1+740*(nᵣ:ℤ)+0*(236400-t)+5122*(n₃:ℤ))
   (t+5242874) ((if upper then 42 else 0)*q) n₀ n₁ n₃ nᵣ nₑ =
  ug6 q upper t n₀ n₁ n₃ nₑ:=by
 have part:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases hq with rfl|rfl<;>cases upper <;>
  norm_num[ueB,ug6,uhE,uc6,feeRows,A6430,
   uuX.1,uuX.2,uuW.1,uuW.2,
   uuT.1,uuT.2,
   uuS.1,uuS.2,uuR.1,uuR.2,
   uuQ.1,uuQ.2,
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
  1000*t+1317*(n₀+n₁)<=320563000+1145*n₃:=by
 have result:1000*t+1317*(n₀+n₁)<=320563000+1145*n₃:=by
  unfold ulO at a7
  push Not at a7
  by_cases h0:0<ug6 q false t n₀ n₁ n₃ nₑ
  ·have h1:=a7 h0
   rcases hq with rfl|rfl<;>unfold ug6 at h1<;>omega
  ·have h1:ug6 q false t n₀ n₁ n₃ nₑ<=0:=le_of_not_gt h0
   rcases hq with rfl|rfl<;>unfold ug6 at h1<;>omega
 exact result
def uj2 (u₀ u₁:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:Jas (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=38287/\
  E.card<=2097152*(42*q)/\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=534729819*q)/\
  ubm Q wY<=40788761877/\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(8736:ℤ)*((Az z).card-(A6430:ℤ))<=282780000)
private theorem un8 (W q T:ℕ) (h:1048575*25719<=W) (r:q*25719<=T+1):
  (YQd 1048575 W 3142 q T 25719 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*75889018-q*0xf0cb4f23b2) -
    (((T:ℤ)+1)*0xf0cb3e648ed0887-q*0x3f490fcb4753781983b):=by
 have ss:=ulF 1048575 W 3142 q T 25719 1 (by decide) (by decide) h r
 dsimp only at ss
 rw[uoy] at ss
 dsimp only at ss
 zify at ss
 linear_combination ss
private theorem un5 (W WF q T H:ℕ) (hW:WF<=W) (hT:H<=T)
  (h:1048575*25714<=W-WF) (r:q*25714<=T-H+1):
  (YQd 1048575 (W-WF) 3141 q (T-H) 25714 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*75850732-q*0xf09fcfd64a) -
    (((T:ℤ)-H+1)*0xf09fbf1a39f0023-q*0x3f3a77115d817cf4f68):=by
 have cs:=ulF 1048575 (W-WF) 3141 q (T-H) 25714 2 (by decide) (by decide) h r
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
   (if i∈s0 then uc6 q T H 8736 0 else 0) +
   (if i∈s1 then uc6 q T H 8736 1 else 0) +
   (if i∈a7 then uc6 q T H 8736 2 else 0) +
   (if i∈a8 then uc6 q T H 9106 2 else 0) +
   (if i∈s3 then uc6 q T H 11297 3 else 0):=by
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
    (if i∈regular f then (740:ℤ) else 0) +
    (if i∈three f then (5122:ℤ) else 0) +
    (if i∈Az then (17472:ℤ)+(if f.k i=0 then 0 else 0)+(if f.k i=1 then 0 else 0) else 0):=by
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
   740*((regular f).card:ℤ)+5122*((three f).card:ℤ)+17472*(Az.card:ℤ) +
   0*((Az.filter fun i=> f.k i=0).card:ℤ) +
   0*((Az.filter fun i=> f.k i=1).card:ℤ):=by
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
   17472*A6430-1+740*((regular f).card:ℤ) +
    0*(236400-((f.WF-5242874:ℕ):ℤ))+5122*((three f).card:ℤ):=by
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
  let W:=17472*1476900+740*nr+0*236400+5122*n₃-0*(wf-5242874)-1
  1048575*25719<=W/\1048575*25714<=W-wf/\wf<=W:=by
 dsimp only;omega
private theorem usF (wf nr n₃ Wq:ℕ) (hwfLo:5242874<=wf) (hwfHi:wf<=5666000)
  (hn₃:n₃<=93013)
  (hwt:Wq+740*nr<=
   (17472*1476900+740*nr+0*236400+5122*n₃-0*(wf-5242874)-1) +
    3142*(wf-1048574)):
  Wq<=40788761877:=by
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
   (1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=320563000+1145*count f.k 3):=by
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
  let T:=534597855*q
  let W:=ufJ f
  have a8:(W:ℤ) =
    17472*A6430-1+740*((regular f).card:ℤ) +
    0*(236400-((f.WF-5242874:ℕ):ℤ))+5122*(count f.k 3:ℤ):=by
   dsimp only[W,ufJ,A6430]
   rw[ak]
   omega
  have ai:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have aK:0<ueB q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card a7.card:=by
   have he:=unk q hq false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card a7.card am
   rw[ite_eq_right Bool.false_ne_true,← a8,zero_mul,ai] at he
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
  have aR:q*25719<=T+1:=by rcases hq with rfl|rfl<;>decide
  have hrc:q*25714<=T-H+1:=by rcases hq with rfl|rfl<;>omega
  have hloc (i:I):
    uc6 q T H (ucC f i) (f.k i) =
     (Fintype.card (YMB (ucC f i) 3142 q T):ℤ) -
      Fintype.card (YMB (ucC f i-f.k i) 3141 q (T-H)):=by
   have hd:ucC f i<=11297:=by unfold ucC;split_ifs<;>omega
   have aM:q*(3142+2*ucC f i)<=T+1:=by rcases hq with rfl|rfl<;>omega
   have aJ:q*(3141+2*(ucC f i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (ucC f i) (f.k i)
    rcases hq with rfl|rfl<;>omega
   have a:=udb (ucC f i) 3142 q T aM
   have b:=udb (ucC f i-f.k i) 3141 q (T-H) aJ
   unfold uc6
   zify [hT] at a b
   linarith only[a,b]
  have hlow:=(uki wY W 3142 q T 25719 (by decide) aG).1
  have hhigh:=(uki wY (W-f.WF) 3141 q (T-H) 25714 (by decide) aD).2
  have aO:=un8 W q T aG aR
  have aT:=un5 W f.WF q T H aI hT aD hrc
  let R:= ↥(regular f)
  have aj:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):ucC f r.val=9106:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[ucC,hr,r.property]
  have a9:
    (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 3142 370 25719 (T+3142*H))) =
     (regular f).card*(feeRows 9106 3142 370 25719*(T+3142*H+1)):=by
   exact uvr 9106 3142 370 25719 (T+3142*H) (by decide)
    (by decide) _ (fun r:R=> ucC f r.val) aj hRdepth
  have aA:
    (∑ i,Fintype.card (YMB (ucC f i) 3142 q T)) +
     (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 3142 370 25719 (T+3142*H))) +
     Fintype.card (JR4 wY (W-wdeg wY f.F) 3141 q (T-H) 25714) <
    Fintype.card (JR4 wY W 3142 q T 25719) +
     ∑ i,Fintype.card (YMB (ucC f i-f.k i) 3141 q (T-H)):=by
   rw[f.fw,a9]
   have hlin:(YQd wY (W-f.WF) 3141 q (T-H) 25714 2:ℤ) +
     2*((∑ i,uc6 q T H (ucC f i) (f.k i)) +
      ((regular f).card:ℤ)*(feeRows 9106 3142 370 25719:ℤ)*((T:ℤ)+3142*H+1)) <
     (YQd wY W 3142 q T 25719 1:ℤ):=by
    rw[un7 f T H kcap]
    change (YQd 1048575 (W-f.WF) 3141 q (T-H) 25714 2:ℤ)+_ <
     (YQd 1048575 W 3142 q T 25719 1:ℤ)
    rw[aO,aT]
    unfold ueB at al
    dsimp only[T,H,W,a7] at al ⊢
    linarith only[al]
   simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
   have hcast:(((regular f).card*(feeRows 9106 3142 370 25719*(T+3142*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(feeRows 9106 3142 370 25719:ℤ)*((T:ℤ)+3142*H+1):=by
    push_cast;ring
   omega
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=usG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=3142) (q:=q) (T:=T) (H:=H) (J:=25719)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (ucC f) (ufg f)
   (Subtype.val:R->I) (fun _=> 370) (regular f) 370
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
  have av: ∀ j a,((Q.coeff j).coeff a).natDegree<=534729819*q:=by
   intro j a
   have:T+3142*H<=534729819*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have aw:ubm Q wY<=40788761877:=by
   have h1:ubm Q wY+740*(regular f).card<=
     W+3142*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   exact usF f.WF (regular f).card (three f).card (ubm Q wY) wfLo wfHi vCap h1
  have aq: ∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (van z hz)
    (fun i=> by rw[udz];exact agree z hz i)
    (un6 f kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (gapLo z hz))
  have aF: ∀ z∈S,(ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(8736:ℤ)*((Az z).card-(A6430:ℤ))<=282780000:=by
   intro z hz
   have hsite (i:I):
     (17472:ℤ)+3142*ucU.charge (f.k i) +
      (if i∈three f then (5122:ℤ) else 0)<=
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
   have aB:(ubm Q wY:ℤ)+740*((regular f).card:ℤ)<=
     (17472*A6430-1+740*((regular f).card:ℤ) +
      0*(236400-((f.WF-5242874:ℕ):ℤ))+5122*((three f).card:ℤ)) +
     3142*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub aU] at this
    rw[a8,← ak,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   push_cast at ab ⊢
   change _<=(282780000:ℤ)
   dsimp only[A6430] at aB ⊢
   omega
  exact ⟨Q,E,qn,qd.trans (by decide),ap,av,aw,aq,aF⟩
 ·right
  exact usD q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) a7.card h3 vCap hpass
