import ProximityPrize.SubmissionBinaryLower.OuterStable72
import ProximityPrize.SubmissionBinaryLower.OuterSpots72
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleHybridProfile6407
import ProximityPrize.SubmissionBinaryLower.GateShort41
set_option Elab.async false
set_option linter.all false
section ProofsOuterNative72
set_option maxHeartbeats 800000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.uiU
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary ubY
open ubi ubw ucZ ucK ucb
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
variable {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {z:K} {p:K[X]} {a:Finset I}
theorem bottom (d:NativeAt f z p a):d.D.gj 0=kHU (cf f.F 1 0) z:=by
 have even:d.D.f1.coeff 0=d.D.gj 0:=by simpa using d.D.ukh 0
 have eq:d.D.f1=(ubu f.F z).coeff 1:=by
  rw[←d.contact]
  unfold ubY.ubN.f1
  rfl
 rw[←even,eq]
 simp only[kHU,cf,ubu,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
theorem spot_max (d:NativeAt f z p a) {h:K[X][X]}
  (ok:Clear BinaryIRSProfile.domain f.F h z)
  (ct:K7r BinaryIRSProfile.domain f.F h z):
  (spots d.D).card<=h.natDegree:=by
 let r:=(kHU h z).map jK
 have inj:Function.Injective jK:=(algebraMap K L).injective
 have rn:r≠0:=(Polynomial.map_ne_zero_iff inj).mpr ok.hn
 have rd:r.natDegree=h.natDegree:=(natDegree_map_eq_of_injective inj _).trans ok.degree
 have sub:spots d.D⊆r.roots.toFinset:=by
  intro x hx
  obtain ⟨e,hx,hl,hb,hc⟩:=Finset.mem_filter.mp hx
  have ha:((d.D.gj 2).map jK).eval x=0:=((mem_roots
    (by intro z;rw[z,map_zero,eval_zero] at hl;exact hl rfl)).mp (Multiset.mem_toFinset.mp e))
  refine Multiset.mem_toFinset.mpr ((mem_roots rn).mpr ?_)
  let l:K[X]→+*L:=(evalRingHom x).comp (mapRingHom jK)
  have off:l (nodes BinaryIRSProfile.domain)≠0:=by
   unfold nodes;rw[map_prod]
   apply Finset.prod_ne_zero_iff.mpr
   intro i _
   change ((X-C (BinaryIRSProfile.domain i)).map jK).eval x≠0
   rw[Polynomial.map_sub,map_X,map_C,eval_sub,eval_X,eval_C]
   exact sub_ne_zero.mpr fun he=>hx ⟨i,he⟩
  have h2:d.D.gj 2=kHU (cf f.F 1 4) z:=d.leading_specialization
  have h1:d.D.gj 1=kHU (cf f.F 1 2) z:=d.middle_specialization
  rw[h2] at ha hl
  rw[h1] at hb
  rw[bottom d] at hc
  apply ct l off _ ha hb hc
  rw[←(shape f.slope f.invariant).1]
  unfold kHU at hl ⊢
  rw[derivative_map,derivative_map] at hl
  exact hl
 exact (Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans rd.le))
def Ready (f:Model u₀ u₁ q) (S:Finset K):Prop:=
 ∃ h:K[X][X],Gate f.F h (mixed q f.F)/\h.natDegree<=423126/\
  ∀z∈S,Clear BinaryIRSProfile.domain f.F h z/\K7r BinaryIRSProfile.domain f.F h z
theorem ready (f:Model u₀ u₁ q) (fw:f.WF<=5666000) (ht:mixed q f.F<=42*q):
 ∃ E:Finset K,E.card<=470000000*q/\∀ S:Finset K,(∀z∈S,z∉E)->Ready f S:=by
 obtain ⟨h,E,g,d,ec,t⟩:=stable BinaryIRSProfile.domain BinaryIRSProfile.card_index f.irreducible.ne_zero f.slope f.invariant f.quartic
  (f.fw.le.trans fw) ht
 exact ⟨E,ec,fun S hz=>⟨h,g,d,fun z e=>t z (hz z e)⟩⟩
end ProximityPrize.SubmissionBinaryLower.uiU
end ProofsOuterNative72
section ProofsGateWr72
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
namespace Wr72
private theorem uow:
  JrG 1048575 4016 22847 4017 =
   ![8070153,21606489632,0,0x507d86563ab2d0,0x3b318fff0202e83f4,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uox:
  JrG 1048575 4016 22847 22847 =
   ![83700848,0xf18c40c898,0,0xf18c2f51e815958,0x38a4eb0fde6ad54430c,0,0,0]:=by
 apply udB 1048575 4016 22847 4017 9415 0 4016 0 4017 0 0 (by decide) _ _ uow
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uoy:
  moments 1048575 4016 22847 =
   (83700848,0xf18c40c898,0xf18c2f51e815958,0x38a4eb0fde6ad54430c):=by
 rw[uj1,uox];rfl
private theorem uot:
  JrG 1048575 4015 22842 4016 =
   ![8066136,21590357360,0,0x506e23ccabefd8,0x3b227a622309bf174,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uou:
  JrG 1048575 4015 22842 22842 =
   ![83661939,0xf161d7101c,0,0xf161c59c813d847,0x3897cb1f9ac5e62b0f0,0,0,0]:=by
 apply udB 1048575 4015 22842 4016 9413 0 4015 0 4016 0 0 (by decide) _ _ uot
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uov:
  moments 1048575 4015 22842 =
   (83661939,0xf161d7101c,0xf161c59c813d847,0x3897cb1f9ac5e62b0f0):=by
 rw[uj1,uou];rfl
private theorem uym:
  Jcl 7646 4016=183962088697/\JQS 7646 4016=0x44a7c93b6e8b2:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uyn:
  Jcl 7646 4015=183926263951/\JQS 7646 4015=0x44a34aced9246:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uyo:
  Jcl 7645 4015=183872921045/\JQS 7645 4015=0x449c75f8ee404:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uyp:
  Jcl 7644 4015=183819586170/\JQS 7644 4015=0x4495a1981e5c8:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uyq:
  Jcl 8082 4016=207989783827/\JQS 8082 4016=0x50f8898b50e46:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uyr:
  Jcl 8080 4015=207835171400/\JQS 8080 4015=0x50e3feb0d7fe4:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uyk:
  Jcl 9436 4016=292342531662/\JQS 9436 4016=0x807fddfd524b0:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uyl:
  Jcl 9433 4015=292080185891/\JQS 9433 4015=0x80585a12505cc:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1235,10964950567,242,119,428206,12685540246,(if q=1 then 23648393661 else 40955144855),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 7646 38910 41461324155 323288000 q (467831399*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
noncomputable def ufJ {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 15292*A6430+872*(regular f).card+0*236400+3580*(three f).card -
  0*(f.WF-5242874)-1
noncomputable def ucC {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if f.k i=0 then 7646
 else if f.k i=1 then 7646
 else if f.k i=2 then (if i∈regular f then 8082 else 7646)
 else 9436
noncomputable def ufg {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 436 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (Jcl m 4016:ℤ)*(T+1)-q*JQS m 4016 -
  ((Jcl (m-k) 4015:ℤ)*((T:ℤ)-H+1)-q*JQS (m-k) 4015)
def uhE (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 7646 0 +
 (n₁:ℤ)*uc6 q T H 7646 1 +
 (nₑ:ℤ)*uc6 q T H 7646 2 +
 (nᵣ:ℤ)*uc6 q T H 8082 2 +
 (n₃:ℤ)*uc6 q T H 9436 3
def ueB (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 let T:=467662727*q
 ((W+1)*(((T:ℤ)+1)*83700848-q*0xf18c40c898) -
  (((T:ℤ)+1)*0xf18c2f51e815958-q*0x38a4eb0fde6ad54430c)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*83661939-q*0xf161d7101c) -
  (((T:ℤ)-H+1)*0xf161c59c813d847-q*0x3897cb1f9ac5e62b0f0)) -
 2*(uhE q T H n₀ n₁ n₃ nᵣ nₑ +
  (nᵣ:ℤ)*(feeRows 8082 4016 436 22846:ℤ)*((T:ℤ)+4016*H+1))
def ug6 (q:ℕ) (upper:Bool) (t n₀ n₁ n₃ nₑ:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -0x29ecdf34af187cf7490+0x8aff8e68bfc1fc*t+99776858953151172*n₀+0xb139fabe317da8*n₁ -0xa6cbe77dc8430c*n₃+292346613616*nₑ
  else
   -0x29ecd199e6bc3d0f704+0x8aff8d974f671e*t+99777440877332808*n₀+0xb13a8346a77934*n₁ -0xa6c832612d3890*n₃+883231728856*nₑ
 else
  if upper=false then
   -0x53d9be67dd35573d19a+78249067704151941*t+0x2c4f50c88b2595e*n₀+99769639839945882*n₁ -93898082383866060*n₃+584693227232*nₑ
  else
   -0x53d9a3324c7cd76d682+78249060676549065*t+0x2c4f61b83770666*n₀+99770812649917362*n₁ -93889929576092628*n₃+1766463457712*nₑ
theorem unk (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
  (t:ℤ) (n₀ n₁ n₃ nᵣ nₑ:ℕ) (partition:n₀+n₁+n₃+nᵣ+nₑ=2097152):
  ueB q (15292*A6430-1+872*(nᵣ:ℤ)+0*(236400-t)+3580*(n₃:ℤ))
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
  (t n₀ n₁ n₃ nₑ:ℕ) (h3:n₃<=t) (hv:n₃<=93013) (ab: ¬ulO q t n₀ n₁ n₃ nₑ):
  1000*t+1275*(2*n₀+n₁)<=316277000+1200*n₃:=by
 unfold ulO at ab
 push Not at ab
 by_cases h0:0<ug6 q false t n₀ n₁ n₃ nₑ
 ·have h1:=ab h0
  rcases hq with rfl|rfl<;>unfold ug6 at h1<;>omega
 ·have h1:ug6 q false t n₀ n₁ n₃ nₑ<=0:=le_of_not_gt h0
  rcases hq with rfl|rfl<;>unfold ug6 at h1<;>omega
def uj2 (u₀ u₁:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:Jas (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=38910/\
  E.card<=2097152*(42*q)/\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=467831399*q)/\
  ubm Q wY<=41461324155/\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(7646:ℤ)*((Az z).card-(A6430:ℤ))<=323288000)
private theorem un8 (W q T:ℕ) (h:1048575*22846<=W) (r:q*22846<=T+1):
  (YQd 1048575 W 4016 q T 22846 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*83700848-q*0xf18c40c898) -
    (((T:ℤ)+1)*0xf18c2f51e815958-q*0x38a4eb0fde6ad54430c):=by
 have ss:=ulF 1048575 W 4016 q T 22846 1 (by decide) (by decide) h r
 dsimp only at ss;rw[uoy] at ss;dsimp only at ss;zify at ss;linear_combination ss
private theorem un5 (W WF q T H:ℕ) (hW:WF<=W) (hT:H<=T)
  (h:1048575*22841<=W-WF) (r:q*22841<=T-H+1):
  (YQd 1048575 (W-WF) 4015 q (T-H) 22841 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*83661939-q*0xf161d7101c) -
    (((T:ℤ)-H+1)*0xf161c59c813d847-q*0x3897cb1f9ac5e62b0f0):=by
 have cs:=ulF 1048575 (W-WF) 4015 q (T-H) 22841 2 (by decide) (by decide) h r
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
  (aj:F = ∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
  (ab:Irreducible F) (slope:F.natDegree=1) (inv:JfU F=0)
  (fweight:wdeg w F<=WF) (ak:w-1<=WF)
  (ai:Irreducible (kd2 F)) (total:JXy F=5)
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
 have al:
   (∑ i,Fintype.card (YMB (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (yRD Empty s JB T H Empty.elim) +
    Fintype.card (JR4 w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (JR4 w W s q T J) +
    (∑ i,Fintype.card (YMB (m i-k i) (s-1) q (T-H))) +
    Fintype.card (yR7 Empty s JB T H Empty.elim Empty.elim):=by
  rw[exRows,exCols,add_zero,add_zero];exact surplus
 obtain ⟨u,v,n,td,pr,re,_⟩:=interpolate hw hs hH (le_refl JB) x y hy k m reg
  (Empty.elim:Empty->I') br Empty.elim fc F aj height ab slope inv ai total fdeg ord exactOrd
  Empty.elim Empty.elim Empty.elim (fun x=> x.elim) (fun x=> x.elim)
  (fun x=> x.elim) (fun x=> x.elim) al
 have deg:=udj.uq4 F (source q T u) s J (fdeg 0) quartic.le td
 exact urR hw hs x y reg (Empty.elim:Empty->I')
  R₀ extra k m b br Empty.elim Empty.elim cover (fun i hi=> Or.inl (marks i hi))
  fc F aj height ab slope inv fweight ak quartic ord kreg regF
  u v n deg pr re Empty.elim (fun x=> x.elim) (fun x=> x.elim)
private theorem un7 {u₀ u₁:I->K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
  (∑ i:I,uc6 q T H (ucC f i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card
    (Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f).card:=by
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let ab:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
 let ai:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have aj: ∀ i:I,
   uc6 q T H (ucC f i) (f.k i) =
    (if i∈s0 then uc6 q T H 7646 0 else 0) +
    (if i∈s1 then uc6 q T H 7646 1 else 0) +
    (if i∈ab then uc6 q T H 7646 2 else 0) +
    (if i∈ai then uc6 q T H 8082 2 else 0) +
    (if i∈s3 then uc6 q T H 9436 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);simp[s0,s1,ab,ai,s3,hki,nr,ucC]
  ·have nr:=notreg (by decide);simp[s0,s1,ab,ai,s3,hki,nr,ucC]
  ·by_cases hr:i∈regular f<;>simp[s0,s1,ab,ai,s3,hki,hr,ucC]
  ·have nr:=notreg (by decide);simp[s0,s1,ab,ai,s3,hki,nr,ucC]
 simp only[aj,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private theorem urQ {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i<=3) (Az:Finset I):
  (f.WF:ℤ)-1048574 - ∑ i∈Az,(2*(f.k i:ℤ)-1)=G_val f.WF f.k Az:=by
 have ab:(∑ i∈Az,(2*(f.k i:ℤ)-1)) =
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
 unfold G_val;rw[ab,show ((wY-1:ℕ):ℤ)=1048574 by decide];ring
private theorem un6 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i<=3) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5666000)
  (Az:Finset I) (many:A6430<=Az.card) (forced:three f ⊆ Az)
  (gapLo:0<=G_val f.WF f.k Az):
  ufJ f < ∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:=by
 have hsite (i:I):
   (if i∈Az then 2*ucC f i else 2*ufg f i) =
    (if i∈Az then 15292 else 0)+(if i∈regular f then 872 else 0) +
    (if i∈three f then 3580 else 0):=by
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
 have ai:((∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ) =
   15292*(Az.card:ℤ)+872*((regular f).card:ℤ)+3580*((three f).card:ℤ):=by
  simp only[hsite,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,
   Finset.sum_const,smul_eq_mul];push_cast;ring
 have hW:(ufJ f:ℤ) =
   15292*A6430-1+872*((regular f).card:ℤ)+3580*((three f).card:ℤ):=by
  unfold ufJ A6430;omega
 apply Int.ofNat_lt.mp;rw[ai,hW]
 have hA:(1476900:ℤ)<=(Az.card:ℤ):=by exact_mod_cast many
 have ab:(A6430:ℤ)=1476900:=rfl
 rw[ab];omega
private theorem usE (wf nr n₃:ℕ) (hwfLo:5242874<=wf) (hwfHi:wf<=5666000)
  (hnr:2097152-244500-279038<=nr):
  let W:=15292*1476900+872*nr+0*236400+3580*n₃-0*(wf-5242874)-1
  1048575*22846<=W/\1048575*22841<=W-wf/\wf<=W:=by
 dsimp only;omega
private theorem usF (wf nr n₃ Wq:ℕ) (hwfLo:5242874<=wf) (hwfHi:wf<=5666000)
  (hn₃:n₃<=93013)
  (hwt:Wq+872*nr<=
   (15292*1476900+872*nr+0*236400+3580*n₃-0*(wf-5242874)-1) +
    4016*(wf-1048574)):
  Wq<=41461324155:=by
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
   (1000*(f.WF-5242874)+1275*(2*count f.k 0+count f.k 1)<=316277000+1200*count f.k 3):=by
 let ab:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
 have ao:(three f).card=count f.k 3:=rfl
 have av:count f.k 0+count f.k 1+count f.k 3+(regular f).card+ab.card=2097152:=by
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
  have aL:(Finset.univ.filter fun i:I=> i∈regular f)=regular f:=by ext i;simp
  rw[aL] at hs;exact hs
 by_cases hpass:ulO q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) ab.card
 ·left
  let H:=mixed q f.F
  let T:=467662727*q
  let W:=ufJ f
  have aj:(W:ℤ) =
    15292*A6430-1+872*((regular f).card:ℤ) +
    0*(236400-((f.WF-5242874:ℕ):ℤ))+3580*(count f.k 3:ℤ):=by
   dsimp only[W,ufJ,A6430];rw[ao];omega
  have al:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have aS:0<ueB q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card ab.card:=by
   have he:=unk q hq false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card ab.card av
   rw[ite_eq_right Bool.false_ne_true,← aj,zero_mul,al] at he
   exact he.symm ▸ hpass.1
  have aT:0<ueB q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card ab.card:=by
   have he:=unk q hq true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card ab.card av
   rw[ite_eq_left rfl,← aj,al] at he
   exact he.symm ▸ hpass.2
  have ap:0<ueB q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card ab.card:=
   usC q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card ab.card
    (by rcases hq with rfl|rfl<;>decide) height aS aT
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have hEvCap':ab.card+3*count f.k 3<=279038:=by rw[← ao];exact evCap
  have aw:2097152-244500-279038<=(regular f).card:=by omega
  obtain ⟨aO,aM,aQ⟩:=usE f.WF (regular f).card (three f).card wfLo wfHi aw
  have aX:q*22846<=T+1:=by rcases hq with rfl|rfl<;>decide
  have hrc:q*22841<=T-H+1:=by rcases hq with rfl|rfl<;>omega
  have hloc (i:I):
    uc6 q T H (ucC f i) (f.k i) =
     (Fintype.card (YMB (ucC f i) 4016 q T):ℤ) -
      Fintype.card (YMB (ucC f i-f.k i) 4015 q (T-H)):=by
   have hd:ucC f i<=9436:=by unfold ucC;split_ifs<;>omega
   have aU:q*(4016+2*ucC f i)<=T+1:=by rcases hq with rfl|rfl<;>omega
   have aR:q*(4015+2*(ucC f i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (ucC f i) (f.k i)
    rcases hq with rfl|rfl<;>omega
   have a:=udb (ucC f i) 4016 q T aU
   have b:=udb (ucC f i-f.k i) 4015 q (T-H) aR
   unfold uc6;zify [hT] at a b;linarith only[a,b]
  have aK:=(uki wY W 4016 q T 22846 (by decide) aO).1
  have aI:=(uki wY (W-f.WF) 4015 q (T-H) 22841 (by decide) aM).2
  have aV:=un8 W q T aO aX
  have aJ:=un5 W f.WF q T H aQ hT aM hrc
  let R:= ↥(regular f)
  have am:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):ucC f r.val=8082:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[ucC,hr,r.property]
  have ak:
    (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 4016 436 22846 (T+4016*H))) =
     (regular f).card*(feeRows 8082 4016 436 22846*(T+4016*H+1)):=by
   exact a7 8082 4016 436 22846 (T+4016*H) (by decide)
    (by decide) _ (fun r:R=> ucC f r.val) am hRdepth
  have aG:
    (∑ i:I,Fintype.card (YMB (ucC f i) 4016 q T)) +
     (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 4016 436 22846 (T+4016*H))) +
     Fintype.card (JR4 wY (W-wdeg wY f.F) 4015 q (T-mixed q f.F) (22846-5)) <
    Fintype.card (JR4 wY W 4016 q T 22846) +
     (∑ i:I,Fintype.card (YMB (ucC f i-f.k i) 4015 q (T-H))):=by
   rw[ak,f.fw]
   have hlin:
     (YQd wY (W-f.WF) 4015 q (T-H) 22841 2:ℤ) +
      2*((∑ i:I,uc6 q T H (ucC f i) (f.k i)) +
      ((regular f).card:ℤ)*(feeRows 8082 4016 436 22846:ℤ)*((T:ℤ)+4016*H+1)) <
     (YQd wY W 4016 q T 22846 1:ℤ):=by
    rw[un7 f T H kcap]
    change (YQd 1048575 (W-f.WF) 4015 q (T-H) 22841 2:ℤ)+_ <
     (YQd 1048575 W 4016 q T 22846 1:ℤ)
    rw[aV,aJ]
    unfold ueB at ap
    dsimp only[T,H,W,ab] at ap ⊢
    linarith only[ap]
   simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
   have aH:(((regular f).card*(feeRows 8082 4016 436 22846*(T+4016*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(feeRows 8082 4016 436 22846:ℤ)*((T:ℤ)+4016*H+1):=by
    push_cast;ring
   have h1:2*(Fintype.card (JR4 wY (W-f.WF) 4015 q (T-H) 22841):ℤ)<=
     (YQd wY (W-f.WF) 4015 q (T-H) 22841 2:ℤ):=by exact_mod_cast aI
   have h2:(YQd wY W 4016 q T 22846 1:ℤ)<=
     2*(Fintype.card (JR4 wY W 4016 q T 22846):ℤ):=by exact_mod_cast aK
   zify at *;linarith only[hlin,aH,h1,h2]
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=usG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=4016) (q:=q) (T:=T) (H:=H) (J:=22846)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (ucC f) (ufg f)
   (Subtype.val:R->I) (fun _=> 436) (regular f) 436
   (fun i hi=> ⟨⟨i,hi⟩,rfl,rfl⟩)
   (fun i hi=> by
    by_cases hr:i∈regular f
    ·exact ⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
    ·exact (hi (by simp[ufg,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=> (Finset.mem_filter.mp r.property).2.1)
   (fun r=> (Finset.mem_filter.mp r.property).2.2) aG
  have aA:E.card<=2097152*(42*q):=by
   have aP:Fintype.card R<=2097152:=by
    rw[am];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
   exact exc.trans (Nat.mul_le_mul aP height)
  have aC: ∀ j a,((Q.coeff j).coeff a).natDegree<=467831399*q:=by
   intro j a
   have:T+4016*H<=467831399*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have aD:ubm Q wY<=41461324155:=by
   have h1:ubm Q wY+872*(regular f).card<=
     W+4016*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   exact usF f.WF (regular f).card (three f).card (ubm Q wY) wfLo wfHi vCap h1
  have aB: ∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (van z hz)
    (fun i=> by rw[udz];exact agree z hz i)
    (un6 f kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (gapLo z hz))
  have aN: ∀ z∈S,(ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(7646:ℤ)*((Az z).card-(A6430:ℤ))<=323288000:=by
   intro z hz
   have hsite (i:I):
     (15292:ℤ)+4016*ucU.charge (f.k i) +
      (if i∈three f then (3580:ℤ) else 0)<=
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
   have ai:=Finset.sum_le_sum (fun i (_:i∈Az z)=> hsite i)
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (forced z hz),
    Finset.sum_const,Finset.sum_const,← Finset.mul_sum] at ai
   simp only[nsmul_eq_mul] at ai
   have aW:=urQ f kcap (Az z)
   have aF:=gapHi z hz
   rw[← aW] at aF
   have aY:wY-1<=f.WF:=f.lower
   have aq:(ubm Q wY:ℤ)+872*((regular f).card:ℤ)<=
     (15292*A6430-1+872*((regular f).card:ℤ) +
      0*(236400-((f.WF-5242874:ℕ):ℤ))+3580*((three f).card:ℤ)) +
     4016*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub aY] at this
    rw[aj,← ao,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   have aJ:(∑ i∈Az z,ucU.charge (f.k i)) = ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
    Finset.sum_congr rfl fun i _=>by unfold ucU.charge;rw[min_eq_left (kcap i)]
   rw[aJ] at ai
   push_cast at ai aF ⊢
   change _<=(323288000:ℤ)
   dsimp only[A6430] at aq ⊢
   linarith only[aq,ai,aF]
  exact ⟨Q,E,qn,qd.trans (by decide),aA,aC,aD,aB,aN⟩
 ·right
  exact usD q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) ab.card h3 vCap hpass
end Wr72
end ProximityPrize.SubmissionBinaryLower.ueX
end ProofsGateWr72
section ProofsGateRate75x533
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
private theorem a8 {R:Type} [Fintype R] (m s b J T:ℕ)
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
namespace Rate75x533
private theorem uow:
  JrG 1048575 4169 22802 4170 =
   ![8696535,24170569610,0,0x5a0ad1879b90b1,0x44bda255f6d346207,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uox:
  JrG 1048575 4169 22802 22802 =
   ![86382659,0xf98ca9de6e,0,0xf98c97bd6d94c29,0x3a71f9bae70f4ce323f,0,0,0]:=by
 apply udB 1048575 4169 22802 4170 9316 0 4169 0 4170 0 0 (by decide) _ _ uow
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uoy:
  moments 1048575 4169 22802 =
   (86382659,0xf98ca9de6e,0xf98c97bd6d94c29,0x3a71f9bae70f4ce323f):=by
 rw[uj1,uox];rfl
private theorem uot:
  JrG 1048575 4168 22797 4169 =
   ![8692365,24153184880,0,0x59fa3d37897858,0x44acc26137685e0a6,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uou:
  JrG 1048575 4168 22797 22797 =
   ![86343183,0xf9615d06b6,0,0xf9614ae8dde0b92,0x3a648cdd37c42902bfa,0,0,0]:=by
 apply udB 1048575 4168 22797 4169 9314 0 4168 0 4169 0 0 (by decide) _ _ uot
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uov:
  moments 1048575 4168 22797 =
   (86343183,0xf9615d06b6,0xf9614ae8dde0b92,0x3a648cdd37c42902bfa):=by
 rw[uj1,uou];rfl
private theorem uym:
  Jcl 7601 4169=186931319014/\JQS 7601 4169=0x461b64d76877f:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uyn:
  Jcl 7601 4168=186896536585/\JQS 7601 4168=0x4616f520bc0d2:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uyo:
  Jcl 7600 4168=186841855244/\JQS 7600 4168=0x460ff2f6cf4de:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uyp:
  Jcl 7599 4168=186787182240/\JQS 7599 4168=0x4608f145bca4a:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uyq:
  Jcl 8064 4169=213149630200/\JQS 8064 4169=0x539341411d4a2:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uyr:
  Jcl 8062 4168=212992450253/\JQS 8062 4168=0x537e37878cb84:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uyk:
  Jcl 9317 4169=293068330852/\JQS 9317 4169=0x8082d1909a2fb:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uyl:
  Jcl 9314 4168=292804731535/\JQS 9314 4168=0x805b364fe8a38:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1282,11021874563,244,116,428209,13168013630,(if q=1 then 24187791041 else 41792703991),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 7601 39477 42021103409 335604500 q (450685686*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
noncomputable def ufJ {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 15202*A6430+926*(regular f).card+0*236400+3432*(three f).card -
  0*(f.WF-5242874)-1
noncomputable def ucC {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if f.k i=0 then 7601
 else if f.k i=1 then 7601
 else if f.k i=2 then (if i∈regular f then 8064 else 7601)
 else 9317
noncomputable def ufg {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 463 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (Jcl m 4169:ℤ)*(T+1)-q*JQS m 4169 -
  ((Jcl (m-k) 4168:ℤ)*((T:ℤ)-H+1)-q*JQS (m-k) 4168)
def uhE (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 7601 0 +
 (n₁:ℤ)*uc6 q T H 7601 1 +
 (nₑ:ℤ)*uc6 q T H 7601 2 +
 (nᵣ:ℤ)*uc6 q T H 8064 2 +
 (n₃:ℤ)*uc6 q T H 9317 3
def ueB (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 let T:=450510588*q
 ((W+1)*(((T:ℤ)+1)*86382659-q*0xf98ca9de6e) -
  (((T:ℤ)+1)*0xf98c97bd6d94c29-q*0x3a71f9bae70f4ce323f)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*86343183-q*0xf9615d06b6) -
  (((T:ℤ)-H+1)*0xf9614ae8dde0b92-q*0x3a648cdd37c42902bfa)) -
 2*(uhE q T H n₀ n₁ n₃ nᵣ nₑ +
  (nᵣ:ℤ)*(feeRows 8064 4169 463 22801:ℤ)*((T:ℤ)+4169*H+1))
def ug6 (q:ℕ) (upper:Bool) (t n₀ n₁ n₃ nₑ:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -0x29ae10e54c2722ddf61+0x8a3105a7fe301d*t+98528971742364728*n₀+0xaf02846bf1100e*n₁ -0xa58ff1cdb3cdec*n₃+317206279102*nₑ
  else
   -0x29ae2571ba92c2b21eb+0x8a3104cfd781a7*t+98529638741195744*n₀+0xaf0320c9f2b2ba*n₁ -0xa58c1c0f023c4c*n₃+993390875098*nₑ
 else
  if upper=false then
   -0x535c21c90b01745c062+77794894211899947*t+0x2bc1727c48a4d9e*n₀+98521777279181636*n₁ -93203279613079514*n₃+634412558204*nₑ
  else
   -0x535c4ae1e7d8b404576+77794886959072575*t+0x2bc185e5cff3cee*n₀+98523120463308956*n₁ -93194846488628378*n₃+1986781750196*nₑ
theorem unk (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
  (t:ℤ) (n₀ n₁ n₃ nᵣ nₑ:ℕ) (partition:n₀+n₁+n₃+nᵣ+nₑ=2097152):
  ueB q (15202*A6430-1+926*(nᵣ:ℤ)+0*(236400-t)+3432*(n₃:ℤ))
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
  (t n₀ n₁ n₃ nₑ:ℕ) (h3:n₃<=t) (hv:n₃<=93013) (ab: ¬ulO q t n₀ n₁ n₃ nₑ):
  1000000*t+2533044*n₀+1266429*n₁<=316263486080+1198065*n₃:=by
 unfold ulO at ab
 push Not at ab
 by_cases h0:0<ug6 q false t n₀ n₁ n₃ nₑ
 ·have h1:=ab h0
  rcases hq with rfl|rfl<;>unfold ug6 at h1<;>omega
 ·have h1:ug6 q false t n₀ n₁ n₃ nₑ<=0:=le_of_not_gt h0
  rcases hq with rfl|rfl<;>unfold ug6 at h1<;>omega
def uj2 (u₀ u₁:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:Jas (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=39477/\
  E.card<=2097152*(42*q)/\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=450685686*q)/\
  ubm Q wY<=42021103409/\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(7601:ℤ)*((Az z).card-(A6430:ℤ))<=335604500)
private theorem un8 (W q T:ℕ) (h:1048575*22801<=W) (r:q*22801<=T+1):
  (YQd 1048575 W 4169 q T 22801 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*86382659-q*0xf98ca9de6e) -
    (((T:ℤ)+1)*0xf98c97bd6d94c29-q*0x3a71f9bae70f4ce323f):=by
 have ss:=ulF 1048575 W 4169 q T 22801 1 (by decide) (by decide) h r
 dsimp only at ss;rw[uoy] at ss;dsimp only at ss;zify at ss;linear_combination ss
private theorem un5 (W WF q T H:ℕ) (hW:WF<=W) (hT:H<=T)
  (h:1048575*22796<=W-WF) (r:q*22796<=T-H+1):
  (YQd 1048575 (W-WF) 4168 q (T-H) 22796 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*86343183-q*0xf9615d06b6) -
    (((T:ℤ)-H+1)*0xf9614ae8dde0b92-q*0x3a648cdd37c42902bfa):=by
 have cs:=ulF 1048575 (W-WF) 4168 q (T-H) 22796 2 (by decide) (by decide) h r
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
  (aj:F = ∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
  (ab:Irreducible F) (slope:F.natDegree=1) (inv:JfU F=0)
  (fweight:wdeg w F<=WF) (ak:w-1<=WF)
  (ai:Irreducible (kd2 F)) (total:JXy F=5)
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
 have al:
   (∑ i,Fintype.card (YMB (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (yRD Empty s JB T H Empty.elim) +
    Fintype.card (JR4 w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (JR4 w W s q T J) +
    (∑ i,Fintype.card (YMB (m i-k i) (s-1) q (T-H))) +
    Fintype.card (yR7 Empty s JB T H Empty.elim Empty.elim):=by
  rw[exRows,exCols,add_zero,add_zero];exact surplus
 obtain ⟨u,v,n,td,pr,re,_⟩:=interpolate hw hs hH (le_refl JB) x y hy k m reg
  (Empty.elim:Empty->I') br Empty.elim fc F aj height ab slope inv ai total fdeg ord exactOrd
  Empty.elim Empty.elim Empty.elim (fun x=> x.elim) (fun x=> x.elim)
  (fun x=> x.elim) (fun x=> x.elim) al
 have deg:=udj.uq4 F (source q T u) s J (fdeg 0) quartic.le td
 exact urR hw hs x y reg (Empty.elim:Empty->I')
  R₀ extra k m b br Empty.elim Empty.elim cover (fun i hi=> Or.inl (marks i hi))
  fc F aj height ab slope inv fweight ak quartic ord kreg regF
  u v n deg pr re Empty.elim (fun x=> x.elim) (fun x=> x.elim)
private theorem un7 {u₀ u₁:I->K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
  (∑ i:I,uc6 q T H (ucC f i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card
    (Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f).card:=by
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let ab:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
 let ai:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have aj: ∀ i:I,
   uc6 q T H (ucC f i) (f.k i) =
    (if i∈s0 then uc6 q T H 7601 0 else 0) +
    (if i∈s1 then uc6 q T H 7601 1 else 0) +
    (if i∈ab then uc6 q T H 7601 2 else 0) +
    (if i∈ai then uc6 q T H 8064 2 else 0) +
    (if i∈s3 then uc6 q T H 9317 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);simp[s0,s1,ab,ai,s3,hki,nr,ucC]
  ·have nr:=notreg (by decide);simp[s0,s1,ab,ai,s3,hki,nr,ucC]
  ·by_cases hr:i∈regular f<;>simp[s0,s1,ab,ai,s3,hki,hr,ucC]
  ·have nr:=notreg (by decide);simp[s0,s1,ab,ai,s3,hki,nr,ucC]
 simp only[aj,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private theorem urQ {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i<=3) (Az:Finset I):
  (f.WF:ℤ)-1048574 - ∑ i∈Az,(2*(f.k i:ℤ)-1)=G_val f.WF f.k Az:=by
 have ab:(∑ i∈Az,(2*(f.k i:ℤ)-1)) =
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
 unfold G_val;rw[ab,show ((wY-1:ℕ):ℤ)=1048574 by decide];ring
private theorem un6 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i<=3) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5666000)
  (Az:Finset I) (many:A6430<=Az.card) (forced:three f ⊆ Az)
  (gapLo:0<=G_val f.WF f.k Az):
  ufJ f < ∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:=by
 have hsite (i:I):
   (if i∈Az then 2*ucC f i else 2*ufg f i) =
    (if i∈Az then 15202 else 0)+(if i∈regular f then 926 else 0) +
    (if i∈three f then 3432 else 0):=by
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
 have ai:((∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ) =
   15202*(Az.card:ℤ)+926*((regular f).card:ℤ)+3432*((three f).card:ℤ):=by
  simp only[hsite,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,
   Finset.sum_const,smul_eq_mul];push_cast;ring
 have hW:(ufJ f:ℤ) =
   15202*A6430-1+926*((regular f).card:ℤ)+3432*((three f).card:ℤ):=by
  unfold ufJ A6430;omega
 apply Int.ofNat_lt.mp;rw[ai,hW]
 have hA:(1476900:ℤ)<=(Az.card:ℤ):=by exact_mod_cast many
 have ab:(A6430:ℤ)=1476900:=rfl
 rw[ab];omega
private theorem usE (wf nr n₃:ℕ) (hwfLo:5242874<=wf) (hwfHi:wf<=5666000)
  (hnr:2097152-244500-279038<=nr):
  let W:=15202*1476900+926*nr+0*236400+3432*n₃-0*(wf-5242874)-1
  1048575*22801<=W/\1048575*22796<=W-wf/\wf<=W:=by
 dsimp only;omega
private theorem usF (wf nr n₃ Wq:ℕ) (hwfLo:5242874<=wf) (hwfHi:wf<=5666000)
  (hn₃:n₃<=93013)
  (hwt:Wq+926*nr<=
   (15202*1476900+926*nr+0*236400+3432*n₃-0*(wf-5242874)-1) +
    4169*(wf-1048574)):
  Wq<=42021103409:=by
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
   (1000000*(f.WF-5242874)+2533044*count f.k 0+1266429*count f.k 1<=316263486080+1198065*count f.k 3):=by
 let ab:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
 have ao:(three f).card=count f.k 3:=rfl
 have av:count f.k 0+count f.k 1+count f.k 3+(regular f).card+ab.card=2097152:=by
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
  have aL:(Finset.univ.filter fun i:I=> i∈regular f)=regular f:=by ext i;simp
  rw[aL] at hs;exact hs
 by_cases hpass:ulO q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) ab.card
 ·left
  let H:=mixed q f.F
  let T:=450510588*q
  let W:=ufJ f
  have aj:(W:ℤ) =
    15202*A6430-1+926*((regular f).card:ℤ) +
    0*(236400-((f.WF-5242874:ℕ):ℤ))+3432*(count f.k 3:ℤ):=by
   dsimp only[W,ufJ,A6430];rw[ao];omega
  have al:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have aS:0<ueB q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card ab.card:=by
   have he:=unk q hq false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card ab.card av
   rw[ite_eq_right Bool.false_ne_true,← aj,zero_mul,al] at he
   exact he.symm ▸ hpass.1
  have aT:0<ueB q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card ab.card:=by
   have he:=unk q hq true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card ab.card av
   rw[ite_eq_left rfl,← aj,al] at he
   exact he.symm ▸ hpass.2
  have ap:0<ueB q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card ab.card:=
   usC q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card ab.card
    (by rcases hq with rfl|rfl<;>decide) height aS aT
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have hEvCap':ab.card+3*count f.k 3<=279038:=by rw[← ao];exact evCap
  have aw:2097152-244500-279038<=(regular f).card:=by omega
  obtain ⟨aO,aM,aQ⟩:=usE f.WF (regular f).card (three f).card wfLo wfHi aw
  have aX:q*22801<=T+1:=by rcases hq with rfl|rfl<;>decide
  have hrc:q*22796<=T-H+1:=by rcases hq with rfl|rfl<;>omega
  have hloc (i:I):
    uc6 q T H (ucC f i) (f.k i) =
     (Fintype.card (YMB (ucC f i) 4169 q T):ℤ) -
      Fintype.card (YMB (ucC f i-f.k i) 4168 q (T-H)):=by
   have hd:ucC f i<=9317:=by unfold ucC;split_ifs<;>omega
   have aU:q*(4169+2*ucC f i)<=T+1:=by rcases hq with rfl|rfl<;>omega
   have aR:q*(4168+2*(ucC f i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (ucC f i) (f.k i)
    rcases hq with rfl|rfl<;>omega
   have a:=udb (ucC f i) 4169 q T aU
   have b:=udb (ucC f i-f.k i) 4168 q (T-H) aR
   unfold uc6;zify [hT] at a b;linarith only[a,b]
  have aK:=(uki wY W 4169 q T 22801 (by decide) aO).1
  have aI:=(uki wY (W-f.WF) 4168 q (T-H) 22796 (by decide) aM).2
  have aV:=un8 W q T aO aX
  have aJ:=un5 W f.WF q T H aQ hT aM hrc
  let R:= ↥(regular f)
  have am:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):ucC f r.val=8064:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[ucC,hr,r.property]
  have ak:
    (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 4169 463 22801 (T+4169*H))) =
     (regular f).card*(feeRows 8064 4169 463 22801*(T+4169*H+1)):=by
   exact a8 8064 4169 463 22801 (T+4169*H) (by decide)
    (by decide) _ (fun r:R=> ucC f r.val) am hRdepth
  have aG:
    (∑ i:I,Fintype.card (YMB (ucC f i) 4169 q T)) +
     (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 4169 463 22801 (T+4169*H))) +
     Fintype.card (JR4 wY (W-wdeg wY f.F) 4168 q (T-mixed q f.F) (22801-5)) <
    Fintype.card (JR4 wY W 4169 q T 22801) +
     (∑ i:I,Fintype.card (YMB (ucC f i-f.k i) 4168 q (T-H))):=by
   rw[ak,f.fw]
   have hlin:
     (YQd wY (W-f.WF) 4168 q (T-H) 22796 2:ℤ) +
      2*((∑ i:I,uc6 q T H (ucC f i) (f.k i)) +
      ((regular f).card:ℤ)*(feeRows 8064 4169 463 22801:ℤ)*((T:ℤ)+4169*H+1)) <
     (YQd wY W 4169 q T 22801 1:ℤ):=by
    rw[un7 f T H kcap]
    change (YQd 1048575 (W-f.WF) 4168 q (T-H) 22796 2:ℤ)+_ <
     (YQd 1048575 W 4169 q T 22801 1:ℤ)
    rw[aV,aJ]
    unfold ueB at ap
    dsimp only[T,H,W,ab] at ap ⊢
    linarith only[ap]
   simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
   have aH:(((regular f).card*(feeRows 8064 4169 463 22801*(T+4169*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(feeRows 8064 4169 463 22801:ℤ)*((T:ℤ)+4169*H+1):=by
    push_cast;ring
   have h1:2*(Fintype.card (JR4 wY (W-f.WF) 4168 q (T-H) 22796):ℤ)<=
     (YQd wY (W-f.WF) 4168 q (T-H) 22796 2:ℤ):=by exact_mod_cast aI
   have h2:(YQd wY W 4169 q T 22801 1:ℤ)<=
     2*(Fintype.card (JR4 wY W 4169 q T 22801):ℤ):=by exact_mod_cast aK
   zify at *;linarith only[hlin,aH,h1,h2]
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=usG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=4169) (q:=q) (T:=T) (H:=H) (J:=22801)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (ucC f) (ufg f)
   (Subtype.val:R->I) (fun _=> 463) (regular f) 463
   (fun i hi=> ⟨⟨i,hi⟩,rfl,rfl⟩)
   (fun i hi=> by
    by_cases hr:i∈regular f
    ·exact ⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
    ·exact (hi (by simp[ufg,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=> (Finset.mem_filter.mp r.property).2.1)
   (fun r=> (Finset.mem_filter.mp r.property).2.2) aG
  have aA:E.card<=2097152*(42*q):=by
   have aP:Fintype.card R<=2097152:=by
    rw[am];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
   exact exc.trans (Nat.mul_le_mul aP height)
  have aC: ∀ j a,((Q.coeff j).coeff a).natDegree<=450685686*q:=by
   intro j a
   have:T+4169*H<=450685686*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have aD:ubm Q wY<=42021103409:=by
   have h1:ubm Q wY+926*(regular f).card<=
     W+4169*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   exact usF f.WF (regular f).card (three f).card (ubm Q wY) wfLo wfHi vCap h1
  have aB: ∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (van z hz)
    (fun i=> by rw[udz];exact agree z hz i)
    (un6 f kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (gapLo z hz))
  have aN: ∀ z∈S,(ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(7601:ℤ)*((Az z).card-(A6430:ℤ))<=335604500:=by
   intro z hz
   have hsite (i:I):
     (15202:ℤ)+4169*ucU.charge (f.k i) +
      (if i∈three f then (3432:ℤ) else 0)<=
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
   have ai:=Finset.sum_le_sum (fun i (_:i∈Az z)=> hsite i)
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (forced z hz),
    Finset.sum_const,Finset.sum_const,← Finset.mul_sum] at ai
   simp only[nsmul_eq_mul] at ai
   have aW:=urQ f kcap (Az z)
   have aF:=gapHi z hz
   rw[← aW] at aF
   have aY:wY-1<=f.WF:=f.lower
   have aq:(ubm Q wY:ℤ)+926*((regular f).card:ℤ)<=
     (15202*A6430-1+926*((regular f).card:ℤ) +
      0*(236400-((f.WF-5242874:ℕ):ℤ))+3432*((three f).card:ℤ)) +
     4169*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub aY] at this
    rw[aj,← ao,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   have aJ:(∑ i∈Az z,ucU.charge (f.k i)) = ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
    Finset.sum_congr rfl fun i _=>by unfold ucU.charge;rw[min_eq_left (kcap i)]
   rw[aJ] at ai
   push_cast at ai aF ⊢
   change _<=(335604500:ℤ)
   dsimp only[A6430] at aq ⊢
   linarith only[aq,ai,aF]
  exact ⟨Q,E,qn,qd.trans (by decide),aA,aC,aD,aB,aN⟩
 ·right
  exact usD q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) ab.card h3 vCap hpass
end Rate75x533
end ProximityPrize.SubmissionBinaryLower.ueX
end ProofsGateRate75x533
section ProofsGateRate75x534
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
private theorem a9 {R:Type} [Fintype R] (m s b J T:ℕ)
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
namespace Rate75x534
private theorem uow:
  JrG 1048575 4324 23267 4325 =
   ![9354975,26967274600,0,0x6475f5db701164,0x4f8bb6f004b885225,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uox:
  JrG 1048575 4324 23267 23267 =
   ![91269654,1157021233480,0,0x10d63c35523d0f94,0x4065d0cc446845e05a3,0,0,0]:=by
 apply udB 1048575 4324 23267 4325 9471 0 4324 0 4325 0 0 (by decide) _ _ uow
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uoy:
  moments 1048575 4324 23267 =
   (91269654,1157021233480,0x10d63c35523d0f94,0x4065d0cc446845e05a3):=by
 rw[uj1,uox];rfl
private theorem uot:
  JrG 1048575 4323 23262 4324 =
   ![9350650,26948573300,0,0x6464201ddc1b52,0x4f78e30ca34600a1d,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uou:
  JrG 1048575 4323 23262 23262 =
   ![91229093,1156257003112,0,0x10d36361d974ec39,0x4057618975459d775e3,0,0,0]:=by
 apply udB 1048575 4323 23262 4324 9469 0 4323 0 4324 0 0 (by decide) _ _ uot
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[JrH,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uov:
  moments 1048575 4323 23262 =
   (91229093,1156257003112,0x10d36361d974ec39,0x4057618975459d775e3):=by
 rw[uj1,uou];rfl
private theorem uym:
  Jcl 7797 4324=203501219047/\JQS 7797 4324=0x4e82eb7eedb97:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uyn:
  Jcl 7797 4323=203464785943/\JQS 7797 4323=0x4e7e2001929af:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uyo:
  Jcl 7796 4323=203406711610/\JQS 7796 4323=0x4e7679ea8307d:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uyp:
  Jcl 7795 4323=203348645924/\JQS 7795 4323=0x4e6ed454077a3:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uyq:
  Jcl 8231 4324=229526793104/\JQS 8231 4324=0x5c37f4db48693:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uyr:
  Jcl 8229 4323=229361634415/\JQS 8229 4323=0x5c214ddd1632f:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uyk:
  Jcl 9674 4324=327771784325/\JQS 9674 4324=0x9533a2165a6eb:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uyl:
  Jcl 9671 4323=327487784110/\JQS 9671 4323=0x9507560869e53:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1330,10964872197,253,114,428211,13656822990,(if q=1 then 24619598035 else 42411915825),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 7797 40562 43345699425 348082000 q (434548939*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
noncomputable def ufJ {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 15594*A6430+868*(regular f).card+0*236400+3754*(three f).card -
  0*(f.WF-5242874)-1
noncomputable def ucC {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if f.k i=0 then 7797
 else if f.k i=1 then 7797
 else if f.k i=2 then (if i∈regular f then 8231 else 7797)
 else 9674
noncomputable def ufg {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 434 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (Jcl m 4324:ℤ)*(T+1)-q*JQS m 4324 -
  ((Jcl (m-k) 4323:ℤ)*((T:ℤ)-H+1)-q*JQS (m-k) 4323)
def uhE (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 7797 0 +
 (n₁:ℤ)*uc6 q T H 7797 1 +
 (nₑ:ℤ)*uc6 q T H 7797 2 +
 (nᵣ:ℤ)*uc6 q T H 8231 2 +
 (n₃:ℤ)*uc6 q T H 9674 3
def ueB (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ:ℕ):ℤ:=
 let T:=434367331*q
 ((W+1)*(((T:ℤ)+1)*91269654-q*1157021233480) -
  (((T:ℤ)+1)*0x10d63c35523d0f94-q*0x4065d0cc446845e05a3)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*91229093-q*1156257003112) -
  (((T:ℤ)-H+1)*0x10d36361d974ec39-q*0x4057618975459d775e3)) -
 2*(uhE q T H n₀ n₁ n₃ nᵣ nₑ +
  (nᵣ:ℤ)*(feeRows 8231 4324 434 23266:ℤ)*((T:ℤ)+4324*H+1))
def ug6 (q:ℕ) (upper:Bool) (t n₀ n₁ n₃ nₑ:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -0x2a720353e8999b05e80+0x8cc770347a4d0c*t+0x16671b64b8a1460*n₀+0xb33594e8837c1c*n₁ -0xaaa7b1b7c6a890*n₃+311258390688*nₑ
  else
   -0x2a71f7e5fdacd64540c+0x8cc76f501863fa*t+0x1667252c625e278*n₀+0xb3363285e362b8*n₁ -0xaaa379d6879a10*n₃+993086081652*nₑ
 else
  if upper=false then
   -0x54e406a62d91a5a088a+79251562849144435*t+0x2cce36c893bd8da*n₀+0x1666b29ca1af20c*n₁ -96070255439634434*n₃+622516781376*nₑ
  else
   -0x54e3efca57b81c1f3a2+79251555185900623*t+0x2cce4a57e73750a*n₀+0x1666c6504dabf44*n₁ -96060979342197506*n₃+1986172163304*nₑ
theorem unk (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
  (t:ℤ) (n₀ n₁ n₃ nᵣ nₑ:ℕ) (partition:n₀+n₁+n₃+nᵣ+nₑ=2097152):
  ueB q (15594*A6430-1+868*(nᵣ:ℤ)+0*(236400-t)+3754*(n₃:ℤ))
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
  (t n₀ n₁ n₃ nₑ:ℕ) (h3:n₃<=t) (hv:n₃<=93013) (ab: ¬ulO q t n₀ n₁ n₃ nₑ):
  1000000*t+2546147*n₀+1272982*n₁<=316149223844+1212220*n₃:=by
 unfold ulO at ab
 push Not at ab
 by_cases h0:0<ug6 q false t n₀ n₁ n₃ nₑ
 ·have h1:=ab h0
  rcases hq with rfl|rfl<;>unfold ug6 at h1<;>omega
 ·have h1:ug6 q false t n₀ n₁ n₃ nₑ<=0:=le_of_not_gt h0
  rcases hq with rfl|rfl<;>unfold ug6 at h1<;>omega
def uj2 (u₀ u₁:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:Jas (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=40562/\
  E.card<=2097152*(42*q)/\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=434548939*q)/\
  ubm Q wY<=43345699425/\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(7797:ℤ)*((Az z).card-(A6430:ℤ))<=348082000)
private theorem un8 (W q T:ℕ) (h:1048575*23266<=W) (r:q*23266<=T+1):
  (YQd 1048575 W 4324 q T 23266 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*91269654-q*1157021233480) -
    (((T:ℤ)+1)*0x10d63c35523d0f94-q*0x4065d0cc446845e05a3):=by
 have ss:=ulF 1048575 W 4324 q T 23266 1 (by decide) (by decide) h r
 dsimp only at ss;rw[uoy] at ss;dsimp only at ss;zify at ss;linear_combination ss
private theorem un5 (W WF q T H:ℕ) (hW:WF<=W) (hT:H<=T)
  (h:1048575*23261<=W-WF) (r:q*23261<=T-H+1):
  (YQd 1048575 (W-WF) 4323 q (T-H) 23261 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*91229093-q*1156257003112) -
    (((T:ℤ)-H+1)*0x10d36361d974ec39-q*0x4057618975459d775e3):=by
 have cs:=ulF 1048575 (W-WF) 4323 q (T-H) 23261 2 (by decide) (by decide) h r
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
  (aj:F = ∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
  (ab:Irreducible F) (slope:F.natDegree=1) (inv:JfU F=0)
  (fweight:wdeg w F<=WF) (ak:w-1<=WF)
  (ai:Irreducible (kd2 F)) (total:JXy F=5)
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
 have al:
   (∑ i,Fintype.card (YMB (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (yRD Empty s JB T H Empty.elim) +
    Fintype.card (JR4 w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (JR4 w W s q T J) +
    (∑ i,Fintype.card (YMB (m i-k i) (s-1) q (T-H))) +
    Fintype.card (yR7 Empty s JB T H Empty.elim Empty.elim):=by
  rw[exRows,exCols,add_zero,add_zero];exact surplus
 obtain ⟨u,v,n,td,pr,re,_⟩:=interpolate hw hs hH (le_refl JB) x y hy k m reg
  (Empty.elim:Empty->I') br Empty.elim fc F aj height ab slope inv ai total fdeg ord exactOrd
  Empty.elim Empty.elim Empty.elim (fun x=> x.elim) (fun x=> x.elim)
  (fun x=> x.elim) (fun x=> x.elim) al
 have deg:=udj.uq4 F (source q T u) s J (fdeg 0) quartic.le td
 exact urR hw hs x y reg (Empty.elim:Empty->I')
  R₀ extra k m b br Empty.elim Empty.elim cover (fun i hi=> Or.inl (marks i hi))
  fc F aj height ab slope inv fweight ak quartic ord kreg regF
  u v n deg pr re Empty.elim (fun x=> x.elim) (fun x=> x.elim)
private theorem un7 {u₀ u₁:I->K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
  (∑ i:I,uc6 q T H (ucC f i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card
    (Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f).card:=by
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let ab:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
 let ai:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have aj: ∀ i:I,
   uc6 q T H (ucC f i) (f.k i) =
    (if i∈s0 then uc6 q T H 7797 0 else 0) +
    (if i∈s1 then uc6 q T H 7797 1 else 0) +
    (if i∈ab then uc6 q T H 7797 2 else 0) +
    (if i∈ai then uc6 q T H 8231 2 else 0) +
    (if i∈s3 then uc6 q T H 9674 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);simp[s0,s1,ab,ai,s3,hki,nr,ucC]
  ·have nr:=notreg (by decide);simp[s0,s1,ab,ai,s3,hki,nr,ucC]
  ·by_cases hr:i∈regular f<;>simp[s0,s1,ab,ai,s3,hki,hr,ucC]
  ·have nr:=notreg (by decide);simp[s0,s1,ab,ai,s3,hki,nr,ucC]
 simp only[aj,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private theorem urQ {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i<=3) (Az:Finset I):
  (f.WF:ℤ)-1048574 - ∑ i∈Az,(2*(f.k i:ℤ)-1)=G_val f.WF f.k Az:=by
 have ab:(∑ i∈Az,(2*(f.k i:ℤ)-1)) =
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
 unfold G_val;rw[ab,show ((wY-1:ℕ):ℤ)=1048574 by decide];ring
private theorem un6 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i<=3) (wfLo:5242874<=f.WF) (wfHi:f.WF<=5666000)
  (Az:Finset I) (many:A6430<=Az.card) (forced:three f ⊆ Az)
  (gapLo:0<=G_val f.WF f.k Az):
  ufJ f < ∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:=by
 have hsite (i:I):
   (if i∈Az then 2*ucC f i else 2*ufg f i) =
    (if i∈Az then 15594 else 0)+(if i∈regular f then 868 else 0) +
    (if i∈three f then 3754 else 0):=by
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
 have ai:((∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ) =
   15594*(Az.card:ℤ)+868*((regular f).card:ℤ)+3754*((three f).card:ℤ):=by
  simp only[hsite,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,
   Finset.sum_const,smul_eq_mul];push_cast;ring
 have hW:(ufJ f:ℤ) =
   15594*A6430-1+868*((regular f).card:ℤ)+3754*((three f).card:ℤ):=by
  unfold ufJ A6430;omega
 apply Int.ofNat_lt.mp;rw[ai,hW]
 have hA:(1476900:ℤ)<=(Az.card:ℤ):=by exact_mod_cast many
 have ab:(A6430:ℤ)=1476900:=rfl
 rw[ab];omega
private theorem usE (wf nr n₃:ℕ) (hwfLo:5242874<=wf) (hwfHi:wf<=5666000)
  (hnr:2097152-244500-279038<=nr):
  let W:=15594*1476900+868*nr+0*236400+3754*n₃-0*(wf-5242874)-1
  1048575*23266<=W/\1048575*23261<=W-wf/\wf<=W:=by
 dsimp only;omega
private theorem usF (wf nr n₃ Wq:ℕ) (hwfLo:5242874<=wf) (hwfHi:wf<=5666000)
  (hn₃:n₃<=93013)
  (hwt:Wq+868*nr<=
   (15594*1476900+868*nr+0*236400+3754*n₃-0*(wf-5242874)-1) +
    4324*(wf-1048574)):
  Wq<=43345699425:=by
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
   (1000000*(f.WF-5242874)+2546147*count f.k 0+1272982*count f.k 1<=316149223844+1212220*count f.k 3):=by
 let ab:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
 have ao:(three f).card=count f.k 3:=rfl
 have av:count f.k 0+count f.k 1+count f.k 3+(regular f).card+ab.card=2097152:=by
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
  have aL:(Finset.univ.filter fun i:I=> i∈regular f)=regular f:=by ext i;simp
  rw[aL] at hs;exact hs
 by_cases hpass:ulO q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) ab.card
 ·left
  let H:=mixed q f.F
  let T:=434367331*q
  let W:=ufJ f
  have aj:(W:ℤ) =
    15594*A6430-1+868*((regular f).card:ℤ) +
    0*(236400-((f.WF-5242874:ℕ):ℤ))+3754*(count f.k 3:ℤ):=by
   dsimp only[W,ufJ,A6430];rw[ao];omega
  have al:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have aS:0<ueB q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card ab.card:=by
   have he:=unk q hq false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card ab.card av
   rw[ite_eq_right Bool.false_ne_true,← aj,zero_mul,al] at he
   exact he.symm ▸ hpass.1
  have aT:0<ueB q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card ab.card:=by
   have he:=unk q hq true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card ab.card av
   rw[ite_eq_left rfl,← aj,al] at he
   exact he.symm ▸ hpass.2
  have ap:0<ueB q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card ab.card:=
   usC q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card ab.card
    (by rcases hq with rfl|rfl<;>decide) height aS aT
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have hEvCap':ab.card+3*count f.k 3<=279038:=by rw[← ao];exact evCap
  have aw:2097152-244500-279038<=(regular f).card:=by omega
  obtain ⟨aO,aM,aQ⟩:=usE f.WF (regular f).card (three f).card wfLo wfHi aw
  have aX:q*23266<=T+1:=by rcases hq with rfl|rfl<;>decide
  have hrc:q*23261<=T-H+1:=by rcases hq with rfl|rfl<;>omega
  have hloc (i:I):
    uc6 q T H (ucC f i) (f.k i) =
     (Fintype.card (YMB (ucC f i) 4324 q T):ℤ) -
      Fintype.card (YMB (ucC f i-f.k i) 4323 q (T-H)):=by
   have hd:ucC f i<=9674:=by unfold ucC;split_ifs<;>omega
   have aU:q*(4324+2*ucC f i)<=T+1:=by rcases hq with rfl|rfl<;>omega
   have aR:q*(4323+2*(ucC f i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (ucC f i) (f.k i)
    rcases hq with rfl|rfl<;>omega
   have a:=udb (ucC f i) 4324 q T aU
   have b:=udb (ucC f i-f.k i) 4323 q (T-H) aR
   unfold uc6;zify [hT] at a b;linarith only[a,b]
  have aK:=(uki wY W 4324 q T 23266 (by decide) aO).1
  have aI:=(uki wY (W-f.WF) 4323 q (T-H) 23261 (by decide) aM).2
  have aV:=un8 W q T aO aX
  have aJ:=un5 W f.WF q T H aQ hT aM hrc
  let R:= ↥(regular f)
  have am:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hRdepth (r:R):ucC f r.val=8231:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[ucC,hr,r.property]
  have ak:
    (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 4324 434 23266 (T+4324*H))) =
     (regular f).card*(feeRows 8231 4324 434 23266*(T+4324*H+1)):=by
   exact a9 8231 4324 434 23266 (T+4324*H) (by decide)
    (by decide) _ (fun r:R=> ucC f r.val) am hRdepth
  have aG:
    (∑ i:I,Fintype.card (YMB (ucC f i) 4324 q T)) +
     (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 4324 434 23266 (T+4324*H))) +
     Fintype.card (JR4 wY (W-wdeg wY f.F) 4323 q (T-mixed q f.F) (23266-5)) <
    Fintype.card (JR4 wY W 4324 q T 23266) +
     (∑ i:I,Fintype.card (YMB (ucC f i-f.k i) 4323 q (T-H))):=by
   rw[ak,f.fw]
   have hlin:
     (YQd wY (W-f.WF) 4323 q (T-H) 23261 2:ℤ) +
      2*((∑ i:I,uc6 q T H (ucC f i) (f.k i)) +
      ((regular f).card:ℤ)*(feeRows 8231 4324 434 23266:ℤ)*((T:ℤ)+4324*H+1)) <
     (YQd wY W 4324 q T 23266 1:ℤ):=by
    rw[un7 f T H kcap]
    change (YQd 1048575 (W-f.WF) 4323 q (T-H) 23261 2:ℤ)+_ <
     (YQd 1048575 W 4324 q T 23266 1:ℤ)
    rw[aV,aJ]
    unfold ueB at ap
    dsimp only[T,H,W,ab] at ap ⊢
    linarith only[ap]
   simp only[hloc,Finset.sum_sub_distrib,← Nat.cast_sum] at hlin
   have aH:(((regular f).card*(feeRows 8231 4324 434 23266*(T+4324*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(feeRows 8231 4324 434 23266:ℤ)*((T:ℤ)+4324*H+1):=by
    push_cast;ring
   have h1:2*(Fintype.card (JR4 wY (W-f.WF) 4323 q (T-H) 23261):ℤ)<=
     (YQd wY (W-f.WF) 4323 q (T-H) 23261 2:ℤ):=by exact_mod_cast aI
   have h2:(YQd wY W 4324 q T 23266 1:ℤ)<=
     2*(Fintype.card (JR4 wY W 4324 q T 23266):ℤ):=by exact_mod_cast aK
   zify at *;linarith only[hlin,aH,h1,h2]
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=usG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=4324) (q:=q) (T:=T) (H:=H) (J:=23266)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (ucC f) (ufg f)
   (Subtype.val:R->I) (fun _=> 434) (regular f) 434
   (fun i hi=> ⟨⟨i,hi⟩,rfl,rfl⟩)
   (fun i hi=> by
    by_cases hr:i∈regular f
    ·exact ⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
    ·exact (hi (by simp[ufg,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=> (Finset.mem_filter.mp r.property).2.1)
   (fun r=> (Finset.mem_filter.mp r.property).2.2) aG
  have aA:E.card<=2097152*(42*q):=by
   have aP:Fintype.card R<=2097152:=by
    rw[am];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
   exact exc.trans (Nat.mul_le_mul aP height)
  have aC: ∀ j a,((Q.coeff j).coeff a).natDegree<=434548939*q:=by
   intro j a
   have:T+4324*H<=434548939*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have aD:ubm Q wY<=43345699425:=by
   have h1:ubm Q wY+868*(regular f).card<=
     W+4324*(f.WF-1048574):=by simpa only [show wY-1=1048574 by decide] using wt
   exact usF f.WF (regular f).card (three f).card (ubm Q wY) wfLo wfHi vCap h1
  have aB: ∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (van z hz)
    (fun i=> by rw[udz];exact agree z hz i)
    (un6 f kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (gapLo z hz))
  have aN: ∀ z∈S,(ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(7797:ℤ)*((Az z).card-(A6430:ℤ))<=348082000:=by
   intro z hz
   have hsite (i:I):
     (15594:ℤ)+4324*ucU.charge (f.k i) +
      (if i∈three f then (3754:ℤ) else 0)<=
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
   have ai:=Finset.sum_le_sum (fun i (_:i∈Az z)=> hsite i)
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (forced z hz),
    Finset.sum_const,Finset.sum_const,← Finset.mul_sum] at ai
   simp only[nsmul_eq_mul] at ai
   have aW:=urQ f kcap (Az z)
   have aF:=gapHi z hz
   rw[← aW] at aF
   have aY:wY-1<=f.WF:=f.lower
   have aq:(ubm Q wY:ℤ)+868*((regular f).card:ℤ)<=
     (15594*A6430-1+868*((regular f).card:ℤ) +
      0*(236400-((f.WF-5242874:ℕ):ℤ))+3754*((three f).card:ℤ)) +
     4324*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub aY] at this
    rw[aj,← ao,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   have aJ:(∑ i∈Az z,ucU.charge (f.k i)) = ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
    Finset.sum_congr rfl fun i _=>by unfold ucU.charge;rw[min_eq_left (kcap i)]
   rw[aJ] at ai
   push_cast at ai aF ⊢
   change _<=(348082000:ℤ)
   dsimp only[A6430] at aq ⊢
   linarith only[aq,ai,aF]
  exact ⟨Q,E,qn,qd.trans (by decide),aA,aC,aD,aB,aN⟩
 ·right
  exact usD q hq (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) ab.card h3 vCap hpass
end Rate75x534
end ProximityPrize.SubmissionBinaryLower.ueX
end ProofsGateRate75x534
