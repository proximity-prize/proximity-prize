import ProximityPrize.SubmissionBinaryLower.GateShort41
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
private lemma uAE9 {R:Type} [Fintype R](m s b J T:ℕ)(e:2*m<=J+s)(d:b<=m)(n:ℕ)(g:R->ℕ)(a:Fintype.card R=n)(c: ∀j,g j=m):
  (∑j,Fintype.card (ubo.Tests (g j) s b J T)) =
  n*(feeRows m s b J*(T+1)):=by
 simp only[c,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,a,
  ubo.card_tests m s b J T e d]
 rfl
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
namespace uAZF
private lemma uow:
  affineMoments 1048575 4263 23744 4264 =
   ![9092980,25842249160,0,0x60450dd605db54,0x4b26e8050b226f5ae,0,0,0]:=
 uel' (by decide +kernel)
private lemma uox:
  affineMoments 1048575 4263 23744 23744 =
   ![92145960,1188874659460,0,0x114ce5f96138414c,0x437c49dce8364bdc082,0,0,0]:=udB_m uow (by decide +kernel)
private lemma uoy:
  moments 1048575 4263 23744 =
   (92145960,1188874659460,0x114ce5f96138414c,0x437c49dce8364bdc082):=by
 rw[uj1,uox];rfl
private lemma uot:
  affineMoments 1048575 4262 23739 4263 =
   ![9088716,25824071728,0,0x6033b7fe25e7b8,0x4b14dd3d2dfd54aea,0,0,0]:=
 uel' (by decide +kernel)
private lemma uou:
  affineMoments 1048575 4262 23739 23739 =
   ![92105166,1188095884822,0,0x1149ff47106b6d6a,0x436d5427318224c99f0,0,0,0]:=udB_m uot (by decide +kernel)
private lemma uov:
  moments 1048575 4262 23739 =
   (92105166,1188095884822,0x1149ff47106b6d6a,0x436d5427318224c99f0):=by
 rw[uj1,uou];rfl
private lemma uym:
  rankKerD 7971 4263=211389186590/\localMoment 7971 4263=0x529cc6ac1c47a:=
 ubt.ubs' (by decide +kernel)
private lemma uyn:
  rankKerD 7971 4262=211350537698/\localMoment 7971 4262=0x5297acb0e2722:=
 ubt.ubs' (by decide +kernel)
private lemma uyo:
  rankKerD 7970 4262=211291669376/\localMoment 7970 4262=0x528fcb19d5e0f:=
 ubt.ubs' (by decide +kernel)
private lemma uyp:
  rankKerD 7969 4262=211232809579/\localMoment 7969 4262=0x5287ea0461370:=
 ubt.ubs' (by decide +kernel)
private lemma uyq:
  rankKerD 8405 4263=237748013189/\localMoment 8405 4263=0x60b821fb0c992:=
 ubt.ubs' (by decide +kernel)
private lemma uyr:
  rankKerD 8403 4262=237578979002/\localMoment 8403 4262=0x60a0a91d0deb2:=
 ubt.ubs' (by decide +kernel)
private lemma uyk:
  rankKerD 9763 4263=330601012638/\localMoment 9763 4263=0x972330d0d267a:=
 ubt.ubs' (by decide +kernel)
private lemma uyl:
  rankKerD 9760 4262=330315812131/\localMoment 9760 4262=0x96f683003feab:=
 ubt.ubs' (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1296,10730836410,260,117,427968,13314260197,(if q=1 then 24042999455 else 41430000536),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 7971 40797 43594241951 355107900 q (425723797*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
noncomputable def ufJ {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q):ℕ:=
 15942*A6430+868*(regular f).card+0*235680+3584*(three f).card -
  0*(f.WF-5242874)-1
noncomputable def ucC {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ:=
 if f.k i=0 then 7971
 else if f.k i=1 then 7971
 else if f.k i=2 then (if i∈regular f then 8405 else 7971)
 else 9763
noncomputable def ufg {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ:=
 if i∈regular f then 434 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (rankKerD m 4263:ℤ)*(T+1)-q*localMoment m 4263 -
  ((rankKerD (m-k) 4262:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 4262)
def uhE (q T H:ℕ)(n₀ n₁ n₃ a b:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 7971 0 +
 (n₁:ℤ)*uc6 q T H 7971 1 +
 (b:ℤ)*uc6 q T H 7971 2 +
 (a:ℤ)*uc6 q T H 8405 2 +
 (n₃:ℤ)*uc6 q T H 9763 3
def ueB (q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ a b:ℕ):ℤ:=
 let T:=425544751*q
 ((W+1)*(((T:ℤ)+1)*92145960-q*1188874659460) -
  (((T:ℤ)+1)*0x114ce5f96138414c-q*0x437c49dce8364bdc082)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*92105166-q*1188095884822) -
  (((T:ℤ)-H+1)*0x1149ff47106b6d6a-q*0x436d5427318224c99f0)) -
 2*(uhE q T H n₀ n₁ n₃ a b +
  (a:ℤ)*(feeRows 8405 4263 434 23743:ℤ)*((T:ℤ)+4263*H+1))
def ug6 (q:ℕ)(upper:Bool)(t n₀ n₁ n₃ a:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -0x2a3637adec6f5374aa4+0x8b3e7230ba808a*t+0x163f71c46266e88*n₀+0xb1f8667190ebee*n₁-0xa87a79b19b402a*n₃+317232816460*a
  else
   -0x2a361ccac57261b1ed4+0x8b3e714a2724be*t+0x163f7b446ad3088*n₀+0xb1f8ff98d57616*n₁-0xa8765c5439b77e*n₃+979965838936*a
 else
  if upper=false then
   -0x546c6f5a2ee622df474+78387363762902854*t+0x2c7ee387e441622*n₀+0x163f0ccdc1d95b2*n₁-94844918242085572*n₃+634465632920*a
  else
   -0x546c3993e0ec3f59cd4+78387356026068910*t+0x2c7ef687f519a22*n₀+0x163f1ff2aa6aa02*n₁-94835869907614060*n₃+1959931677872*a
lemma unk (q:ℕ)(c:q=1\/q=2)(upper:Bool)(t:ℤ)(n₀ n₁ n₃ a b:ℕ)(d:n₀+n₁+n₃+a+b=2097152):
  ueB q (15942*A6430-1+868*(a:ℤ)+0*(235680-t)+3584*(n₃:ℤ))
   (t+5242874) ((if upper then 42 else 0)*q) n₀ n₁ n₃ a b =
  ug6 q upper t n₀ n₁ n₃ b:=by
 have part:(a:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-b:=by omega
 rcases c with rfl | rfl<;>cases upper <;>
  norm_num[ueB,ug6,uhE,uc6,feeRows,A6430,
   uym.1,uym.2,uyn.1,uyn.2,
   uyo.1,uyo.2,uyp.1,uyp.2,
   uyq.1,uyq.2,uyr.1,uyr.2,
   uyk.1,uyk.2,uyl.1,uyl.2,part] <;>
  ring
private lemma usC (q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ b c:ℕ)(g:0<q)(f:H<=42*q)(p0:0<ueB q W WF 0 n₀ n₁ n₃ b c)(p1:0<ueB q W WF (42*q) n₀ n₁ n₃ b c):
  0<ueB q W WF H n₀ n₁ n₃ b c:=by
 have d:(42*(q:ℤ))*ueB q W WF H n₀ n₁ n₃ b c =
   ((42*(q:ℤ))-H)*ueB q W WF 0 n₀ n₁ n₃ b c +
   (H:ℤ)*ueB q W WF (42*q) n₀ n₁ n₃ b c:=by
  unfold ueB uhE uc6
  push_cast;ring
 by_contra! hle
 have e:42*(q:ℤ)*ueB q W WF H n₀ n₁ n₃ b c<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0<=(H:ℤ):=Int.natCast_nonneg H;have h2:0<=42*(q:ℤ)-H:=by omega
 rcases (show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with a | a
 .have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 .have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
def ulO (q:ℕ)(t n₀ n₁ n₃ a:ℤ):Prop:=
 0<ug6 q false t n₀ n₁ n₃ a /\
 0<ug6 q true t n₀ n₁ n₃ a
lemma usD (q:ℕ)(c:q=1\/q=2)(t n₀ n₁ n₃ b:ℕ)(h3:n₃<=t)(d:n₃<=96471)(a: ¬ulO q t n₀ n₁ n₃ b):
  1000*t+1278*(2*n₀+n₁)<=317877000+1210*n₃:=by
 unfold ulO at a
 push Not at a
 by_cases h0:0<ug6 q false t n₀ n₁ n₃ b
 .have h1:=a h0
  rcases c with rfl | rfl<;>unfold ug6 at h1<;>omega
 .have h1:ug6 q false t n₀ n₁ n₃ b<=0:=le_of_not_gt h0
  rcases c with rfl | rfl<;>unfold ug6 at h1<;>omega
def uj2 (u₀ u₁:I->K)(q:ℕ)(S:Finset K)(P:K->K[X])(Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=40797 /\
  E.card<=2097152*(42*q) /\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=425723797*q) /\
  ubm Q wY<=43594241951 /\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0) /\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(7971:ℤ)*((Az z).card-(A6430:ℤ))<=355107900)
private lemma un8 (W q T:ℕ)(h:1048575*23743<=W)(r:q*23743<=T+1):
  (linearDimension 1048575 W 4263 q T 23743 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*92145960-q*1188874659460) -
    (((T:ℤ)+1)*0x114ce5f96138414c-q*0x437c49dce8364bdc082):=by have a:=ulF 1048575 W 4263 q T 23743 1 (by decide) (by decide) h r;dsimp only at a;rw[uoy] at a;dsimp only at a;zify at a;linear_combination a
private lemma un5 (W WF q T H:ℕ)(c:WF<=W)(b:H<=T)(h:1048575*23738<=W-WF)(r:q*23738<=T-H+1):
  (linearDimension 1048575 (W-WF) 4262 q (T-H) 23738 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*92105166-q*1188095884822) -
    (((T:ℤ)-H+1)*0x1149ff47106b6d6a-q*0x436d5427318224c99f0):=by have a:=ulF 1048575 (W-WF) 4262 q (T-H) 23738 2 (by decide) (by decide) h r;dsimp only at a;rw[uov] at a;dsimp only at a;zify [c,b] at a;linear_combination a
private lemma usG
  {d:Type} [Field d] [CharP d 2]
  {c l:Type*} [Fintype c] [DecidableEq c] [Fintype l]
  {w W WF s q T H J:ℕ}(hw:1<w)(hs:1<=s)(hH:H<=T)(x:c ↪ d)(y:c->d[X])(hy: ∀ i,(y i).natDegree<=q)(k m b:c->ℕ)(f:l->c)(g:l->ℕ)(R₀:Finset c)(extra:ℕ)(aj: ∀ i∈R₀,∃ r,f r=i/\g r=extra)(marks: ∀ i,b i≠0 -> ∃ r,f r=i/\g r=b i)(h:KerDIdx w WF 1->d[X])(F:ContactPoly (Polynomial d))(ab:F = ∑ e,cC (h e)*ucS e.1)(height:mixed q F<=H)(aa:Irreducible F)(p:F.natDegree=1)(ac:contactDeriv F=0)(af:wdeg w F<=WF)(ap:w-1<=WF)(ak:Irreducible (liftCRat F))(al:totalDegree F=5)(o:(F.coeff 1).natDegree=4)(t: ∀ j,(F.coeff j).natDegree<=5)(ad: ∀ i,twOrdGE (localized (x i) (y i) h) (k i))(ae: ∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) h) a b≠0)(am: ∀ r,k (f r)=2)(an: ∀ r,evalXAt (F.coeff 1) (x (f r))≠0)(ag:(∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (f r)) s (g r) J (T+s*H))) +
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:BiPoly (Polynomial d))(E:Finset d),Q≠0/\Q.natDegree<=J+4*s /\
   E.card<=Fintype.card l*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H) /\
   ubm Q w+2*extra*R₀.card<=W+s*(WF-(w-1)) /\
   (∀ i,resultantOrder (m i) (k i) s<=lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0)) /\
   ∀ z ∉ E,∀ (P:d[X])(Az:Finset c),P.natDegree<=w->evalContact (ubu F z) P=0 ->
    (∀ i,i∈Az↔P.eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈Az then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 let JB:=W/(w-1)
 have ai:Fintype.card (ExceptionalRows Empty s JB T H Empty.elim)=0:=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
 have ah:Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
 have ao:
   (∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (f r)) s (g r) J (T+s*H))) +
    Fintype.card (ExceptionalRows Empty s JB T H Empty.elim) +
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H))) +
    Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim):=by
  rw[ai,ah,add_zero,add_zero];exact ag
 obtain ⟨u,v,n,td,pr,re,_⟩:=interpolate hw hs hH (le_refl JB) x y hy k m f
  (Empty.elim:Empty->c) g Empty.elim h F ab height aa p ac ak al t ad ae
  Empty.elim Empty.elim Empty.elim (fun x=> x.elim) (fun x=> x.elim)
  (fun x=> x.elim) (fun x=> x.elim) ao
 have deg:=udj.uq4 F (source q T u) s J (t 0) o.le td
 exact urR hw hs x y f (Empty.elim:Empty->c)
  R₀ extra k m b g Empty.elim Empty.elim aj (fun i hi=> Or.inl (marks i hi))
  h F ab height aa p ac af ap o ad am an
  u v n deg pr re Empty.elim (fun x=> x.elim) (fun x=> x.elim)
private lemma un7 {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(T H:ℕ)(l: ∀ i,f.k i<=3):
  (∑ i:I,uc6 q T H (ucC f i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card
    (Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f).card:=by
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let d:=Finset.univ.filter fun i:I=> f.k i=1
 let a:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
 let b:=regular f;let e:=Finset.univ.filter fun i:I=> f.k i=3
 have j: ∀ i:I,
   uc6 q T H (ucC f i) (f.k i) =
    (if i∈s0 then uc6 q T H 7971 0 else 0) +
    (if i∈d then uc6 q T H 7971 1 else 0) +
    (if i∈a then uc6 q T H 7971 2 else 0) +
    (if i∈b then uc6 q T H 8405 2 else 0) +
    (if i∈e then uc6 q T H 9763 3 else 0):=by
  intro i;have m:=l i
  have g (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  .have c:=g (by decide);simp[s0,d,a,b,e,hki,c,ucC]
  .have c:=g (by decide);simp[s0,d,a,b,e,hki,c,ucC]
  .by_cases hr:i∈regular f<;>simp[s0,d,a,b,e,hki,hr,ucC]
  .have c:=g (by decide);simp[s0,d,a,b,e,hki,c,ucC]
 simp only[j,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private lemma urQ {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(b: ∀ i,f.k i<=3)(Az:Finset I):
  (f.WF:ℤ)-1048574 - ∑ i∈Az,(2*(f.k i:ℤ)-1)=G_val f.WF f.k Az:=by
 have a:(∑ i∈Az,(2*(f.k i:ℤ)-1)) =
   (((Az.filter fun i=> f.k i=1).card+3*(Az.filter fun i=> f.k i=2).card +
    5*(Az.filter fun i=> 3<=f.k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> f.k i=0).card:ℤ):=by
  have c (i:I):(2*(f.k i:ℤ)-1)=(if f.k i=1 then (1:ℤ) else 0) +
    (if f.k i=2 then 3 else 0)+(if 3<=f.k i then 5 else 0) -
    (if f.k i=0 then 1 else 0):=by
   have d:=b i;interval_cases f.k i<;>norm_num
  simp only[c,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold G_val;rw[a,show ((wY-1:ℕ):ℤ)=1048574 by decide];ring
private lemma un6 {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(l: ∀ i,f.k i<=3)(r:5242874<=f.WF)(p:f.WF<=5671510)(Az:Finset I)(m:A6430<=Az.card)(d:three f ⊆ Az)(o:0<=G_val f.WF f.k Az):
  ufJ f < ∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:=by
 have g (i:I):
   (if i∈Az then 2*ucC f i else 2*ufg f i) =
    (if i∈Az then 15942 else 0)+(if i∈regular f then 868 else 0) +
    (if i∈three f then 3584 else 0):=by
  have s:=l i;have c (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  by_cases a:i∈Az
  .interval_cases hki:f.k i
   .have b:=c (by decide);simp[a,hki,b,three,ucC]
   .have b:=c (by decide);simp[a,hki,b,three,ucC]
   .by_cases hr:i∈regular f<;>simp[a,hki,hr,three,ucC]
   .have b:=c (by decide);simp[a,hki,b,three,ucC]
  .have nt:i ∉ three f:=fun ht=> a (d ht)
   by_cases hr:i∈regular f<;>simp[a,hr,nt,ufg]
 have j:((∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ) =
   15942*(Az.card:ℤ)+868*((regular f).card:ℤ)+3584*((three f).card:ℤ):=by
  simp only[g,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,
   Finset.sum_const,smul_eq_mul];push_cast;ring
 have n:(ufJ f:ℤ) =
   15942*A6430-1+868*((regular f).card:ℤ)+3584*((three f).card:ℤ):=by
  unfold ufJ A6430;omega
 apply Int.ofNat_lt.mp;rw[j,n]
 have a:(1476660:ℤ)<=(Az.card:ℤ):=by exact_mod_cast m
 have e:(A6430:ℤ)=1476660:=rfl;rw[e];omega
private lemma usE (a b n₃:ℕ)(d:5242874<=a)(c:a<=5671510)(e:2097152-245000-289412<=b):
  let W:=15942*1476660+868*b+0*235680+3584*n₃-0*(a-5242874)-1
  1048575*23743<=W/\1048575*23738<=W-a/\a<=W:=by
 dsimp only;omega
private lemma usF (a c n₃ b:ℕ)(f:5242874<=a)(e:a<=5671510)(d:n₃<=96471)(g:b+868*c <=
   (15942*1476660+868*c+0*235680+3584*n₃-0*(a-5242874)-1) +
    4263*(a-1048574)):
  b<=43594241951:=by
 omega
lemma usB {u₀ u₁:I->K} {q:ℕ}(d:q=1\/q=2)(f:Model u₀ u₁ q)(y:5242874<=f.WF)(x:f.WF<=5671510)(height:mixed q f.F<=42*q)(g: ∀ i,f.k i<=3)(h3:count f.k 3<=f.WF-5242874)(aR:count f.k 0+count f.k 1<=245000+2*count f.k 3)(ao:(Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f).card +
   3*(three f).card<=289412)(ai:(three f).card<=96471)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(deg: ∀ z∈S,(P z).natDegree<=wY)(aP: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)(aF: ∀ z∈S,A6430<=(Az z).card)(an: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)(ac: ∀ z∈S,three f ⊆ Az z)(aq: ∀ z∈S,0<=G_val f.WF f.k (Az z))(ap: ∀ z∈S,G_val f.WF f.k (Az z)<=83300):
  uj2 u₀ u₁ q S P Az \/
   (1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=317877000+1210*count f.k 3):=by
 let c:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
 have t:(three f).card=count f.k 3:=rfl
 have ag:count f.k 0+count f.k 1+count f.k 3+(regular f).card+c.card=2097152:=by
  have hp: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
   intro i;have hk:=g i
   have e (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   .simp[e (by decide)]
   .simp[e (by decide)]
   .by_cases hr:i∈regular f<;>simp[hr]
   .simp[e (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=> hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at hs
  have aE:(Finset.univ.filter fun i:I=> i∈regular f)=regular f:=by ext i;simp
  rw[aE] at hs;exact hs
 by_cases p:ulO q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) c.card
 .left
  let H:=mixed q f.F;let T:=425544751*q;let W:=ufJ f
  have n:(W:ℤ) =
    15942*A6430-1+868*((regular f).card:ℤ) +
    0*(235680-((f.WF-5242874:ℕ):ℤ))+3584*(count f.k 3:ℤ):=by
   dsimp only[W,ufJ,A6430];rw[t];omega
  have ae:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have aI:0<ueB q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c.card:=by
   have he:=unk q d false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c.card ag;rw[ite_eq_right Bool.false_ne_true,<- n,zero_mul,ae] at he;exact he.symm ▸ p.1
  have aJ:0<ueB q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c.card:=by
   have he:=unk q d true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c.card ag;rw[ite_eq_left rfl,<- n,ae] at he;exact he.symm ▸ p.2
  have v:0<ueB q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c.card:=
   usC q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c.card
    (by rcases d with rfl | rfl<;>decide) height aI aJ
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have aQ:c.card+3*count f.k 3<=289412:=by rw[<- t];exact ao
  have am:2097152-245000-289412<=(regular f).card:=by omega
  obtain ⟨hsr,hcr,hWle⟩:=usE f.WF (regular f).card (three f).card y x am;have aN:q*23743<=T+1:=by rcases d with rfl | rfl<;>decide
  have aM:q*23738<=T-H+1:=by rcases d with rfl | rfl<;>omega
  have aC (i:I):
    uc6 q T H (ucC f i) (f.k i) =
     (Fintype.card (Seeds (ucC f i) 4263 q T):ℤ) -
      Fintype.card (Seeds (ucC f i-f.k i) 4262 q (T-H)):=by
   have hd:ucC f i<=9763:=by unfold ucC;split_ifs<;>omega
   have aK:q*(4263+2*ucC f i)<=T+1:=by rcases d with rfl | rfl<;>omega
   have aL:q*(4262+2*(ucC f i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (ucC f i) (f.k i);rcases d with rfl | rfl<;>omega
   have a:=udb (ucC f i) 4263 q T aK;have b:=udb (ucC f i-f.k i) 4262 q (T-H) aL;unfold uc6;zify [hT] at a b;linarith only[a,b]
  have aD:=(uki wY W 4263 q T 23743 (by decide) hsr).1
  have ax:=(uki wY (W-f.WF) 4262 q (T-H) 23738 (by decide) hcr).2
  have aO:=un8 W q T hsr aN;have aa:=un5 W f.WF q T H hWle hT hcr aM;let R:=↥(regular f);have ad:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have ak (r:R):ucC f r.val=8405:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1;simp[ucC,hr,r.property]
  have aj:
    (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 4263 434 23743 (T+4263*H))) =
     (regular f).card*(feeRows 8405 4263 434 23743*(T+4263*H+1)):=by
   exact uAE9 8405 4263 434 23743 (T+4263*H) (by decide)
    (by decide) _ (fun r:R=> ucC f r.val) ad ak
  have az:
    (∑ i:I,Fintype.card (Seeds (ucC f i) 4263 q T)) +
     (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 4263 434 23743 (T+4263*H))) +
     Fintype.card (TotalSlots wY (W-wdeg wY f.F) 4262 q (T-mixed q f.F) (23743-5)) <
    Fintype.card (TotalSlots wY W 4263 q T 23743) +
     (∑ i:I,Fintype.card (Seeds (ucC f i-f.k i) 4262 q (T-H))):=by
   rw[aj,f.fw]
   have ah:
     (linearDimension wY (W-f.WF) 4262 q (T-H) 23738 2:ℤ) +
      2*((∑ i:I,uc6 q T H (ucC f i) (f.k i)) +
      ((regular f).card:ℤ)*(feeRows 8405 4263 434 23743:ℤ)*((T:ℤ)+4263*H+1)) <
     (linearDimension wY W 4263 q T 23743 1:ℤ):=by
    rw[un7 f T H g]
    change (linearDimension 1048575 (W-f.WF) 4262 q (T-H) 23738 2:ℤ)+_ <
     (linearDimension 1048575 W 4263 q T 23743 1:ℤ)
    rw[aO,aa];unfold ueB at v;dsimp only[T,H,W,c] at v ⊢;linarith only[v]
   simp only[aC,Finset.sum_sub_distrib,<- Nat.cast_sum] at ah
   have aw:(((regular f).card*(feeRows 8405 4263 434 23743*(T+4263*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(feeRows 8405 4263 434 23743:ℤ)*((T:ℤ)+4263*H+1):=by
    push_cast;ring
   have h1:2*(Fintype.card (TotalSlots wY (W-f.WF) 4262 q (T-H) 23738):ℤ)<=
     (linearDimension wY (W-f.WF) 4262 q (T-H) 23738 2:ℤ):=by exact_mod_cast ax
   have h2:(linearDimension wY W 4263 q T 23743 1:ℤ)<=
     2*(Fintype.card (TotalSlots wY W 4263 q T 23743):ℤ):=by exact_mod_cast aD
   zify at *;linarith only[ah,aw,h1,h2]
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=usG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=4263) (q:=q) (T:=T) (H:=H) (J:=23743)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (ucC f) (ufg f)
   (Subtype.val:R->I) (fun _=> 434) (regular f) 434
   (fun i hi=> ⟨⟨i,hi⟩,rfl,rfl⟩)
   (fun i hi=> by
    by_cases hr:i∈regular f
    .exact ⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
    .exact (hi (by simp[ufg,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=> (Finset.mem_filter.mp r.property).2.1)
   (fun r=> (Finset.mem_filter.mp r.property).2.2) az
  have al:E.card<=2097152*(42*q):=by
   have aB:Fintype.card R<=2097152:=by
    rw[ad];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
   exact exc.trans (Nat.mul_le_mul aB height)
  have au: ∀ j a,((Q.coeff j).coeff a).natDegree<=425723797*q:=by
   intro j a;have:T+4263*H<=425723797*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have av:ubm Q wY<=43594241951:=by
   have h1:ubm Q wY+868*(regular f).card <=
     W+4263*(f.WF-1048574):=by simpa only[show wY-1=1048574 by decide] using wt
   exact usF f.WF (regular f).card (three f).card (ubm Q wY) y x ai h1
  have ar: ∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (aP z hz)
    (fun i=> by rw[udz];exact an z hz i)
    (un6 f g y x (Az z) (aF z hz) (ac z hz) (aq z hz))
  have aA: ∀ z∈S,(ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(7971:ℤ)*((Az z).card-(A6430:ℤ))<=355107900:=by
   intro z hz
   have ay (i:I):
     (15942:ℤ)+4263*ucU.charge (f.k i) +
      (if i∈three f then (3584:ℤ) else 0) <=
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have o:=ord i;have hk:=g i
    have e (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
    unfold resultantOrder ucC at o;unfold ucU.charge
    rw[min_eq_left hk]
    interval_cases h:f.k i
    .have m:=e (by decide);simp[h,m,three] at o ⊢;omega
    .have m:=e (by decide);simp[h,m,three] at o ⊢;omega
    .by_cases hr:i∈regular f<;>simp[h,hr,three] at o ⊢<;>omega
    .have m:=e (by decide);simp[h,m,three] at o ⊢;omega
   have l:=Finset.sum_le_sum (fun i (_:i∈Az z)=> ay i)
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (ac z hz),
    Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at l
   simp only[nsmul_eq_mul] at l;have aG:=urQ f g (Az z);have ab:=ap z hz;rw[<- aG] at ab;have aH:wY-1<=f.WF:=f.lower
   have af:(ubm Q wY:ℤ)+868*((regular f).card:ℤ) <=
     (15942*A6430-1+868*((regular f).card:ℤ) +
      0*(235680-((f.WF-5242874:ℕ):ℤ))+3584*((three f).card:ℤ)) +
     4263*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub aH] at this
    rw[n,<- t,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   have aa:(∑ i∈Az z,ucU.charge (f.k i)) = ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
    Finset.sum_congr rfl fun i _=>by unfold ucU.charge;rw[min_eq_left (g i)]
   rw[aa] at l
   push_cast at l ab ⊢
   change _<=(355107900:ℤ);dsimp only[A6430] at af ⊢;linarith only[af,l,ab]
  exact ⟨Q,E,qn,qd.trans (by decide),al,au,av,ar,aA⟩
 .right
  exact usD q d (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) c.card h3 ai p
end uAZF
end ProximityPrize.SubmissionBinaryLower.ueX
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
set_option maxRecDepth 16500
private lemma kSize9 {R:Type} [Fintype R](m s b J T:ℕ)(e:2*m<=J+s)(d:b<=m)(n:ℕ)(g:R->ℕ)(a:Fintype.card R=n)(c: ∀j,g j=m):
  (∑j,Fintype.card (ubo.Tests (g j) s b J T)) =
  n*(feeRows m s b J*(T+1)):=by
 simp only[c,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,a,
  ubo.card_tests m s b J T e d]
 rfl
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
namespace uAZK9
private lemma uow:
  affineMoments 1048575 4286 22825 4287 =
   ![9191328,26262687872,0,0x61d603dbeec740,0x4cc9644f614bc9af0,0,0,0]:=
 uel' (by decide +kernel)
private lemma uox:
  affineMoments 1048575 4286 22825 22825 =
   ![88654465,1103425246110,0,0x100e93259d0e024e,0x3c42734b2b859e6cd81,0,0,0]:=udB_m uow (by decide +kernel)
private lemma uoy:
  moments 1048575 4286 22825 =
   (88654465,1103425246110,0x100e93259d0e024e,0x3c42734b2b859e6cd81):=by
 rw[uj1,uox];rfl
private lemma uot:
  affineMoments 1048575 4285 22820 4286 =
   ![9187041,26244313790,0,0x61c47e017353e3,0x4cb70e5f635e72bea,0,0,0]:=
 uel' (by decide +kernel)
private lemma uou:
  affineMoments 1048575 4285 22820 22820 =
   ![88614498,1102684929416,0,0x100bd1206f4718ce,0x3c34b817f0c11f9404f,0,0,0]:=udB_m uot (by decide +kernel)
private lemma uov:
  moments 1048575 4285 22820 =
   (88614498,1102684929416,0x100bd1206f4718ce,0x3c34b817f0c11f9404f):=by
 rw[uj1,uou];rfl
private lemma uym:
  rankKerD 7644 4286=193392531361/\localMoment 7644 4286=0x495b083cc70e9:=
 ubt.ubs' (by decide +kernel)
private lemma uyn:
  rankKerD 7644 4285=193357672410/\localMoment 7644 4285=0x49568203139cd:=
 ubt.ubs' (by decide +kernel)
private lemma uyo:
  rankKerD 7643 4285=193301338441/\localMoment 7643 4285=0x494f388f521ae:=
 ubt.ubs' (by decide +kernel)
private lemma uyp:
  rankKerD 7642 4285=193245013043/\localMoment 7642 4285=0x4947ef9883001:=
 ubt.ubs' (by decide +kernel)
private lemma uyq:
  rankKerD 8079 4286=218715571336/\localMoment 8079 4286=0x5675de7334700:=
 ubt.ubs' (by decide +kernel)
private lemma uyr:
  rankKerD 8077 4285=218555620718/\localMoment 8077 4285=0x566048bcf7044:=
 ubt.ubs' (by decide +kernel)
private lemma uyk:
  rankKerD 9372 4286=303563468737/\localMoment 9372 4286=0x8685786a1c269:=
 ubt.ubs' (by decide +kernel)
private lemma uyl:
  rankKerD 9369 4285=303293202360/\localMoment 9369 4285=0x865c701798390:=
 ubt.ubs' (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1364,11114769200,246,111,427974,14014904548,(if q=1 then 25127576596 else 43248830981),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 7644 39968 42722485551 357023800 q (423445596*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
noncomputable def ufJ {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q):ℕ:=
 15288*A6430+870*(regular f).card+0*235680+3456*(three f).card -
  0*(f.WF-5242874)-1
noncomputable def ucC {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ:=
 if f.k i=0 then 7644
 else if f.k i=1 then 7644
 else if f.k i=2 then (if i∈regular f then 8079 else 7644)
 else 9372
noncomputable def ufg {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ:=
 if i∈regular f then 435 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (rankKerD m 4286:ℤ)*(T+1)-q*localMoment m 4286 -
  ((rankKerD (m-k) 4285:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 4285)
def uhE (q T H:ℕ)(n₀ n₁ n₃ a b:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 7644 0 +
 (n₁:ℤ)*uc6 q T H 7644 1 +
 (b:ℤ)*uc6 q T H 7644 2 +
 (a:ℤ)*uc6 q T H 8079 2 +
 (n₃:ℤ)*uc6 q T H 9372 3
def ueB (q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ a b:ℕ):ℤ:=
 let T:=423265584*q
 ((W+1)*(((T:ℤ)+1)*88654465-q*1103425246110) -
  (((T:ℤ)+1)*0x100e93259d0e024e-q*0x3c42734b2b859e6cd81)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*88614498-q*1102684929416) -
  (((T:ℤ)-H+1)*0x100bd1206f4718ce-q*0x3c34b817f0c11f9404f)) -
 2*(uhE q T H n₀ n₁ n₃ a b +
  (a:ℤ)*(feeRows 8079 4286 435 22824:ℤ)*((T:ℤ)+4286*H+1))
def ug6 (q:ℕ)(upper:Bool)(t n₀ n₁ n₃ a:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -0x2862d49a68a3a30fe84+0x853fd705cf853a*t+95367965057043314*n₀+0xa9652adf6f2e2e*n₁-0xa1744b3afbf0d8*n₃+302051058460*a
  else
   -0x2862d73484c9b60e044+0x853fd627f93926*t+95368627034024546*n₀+0xa965c61a63b4b2*n₁-0xa170646532f8c0*n₃+973491426520*a
 else
  if upper=false then
   -0x50c5a9333788b3ed17a+75012729212429330*t+0x2a5a15152ec7f96*n₀+95361011638825520*n₁-90890675315378938*n₃+604102116920*a
  else
   -0x50c5ae676fd4d9e94fa+75012721768811498*t+0x2a5a28594babd76*n₀+95362345056894776*n₁-90882095387220682*n₃+1946982853040*a
lemma unk (q:ℕ)(c:q=1\/q=2)(upper:Bool)(t:ℤ)(n₀ n₁ n₃ a b:ℕ)(d:n₀+n₁+n₃+a+b=2097152):
  ueB q (15288*A6430-1+870*(a:ℤ)+0*(235680-t)+3456*(n₃:ℤ))
   (t+5242874) ((if upper then 42 else 0)*q) n₀ n₁ n₃ a b =
  ug6 q upper t n₀ n₁ n₃ b:=by
 have part:(a:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-b:=by omega
 rcases c with rfl | rfl<;>cases upper <;>
  norm_num[ueB,ug6,uhE,uc6,feeRows,A6430,
   uym.1,uym.2,uyn.1,uyn.2,
   uyo.1,uyo.2,uyp.1,uyp.2,
   uyq.1,uyq.2,uyr.1,uyr.2,
   uyk.1,uyk.2,uyl.1,uyl.2,part] <;>
  ring
private lemma usC (q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ b c:ℕ)(g:0<q)(f:H<=42*q)(p0:0<ueB q W WF 0 n₀ n₁ n₃ b c)(p1:0<ueB q W WF (42*q) n₀ n₁ n₃ b c):
  0<ueB q W WF H n₀ n₁ n₃ b c:=by
 have d:(42*(q:ℤ))*ueB q W WF H n₀ n₁ n₃ b c =
   ((42*(q:ℤ))-H)*ueB q W WF 0 n₀ n₁ n₃ b c +
   (H:ℤ)*ueB q W WF (42*q) n₀ n₁ n₃ b c:=by
  unfold ueB uhE uc6
  push_cast;ring
 by_contra! hle
 have e:42*(q:ℤ)*ueB q W WF H n₀ n₁ n₃ b c<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0<=(H:ℤ):=Int.natCast_nonneg H;have h2:0<=42*(q:ℤ)-H:=by omega
 rcases (show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with a | a
 .have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 .have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
def ulO (q:ℕ)(t n₀ n₁ n₃ a:ℤ):Prop:=
 0<ug6 q false t n₀ n₁ n₃ a /\
 0<ug6 q true t n₀ n₁ n₃ a
lemma usD (q:ℕ)(c:q=1\/q=2)(t n₀ n₁ n₃ b:ℕ)(h3:n₃<=t)(d:n₃<=96471)(a: ¬ulO q t n₀ n₁ n₃ b):
  10000*t+12712*(2*n₀+n₁)<=3178094000+12117*n₃:=by
 unfold ulO at a
 push Not at a
 by_cases h0:0<ug6 q false t n₀ n₁ n₃ b
 .have h1:=a h0
  rcases c with rfl | rfl<;>unfold ug6 at h1<;>omega
 .have h1:ug6 q false t n₀ n₁ n₃ b<=0:=le_of_not_gt h0
  rcases c with rfl | rfl<;>unfold ug6 at h1<;>omega
def uj2 (u₀ u₁:I->K)(q:ℕ)(S:Finset K)(P:K->K[X])(Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=39968 /\
  E.card<=2097152*(42*q) /\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=423445596*q) /\
  ubm Q wY<=42722485551 /\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0) /\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(7644:ℤ)*((Az z).card-(A6430:ℤ))<=357023800)
private lemma un8 (W q T:ℕ)(h:1048575*22824<=W)(r:q*22824<=T+1):
  (linearDimension 1048575 W 4286 q T 22824 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*88654465-q*1103425246110) -
    (((T:ℤ)+1)*0x100e93259d0e024e-q*0x3c42734b2b859e6cd81):=by have a:=ulF 1048575 W 4286 q T 22824 1 (by decide) (by decide) h r;dsimp only at a;rw[uoy] at a;dsimp only at a;zify at a;linear_combination a
private lemma un5 (W WF q T H:ℕ)(c:WF<=W)(b:H<=T)(h:1048575*22819<=W-WF)(r:q*22819<=T-H+1):
  (linearDimension 1048575 (W-WF) 4285 q (T-H) 22819 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*88614498-q*1102684929416) -
    (((T:ℤ)-H+1)*0x100bd1206f4718ce-q*0x3c34b817f0c11f9404f):=by have a:=ulF 1048575 (W-WF) 4285 q (T-H) 22819 2 (by decide) (by decide) h r;dsimp only at a;rw[uov] at a;dsimp only at a;zify [c,b] at a;linear_combination a
private lemma usG
  {d:Type} [Field d] [CharP d 2]
  {c l:Type*} [Fintype c] [DecidableEq c] [Fintype l]
  {w W WF s q T H J:ℕ}(hw:1<w)(hs:1<=s)(hH:H<=T)(x:c ↪ d)(y:c->d[X])(hy: ∀ i,(y i).natDegree<=q)(k m b:c->ℕ)(f:l->c)(g:l->ℕ)(R₀:Finset c)(extra:ℕ)(aj: ∀ i∈R₀,∃ r,f r=i/\g r=extra)(marks: ∀ i,b i≠0 -> ∃ r,f r=i/\g r=b i)(h:KerDIdx w WF 1->d[X])(F:ContactPoly (Polynomial d))(ab:F = ∑ e,cC (h e)*ucS e.1)(height:mixed q F<=H)(aa:Irreducible F)(p:F.natDegree=1)(ac:contactDeriv F=0)(af:wdeg w F<=WF)(ap:w-1<=WF)(ak:Irreducible (liftCRat F))(al:totalDegree F=5)(o:(F.coeff 1).natDegree=4)(t: ∀ j,(F.coeff j).natDegree<=5)(ad: ∀ i,twOrdGE (localized (x i) (y i) h) (k i))(ae: ∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) h) a b≠0)(am: ∀ r,k (f r)=2)(an: ∀ r,evalXAt (F.coeff 1) (x (f r))≠0)(ag:(∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (f r)) s (g r) J (T+s*H))) +
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:BiPoly (Polynomial d))(E:Finset d),Q≠0/\Q.natDegree<=J+4*s /\
   E.card<=Fintype.card l*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H) /\
   ubm Q w+2*extra*R₀.card<=W+s*(WF-(w-1)) /\
   (∀ i,resultantOrder (m i) (k i) s<=lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0)) /\
   ∀ z ∉ E,∀ (P:d[X])(Az:Finset c),P.natDegree<=w->evalContact (ubu F z) P=0 ->
    (∀ i,i∈Az↔P.eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈Az then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 let JB:=W/(w-1)
 have ai:Fintype.card (ExceptionalRows Empty s JB T H Empty.elim)=0:=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
 have ah:Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
 have ao:
   (∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (f r)) s (g r) J (T+s*H))) +
    Fintype.card (ExceptionalRows Empty s JB T H Empty.elim) +
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H))) +
    Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim):=by
  rw[ai,ah,add_zero,add_zero];exact ag
 obtain ⟨u,v,n,td,pr,re,_⟩:=interpolate hw hs hH (le_refl JB) x y hy k m f
  (Empty.elim:Empty->c) g Empty.elim h F ab height aa p ac ak al t ad ae
  Empty.elim Empty.elim Empty.elim (fun x=> x.elim) (fun x=> x.elim)
  (fun x=> x.elim) (fun x=> x.elim) ao
 have deg:=udj.uq4 F (source q T u) s J (t 0) o.le td
 exact urR hw hs x y f (Empty.elim:Empty->c)
  R₀ extra k m b g Empty.elim Empty.elim aj (fun i hi=> Or.inl (marks i hi))
  h F ab height aa p ac af ap o ad am an
  u v n deg pr re Empty.elim (fun x=> x.elim) (fun x=> x.elim)
private lemma un7 {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(T H:ℕ)(l: ∀ i,f.k i<=3):
  (∑ i:I,uc6 q T H (ucC f i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card
    (Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f).card:=by
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let d:=Finset.univ.filter fun i:I=> f.k i=1
 let a:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
 let b:=regular f;let e:=Finset.univ.filter fun i:I=> f.k i=3
 have j: ∀ i:I,
   uc6 q T H (ucC f i) (f.k i) =
    (if i∈s0 then uc6 q T H 7644 0 else 0) +
    (if i∈d then uc6 q T H 7644 1 else 0) +
    (if i∈a then uc6 q T H 7644 2 else 0) +
    (if i∈b then uc6 q T H 8079 2 else 0) +
    (if i∈e then uc6 q T H 9372 3 else 0):=by
  intro i;have m:=l i
  have g (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  .have c:=g (by decide);simp[s0,d,a,b,e,hki,c,ucC]
  .have c:=g (by decide);simp[s0,d,a,b,e,hki,c,ucC]
  .by_cases hr:i∈regular f<;>simp[s0,d,a,b,e,hki,hr,ucC]
  .have c:=g (by decide);simp[s0,d,a,b,e,hki,c,ucC]
 simp only[j,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private lemma urQ {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(b: ∀ i,f.k i<=3)(Az:Finset I):
  (f.WF:ℤ)-1048574 - ∑ i∈Az,(2*(f.k i:ℤ)-1)=G_val f.WF f.k Az:=by
 have a:(∑ i∈Az,(2*(f.k i:ℤ)-1)) =
   (((Az.filter fun i=> f.k i=1).card+3*(Az.filter fun i=> f.k i=2).card +
    5*(Az.filter fun i=> 3<=f.k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> f.k i=0).card:ℤ):=by
  have c (i:I):(2*(f.k i:ℤ)-1)=(if f.k i=1 then (1:ℤ) else 0) +
    (if f.k i=2 then 3 else 0)+(if 3<=f.k i then 5 else 0) -
    (if f.k i=0 then 1 else 0):=by
   have d:=b i;interval_cases f.k i<;>norm_num
  simp only[c,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold G_val;rw[a,show ((wY-1:ℕ):ℤ)=1048574 by decide];ring
private lemma un6 {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(l: ∀ i,f.k i<=3)(r:5242874<=f.WF)(p:f.WF<=5671510)(Az:Finset I)(m:A6430<=Az.card)(d:three f ⊆ Az)(o:0<=G_val f.WF f.k Az):
  ufJ f < ∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:=by
 have g (i:I):
   (if i∈Az then 2*ucC f i else 2*ufg f i) =
    (if i∈Az then 15288 else 0)+(if i∈regular f then 870 else 0) +
    (if i∈three f then 3456 else 0):=by
  have s:=l i;have c (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  by_cases a:i∈Az
  .interval_cases hki:f.k i
   .have b:=c (by decide);simp[a,hki,b,three,ucC]
   .have b:=c (by decide);simp[a,hki,b,three,ucC]
   .by_cases hr:i∈regular f<;>simp[a,hki,hr,three,ucC]
   .have b:=c (by decide);simp[a,hki,b,three,ucC]
  .have nt:i ∉ three f:=fun ht=> a (d ht)
   by_cases hr:i∈regular f<;>simp[a,hr,nt,ufg]
 have j:((∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ) =
   15288*(Az.card:ℤ)+870*((regular f).card:ℤ)+3456*((three f).card:ℤ):=by
  simp only[g,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,
   Finset.sum_const,smul_eq_mul];push_cast;ring
 have n:(ufJ f:ℤ) =
   15288*A6430-1+870*((regular f).card:ℤ)+3456*((three f).card:ℤ):=by
  unfold ufJ A6430;omega
 apply Int.ofNat_lt.mp;rw[j,n]
 have a:(1476660:ℤ)<=(Az.card:ℤ):=by exact_mod_cast m
 have e:(A6430:ℤ)=1476660:=rfl;rw[e];omega
private lemma usE (a b n₃:ℕ)(d:5242874<=a)(c:a<=5671510)(e:2097152-245000-289412<=b):
  let W:=15288*1476660+870*b+0*235680+3456*n₃-0*(a-5242874)-1
  1048575*22824<=W/\1048575*22819<=W-a/\a<=W:=by
 dsimp only;omega
private lemma usF (a c n₃ b:ℕ)(f:5242874<=a)(e:a<=5671510)(d:n₃<=96471)(g:b+870*c <=
   (15288*1476660+870*c+0*235680+3456*n₃-0*(a-5242874)-1) +
    4286*(a-1048574)):
  b<=42722485551:=by
 omega
lemma usB {u₀ u₁:I->K} {q:ℕ}(d:q=1\/q=2)(f:Model u₀ u₁ q)(y:5242874<=f.WF)(x:f.WF<=5671510)(height:mixed q f.F<=42*q)(g: ∀ i,f.k i<=3)(h3:count f.k 3<=f.WF-5242874)(aR:count f.k 0+count f.k 1<=245000+2*count f.k 3)(ao:(Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f).card +
   3*(three f).card<=289412)(ai:(three f).card<=96471)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(deg: ∀ z∈S,(P z).natDegree<=wY)(aP: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)(aF: ∀ z∈S,A6430<=(Az z).card)(an: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)(ac: ∀ z∈S,three f ⊆ Az z)(aq: ∀ z∈S,0<=G_val f.WF f.k (Az z))(ap: ∀ z∈S,G_val f.WF f.k (Az z)<=83300):
  uj2 u₀ u₁ q S P Az \/
   (10000*(f.WF-5242874)+12712*(2*count f.k 0+count f.k 1)<=3178094000+12117*count f.k 3):=by
 let c:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
 have t:(three f).card=count f.k 3:=rfl
 have ag:count f.k 0+count f.k 1+count f.k 3+(regular f).card+c.card=2097152:=by
  have hp: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
   intro i;have hk:=g i
   have e (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   .simp[e (by decide)]
   .simp[e (by decide)]
   .by_cases hr:i∈regular f<;>simp[hr]
   .simp[e (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=> hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at hs
  have aE:(Finset.univ.filter fun i:I=> i∈regular f)=regular f:=by ext i;simp
  rw[aE] at hs;exact hs
 by_cases p:ulO q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) c.card
 .left
  let H:=mixed q f.F;let T:=423265584*q;let W:=ufJ f
  have n:(W:ℤ) =
    15288*A6430-1+870*((regular f).card:ℤ) +
    0*(235680-((f.WF-5242874:ℕ):ℤ))+3456*(count f.k 3:ℤ):=by
   dsimp only[W,ufJ,A6430];rw[t];omega
  have ae:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have aI:0<ueB q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c.card:=by
   have he:=unk q d false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c.card ag;rw[ite_eq_right Bool.false_ne_true,<- n,zero_mul,ae] at he;exact he.symm ▸ p.1
  have aJ:0<ueB q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c.card:=by
   have he:=unk q d true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c.card ag;rw[ite_eq_left rfl,<- n,ae] at he;exact he.symm ▸ p.2
  have v:0<ueB q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c.card:=
   usC q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c.card
    (by rcases d with rfl | rfl<;>decide) height aI aJ
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have aQ:c.card+3*count f.k 3<=289412:=by rw[<- t];exact ao
  have am:2097152-245000-289412<=(regular f).card:=by omega
  obtain ⟨hsr,hcr,hWle⟩:=usE f.WF (regular f).card (three f).card y x am;have aN:q*22824<=T+1:=by rcases d with rfl | rfl<;>decide
  have aM:q*22819<=T-H+1:=by rcases d with rfl | rfl<;>omega
  have aC (i:I):
    uc6 q T H (ucC f i) (f.k i) =
     (Fintype.card (Seeds (ucC f i) 4286 q T):ℤ) -
      Fintype.card (Seeds (ucC f i-f.k i) 4285 q (T-H)):=by
   have hd:ucC f i<=9372:=by unfold ucC;split_ifs<;>omega
   have aK:q*(4286+2*ucC f i)<=T+1:=by rcases d with rfl | rfl<;>omega
   have aL:q*(4285+2*(ucC f i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (ucC f i) (f.k i);rcases d with rfl | rfl<;>omega
   have a:=udb (ucC f i) 4286 q T aK;have b:=udb (ucC f i-f.k i) 4285 q (T-H) aL;unfold uc6;zify [hT] at a b;linarith only[a,b]
  have aD:=(uki wY W 4286 q T 22824 (by decide) hsr).1
  have ax:=(uki wY (W-f.WF) 4285 q (T-H) 22819 (by decide) hcr).2
  have aO:=un8 W q T hsr aN;have aa:=un5 W f.WF q T H hWle hT hcr aM;let R:=↥(regular f);have ad:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have ak (r:R):ucC f r.val=8079:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1;simp[ucC,hr,r.property]
  have aj:
    (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 4286 435 22824 (T+4286*H))) =
     (regular f).card*(feeRows 8079 4286 435 22824*(T+4286*H+1)):=by
   exact kSize9 8079 4286 435 22824 (T+4286*H) (by decide)
    (by decide) _ (fun r:R=> ucC f r.val) ad ak
  have az:
    (∑ i:I,Fintype.card (Seeds (ucC f i) 4286 q T)) +
     (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 4286 435 22824 (T+4286*H))) +
     Fintype.card (TotalSlots wY (W-wdeg wY f.F) 4285 q (T-mixed q f.F) (22824-5)) <
    Fintype.card (TotalSlots wY W 4286 q T 22824) +
     (∑ i:I,Fintype.card (Seeds (ucC f i-f.k i) 4285 q (T-H))):=by
   rw[aj,f.fw]
   have ah:
     (linearDimension wY (W-f.WF) 4285 q (T-H) 22819 2:ℤ) +
      2*((∑ i:I,uc6 q T H (ucC f i) (f.k i)) +
      ((regular f).card:ℤ)*(feeRows 8079 4286 435 22824:ℤ)*((T:ℤ)+4286*H+1)) <
     (linearDimension wY W 4286 q T 22824 1:ℤ):=by
    rw[un7 f T H g]
    change (linearDimension 1048575 (W-f.WF) 4285 q (T-H) 22819 2:ℤ)+_ <
     (linearDimension 1048575 W 4286 q T 22824 1:ℤ)
    rw[aO,aa];unfold ueB at v;dsimp only[T,H,W,c] at v ⊢;linarith only[v]
   simp only[aC,Finset.sum_sub_distrib,<- Nat.cast_sum] at ah
   have aw:(((regular f).card*(feeRows 8079 4286 435 22824*(T+4286*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(feeRows 8079 4286 435 22824:ℤ)*((T:ℤ)+4286*H+1):=by
    push_cast;ring
   have h1:2*(Fintype.card (TotalSlots wY (W-f.WF) 4285 q (T-H) 22819):ℤ)<=
     (linearDimension wY (W-f.WF) 4285 q (T-H) 22819 2:ℤ):=by exact_mod_cast ax
   have h2:(linearDimension wY W 4286 q T 22824 1:ℤ)<=
     2*(Fintype.card (TotalSlots wY W 4286 q T 22824):ℤ):=by exact_mod_cast aD
   zify at *;linarith only[ah,aw,h1,h2]
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=usG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=4286) (q:=q) (T:=T) (H:=H) (J:=22824)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (ucC f) (ufg f)
   (Subtype.val:R->I) (fun _=> 435) (regular f) 435
   (fun i hi=> ⟨⟨i,hi⟩,rfl,rfl⟩)
   (fun i hi=> by
    by_cases hr:i∈regular f
    .exact ⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
    .exact (hi (by simp[ufg,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=> (Finset.mem_filter.mp r.property).2.1)
   (fun r=> (Finset.mem_filter.mp r.property).2.2) az
  have al:E.card<=2097152*(42*q):=by
   have aB:Fintype.card R<=2097152:=by
    rw[ad];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
   exact exc.trans (Nat.mul_le_mul aB height)
  have au: ∀ j a,((Q.coeff j).coeff a).natDegree<=423445596*q:=by
   intro j a;have:T+4286*H<=423445596*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have av:ubm Q wY<=42722485551:=by
   have h1:ubm Q wY+870*(regular f).card <=
     W+4286*(f.WF-1048574):=by simpa only[show wY-1=1048574 by decide] using wt
   exact usF f.WF (regular f).card (three f).card (ubm Q wY) y x ai h1
  have ar: ∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (aP z hz)
    (fun i=> by rw[udz];exact an z hz i)
    (un6 f g y x (Az z) (aF z hz) (ac z hz) (aq z hz))
  have aA: ∀ z∈S,(ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(7644:ℤ)*((Az z).card-(A6430:ℤ))<=357023800:=by
   intro z hz
   have ay (i:I):
     (15288:ℤ)+4286*ucU.charge (f.k i) +
      (if i∈three f then (3456:ℤ) else 0) <=
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have o:=ord i;have hk:=g i
    have e (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
    unfold resultantOrder ucC at o;unfold ucU.charge
    rw[min_eq_left hk]
    interval_cases h:f.k i
    .have m:=e (by decide);simp[h,m,three] at o ⊢;omega
    .have m:=e (by decide);simp[h,m,three] at o ⊢;omega
    .by_cases hr:i∈regular f<;>simp[h,hr,three] at o ⊢<;>omega
    .have m:=e (by decide);simp[h,m,three] at o ⊢;omega
   have l:=Finset.sum_le_sum (fun i (_:i∈Az z)=> ay i)
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (ac z hz),
    Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at l
   simp only[nsmul_eq_mul] at l;have aG:=urQ f g (Az z);have ab:=ap z hz;rw[<- aG] at ab;have aH:wY-1<=f.WF:=f.lower
   have af:(ubm Q wY:ℤ)+870*((regular f).card:ℤ) <=
     (15288*A6430-1+870*((regular f).card:ℤ) +
      0*(235680-((f.WF-5242874:ℕ):ℤ))+3456*((three f).card:ℤ)) +
     4286*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub aH] at this
    rw[n,<- t,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   have aa:(∑ i∈Az z,ucU.charge (f.k i)) = ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
    Finset.sum_congr rfl fun i _=>by unfold ucU.charge;rw[min_eq_left (g i)]
   rw[aa] at l
   push_cast at l ab ⊢
   change _<=(357023800:ℤ);dsimp only[A6430] at af ⊢;linarith only[af,l,ab]
  exact ⟨Q,E,qn,qd.trans (by decide),al,au,av,ar,aA⟩
 .right
  exact usD q d (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) c.card h3 ai p
