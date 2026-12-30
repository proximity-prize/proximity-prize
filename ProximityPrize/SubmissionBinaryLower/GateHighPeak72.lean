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
namespace uAYt
private lemma uow:
  affineMoments 1048575 3847 22612 3848 =
   ![7405476,18992577448,0,0x46c0b5186e6684,0x31d7d1936e06080d6,0,0,0]:=
 uel' (by decide +kernel)
private lemma uox:
  affineMoments 1048575 3847 22612 22612 =
   ![79599966,974089587594,0,0xe2cc333625966dc,0x349c3af1fdaa075e20c,0,0,0]:=udB_m uow (by decide +kernel)
private lemma uoy:
  moments 1048575 3847 22612 =
   (79599966,974089587594,0xe2cc333625966dc,0x349c3af1fdaa075e20c):=by
 rw[uj1,uox];rfl
private lemma uot:
  affineMoments 1048575 3846 22607 3847 =
   ![7401628,18977774192,0,0x46b29706413858,0x31ca8f353bb6fa9a2,0,0,0]:=
 uel' (by decide +kernel)
private lemma uou:
  affineMoments 1048575 3846 22607 22607 =
   ![79561968,973406515892,0,0xe2a37c60431e904,0x348fcd2a48fc9622bee,0,0,0]:=udB_m uot (by decide +kernel)
private lemma uov:
  moments 1048575 3846 22607 =
   (79561968,973406515892,0xe2a37c60431e904,0x348fcd2a48fc9622bee):=by
 rw[uj1,uou];rfl
private lemma uym:
  rankKerD 7483 3847=169573170042/\localMoment 7483 3847=0x3d9d7706c3ea2:=
 ubt.ubs' (by decide +kernel)
private lemma uyn:
  rankKerD 7483 3846=169538556590/\localMoment 7483 3846=0x3d9942f7eeeb2:=
 ubt.ubs' (by decide +kernel)
private lemma uyo:
  rankKerD 7482 3846=169488387652/\localMoment 7482 3846=0x3d92fe67d0e57:=
 ubt.ubs' (by decide +kernel)
private lemma uyp:
  rankKerD 7481 3846=169438226407/\localMoment 7481 3846=0x3d8cba457bde0:=
 ubt.ubs' (by decide +kernel)
private lemma uyq:
  rankKerD 7999 3847=196492484724/\localMoment 7999 3847=0x4b252a69f9d6a:=
 ubt.ubs' (by decide +kernel)
private lemma uyr:
  rankKerD 7997 3846=196343597737/\localMoment 7997 3846=0x4b11bd5c1057c:=
 ubt.ubs' (by decide +kernel)
private lemma uyk:
  rankKerD 9385 3847=278941687791/\localMoment 9385 3847=0x790ba96da87d2:=
 ubt.ubs' (by decide +kernel)
private lemma uyl:
  rankKerD 9382 3846=278687926502/\localMoment 9382 3846=0x78e5eec7d842f:=
 ubt.ubs' (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1169,10601060209,243,124,427961,12016972031,(if q=1 then 22615935088 else 39224509508),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 7483 37999 40251104035 320455100 q (471700623*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
noncomputable def ufJ {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q):ℕ:=
 14966*A6430+1032*(regular f).card+0*235680+3804*(three f).card -
  0*(f.WF-5242874)-1
noncomputable def ucC {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ:=
 if f.k i=0 then 7483
 else if f.k i=1 then 7483
 else if f.k i=2 then (if i∈regular f then 7999 else 7483)
 else 9385
noncomputable def ufg {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ:=
 if i∈regular f then 516 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (rankKerD m 3847:ℤ)*(T+1)-q*localMoment m 3847 -
  ((rankKerD (m-k) 3846:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 3846)
def uhE (q T H:ℕ)(n₀ n₁ n₃ a b:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 7483 0 +
 (n₁:ℤ)*uc6 q T H 7483 1 +
 (b:ℤ)*uc6 q T H 7483 2 +
 (a:ℤ)*uc6 q T H 7999 2 +
 (n₃:ℤ)*uc6 q T H 9385 3
def ueB (q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ a b:ℕ):ℤ:=
 let T:=471539049*q
 ((W+1)*(((T:ℤ)+1)*79599966-q*974089587594) -
  (((T:ℤ)+1)*0xe2cc333625966dc-q*0x349c3af1fdaa075e20c)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*79561968-q*973406515892) -
  (((T:ℤ)-H+1)*0xe2a37c60431e904-q*0x348fcd2a48fc9622bee)) -
 2*(uhE q T H n₀ n₁ n₃ a b +
  (a:ℤ)*(feeRows 7999 3847 516 22611:ℤ)*((T:ℤ)+3847*H+1))
def ug6 (q:ℕ)(upper:Bool)(t n₀ n₁ n₃ a:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -0x28894cfa7a9c881cfb6+0x85483d9f0088ac*t+94617811102273920*n₀+0xa8100d65e3266e*n₁-0x9bf29d94ca9b36*n₃+335402102872*a
  else
   -0x28898089d398e78d9be+0x85483cd7d3b94c*t+94618444377972444*n₀+0xa810a1d33ee692*n₁-0x9beed13cc2a1ba*n₃+977105536768*a
 else
  if upper=false then
   -0x511299f3840e4073b94+75031202721107048*t+0x2a04ccbac644d72*n₀+94610891534467106*n₁-87790759927398920*n₃+670804205744*a
  else
   -0x511301123606ff54fa4+75031196037901736*t+0x2a04df290bce82a*n₀+94612166514245738*n₁-87782407557140240*n₃+1954211073536*a
lemma unk (q:ℕ)(c:q=1\/q=2)(upper:Bool)(t:ℤ)(n₀ n₁ n₃ a b:ℕ)(d:n₀+n₁+n₃+a+b=2097152):
  ueB q (14966*A6430-1+1032*(a:ℤ)+0*(235680-t)+3804*(n₃:ℤ))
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
  1000*t+1240*(2*n₀+n₁)<=318920000+1170*n₃:=by
 unfold ulO at a
 push Not at a
 by_cases h0:0<ug6 q false t n₀ n₁ n₃ b
 .have h1:=a h0
  rcases c with rfl | rfl<;>unfold ug6 at h1<;>omega
 .have h1:ug6 q false t n₀ n₁ n₃ b<=0:=le_of_not_gt h0
  rcases c with rfl | rfl<;>unfold ug6 at h1<;>omega
def uj2 (u₀ u₁:I->K)(q:ℕ)(S:Finset K)(P:K->K[X])(Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=37999 /\
  E.card<=2097152*(42*q) /\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=471700623*q) /\
  ubm Q wY<=40251104035 /\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0) /\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(7483:ℤ)*((Az z).card-(A6430:ℤ))<=320455100)
private lemma un8 (W q T:ℕ)(h:1048575*22611<=W)(r:q*22611<=T+1):
  (linearDimension 1048575 W 3847 q T 22611 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*79599966-q*974089587594) -
    (((T:ℤ)+1)*0xe2cc333625966dc-q*0x349c3af1fdaa075e20c):=by have a:=ulF 1048575 W 3847 q T 22611 1 (by decide) (by decide) h r;dsimp only at a;rw[uoy] at a;dsimp only at a;zify at a;linear_combination a
private lemma un5 (W WF q T H:ℕ)(c:WF<=W)(b:H<=T)(h:1048575*22606<=W-WF)(r:q*22606<=T-H+1):
  (linearDimension 1048575 (W-WF) 3846 q (T-H) 22606 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*79561968-q*973406515892) -
    (((T:ℤ)-H+1)*0xe2a37c60431e904-q*0x348fcd2a48fc9622bee):=by have a:=ulF 1048575 (W-WF) 3846 q (T-H) 22606 2 (by decide) (by decide) h r;dsimp only at a;rw[uov] at a;dsimp only at a;zify [c,b] at a;linear_combination a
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
    (if i∈s0 then uc6 q T H 7483 0 else 0) +
    (if i∈d then uc6 q T H 7483 1 else 0) +
    (if i∈a then uc6 q T H 7483 2 else 0) +
    (if i∈b then uc6 q T H 7999 2 else 0) +
    (if i∈e then uc6 q T H 9385 3 else 0):=by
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
    (if i∈Az then 14966 else 0)+(if i∈regular f then 1032 else 0) +
    (if i∈three f then 3804 else 0):=by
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
   14966*(Az.card:ℤ)+1032*((regular f).card:ℤ)+3804*((three f).card:ℤ):=by
  simp only[g,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,
   Finset.sum_const,smul_eq_mul];push_cast;ring
 have n:(ufJ f:ℤ) =
   14966*A6430-1+1032*((regular f).card:ℤ)+3804*((three f).card:ℤ):=by
  unfold ufJ A6430;omega
 apply Int.ofNat_lt.mp;rw[j,n]
 have a:(1476660:ℤ)<=(Az.card:ℤ):=by exact_mod_cast m
 have e:(A6430:ℤ)=1476660:=rfl;rw[e];omega
private lemma usE (a b n₃:ℕ)(d:5242874<=a)(c:a<=5671510)(e:2097152-245000-289412<=b):
  let W:=14966*1476660+1032*b+0*235680+3804*n₃-0*(a-5242874)-1
  1048575*22611<=W/\1048575*22606<=W-a/\a<=W:=by
 dsimp only;omega
private lemma usF (a c n₃ b:ℕ)(f:5242874<=a)(e:a<=5671510)(d:n₃<=96471)(g:b+1032*c <=
   (14966*1476660+1032*c+0*235680+3804*n₃-0*(a-5242874)-1) +
    3847*(a-1048574)):
  b<=40251104035:=by
 omega
lemma usB {u₀ u₁:I->K} {q:ℕ}(d:q=1\/q=2)(f:Model u₀ u₁ q)(y:5242874<=f.WF)(x:f.WF<=5671510)(height:mixed q f.F<=42*q)(g: ∀ i,f.k i<=3)(h3:count f.k 3<=f.WF-5242874)(aR:count f.k 0+count f.k 1<=245000+2*count f.k 3)(ao:(Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f).card +
   3*(three f).card<=289412)(ai:(three f).card<=96471)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(deg: ∀ z∈S,(P z).natDegree<=wY)(aP: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)(aF: ∀ z∈S,A6430<=(Az z).card)(an: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)(ac: ∀ z∈S,three f ⊆ Az z)(aq: ∀ z∈S,0<=G_val f.WF f.k (Az z))(ap: ∀ z∈S,G_val f.WF f.k (Az z)<=83300):
  uj2 u₀ u₁ q S P Az \/
   (1000*(f.WF-5242874)+1240*(2*count f.k 0+count f.k 1)<=318920000+1170*count f.k 3):=by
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
  let H:=mixed q f.F;let T:=471539049*q;let W:=ufJ f
  have n:(W:ℤ) =
    14966*A6430-1+1032*((regular f).card:ℤ) +
    0*(235680-((f.WF-5242874:ℕ):ℤ))+3804*(count f.k 3:ℤ):=by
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
  obtain ⟨hsr,hcr,hWle⟩:=usE f.WF (regular f).card (three f).card y x am;have aN:q*22611<=T+1:=by rcases d with rfl | rfl<;>decide
  have aM:q*22606<=T-H+1:=by rcases d with rfl | rfl<;>omega
  have aC (i:I):
    uc6 q T H (ucC f i) (f.k i) =
     (Fintype.card (Seeds (ucC f i) 3847 q T):ℤ) -
      Fintype.card (Seeds (ucC f i-f.k i) 3846 q (T-H)):=by
   have hd:ucC f i<=9385:=by unfold ucC;split_ifs<;>omega
   have aK:q*(3847+2*ucC f i)<=T+1:=by rcases d with rfl | rfl<;>omega
   have aL:q*(3846+2*(ucC f i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (ucC f i) (f.k i);rcases d with rfl | rfl<;>omega
   have a:=udb (ucC f i) 3847 q T aK;have b:=udb (ucC f i-f.k i) 3846 q (T-H) aL;unfold uc6;zify [hT] at a b;linarith only[a,b]
  have aD:=(uki wY W 3847 q T 22611 (by decide) hsr).1
  have ax:=(uki wY (W-f.WF) 3846 q (T-H) 22606 (by decide) hcr).2
  have aO:=un8 W q T hsr aN;have aa:=un5 W f.WF q T H hWle hT hcr aM;let R:=↥(regular f);have ad:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have ak (r:R):ucC f r.val=7999:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1;simp[ucC,hr,r.property]
  have aj:
    (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 3847 516 22611 (T+3847*H))) =
     (regular f).card*(feeRows 7999 3847 516 22611*(T+3847*H+1)):=by
   exact uAE9 7999 3847 516 22611 (T+3847*H) (by decide)
    (by decide) _ (fun r:R=> ucC f r.val) ad ak
  have az:
    (∑ i:I,Fintype.card (Seeds (ucC f i) 3847 q T)) +
     (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 3847 516 22611 (T+3847*H))) +
     Fintype.card (TotalSlots wY (W-wdeg wY f.F) 3846 q (T-mixed q f.F) (22611-5)) <
    Fintype.card (TotalSlots wY W 3847 q T 22611) +
     (∑ i:I,Fintype.card (Seeds (ucC f i-f.k i) 3846 q (T-H))):=by
   rw[aj,f.fw]
   have ah:
     (linearDimension wY (W-f.WF) 3846 q (T-H) 22606 2:ℤ) +
      2*((∑ i:I,uc6 q T H (ucC f i) (f.k i)) +
      ((regular f).card:ℤ)*(feeRows 7999 3847 516 22611:ℤ)*((T:ℤ)+3847*H+1)) <
     (linearDimension wY W 3847 q T 22611 1:ℤ):=by
    rw[un7 f T H g]
    change (linearDimension 1048575 (W-f.WF) 3846 q (T-H) 22606 2:ℤ)+_ <
     (linearDimension 1048575 W 3847 q T 22611 1:ℤ)
    rw[aO,aa];unfold ueB at v;dsimp only[T,H,W,c] at v ⊢;linarith only[v]
   simp only[aC,Finset.sum_sub_distrib,<- Nat.cast_sum] at ah
   have aw:(((regular f).card*(feeRows 7999 3847 516 22611*(T+3847*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(feeRows 7999 3847 516 22611:ℤ)*((T:ℤ)+3847*H+1):=by
    push_cast;ring
   have h1:2*(Fintype.card (TotalSlots wY (W-f.WF) 3846 q (T-H) 22606):ℤ)<=
     (linearDimension wY (W-f.WF) 3846 q (T-H) 22606 2:ℤ):=by exact_mod_cast ax
   have h2:(linearDimension wY W 3847 q T 22611 1:ℤ)<=
     2*(Fintype.card (TotalSlots wY W 3847 q T 22611):ℤ):=by exact_mod_cast aD
   zify at *;linarith only[ah,aw,h1,h2]
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=usG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=3847) (q:=q) (T:=T) (H:=H) (J:=22611)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (ucC f) (ufg f)
   (Subtype.val:R->I) (fun _=> 516) (regular f) 516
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
  have au: ∀ j a,((Q.coeff j).coeff a).natDegree<=471700623*q:=by
   intro j a;have:T+3847*H<=471700623*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have av:ubm Q wY<=40251104035:=by
   have h1:ubm Q wY+1032*(regular f).card <=
     W+3847*(f.WF-1048574):=by simpa only[show wY-1=1048574 by decide] using wt
   exact usF f.WF (regular f).card (three f).card (ubm Q wY) y x ai h1
  have ar: ∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (aP z hz)
    (fun i=> by rw[udz];exact an z hz i)
    (un6 f g y x (Az z) (aF z hz) (ac z hz) (aq z hz))
  have aA: ∀ z∈S,(ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(7483:ℤ)*((Az z).card-(A6430:ℤ))<=320455100:=by
   intro z hz
   have ay (i:I):
     (14966:ℤ)+3847*ucU.charge (f.k i) +
      (if i∈three f then (3804:ℤ) else 0) <=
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
   have af:(ubm Q wY:ℤ)+1032*((regular f).card:ℤ) <=
     (14966*A6430-1+1032*((regular f).card:ℤ) +
      0*(235680-((f.WF-5242874:ℕ):ℤ))+3804*((three f).card:ℤ)) +
     3847*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub aH] at this
    rw[n,<- t,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   have aa:(∑ i∈Az z,ucU.charge (f.k i)) = ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
    Finset.sum_congr rfl fun i _=>by unfold ucU.charge;rw[min_eq_left (g i)]
   rw[aa] at l
   push_cast at l ab ⊢
   change _<=(320455100:ℤ);dsimp only[A6430] at af ⊢;linarith only[af,l,ab]
  exact ⟨Q,E,qn,qd.trans (by decide),al,au,av,ar,aA⟩
 .right
  exact usD q d (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) c.card h3 ai p
