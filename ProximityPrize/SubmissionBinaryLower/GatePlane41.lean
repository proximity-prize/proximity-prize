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
private lemma uvr {R:Type} [Fintype R](m s b J T:ℕ)(e:2*m<= J+s)(d:b<= m)(n:ℕ)(g:R->ℕ)(a:Fintype.card R=n)(c: ∀j,g j=m):
  (∑j,Fintype.card (ubo.Tests (g j) s b J T)) =
  n*(feeRows m s b J*(T+1)):=by
 simp only[c,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,a,
  ubo.card_tests m s b J T e d]
 rfl
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
private lemma uow:
  affineMoments 1048575 4756 23892 4757 =
   ![11316903,35882127112,0,0x85abd068634974,0x746a667d2998549a9,0,0,0]:=
 uel' (by decide +kernel)
private lemma u2C:
  affineMoments 1048575 4756 23892 23891 =
   ![102327774,1339476342664,0,0x137deec1099b6084,0x4ca7def2de2f169f86f,0,0,0]:=udB_m uow (by decide +kernel)
private lemma uox:
  affineMoments 1048575 4756 23892 23892 =
   ![102332530,1339589968260,0,0x137e5b1da1e90d0a,0x4caa56ff33c8a4595e1,0,0,0]:=udB_s u2C (by decide +kernel)
private lemma uoy:
  moments 1048575 4756 23892 =
   (102332530,1339589968260,0x137e5b1da1e90d0a,0x4caa56ff33c8a4595e1):=by
 rw[uj1,uox];rfl
private lemma uot:
  affineMoments 1048575 4755 23887 4756 =
   ![11312146,35859502820,0,0x85963ce8291daa,0x745158f8860cfc4e1,0,0,0]:=
 uel' (by decide +kernel)
private lemma u2B:
  affineMoments 1048575 4755 23887 23886 =
   ![102284861,1338634272760,0,0x137acbb1cb976171,0x4c976de9d120001649f,0,0,0]:=udB_m uot (by decide +kernel)
private lemma uou:
  affineMoments 1048575 4755 23887 23887 =
   ![102289616,1338747850690,0,0x137b3802c0c5dabc,0x4c99e5906ce963a9879,0,0,0]:=udB_s u2B (by decide +kernel)
private lemma uov:
  moments 1048575 4755 23887 =
   (102289616,1338747850690,0x137b3802c0c5dabc,0x4c99e5906ce963a9879):=by
 rw[uj1,uou];rfl
private lemma uuX:
  rankKerD 11175 4756=485564366560/\localMoment 11175 4756=0xfcc3f2c4b522f:=
 ubt.ubs' (by decide +kernel)
private lemma uuW:
  rankKerD 11175 4755=485481315670/\localMoment 11175 4755=0xfcb625f49b14f:=
 ubt.ubs' (by decide +kernel)
private lemma u4Y:
  rankKerD 9715 4756=357002759130/\localMoment 9715 4756=0xa67dddfa4293f:=
 ubt.ubs' (by decide +kernel)
private lemma uuT:
  rankKerD 9714 4755=356862173365/\localMoment 9714 4755=0xa667a62215947:=
 ubt.ubs' (by decide +kernel)
private lemma uuS:
  rankKerD 8561 4756=269734504337/\localMoment 8561 4756=0x725041f43de53:=
 ubt.ubs' (by decide +kernel)
private lemma uuR:
  rankKerD 8559 4755=269550390730/\localMoment 8559 4755=0x7235a0597facf:=
 ubt.ubs' (by decide +kernel)
private lemma u4X:
  rankKerD 8255 4756=248719062500/\localMoment 8255 4756=0x669d3cd844caf:=
 ubt.ubs' (by decide +kernel)
private lemma uuQ:
  rankKerD 8253 4755=248544460291/\localMoment 8253 4755=0x6684a90819f1b:=
 ubt.ubs' (by decide +kernel)
private lemma uuV:
  rankKerD 9568 4756=345182165730/\localMoment 9568 4756=0x9f1a24325ef61:=
 ubt.ubs' (by decide +kernel)
private lemma uuU:
  rankKerD 9565 4755=344885754515/\localMoment 9565 4755=0x9eeb62010651b:=
 ubt.ubs' (by decide +kernel)
noncomputable def ufJ {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q):ℕ:=
 16510*A6430+612*(regular f).card+1460*235680+5546*(three f).card -
  1460*(f.WF-5242874)-1
noncomputable def ucC {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ:=
 if f.k i=0 then 11175
 else if f.k i=1 then 9715
 else if f.k i=2 then (if i∈regular f then 8561 else 8255)
 else 9568
noncomputable def ufg {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ:=
 if i∈regular f then 306 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (rankKerD m 4756:ℤ)*(T+1)-q*localMoment m 4756 -
  ((rankKerD (m-k) 4755:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 4755)
def uhE (q T H:ℕ)(n₀ n₁ n₃ a b:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 11175 0 +
 (n₁:ℤ)*uc6 q T H 9715 1 +
 (b:ℤ)*uc6 q T H 8255 2 +
 (a:ℤ)*uc6 q T H 8561 2 +
 (n₃:ℤ)*uc6 q T H 9568 3
def ueB (q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ a b:ℕ):ℤ:=
 let T:=495536055*q
 ((W+1)*(((T:ℤ)+1)*102332530-q*1339589968260) -
  (((T:ℤ)+1)*0x137e5b1da1e90d0a-q*0x4caa56ff33c8a4595e1)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*102289616-q*1338747850690) -
  (((T:ℤ)-H+1)*0x137b3802c0c5dabc-q*0x4c99e5906ce963a9879)) -
 2*(uhE q T H n₀ n₁ n₃ a b +
  (a:ℤ)*(feeRows 8561 4756 306 23891:ℤ)*((T:ℤ)+4756*H+1))
def ug6 (q:ℕ)(upper:Bool)(t n₀ n₁ n₃ a:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -0x1e594f99331cae7888a+0x45c6f9ca637566*t+90732710944624016*n₀+0x77c57bd2e562f0*n₁-0x9e4c2855df748*n₃+233093892072*a
  else
   -0x1e575fd7200f3e42982+0x45c144623014c6*t+90713389813377536*n₀+0x77bdbcc6c9a434*n₁-0x9d5ebca82a99c*n₃+814658497428*a
 else
  if upper=false then
   -0x3cb29f315f3f7bd1446+0x8b8df3926a21e4*t+0x284b1d6efcfae72*n₀+0xef8af7a1bcac68*n₁-5569597799807304*n₃+466187784144*a
  else
   -0x3caebfad39249b65636+0x8b8288c20360a4*t+0x2848eb1d57b6752*n₀+0xef7b7989852ef0*n₁-5536966958358000*n₃+1629316994856*a
lemma unk (q:ℕ)(c:q=1\/q=2)(upper:Bool)(t:ℤ)(n₀ n₁ n₃ a b:ℕ)(d:n₀+n₁+n₃+a+b=2097152):
  ueB q (16510*A6430-1+612*(a:ℤ)+1460*(235680-t)+5546*(n₃:ℤ))
   (t+5242874) ((if upper then 42 else 0)*q) n₀ n₁ n₃ a b =
  ug6 q upper t n₀ n₁ n₃ b:=by
 have part:(a:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-b:=by omega
 rcases c with rfl | rfl<;>cases upper <;>
  norm_num[ueB,ug6,uhE,uc6,feeRows,A6430,
   uuX.1,uuX.2,uuW.1,uuW.2,
   u4Y.1,u4Y.2,uuT.1,uuT.2,
   uuS.1,uuS.2,uuR.1,uuR.2,
   u4X.1,u4X.2,uuQ.1,uuQ.2,
   uuV.1,uuV.2,uuU.1,uuU.2,part] <;>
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
lemma usD (q:ℕ)(c:q=1\/q=2)(t n₀ n₁ n₃ b:ℕ)(h3:n₃<= t)(e:n₃<=96471)(a: ¬ulO q t n₀ n₁ n₃ b):
  1000*t+5000*n₀+2000*n₁<=531401000:=by
 have d:1000*t+5000*n₀+2000*n₁<=531401000:=by
  unfold ulO at a
  push Not at a
  by_cases h0:0<ug6 q false t n₀ n₁ n₃ b
  .have h1:=a h0
   rcases c with rfl | rfl<;>unfold ug6 at h1<;>omega
  .have h1:ug6 q false t n₀ n₁ n₃ b<=0:=le_of_not_gt h0
   rcases c with rfl | rfl<;>unfold ug6 at h1<;>omega
 exact d
def uj2 (u₀ u₁:I->K)(q:ℕ)(S:Finset K)(P:K->K[X])(Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=42915 /\
  E.card<=2097152*(42*q) /\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=495735807*q) /\
  ubm Q wY<=46619652621 /\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0) /\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(10445:ℤ)*((Az z).card-(A6430:ℤ))<=304880000)
private lemma un8 (W q T:ℕ)(h:1048575*23891<= W)(r:q*23891<= T+1):
  (linearDimension 1048575 W 4756 q T 23891 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*102332530-q*1339589968260) -
    (((T:ℤ)+1)*0x137e5b1da1e90d0a-q*0x4caa56ff33c8a4595e1):=by
 have a:=ulF 1048575 W 4756 q T 23891 1 (by decide) (by decide) h r
 dsimp only at a;rw[uoy] at a;dsimp only at a
 zify at a
 linear_combination a
private lemma un5 (W WF q T H:ℕ)(c:WF<= W)(b:H<= T)(h:1048575*23886<= W-WF)(r:q*23886<= T-H+1):
  (linearDimension 1048575 (W-WF) 4755 q (T-H) 23886 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*102289616-q*1338747850690) -
    (((T:ℤ)-H+1)*0x137b3802c0c5dabc-q*0x4c99e5906ce963a9879):=by
 have a:=ulF 1048575 (W-WF) 4755 q (T-H) 23886 2 (by decide) (by decide) h r
 dsimp only at a;rw[uov] at a;dsimp only at a
 zify [c,b] at a
 linear_combination a
private lemma usG
  {d:Type} [Field d] [CharP d 2]
  {c l:Type*} [Fintype c] [DecidableEq c] [Fintype l]
  {w W WF s q T H J:ℕ}(hw:1<w)(hs:1<= s)(hH:H<= T)(x:c ↪ d)(y:c->d[X])(hy: ∀ i,(y i).natDegree<= q)(k m b:c->ℕ)(f:l->c)(g:l->ℕ)(R₀:Finset c)(extra:ℕ)(aj: ∀ i∈R₀,∃ r,f r=i/\g r=extra)(marks: ∀ i,b i≠0 -> ∃ r,f r=i/\g r=b i)(h:KerDIdx w WF 1->d[X])(F:ContactPoly (Polynomial d))(ab:F = ∑ e,cC (h e)*ucS e.1)(height:mixed q F<= H)(aa:Irreducible F)(p:F.natDegree=1)(ac:contactDeriv F=0)(af:wdeg w F<= WF)(ap:w-1<= WF)(ak:Irreducible (liftCRat F))(al:totalDegree F=5)(o:(F.coeff 1).natDegree=4)(t: ∀ j,(F.coeff j).natDegree<=5)(ad: ∀ i,twOrdGE (localized (x i) (y i) h) (k i))(ae: ∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) h) a b≠0)(am: ∀ r,k (f r)=2)(an: ∀ r,evalXAt (F.coeff 1) (x (f r))≠0)(ag:(∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (f r)) s (g r) J (T+s*H))) +
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:BiPoly (Polynomial d))(E:Finset d),Q≠0/\Q.natDegree<= J+4*s /\
   E.card<= Fintype.card l*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<= T+s*H) /\
   ubm Q w+2*extra*R₀.card<= W+s*(WF-(w-1)) /\
   (∀ i,resultantOrder (m i) (k i) s<= lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0)) /\
   ∀ z ∉ E,∀ (P:d[X])(Az:Finset c),P.natDegree<= w->evalContact (ubu F z) P=0 ->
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
private lemma un7 {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(T H:ℕ)(m: ∀ i,f.k i<=3):
  let l:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
  (∑ i:I,uc6 q T H (ucC f i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card l.card:=by
 dsimp only;let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let d:=Finset.univ.filter fun i:I=> f.k i=1
 let a:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
 let b:=regular f;let e:=Finset.univ.filter fun i:I=> f.k i=3
 have j: ∀ i:I,
   uc6 q T H (ucC f i) (f.k i) =
   (if i∈s0 then uc6 q T H 11175 0 else 0) +
   (if i∈d then uc6 q T H 9715 1 else 0) +
   (if i∈a then uc6 q T H 8255 2 else 0) +
   (if i∈b then uc6 q T H 8561 2 else 0) +
   (if i∈e then uc6 q T H 9568 3 else 0):=by
  intro i;have n:=m i;have g (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  .have c:=g (by decide);simp[s0,d,a,b,e,hki,c,ucC]
  .have c:=g (by decide);simp[s0,d,a,b,e,hki,c,ucC]
  .by_cases hr:i∈regular f<;>simp[s0,d,a,b,e,hki,hr,ucC]
  .have c:=g (by decide);simp[s0,d,a,b,e,hki,c,ucC]
 simp only[j,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private lemma un6 {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(d: ∀ i,f.k i<=3)(aa:5242874<= f.WF)(z:f.WF<=5671510)(Az:Finset I)(j:A6430<= Az.card)(e:three f ⊆ Az)(g:0<= G_val f.WF f.k Az):
  ufJ f < ∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:=by
 have p (i:I):
   ((if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ) =
    (if i∈regular f then (612:ℤ) else 0) +
    (if i∈three f then (2626:ℤ) else 0) +
    (if i∈Az then (16510:ℤ)+(if f.k i=0 then 5840 else 0)+(if f.k i=1 then 2920 else 0) else 0):=by
  have x:=d i;have c (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  by_cases a:i∈Az
  .interval_cases hki:f.k i
   .have b:=c (by decide);simp[a,b,three,hki,ucC]
   .have b:=c (by decide);simp[a,b,three,hki,ucC]
   .by_cases hr:i∈regular f<;>simp[a,hr,three,hki,ucC]
   .have b:=c (by decide);simp[a,b,three,hki,ucC]
  .have n3:i ∉ three f:=fun h3=> a (e h3)
   by_cases hr:i∈regular f<;>simp[a,hr,n3,ufg]
 have r:((∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ) =
   612*((regular f).card:ℤ)+2626*((three f).card:ℤ)+16510*(Az.card:ℤ) +
   5840*((Az.filter fun i=> f.k i=0).card:ℤ) +
   2920*((Az.filter fun i=> f.k i=1).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[p,Finset.sum_add_distrib,<- Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 have l:(Az.filter fun i=> 3<= f.k i).card=(three f).card:=by
  have t:(Az.filter fun i=> 3<= f.k i)=three f:=by
   ext i;simp only[Finset.mem_filter,three,Finset.mem_univ,true_and];have x:=d i;constructor
   .intro h;omega
   .intro h;exact ⟨e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),by omega⟩
  rw[t]
 have n:(Az.filter fun i=> f.k i=0).card+(Az.filter fun i=> f.k i=1).card +
   (Az.filter fun i=> f.k i=2).card+(Az.filter fun i=> 3<= f.k i).card=Az.card:=by
  have y: ∀ i∈Az,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=2 then 1 else 0)+(if 3<= f.k i then 1 else 0)=1:=by
   intro i _;have:=d i;interval_cases f.k i<;>decide
  have hs:=Finset.sum_congr (s₁:=Az) rfl y
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one] at hs
  exact hs
 have v:G_val f.WF f.k Az =
   (f.WF:ℤ)-1048574+((Az.filter fun i=> f.k i=0).card:ℤ) -
    ((Az.filter fun i=> f.k i=1).card:ℤ)-3*((Az.filter fun i=> f.k i=2).card:ℤ) -
    5*((three f).card:ℤ):=by
  unfold G_val;rw[l,show ((wY-1:ℕ):ℤ)=1048574 by decide]
  push_cast
  ring
 have w:(ufJ f:ℤ) =
   16510*A6430-1+612*((regular f).card:ℤ) +
    1460*(235680-((f.WF-5242874:ℕ):ℤ))+5546*((three f).card:ℤ):=by
  unfold ufJ A6430;omega
 apply Int.ofNat_lt.mp;rw[r,w];rw[v] at g;change (A6430:ℕ)<= Az.card at j;have a:(1476660:ℤ)<=(Az.card:ℤ):=by exact_mod_cast j
 have o:((Az.filter fun i=> f.k i=0).card:ℤ) +
   ((Az.filter fun i=> f.k i=1).card:ℤ)+((Az.filter fun i=> f.k i=2).card:ℤ) +
   ((three f).card:ℤ)=(Az.card:ℤ):=by
  rw[<- l];exact_mod_cast n
 have m:(A6430:ℤ)=1476660:=rfl;rw[m];have s:((f.WF-5242874:ℕ):ℤ)=(f.WF:ℤ)-5242874:=by omega
 rw[s];linarith only[g,a,o]
private lemma usE (a b n₃:ℕ)(d:5242874<= a)(c:a<=5671510)(e:2097152-245000-289412<= b):
  let W:=16510*1476660+612*b+1460*235680+5546*n₃-1460*(a-5242874)-1
  1048575*23891<= W/\1048575*23886<= W-a/\a<= W:=by
 dsimp only;omega
private lemma usF (a c n₃ b:ℕ)(f:5242874<= a)(e:a<=5671510)(d:n₃<=96471)(g:b+612*c <=
   (16510*1476660+612*c+1460*235680+5546*n₃-1460*(a-5242874)-1) +
    4756*(a-1048574)):
  b<=46619652621:=by
 omega
lemma usB {u₀ u₁:I->K} {q:ℕ}(d:q=1\/q=2)(f:Model u₀ u₁ q)(y:5242874<= f.WF)(x:f.WF<=5671510)(height:mixed q f.F<=42*q)(g: ∀ i,f.k i<=3)(h3:count f.k 3<= f.WF-5242874)(aR:count f.k 0+count f.k 1<=245000+2*count f.k 3)(ak:(Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f).card +
   3*(three f).card<=289412)(ae:(three f).card<=96471)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(deg: ∀ z∈S,(P z).natDegree<= wY)(aM: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)(aA: ∀ z∈S,A6430<=(Az z).card)(aj: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)(aa: ∀ z∈S,three f ⊆ Az z)(am: ∀ z∈S,0<= G_val f.WF f.k (Az z))(al: ∀ z∈S,G_val f.WF f.k (Az z)<=92500):
  uj2 u₀ u₁ q S P Az \/
   (1000*(f.WF-5242874)+5000*count f.k 0+2000*count f.k 1<=531401000):=by
 let c:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
 have t:(three f).card=count f.k 3:=rfl
 have ad:count f.k 0+count f.k 1+count f.k 3+(regular f).card+c.card=2097152:=by
  have hp: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
   intro i;have hk:=g i;have e (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   .simp[e (by decide)]
   .simp[e (by decide)]
   .by_cases hr:i∈regular f<;>simp[hr]
   .simp[e (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=> hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at hs
  have az:(Finset.univ.filter fun i:I=> i∈regular f)=regular f:=by ext i;simp
  rw[az] at hs;exact hs
 by_cases n:ulO q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) c.card
 .left
  let H:=mixed q f.F;let T:=495536055*q;let W:=ufJ f
  have m:(W:ℤ) =
    16510*A6430-1+612*((regular f).card:ℤ) +
    1460*(235680-((f.WF-5242874:ℕ):ℤ))+5546*(count f.k 3:ℤ):=by
   dsimp only[W,ufJ,A6430];rw[t];omega
  have ac:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have aF:0<ueB q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c.card:=by
   have he:=unk q d false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c.card ad;rw[ite_eq_right Bool.false_ne_true,zero_mul,<- m,ac] at he;exact he.symm ▸ n.1
  have aG:0<ueB q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c.card:=by
   have he:=unk q d true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c.card ad;rw[ite_eq_left rfl,<- m,ac] at he;exact he.symm ▸ n.2
  have v:0<ueB q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c.card:=
   usC q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c.card
    (by rcases d with rfl | rfl<;>decide) height aF aG
  have hT:H<= T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have aN:c.card+3*count f.k 3<=289412:=by rw[<- t];exact ak
  have ai:2097152-245000-289412<=(regular f).card:=by omega
  obtain ⟨hsr,hcr,hWle⟩:=usE f.WF (regular f).card (three f).card y x ai;have aK:q*23891<= T+1:=by rcases d with rfl | rfl<;>decide
  have aJ:q*23886<= T-H+1:=by rcases d with rfl | rfl<;>omega
  have ay (i:I):
    uc6 q T H (ucC f i) (f.k i) =
     (Fintype.card (Seeds (ucC f i) 4756 q T):ℤ) -
      Fintype.card (Seeds (ucC f i-f.k i) 4755 q (T-H)):=by
   have hd:ucC f i<=11175:=by unfold ucC;split_ifs<;>omega
   have aH:q*(4756+2*ucC f i)<= T+1:=by rcases d with rfl | rfl<;>omega
   have aI:q*(4755+2*(ucC f i-f.k i))<= T-H+1:=by
    have:=Nat.sub_le (ucC f i) (f.k i);rcases d with rfl | rfl<;>omega
   have a:=udb (ucC f i) 4756 q T aH;have b:=udb (ucC f i-f.k i) 4755 q (T-H) aI;unfold uc6
   zify [hT] at a b
   linarith only[a,b]
  have aQ:=(uki wY W 4756 q T 23891 (by decide) hsr).1
  have aP:=(uki wY (W-f.WF) 4755 q (T-H) 23886 (by decide) hcr).2
  have aL:=un8 W q T hsr aK;have aB:=un5 W f.WF q T H hWle hT hcr aJ;let R:=↥(regular f);have ab:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have ag (r:R):ucC f r.val=8561:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1;simp[ucC,hr,r.property]
  have af:
    (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 4756 306 23891 (T+4756*H))) =
     (regular f).card*(feeRows 8561 4756 306 23891*(T+4756*H+1)):=by
   exact uvr 8561 4756 306 23891 (T+4756*H) (by decide)
    (by decide) _ (fun r:R=> ucC f r.val) ab ag
  have au:
    (∑ i,Fintype.card (Seeds (ucC f i) 4756 q T)) +
     (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 4756 306 23891 (T+4756*H))) +
     Fintype.card (TotalSlots wY (W-wdeg wY f.F) 4755 q (T-H) 23886) <
    Fintype.card (TotalSlots wY W 4756 q T 23891) +
     ∑ i,Fintype.card (Seeds (ucC f i-f.k i) 4755 q (T-H)):=by
   rw[f.fw,af]
   have ax:(linearDimension wY (W-f.WF) 4755 q (T-H) 23886 2:ℤ) +
     2*((∑ i,uc6 q T H (ucC f i) (f.k i)) +
      ((regular f).card:ℤ)*(feeRows 8561 4756 306 23891:ℤ)*((T:ℤ)+4756*H+1)) <
     (linearDimension wY W 4756 q T 23891 1:ℤ):=by
    rw[un7 f T H g]
    change (linearDimension 1048575 (W-f.WF) 4755 q (T-H) 23886 2:ℤ)+_ <
     (linearDimension 1048575 W 4756 q T 23891 1:ℤ)
    rw[aL,aB];unfold ueB at v;dsimp only[T,H,W,c] at v ⊢;linarith only[v]
   simp only[ay,Finset.sum_sub_distrib,<- Nat.cast_sum] at ax
   have aO:(((regular f).card*(feeRows 8561 4756 306 23891*(T+4756*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(feeRows 8561 4756 306 23891:ℤ)*((T:ℤ)+4756*H+1):=by
    push_cast;ring
   omega
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=usG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=4756) (q:=q) (T:=T) (H:=H) (J:=23891)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (ucC f) (ufg f)
   (Subtype.val:R->I) (fun _=> 306) (regular f) 306
   (fun i hi=> ⟨⟨i,hi⟩,rfl,rfl⟩)
   (fun i hi=> by
    by_cases hr:i∈regular f
    .exact ⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
    .exact (hi (by simp[ufg,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=> (Finset.mem_filter.mp r.property).2.1)
   (fun r=> (Finset.mem_filter.mp r.property).2.2) au
  have ah:E.card<=2097152*(42*q):=by
   have aw:Fintype.card R<=2097152:=by
    rw[ab];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
   exact exc.trans (Nat.mul_le_mul aw height)
  have ao: ∀ j a,((Q.coeff j).coeff a).natDegree<=495735807*q:=by
   intro j a;have:T+4756*H<=495735807*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have ap:ubm Q wY<=46619652621:=by
   have h1:ubm Q wY+612*(regular f).card <=
     W+4756*(f.WF-1048574):=by simpa only[show wY-1=1048574 by decide] using wt
   exact usF f.WF (regular f).card (three f).card (ubm Q wY) y x ae h1
  have an: ∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (aM z hz)
    (fun i=> by rw[udz];exact aj z hz i)
    (un6 f g y x (Az z) (aA z hz) (aa z hz) (am z hz))
  have av: ∀ z∈S,(ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(10445:ℤ)*((Az z).card-(A6430:ℤ))<=304880000:=by
   intro z hz
   have ar (i:I):
     (20890:ℤ)+3296*ucU.charge (f.k i) +
      (if i∈three f then (5546:ℤ) else 0) <=
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have o:=ord i;have hk:=g i;have e (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
    unfold resultantOrder ucC at o;unfold ucU.charge;rw[min_eq_left hk]
    interval_cases h:f.k i
    .have l:=e (by decide);simp[h,l,three] at o ⊢;omega
    .have l:=e (by decide);simp[h,l,three] at o ⊢;omega
    .by_cases hr:i∈regular f<;>simp[h,hr,three] at o ⊢<;>omega
    .have l:=e (by decide);simp[h,l,three] at o ⊢;omega
   have p:=Finset.sum_le_sum (fun i (_:i∈Az z)=> ar i)
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (aa z hz),
    Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at p
   simp only[nsmul_eq_mul] at p;have aC:=urQ f g (Az z);have aE:=al z hz;rw[<- aC] at aE;have aD:wY-1<= f.WF:=f.lower
   have aq:(ubm Q wY:ℤ)+612*((regular f).card:ℤ) <=
     (16510*A6430-1+612*((regular f).card:ℤ) +
      1460*(235680-((f.WF-5242874:ℕ):ℤ))+5546*((three f).card:ℤ)) +
     4756*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub aD] at this
    rw[m,<- t,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   push_cast at p ⊢
   change _<=(304880000:ℤ);dsimp only[A6430] at aq ⊢;omega
  exact ⟨Q,E,qn,qd.trans (by decide),ah,ao,ap,an,av⟩
 .right
  exact usD q d (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) c.card h3 ae n
