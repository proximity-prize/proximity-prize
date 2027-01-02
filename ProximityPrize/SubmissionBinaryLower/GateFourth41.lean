import ProximityPrize.SubmissionBinaryLower.GateShort41
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz LA Sf
open KW MX LG
open BE (jS)
open udj (regular three interpolate uxF)
open ucg (count)
open ubx (linePow udz)
open Og (aax)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
private lemma uvr{R:Type} [Fintype R](m s b J T:ℕ)
  (e:2*m<=J+s)(d:b<=m)(n:ℕ)(g:R->ℕ)
  (a:Fintype.card R=n)(c: ∀j,g j=m):
  (∑j,Fintype.card (DG.acV (g j) s b J T)) =
  n*(MY m s b J*(T+1)):=by
 simp only[c,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,a,
  DG.aUG m s b J T e d]
 rfl
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD tH
namespace hDx
private lemma uow:
  oN 1048575 3143 25726 3144 =
   ![4943940,10359202280,0,10862395351149860,25608097040335794950,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma uox:
  oN 1048575 3143 25726 25726 =
   ![75930457,1035014087562,0,1085289780148155351,18697573997128337166408,0,0,0]:=by
 apply Iq 1048575 3143 25726 3144 11291 0 3143 0 3144 0 0 (by decide) _ _ uow
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma uoy:
  ae3 1048575 3143 25726 =
   (75930457,1035014087562,1085289780148155351,18697573997128337166408):=by
 rw[uj1,uox];rfl
private lemma uot:
  oN 1048575 3142 25721 3143 =
   ![4940796,10349320688,0,10852033765759256,25575530577453126578,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma uou:
  oN 1048575 3142 25721 25721 =
   ![75892161,1034283950330,0,1084524176595760010,18680732573273885961635,0,0,0]:=by
 apply Iq 1048575 3142 25721 3143 11289 0 3142 0 3143 0 0 (by decide) _ _ uot
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma uov:
  ae3 1048575 3142 25721 =
   (75892161,1034283950330,1084524176595760010,18680732573273885961635):=by
 rw[uj1,uou];rfl
private lemma uuX:
  rankKerD 8738 3143=202043989213/\tH 8738 3143=1402271235855660:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuW:
  rankKerD 8738 3142=201990153712/\tH 8738 3142=1401821259073079:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuT:
  rankKerD 8737 3142=201940173035/\tH 8737 3142=1401341432686216:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuS:
  rankKerD 9117 3143=221444824873/\tH 9117 3143=1592209248300042:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuR:
  rankKerD 9115 3142=221280694046/\tH 9115 3142=1590654253281730:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuQ:
  rankKerD 8736 3142=201890198643/\tH 8736 3142=1400861716123443:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuV:
  rankKerD 11291 3143=350178007690/\tH 11291 3143=3020730980927282:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
private lemma uuU:
  rankKerD 11288 3142=349882999687/\tH 11288 3142=3017363003422979:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
noncomputable def ufJ {a b:I->K}{q:ℕ}(f:Model a b q):ℕ:=
 17476*GJ+758*(regular f).card+0*234963+5106*(three f).card -
  0*(f.WF-5242874)-1
noncomputable def tY {a b:I->K}{q:ℕ}(f:Model a b q)(i:I):ℕ:=
 if f.k i=0 then 8738
 else if f.k i=1 then 8738
 else if f.k i=2 then (if i∈regular f then 9117 else 8738)
 else 11291
noncomputable def ufg {a b:I->K}{q:ℕ}(f:Model a b q)(i:I):ℕ:=
 if i∈regular f then 379 else 0
def Ka(q T H m k:ℕ):ℤ:=
 (rankKerD m 3143:ℤ)*(T+1)-q*tH m 3143 -
  ((rankKerD (m-k) 3142:ℤ)*((T:ℤ)-H+1)-q*tH (m-k) 3142)
def uhE(q T H:ℕ)(n₀ n₁ n₃ a b:ℕ):ℤ:=
 (n₀:ℤ)*Ka q T H 8738 0 +
 (n₁:ℤ)*Ka q T H 8738 1 +
 (b:ℤ)*Ka q T H 8738 2 +
 (a:ℤ)*Ka q T H 9117 2 +
 (n₃:ℤ)*Ka q T H 11291 3
def RF(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ a b:ℕ):ℤ:=
 let T:=621247851*q
 ((W+1)*(((T:ℤ)+1)*75930457-q*1035014087562) -
  (((T:ℤ)+1)*1085289780148155351-q*18697573997128337166408)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*75892161-q*1034283950330) -
  (((T:ℤ)-H+1)*1084524176595760010-q*18680732573273885961635)) -
 2*(uhE q T H n₀ n₁ n₃ a b +
  (a:ℤ)*(MY 9117 3143 379 25725:ℤ)*((T:ℤ)+3143*H+1))
def ug6(q:ℕ)(b:Bool)(t n₀ n₁ n₃ a:ℤ):ℤ:=
 if q=1 then
  if b=false then
   -15312185273990580434357+47146807720937842*t+124192087233073970*n₀+62092270430336088*n₁-53983185182700234*n₃+262493449666*a
  else
   -15311734126628094553835+47146804533467080*t+124192393502439554*n₀+62092580898078540*n₁-53979026686685778*n₃+577159041046*a
 else
  if b=false then
   -30624370523337008711862+94293615365983523*t+248384174266237802*n₀+124184540760723392*n₁-107966370278504978*n₃+524986899332*a
  else
   -30623468228612036950818+94293608991041999*t+248384786804968970*n₀+124185161696208296*n₁-107958053286476066*n₃+1154318082092*a
lemma unk(q:ℕ)(f:q=1\/q=2)(a:Bool)
  (t:ℤ)(n₀ n₁ n₃ b c:ℕ)(d:n₀+n₁+n₃+b+c=2097152):
  RF q (17476*GJ-1+758*(b:ℤ)+0*(234963-t)+5106*(n₃:ℤ))
   (t+5242874) ((if a then 42 else 0)*q) n₀ n₁ n₃ b c =
  ug6 q a t n₀ n₁ n₃ c:=by
 have e:(b:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-c:=by omega
 rcases f with rfl | rfl<;>cases a<;>
  norm_num[RF,ug6,uhE,Ka,MY,GJ,
   uuX.1,uuX.2,uuW.1,uuW.2,
   uuT.1,uuT.2,
   uuS.1,uuS.2,uuR.1,uuR.2,
   uuQ.1,uuQ.2,
   uuV.1,uuV.2,uuU.1,uuU.2,e]<;>
  ring
private lemma usC(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ b c:ℕ)
  (k:0<q)(j:H<=42*q)
  (p0:0<RF q W WF 0 n₀ n₁ n₃ b c)
  (p1:0<RF q W WF (42*q) n₀ n₁ n₃ b c):
  0<RF q W WF H n₀ n₁ n₃ b c:=by
 have g:(42*(q:ℤ))*RF q W WF H n₀ n₁ n₃ b c =
   ((42*(q:ℤ))-H)*RF q W WF 0 n₀ n₁ n₃ b c +
   (H:ℤ)*RF q W WF (42*q) n₀ n₁ n₃ b c:=by
  unfold RF uhE Ka
  push_cast;ring
 by_contra! d
 have h:42*(q:ℤ)*RF q W WF H n₀ n₁ n₃ b c<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) d
 have e:0<=(H:ℤ):=Int.natCast_nonneg H
 have f:0<=42*(q:ℤ)-H:=by omega
 rcases(show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with a | a
 ·have:=mul_pos a p1;have:=mul_nonneg f p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg e p1.le;omega
def ulO(q:ℕ)(t n₀ n₁ n₃ a:ℤ):Prop:=
 0<ug6 q false t n₀ n₁ n₃ a /\
 0<ug6 q true t n₀ n₁ n₃ a
lemma usD(q:ℕ)(f:q=1\/q=2)
  (t n₀ n₁ n₃ b:ℕ)(h3:n₃<=t)(g:n₃<=99880)(a: ¬ulO q t n₀ n₁ n₃ b):
  1000*t+1317*(n₀+n₁)<=324779000+1145*n₃:=by
 have c:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃:=by
  unfold ulO at a
  push Not at a
  by_cases e:0<ug6 q false t n₀ n₁ n₃ b
  ·have d:=a e
   rcases f with rfl | rfl<;>unfold ug6 at d<;>omega
  ·have d:ug6 q false t n₀ n₁ n₃ b<=0:=le_of_not_gt e
   rcases f with rfl | rfl<;>unfold ug6 at d<;>omega
 exact c
def uj2(b c:I->K)(q:ℕ)(S:Finset K)(P:K->K[X])(Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K))(E:Finset K),Q≠0/\Q.natDegree<=38297 /\
  E.card<=2097152*(42*q) /\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=621379857*q) /\
  tG Q wY<=40860917963 /\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0) /\
  (∀ z∈S,(tG Q wY:ℤ) -
   (∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow b c q i):ℤ)) +
   2*(8738:ℤ)*((Az z).card-(GJ:ℤ))<=302042300)
private lemma un8(W q T:ℕ)(h:1048575*25725<=W)(r:q*25725<=T+1):
  (aay 1048575 W 3143 q T 25725 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*75930457-q*1035014087562) -
    (((T:ℤ)+1)*1085289780148155351-q*18697573997128337166408):=by
 have a:=ulF 1048575 W 3143 q T 25725 1 (by decide) (by decide) h r
 dsimp only at a
 rw[uoy] at a
 dsimp only at a
 zify at a
 linear_combination a
private lemma un5(W WF q T H:ℕ)(c:WF<=W)(b:H<=T)
  (h:1048575*25720<=W-WF)(r:q*25720<=T-H+1):
  (aay 1048575 (W-WF) 3142 q (T-H) 25720 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*75892161-q*1034283950330) -
    (((T:ℤ)-H+1)*1084524176595760010-q*18680732573273885961635):=by
 have a:=ulF 1048575 (W-WF) 3142 q (T-H) 25720 2 (by decide) (by decide) h r
 dsimp only at a
 rw[uov] at a
 dsimp only at a
 zify [c,b] at a
 linear_combination a
private lemma usG
  {p:Type} [Field p] [CharP p 2]
  {o R':Type*} [Fintype o] [DecidableEq o] [Fintype R']
  {w W WF s q T H J:ℕ}(hw:1<w)(hs:1<=s)(hH:H<=T)
  (x:o ↪ p)(y:o->p[X])(hy: ∀ i,(y i).natDegree<=q)
  (k m b:o->ℕ)(d:R'->o)(M:R'→ℕ)
  (R₀:Finset o)(extra:ℕ)
  (D: ∀ i∈R₀,∃ r,d r=i/\M r=extra)
  (marks: ∀ i,b i≠0 -> ∃ r,d r=i/\M r=b i)
  (O:KerDIdx w WF 1->p[X])(F:ContactPoly (Polynomial p))
  (R:F = ∑ e,cC (O e)*ucS e.1)(height:mixed q F<=H)
  (C:Irreducible F)(h:F.natDegree=1)(S:contactDeriv F=0)
  (g:wdeg w F<=WF)(wd:w-1<=WF)
  (G:Irreducible (adY F))(L:totalDegree F=5)
  (c:(F.coeff 1).natDegree=4)(B: ∀ j,(F.coeff j).natDegree<=5)
  (V: ∀ i,twOrdGE (localized (x i) (y i) O) (k i))
  (f: ∀ i,∃ a b,a+b=k i/\acO (localized (x i) (y i) O) a b≠0)
  (U: ∀ r,k (d r)=2)(wa: ∀ r,GU (F.coeff 1) (x (d r))≠0)
  (l:(∑ i,Fintype.card (FC (m i) s q T)) +
    (∑ r,Fintype.card (DG.acV (m (d r)) s (M r) J (T+s*H))) +
    Fintype.card (Tg w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (Tg w W s q T J) +
    (∑ i,Fintype.card (FC (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:BiPoly (Polynomial p))(E:Finset p),Q≠0/\Q.natDegree<=J+4*s /\
   E.card<=Fintype.card R'*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H) /\
   tG Q w+2*extra*R₀.card<=W+s*(WF-(w-1)) /\
   (∀ i,UL (m i) (k i) s<=Da Q (x i) (y i)+(if i∈R₀ then 2*extra else 0)) /\
   ∀ z ∉ E,∀ (P:p[X])(Az:Finset o),P.natDegree<=w->evalContact (ubu F z) P=0 ->
    (∀ i,i∈Az↔P.eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈Az then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 let N:=W/(w-1)
 have A:Fintype.card (akd Empty s N T H Empty.elim)=0:=by
  simp only[akd,Fintype.card_sigma,Fintype.sum_empty]
 have t:Fintype.card (alu Empty s N T H Empty.elim Empty.elim)=0:=by
  simp only[alu,Fintype.card_sigma,Fintype.sum_empty]
 have wc:
   (∑ i,Fintype.card (FC (m i) s q T)) +
    (∑ r,Fintype.card (DG.acV (m (d r)) s (M r) J (T+s*H))) +
    Fintype.card (akd Empty s N T H Empty.elim) +
    Fintype.card (Tg w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (Tg w W s q T J) +
    (∑ i,Fintype.card (FC (m i-k i) (s-1) q (T-H))) +
    Fintype.card (alu Empty s N T H Empty.elim Empty.elim):=by
  rw[A,t,add_zero,add_zero]
  exact l
 obtain⟨u,v,n,td,pr,re,_⟩:=interpolate hw hs hH (le_refl N) x y hy k m d
  (Empty.elim:Empty->o) M Empty.elim O F R height C h S G L B V f
  Empty.elim Empty.elim Empty.elim (fun x=>x.elim) (fun x=>x.elim)
  (fun x=>x.elim) (fun x=>x.elim) wc
 have wb:=udj.uq4 F (source q T u) s J (B 0) c.le td
 exact urR hw hs x y d (Empty.elim:Empty->o)
  R₀ extra k m b M Empty.elim Empty.elim D (fun i hi=>Or.inl (marks i hi))
  O F R height C h S g wd c V U wa
  u v n wb pr re Empty.elim (fun x=>x.elim) (fun x=>x.elim)
private lemma un7{o p:I->K}{q:ℕ}
  (f:Model o p q)(T H:ℕ)(g: ∀ i,f.k i<=3):
  let e:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
  (∑ i:I,Ka q T H (tY f i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card e.card:=by
 dsimp only
 let l:=Finset.univ.filter fun i:I=>f.k i=0
 let m:=Finset.univ.filter fun i:I=>f.k i=1
 let b:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 let c:=regular f
 let n:=Finset.univ.filter fun i:I=>f.k i=3
 have d: ∀ i:I,
   Ka q T H (tY f i) (f.k i) =
   (if i∈l then Ka q T H 8738 0 else 0) +
   (if i∈m then Ka q T H 8738 1 else 0) +
   (if i∈b then Ka q T H 8738 2 else 0) +
   (if i∈c then Ka q T H 9117 2 else 0) +
   (if i∈n then Ka q T H 11291 3 else 0):=by
  intro i
  have r:=g i
  have a (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  ·have j:=a (by decide);simp[l,m,b,c,n,hki,j,tY]
  ·have j:=a (by decide);simp[l,m,b,c,n,hki,j,tY]
  ·by_cases hr:i∈regular f<;>simp[l,m,b,c,n,hki,hr,tY]
  ·have j:=a (by decide);simp[l,m,b,c,n,hki,j,tY]
 simp only[d,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private lemma un6{t u:I->K}{q:ℕ}(f:Model t u q)
  (d: ∀ i,f.k i<=3)(y:5242874<=f.WF)(x:f.WF<=5677590)
  (Az:Finset I)(n:GJ<=Az.card)(b:three f⊆Az)
  (c:0<=G_val f.WF f.k Az):
  ufJ f < ∑ i:I,if i∈Az then 2*tY f i else 2*ufg f i:=by
 have l (i:I):
   ((if i∈Az then 2*tY f i else 2*ufg f i:ℕ):ℤ) =
    (if i∈regular f then (758:ℤ) else 0) +
    (if i∈three f then (5106:ℤ) else 0) +
    (if i∈Az then (17476:ℤ)+(if f.k i=0 then 0 else 0)+(if f.k i=1 then 0 else 0) else 0):=by
  have C:=d i
  have a (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  by_cases m:i∈Az
  ·interval_cases hki:f.k i
   ·have s:=a (by decide);simp[m,s,three,hki,tY]
   ·have s:=a (by decide);simp[m,s,three,hki,tY]
   ·by_cases hr:i∈regular f<;>simp[m,hr,three,hki,tY]
   ·have s:=a (by decide);simp[m,s,three,hki,tY]
  ·have E:i ∉ three f:=fun z=>m (b z)
   by_cases hr:i∈regular f<;>simp[m,hr,E,ufg]
 have p:((∑ i:I,if i∈Az then 2*tY f i else 2*ufg f i:ℕ):ℤ) =
   758*((regular f).card:ℤ)+5106*((three f).card:ℤ)+17476*(Az.card:ℤ) +
   0*((Az.filter fun i=>f.k i=0).card:ℤ) +
   0*((Az.filter fun i=>f.k i=1).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[l,Finset.sum_add_distrib,<- Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 have o:(Az.filter fun i=>3<=f.k i).card=(three f).card:=by
  have v:(Az.filter fun i=>3<=f.k i)=three f:=by
   ext i
   simp only[Finset.mem_filter,three,Finset.mem_univ,true_and]
   have C:=d i
   constructor
   ·intro h;omega
   ·intro h;exact⟨b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),by omega⟩
  rw[v]
 have g:(Az.filter fun i=>f.k i=0).card+(Az.filter fun i=>f.k i=1).card +
   (Az.filter fun i=>f.k i=2).card+(Az.filter fun i=>3<=f.k i).card=Az.card:=by
  have D: ∀ i∈Az,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=2 then 1 else 0)+(if 3<=f.k i then 1 else 0)=1:=by
   intro i _;have:=d i;interval_cases f.k i<;>decide
  have w:=Finset.sum_congr (s₁:=Az) rfl D
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one] at w
  exact w
 have A:G_val f.WF f.k Az =
   (f.WF:ℤ)-1048574+((Az.filter fun i=>f.k i=0).card:ℤ) -
    ((Az.filter fun i=>f.k i=1).card:ℤ)-3*((Az.filter fun i=>f.k i=2).card:ℤ) -
    5*((three f).card:ℤ):=by
  unfold G_val
  rw[o,show ((wY-1:ℕ):ℤ)=1048574 by decide]
  push_cast
  ring
 have B:(ufJ f:ℤ) =
   17476*GJ-1+758*((regular f).card:ℤ) +
    0*(234963-((f.WF-5242874:ℕ):ℤ))+5106*((three f).card:ℤ):=by
  unfold ufJ GJ
  omega
 apply Int.ofNat_lt.mp
 rw[p,B]
 rw[A] at c
 change (GJ:ℕ)<=Az.card at n
 have m:(1476421:ℤ)<=(Az.card:ℤ):=by exact_mod_cast n
 have j:((Az.filter fun i=>f.k i=0).card:ℤ) +
   ((Az.filter fun i=>f.k i=1).card:ℤ)+((Az.filter fun i=>f.k i=2).card:ℤ) +
   ((three f).card:ℤ)=(Az.card:ℤ):=by
  rw[<- o];exact_mod_cast g
 have e:(GJ:ℤ)=1476421:=rfl
 rw[e]
 have r:((f.WF-5242874:ℕ):ℤ)=(f.WF:ℤ)-5242874:=by omega
 rw[r]
 linarith only[c,m,j]
private lemma usE(wf c n₃:ℕ)(b:5242874<=wf)(a:wf<=5677590)
  (d:2097152-248300-299639<=c):
  let W:=17476*1476421+758*c+0*234963+5106*n₃-0*(wf-5242874)-1
  1048575*25725<=W/\1048575*25720<=W-wf/\wf<=W:=by
 dsimp only;omega
private lemma usF(wf e n₃ d:ℕ)(c:5242874<=wf)(b:wf<=5677590)
  (a:n₃<=99880)
  (f:d+758*e <=
   (17476*1476421+758*e+0*234963+5106*n₃-0*(wf-5242874)-1) +
    3143*(wf-1048574)):
  d<=40860917963:=by
 omega
lemma usB{e g:I->K}{q:ℕ}(O:q=1\/q=2)
  (f:Model e g q)(G:5242874<=f.WF)(D:f.WF<=5677590)
  (height:mixed q f.F<=42*q)(l: ∀ i,f.k i<=3)
  (h3:count f.k 3<=f.WF-5242874)
  (wG:count f.k 0+count f.k 1<=248300+2*count f.k 3)
  (wa:(Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card +
   3*(three f).card<=299639)
  (U:(three f).card<=99880)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<=wY)
  (wE: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (wp: ∀ z∈S,GJ<=(Az z).card)
  (V: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=e i+z^q*g i)
  (u: ∀ z∈S,three f⊆Az z)
  (wc: ∀ z∈S,0<=G_val f.WF f.k (Az z))
  (wb: ∀ z∈S,G_val f.WF f.k (Az z)<=96100):
  uj2 e g q S P Az \/
   (1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3):=by
 let d:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 have y:(three f).card=count f.k 3:=rfl
 have B:count f.k 0+count f.k 1+count f.k 3+(regular f).card+d.card=2097152:=by
  have hp: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
   intro i
   have hk:=l i
   have c (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   ·simp[c (by decide)]
   ·simp[c (by decide)]
   ·by_cases hr:i∈regular f<;>simp[hr]
   ·simp[c (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=>hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,ahk.ahW] at hs
  have wo:(Finset.univ.filter fun i:I=>i∈regular f)=regular f:=by ext i;simp
  rw[wo] at hs
  exact hs
 by_cases p:ulO q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) d.card
 ·left
  let H:=mixed q f.F
  let T:=621247851*q
  let W:=ufJ f
  have n:(W:ℤ) =
    17476*GJ-1+758*((regular f).card:ℤ) +
    0*(234963-((f.WF-5242874:ℕ):ℤ))+5106*(count f.k 3:ℤ):=by
   dsimp only[W,ufJ,GJ]
   rw[y]
   omega
  have x:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have wx:0<RF q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card:=by
   have he:=unk q O false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card B
   rw[ite_eq_right Bool.false_ne_true,<- n,zero_mul,x] at he
   exact he.symm ▸ p.1
  have wy:0<RF q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card:=by
   have he:=unk q O true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card B
   rw[ite_eq_left rfl,<- n,x] at he
   exact he.symm ▸ p.2
  have C:0<RF q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card:=
   usC q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card d.card
    (by rcases O with rfl | rfl<;>decide) height wx wy
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have wk:d.card+3*count f.k 3<=299639:=by rw[<- y];exact wa
  have M:2097152-248300-299639<=(regular f).card:=by omega
  obtain⟨hsr,hcr,hWle⟩:=usE f.WF (regular f).card (three f).card G D M
  have wC:q*25725<=T+1:=by rcases O with rfl | rfl<;>decide
  have wB:q*25720<=T-H+1:=by rcases O with rfl | rfl<;>omega
  have wn (i:I):
    Ka q T H (tY f i) (f.k i) =
     (Fintype.card (FC (tY f i) 3143 q T):ℤ) -
      Fintype.card (FC (tY f i-f.k i) 3142 q (T-H)):=by
   have hd:tY f i<=11291:=by unfold tY;split_ifs<;>omega
   have wz:q*(3143+2*tY f i)<=T+1:=by rcases O with rfl | rfl<;>omega
   have wA:q*(3142+2*(tY f i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (tY f i) (f.k i)
    rcases O with rfl | rfl<;>omega
   have a:=TB (tY f i) 3143 q T wz
   have b:=TB (tY f i-f.k i) 3142 q (T-H) wA
   unfold Ka
   zify [hT] at a b
   linarith only[a,b]
  have wF:=(uki wY W 3143 q T 25725 (by decide) hsr).1
  have ww:=(uki wY (W-f.WF) 3142 q (T-H) 25720 (by decide) hcr).2
  have wD:=un8 W q T hsr wC
  have wr:=un5 W f.WF q T H hWle hT hcr wB
  let R:= ↥(regular f)
  have v:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have A (r:R):tY f r.val=9117:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[tY,hr,r.property]
  have m:
    (∑ r:R,Fintype.card (DG.acV (tY f r.val) 3143 379 25725 (T+3143*H))) =
     (regular f).card*(MY 9117 3143 379 25725*(T+3143*H+1)):=by
   exact uvr 9117 3143 379 25725 (T+3143*H) (by decide)
    (by decide) _ (fun r:R=>tY f r.val) v A
  have wi:
    (∑ i,Fintype.card (FC (tY f i) 3143 q T)) +
     (∑ r:R,Fintype.card (DG.acV (tY f r.val) 3143 379 25725 (T+3143*H))) +
     Fintype.card (Tg wY (W-wdeg wY f.F) 3142 q (T-H) 25720) <
    Fintype.card (Tg wY W 3143 q T 25725) +
     ∑ i,Fintype.card (FC (tY f i-f.k i) 3142 q (T-H)):=by
   rw[f.fw,m]
   have wm:(aay wY (W-f.WF) 3142 q (T-H) 25720 2:ℤ) +
     2*((∑ i,Ka q T H (tY f i) (f.k i)) +
      ((regular f).card:ℤ)*(MY 9117 3143 379 25725:ℤ)*((T:ℤ)+3143*H+1)) <
     (aay wY W 3143 q T 25725 1:ℤ):=by
    rw[un7 f T H l]
    change (aay 1048575 (W-f.WF) 3142 q (T-H) 25720 2:ℤ)+_ <
     (aay 1048575 W 3143 q T 25725 1:ℤ)
    rw[wD,wr]
    unfold RF at C
    dsimp only[T,H,W,d] at C ⊢
    linarith only[C]
   simp only[wn,Finset.sum_sub_distrib,<- Nat.cast_sum] at wm
   have wq:(((regular f).card*(MY 9117 3143 379 25725*(T+3143*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(MY 9117 3143 379 25725:ℤ)*((T:ℤ)+3143*H+1):=by
    push_cast;ring
   omega
  obtain⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=usG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=3143) (q:=q) (T:=T) (H:=H) (J:=25725)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow e g q)
   (ubx.ugF e g q) f.k (tY f) (ufg f)
   (Subtype.val:R->I) (fun _=>379) (regular f) 379
   (fun i hi=>⟨⟨i,hi⟩,rfl,rfl⟩)
   (fun i hi=>by
    by_cases hr:i∈regular f
    ·exact⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
    ·exact(hi (by simp[ufg,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=>(Finset.mem_filter.mp r.property).2.1)
   (fun r=>(Finset.mem_filter.mp r.property).2.2) wi
  have L:E.card<=2097152*(42*q):=by
   have wl:Fintype.card R<=2097152:=by
    rw[v];exact(Finset.card_le_univ _).trans (le_of_eq ahk.ahW)
   exact exc.trans (Nat.mul_le_mul wl height)
  have we: ∀ j a,((Q.coeff j).coeff a).natDegree<=621379857*q:=by
   intro j a
   have:T+3143*H<=621379857*q:=by dsimp only[T,H];omega
   exact(zcap j a).trans this
  have wf:tG Q wY<=40860917963:=by
   have h1:tG Q wY+758*(regular f).card <=
     W+3143*(f.WF-1048574):=by simpa only[show wY-1=1048574 by decide] using wt
   exact usF f.WF (regular f).card (three f).card (tG Q wY) G D U h1
  have wd: ∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z N he
   exact roots z he (P z) (Az z) (deg z N) (wE z N)
    (fun i=>by rw[udz];exact V z N i)
    (un6 f l G D (Az z) (wp z N) (u z N) (wc z N))
  have wj: ∀ z∈S,(tG Q wY:ℤ) -
    (∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow e g q i):ℤ)) +
    2*(8738:ℤ)*((Az z).card-(GJ:ℤ))<=302042300:=by
   intro z N
   have wh (i:I):
     (17476:ℤ)+3143*ucU.charge (f.k i) +
      (if i∈three f then (5106:ℤ) else 0) <=
      Da Q (BinaryIRSProfile.domain i) (linePow e g q i):=by
    have o:=ord i
    have hk:=l i
    have c (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
    unfold UL tY at o
    unfold ucU.charge
    rw[min_eq_left hk]
    interval_cases h:f.k i
    ·have nr:=c (by decide);simp[h,nr,three] at o ⊢;omega
    ·have nr:=c (by decide);simp[h,nr,three] at o ⊢;omega
    ·by_cases hr:i∈regular f<;>simp[h,hr,three] at o ⊢<;>omega
    ·have nr:=c (by decide);simp[h,nr,three] at o ⊢;omega
   have t:=Finset.sum_le_sum (fun i (_:i∈Az z)=>wh i)
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (u z N),
    Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at t
   simp only[nsmul_eq_mul] at t
   have ws:=urQ f l (Az z)
   have wv:=wb z N
   rw[<- ws] at wv
   have wu:wY-1<=f.WF:=f.lower
   have wg:(tG Q wY:ℤ)+758*((regular f).card:ℤ) <=
     (17476*GJ-1+758*((regular f).card:ℤ) +
      0*(234963-((f.WF-5242874:ℕ):ℤ))+5106*((three f).card:ℤ)) +
     3143*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub wu] at this
    rw[n,<- y,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   push_cast at t ⊢
   change _<=(302042300:ℤ)
   dsimp only[GJ] at wg ⊢
   omega
  exact⟨Q,E,qn,qd.trans (by decide),L,we,wf,wd,wj⟩
 ·right
  exact usD q O (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) d.card h3 U p
