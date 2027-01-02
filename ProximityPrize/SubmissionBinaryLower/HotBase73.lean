import ProximityPrize.SubmissionBinaryLower.BlockInfGain51
import ProximityPrize.SubmissionBinaryLower.ExcRows73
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
open udj (regular three interpolate)
open ucg (count)
open ubx (linePow udz)
open Og (aax)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD tH
open uht
namespace uiv.aA3
section
private lemma uow:
  oN 1048575 1860 12150 1861 =
   ![1732591,2148412840,0,2252770919496580,3143178625427603245,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma fqP:
  oN 1048575 1860 12150 12149 =
   ![20873415,136220317120,0,142837200153715180,1164894354016824712525,0,0,0]:=by
 apply Iq 1048575 1860 12150 1861 5144 0 1860 0 1861 0 0 (by decide) _ _ uow
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma uox:
  oN 1048575 1860 12150 12150 =
   ![20875275,136242914260,0,142860894948061810,1165182222073341920395,0,0,0]:=by
 rw[show (12150:ℕ)=12149+1 by decide,Xp,fqP]
 decide+kernel
private lemma uoy:
  ae3 1048575 1860 12150 =
   (20875275,136242914260,142860894948061810,1165182222073341920395):=by
 rw[uj1,uox];rfl
private lemma uot:
  oN 1048575 1859 12145 1860 =
   ![1730730,2144951380,0,2249141320807810,3136427571866491045,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma fqO:
  oN 1048575 1859 12145 12144 =
   ![20853828,136035324598,0,142643221647732058,1162831676265423597103,0,0,0]:=by
 apply Iq 1048575 1859 12145 1860 5142 0 1859 0 1860 0 0 (by decide) _ _ uot
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma uou:
  oN 1048575 1859 12145 12145 =
   ![20855687,136057900294,0,142666893956438247,1163119152782351556319,0,0,0]:=by
 rw[show (12145:ℕ)=12144+1 by decide,Xp,fqO]
 decide+kernel
private lemma uov:
  ae3 1048575 1859 12145 =
   (20855687,136057900294,142666893956438247,1163119152782351556319):=by
 rw[uj1,uou];rfl
lemma un8(W q T:ℕ)(h:1048575*12149<=W)(r:q*12149<=T+1):
  (aay 1048575 W 1860 q T 12149 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*20875275-q*136242914260) -
    (((T:ℤ)+1)*142860894948061810-q*1165182222073341920395):=by
 have a:=ulF 1048575 W 1860 q T 12149 1 (by decide) (by decide) h r
 dsimp only at a
 rw[uoy] at a
 dsimp only at a
 zify at a
 linear_combination a
lemma un5(W WF q T H:ℕ)(c:WF<=W)(b:H<=T)
  (h:1048575*12144<=W-WF)(r:q*12144<=T-H+1):
  (aay 1048575 (W-WF) 1859 q (T-H) 12144 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*20855687-q*136057900294) -
    (((T:ℤ)-H+1)*142666893956438247-q*1163119152782351556319):=by
 have a:=ulF 1048575 (W-WF) 1859 q (T-H) 12144 2 (by decide) (by decide) h r
 dsimp only at a
 rw[uov] at a
 dsimp only at a
 zify [c,b] at a
 linear_combination a
end
section
lemma ulu:
  rankKerD 0 1860=0/\tH 0 1860=0:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma ult:
  rankKerD 0 1859=0/\tH 0 1859=0:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma ulx:
  rankKerD 4072 1860=24881811918/\tH 4072 1860=84250754381197:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma ulw:
  rankKerD 4071 1859=24857656814/\tH 4071 1859=84143011667275:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma ulv:
  rankKerD 4070 1859=24844245635/\tH 4070 1859=84081389938975:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma ulz:
  rankKerD 4426 1860=29866719381/\tH 4426 1860=108046466448435:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uly:
  rankKerD 4424 1859=29824169840/\tH 4424 1859=107841941311865:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma ul1:
  rankKerD 4772 1860=35189586668/\tH 4772 1860=135290846202097:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma ul0:
  rankKerD 4769 1859=35125913525/\tH 4769 1859=134963408792535:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
end
section
noncomputable def uhu {a b:I->K}{q:ℕ}(f:Model a b q):Finset I:=
 Finset.univ.filter fun i=>f.k i=2/\i ∉ regular f
def A48:ℕ:=1476421
noncomputable def ufJ {a b:I->K}{q:ℕ}(f:Model a b q)(U:Finset I)(L:ℕ):ℕ:=
 8144*A48+708*(regular f).card+708*(uhu f).card+5580*L+1400*(three f).card+11378*(U).card-1
noncomputable def tY {a b:I->K}{q:ℕ}(f:Model a b q)(U:Finset I)(i:I):ℕ:=
 if f.k i=0 then 0
 else if f.k i=1 then (if i∈U then 0 else 4072)
 else if f.k i=2 then 4426
 else 4772
noncomputable def ufg {a b:I->K}{q:ℕ}(f:Model a b q)(i:I):ℕ:=
 if i∈regular f then 354 else if i∈uhu f then 354 else 0
def Ka(q T H m k:ℕ):ℤ:=
 (rankKerD m 1860:ℤ)*(T+1)-q*tH m 1860 -
  ((rankKerD (m-k) 1859:ℤ)*((T:ℤ)-H+1)-q*tH (m-k) 1859)
def uhE(q T H:ℕ)(n₀ n₁ n₃ a b M:ℕ):ℤ:=
 (n₀:ℤ)*Ka q T H 0 0 +
 (n₁:ℤ)*Ka q T H 4072 1 +
 (b:ℤ)*Ka q T H 4426 2 +
 (a:ℤ)*Ka q T H 4426 2 +
 (n₃:ℤ)*Ka q T H 4772 3 +
 (M:ℤ)*(Ka q T H 0 1-Ka q T H 4072 1)
lemma un7{r s:I->K}{q:ℕ}
  (f:Model r s q)(U:Finset I)(t:∀i∈U,f.k i=1)(T H:ℕ)(p: ∀ i,f.k i<=3):
  let o:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
  (∑ i:I,Ka q T H (tY f U i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card o.card (U).card:=by
 dsimp only
 let l:=Finset.univ.filter fun i:I=>f.k i=0
 let m:=Finset.univ.filter fun i:I=>f.k i=1
 let c:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 let d:=regular f
 let n:=Finset.univ.filter fun i:I=>f.k i=3
 have e: ∀ i:I,
   Ka q T H (tY f U i) (f.k i) =
   (if i∈l then Ka q T H 0 0 else 0) +
   (if i∈m then Ka q T H 4072 1 else 0) +
   (if i∈c then Ka q T H 4426 2 else 0) +
   (if i∈d then Ka q T H 4426 2 else 0) +
   (if i∈n then Ka q T H 4772 3 else 0) +
   (if i∈U then Ka q T H 0 1-Ka q T H 4072 1 else 0):=by
  intro i
  have u:=p i
  have a (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  by_cases j:i∈U
  ·have b:=t i j
   have g:=a (by omega)
   simp[l,m,c,d,n,b,g,tY,j]
  interval_cases b:f.k i
  ·have g:=a (by decide);simp[l,m,c,d,n,b,g,tY,j]
  ·have g:=a (by decide);simp[l,m,c,d,n,b,g,tY,j]
  ·by_cases hr:i∈regular f<;>simp[l,m,c,d,n,b,hr,tY,j]
  ·have g:=a (by decide);simp[l,m,c,d,n,b,g,tY,j]
 simp only[e,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
end
section
lemma un6{o p:I->K}{q:ℕ}(f:Model o p q)
  (U:Finset I)(x:∀i∈U,f.k i=1)(n: ∀ i,f.k i<=3)(t:5242874<=f.WF)(s:f.WF<=5625471)
  (L:ℕ)(Az:Finset I)(v:L<=(Az.filter fun i=>f.k i=0).card)(r:A48<=Az.card)(c:three f⊆Az)(j:U⊆Az)
  :
  ufJ f U L < ∑ i:I,if i∈Az then 2*DC.al6 (f.k i) (tY f U i) 6862 (9761) (i∈U) else 2*ufg f i:=by
 have d (i:I):
   ((if i∈Az then 2*DC.al6 (f.k i) (tY f U i) 6862 (9761) (i∈U) else 2*ufg f i:ℕ):ℤ) =
    (if i∈regular f then (708:ℤ) else 0) +
    (if i∈uhu f then (708:ℤ) else 0) +
    (if i∈three f then (1400:ℤ) else 0) +
    (if i∈Az then (8144:ℤ)+(if f.k i=0 then 5580 else 0) else 0) +
    (if i∈U then (11378:ℤ) else 0):=by
  have y:=n i
  have a (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  by_cases g:i∈U
  ·have b:=x i g
   have l:=a (by omega)
   have e:=j g
   simp[e,l,three,b,uhu,tY,DC.al6,g]
  by_cases e:i∈Az
  ·interval_cases b:f.k i
   ·have l:=a (by decide);simp[e,l,three,b,uhu,tY,DC.al6,g]
   ·have l:=a (by decide);simp[e,l,three,b,uhu,tY,DC.al6,g]
   ·by_cases hr:i∈regular f<;>simp[e,hr,three,b,uhu,tY,DC.al6,g]
   ·have l:=a (by decide);simp[e,l,three,b,uhu,tY,DC.al6,g]
  ·have w:i ∉ three f:=fun u=>e (c u)
   by_cases hr:i∈regular f<;>simp[e,hr,w,ufg,uhu,g]<;>split_ifs<;>simp
 have m:((∑ i:I,if i∈Az then 2*DC.al6 (f.k i) (tY f U i) 6862 (9761) (i∈U) else 2*ufg f i:ℕ):ℤ) =
   708*((regular f).card:ℤ)+708*((uhu f).card:ℤ)+1400*((three f).card:ℤ)+8144*(Az.card:ℤ) +
   5580*((Az.filter fun i=>f.k i=0).card:ℤ)+11378*((U).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[d,Finset.sum_add_distrib,<- Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 apply Int.ofNat_lt.mp
 rw[m]
 unfold ufJ A48 at *
 omega
def uj2(b c:I->K)(q:ℕ)(S:Finset K)(P:K->K[X])(Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K))(E:Finset K),Q≠0/\Q.natDegree<=19589 /\
  E.card<=2097152*(42*q) /\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=260092400*q) /\
  tG Q wY<=24500000000 /\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0) /\
  (∀ z∈S,(tG Q wY:ℤ) -
   (∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow b c q i):ℤ)) +
   2*(4072:ℤ)*((Az z).card-(A48:ℤ))<=450000000)
def bOk(q:ℕ):aax:=
 ⟨true,1381,9445774744,166,100,427746,14251744348,(if q=1 then 23695421940 else 40266067011),0,0⟩
open ucb
lemma bBT{a b:I->K}{q:ℕ}(f:q=1\/q=2)
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}
  (paid:uj2 a b q S P Az):
  PC a b q S P Az (4580000000000000000*q):=by
 obtain⟨Q,E,qn,qd,exc,ht,wt,van,arE⟩:=paid
 have c:adN a b q (S \ E) P Az (4579999999900000000*q):=
  adN.lineOrder Q 4072 19589 (260092400*q) 24500000000 450000000
   (bOk q) (by rcases f with rfl|rfl<;>decide+kernel) qn qd ht wt
   (fun z d=>van z (Finset.mem_sdiff.mp d).1 (Finset.mem_sdiff.mp d).2)
   (fun z d=>by
    have h:=arE z (Finset.mem_sdiff.mp d).1
    have g:A48<=ubx.A:=by decide
    omega)
 refine⟨E,1,fun _=>S \ E,fun _=>4579999999900000000*q,fun _=>Finset.sdiff_subset,?_,fun _=>c,?_⟩
 ·intro z d
  by_cases e:z∈E
  ·exact Finset.mem_union_left _ e
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨d,e⟩⟩)
 ·rw[Fin.sum_univ_one];omega
end
section
def agh(q H n₀ M dt:ℕ):ℤ:=
 let T:=260000000*q
 (n₀:ℤ)*23546953*((T:ℤ)+15584*H+1)+
 (dt:ℤ)*57490164*((T:ℤ)+1860*H+1)+
 ((dt:ℤ)*930^2+(M:ℤ)*(10691^2-930^2))*((T:ℤ)+21449*H+1)
def amx(q o d:ℕ):ℤ:=
 (q:ℤ)*(429182588501054740*o+32958895297218000*d)
def RF(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ a b M dt o d:ℕ):ℤ:=
 let T:=260000000*q
 ((W+1)*(((T:ℤ)+1)*20875275-q*136242914260) -
  (((T:ℤ)+1)*142860894948061810-q*1165182222073341920395)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*20855687-q*136057900294) -
  (((T:ℤ)-H+1)*142666893956438247-q*1163119152782351556319)) -
 2*(uhE q T H n₀ n₁ n₃ a b M +
  (a:ℤ)*(MY 4426 1860 354 12149:ℤ)*((T:ℤ)+1860*H+1) +
  b*(1567512*((T:ℤ)+1)+20614769389*H)+agh q H n₀ M dt)-amx q o d
end
section
variable {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
section
lemma u1k(U:Finset I)(S:Finset K)(P:K->K[X])(t:K[X])(p:Data f U S P t)
  (b:p.E.natDegree=U.card)(e:p.D.natDegree+p.E.natDegree<=t.natDegree)
  {β:ℕ}(g:β<=1)(tight:β=0->p.tight=true):
  (Fintype.card (p.aBU 1860 12149 (260000000*q+1860*mixed q f.F) 6862 9761):ℤ)+
   (1-(β:ℤ))*(1180524*t.natDegree+3163056*U.card)*(260000000*q+1860*mixed q f.F+1)
   <= agh q (mixed q f.F) (count f.k 0) U.card t.natDegree:=by
 let H:=mixed q f.F
 let T:=260000000*q
 have c:p.E.natDegree<=t.natDegree:=by omega
 have a:(Fintype.card (DC.akH.upc p.tight 1860 12149 t.natDegree p.E.natDegree):ℤ)+
   (1-(β:ℤ))*(1180524*t.natDegree+3163056*U.card)<=57490164*t.natDegree:=by
  rcases(show β=0\/β=1 by omega) with rfl|rfl
  ·rw[tight rfl]
   rw[show Fintype.card (DC.akH.upc true 1860 12149 t.natDegree p.E.natDegree)=
    Fintype.card (DC.akH.uru 1860 12149 t.natDegree p.E.natDegree) by rfl,
    DC.akH.gzr _ _ c]
   omega
  cases p.tight with
  | false=>
   rw[show Fintype.card (DC.akH.upc false 1860 12149 t.natDegree p.E.natDegree)=
    Fintype.card (DC.akH.a5W 1860 12149 t.natDegree) by rfl,
    DC.akH.jWu]
   omega
  | true=>
   rw[show Fintype.card (DC.akH.upc true 1860 12149 t.natDegree p.E.natDegree)=
    Fintype.card (DC.akH.uru 1860 12149 t.natDegree p.E.natDegree) by rfl,
    DC.akH.gzr _ _ c]
   omega
 have d:=mul_le_mul_of_nonneg_right a
  (show (0:ℤ)<=260000000*q+1860*mixed q f.F+1 by positivity)
 unfold DC.auN.aBU
 rw[Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,
  Fintype.card_prod,Fintype.card_prod,DC.aBP.count,
  Fintype.card_prod,DC.aBP.count,Fintype.card_prod,cRl,Fintype.card_subtype]
 simp only[Fintype.card_fin]
 unfold agh count
 rw[b] at e
 have v:((p.D.natDegree:ℤ)+U.card)<=t.natDegree:=by omega
 have h:=mul_le_mul_of_nonneg_right v
  (show (0:ℤ)<=930^2*((260000000:ℤ)*q+21449*H+1) by positivity)
 dsimp only[H] at h
 rw[show (6862*(6862+1)/2:ℕ)=23546953 by decide,show (1860/2:ℕ)=930 by decide]
 push_cast
 rw[b] at d ⊢
 linarith only[h,d]
end
section
noncomputable def amA (U:Finset I)(L dt B:ℕ):=ufJ f U L+7440*dt+B
noncomputable def effective (U:Finset I)(L dt B:ℕ):=amA f U L dt B+1860*(f.WF-1048574)
end
end
open DC.dgI
section
def uky(q H e β:ℕ):ℤ:=
 (147593790+3459600*(β:ℤ))*e*(260000000*q+1860*H+1)
def ula(q H M dt β:ℕ):ℤ:=
 (1-(β:ℤ))*(1180524*dt+3163056*M)*(260000000*q+1860*H+1)
def uhF(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ a b M dt o d e β:ℕ):ℤ:=
 RF q (W+9300*e) WF H n₀ n₁ n₃ a b M dt o d
  + 2*ula q H M dt β-uky q H e β
def ugR(t n₀ n₁ n₃ L M dt B o d e β E:ℕ):Prop:=
 32114126238144+118866745*n₃+7915078255*o+607835086*d <
 100000000*t+133911500*n₀+128611622*n₁+524087515*L+208910870*M+139072641*dt+93922*B+3650301*E+
  (if β=0 then 165690299*e+11321572*dt+30334637*M else 149096615*e)
lemma u7U(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ b c M dt o d e β:ℕ)
  (n:0<q)(m:5*q<=H)(l:H<=42*q)
  (p0:0 < uhF q W WF (5*q) n₀ n₁ n₃ b c M dt o d e β)
  (p1:0 < uhF q W WF (42*q) n₀ n₁ n₃ b c M dt o d e β):
  0 < uhF q W WF H n₀ n₁ n₃ b c M dt o d e β:=by
 have j:(37*(q:ℤ))*uhF q W WF H n₀ n₁ n₃ b c M dt o d e β =
   ((42*(q:ℤ))-H)*uhF q W WF (5*q) n₀ n₁ n₃ b c M dt o d e β +
   ((H:ℤ)-5*q)*uhF q W WF (42*q) n₀ n₁ n₃ b c M dt o d e β:=by
  unfold uhF RF ula uky uhE Ka agh
  push_cast;ring
 by_contra! f
 have k:37*(q:ℤ)*uhF q W WF H n₀ n₁ n₃ b c M dt o d e β<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) f
 have g:0<=(H:ℤ)-5*q:=by omega
 have h:0<=42*(q:ℤ)-H:=by omega
 rcases(show 0<(H:ℤ)-5*q\/0<42*(q:ℤ)-H by omega) with a | a
 ·have:=mul_pos a p1;have:=mul_nonneg h p0.le;omega
 ·have:=mul_pos a p0;have:=mul_nonneg g p1.le;omega
end
section
lemma u7B
  (t n₀ n₁ n₃ b a L M dt B o d e β:ℕ)
  (f:n₀+n₁+n₃+b+a=2097152)
  (h:β<=1)(c:ugR t n₀ n₁ n₃ L M dt B o d e β a):
  0 < uhF 1 (8144*A48-1+708*(b:ℤ)+708*a+5580*L+1400*n₃+11378*M+7440*dt+B)
    ((t:ℤ)+5242874) (5*1) n₀ n₁ n₃ b a M dt o d e β:=by
 have g:(b:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-a:=by omega
 rcases(show β=0\/β=1 by omega) with rfl|rfl<;>
  norm_num[ugR,uhF,ula,uky,RF,uhE,Ka,MY,A48,agh,amx,
   ulu.1,ulu.2,
   ult.1,ult.2,
   ulx.1,ulx.2,
   ulw.1,ulw.2,
   ulv.1,ulv.2,
   ulz.1,ulz.2,
   uly.1,uly.2,
   ul1.1,ul1.2,
   ul0.1,ul0.2,g] at c ⊢<;>omega
lemma u7A
  (t n₀ n₁ n₃ b a L M dt B o d e β:ℕ)
  (f:n₀+n₁+n₃+b+a=2097152)
  (h:β<=1)(c:ugR t n₀ n₁ n₃ L M dt B o d e β a):
  0 < uhF 1 (8144*A48-1+708*(b:ℤ)+708*a+5580*L+1400*n₃+11378*M+7440*dt+B)
    ((t:ℤ)+5242874) (42*1) n₀ n₁ n₃ b a M dt o d e β:=by
 have g:(b:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-a:=by omega
 rcases(show β=0\/β=1 by omega) with rfl|rfl<;>
  norm_num[ugR,uhF,ula,uky,RF,uhE,Ka,MY,A48,agh,amx,
   ulu.1,ulu.2,
   ult.1,ult.2,
   ulx.1,ulx.2,
   ulw.1,ulw.2,
   ulv.1,ulv.2,
   ulz.1,ulz.2,
   uly.1,uly.2,
   ul1.1,ul1.2,
   ul0.1,ul0.2,g] at c ⊢<;>omega
end
section
lemma u7D
  (t n₀ n₁ n₃ b a L M dt B o d e β:ℕ)
  (f:n₀+n₁+n₃+b+a=2097152)
  (h:β<=1)(c:ugR t n₀ n₁ n₃ L M dt B o d e β a):
  0 < uhF 2 (8144*A48-1+708*(b:ℤ)+708*a+5580*L+1400*n₃+11378*M+7440*dt+B)
    ((t:ℤ)+5242874) (5*2) n₀ n₁ n₃ b a M dt o d e β:=by
 have g:(b:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-a:=by omega
 rcases(show β=0\/β=1 by omega) with rfl|rfl<;>
  norm_num[ugR,uhF,ula,uky,RF,uhE,Ka,MY,A48,agh,amx,
   ulu.1,ulu.2,
   ult.1,ult.2,
   ulx.1,ulx.2,
   ulw.1,ulw.2,
   ulv.1,ulv.2,
   ulz.1,ulz.2,
   uly.1,uly.2,
   ul1.1,ul1.2,
   ul0.1,ul0.2,g] at c ⊢<;>omega
lemma u7C
  (t n₀ n₁ n₃ b a L M dt B o d e β:ℕ)
  (f:n₀+n₁+n₃+b+a=2097152)
  (h:β<=1)(c:ugR t n₀ n₁ n₃ L M dt B o d e β a):
  0 < uhF 2 (8144*A48-1+708*(b:ℤ)+708*a+5580*L+1400*n₃+11378*M+7440*dt+B)
    ((t:ℤ)+5242874) (42*2) n₀ n₁ n₃ b a M dt o d e β:=by
 have g:(b:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-a:=by omega
 rcases(show β=0\/β=1 by omega) with rfl|rfl<;>
  norm_num[ugR,uhF,ula,uky,RF,uhE,Ka,MY,A48,agh,amx,
   ulu.1,ulu.2,
   ult.1,ult.2,
   ulx.1,ulx.2,
   ulw.1,ulw.2,
   ulv.1,ulv.2,
   ulz.1,ulz.2,
   uly.1,uly.2,
   ul1.1,ul1.2,
   ul0.1,ul0.2,g] at c ⊢<;>omega
end
section
variable {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
def aUI(U:Finset I)(S:Finset K)(P:K->K[X])(t:K[X])(p:Data f U S P t)(β:ℕ):Prop:=
 (Fintype.card (p.aBU 1860 12149 (260000000*q+1860*mixed q f.F) 6862 9761):ℤ)
  + ula q (mixed q f.F) U.card t.natDegree β <=
  agh q (mixed q f.F) (count f.k 0) U.card t.natDegree
lemma u8B(j:q=1\/q=2)(l:5242874<=f.WF)(U:Finset I)(L dt B o d e β:ℕ)(h:β<=1)
  (height:mixed q f.F<=42*q)(g:5*q<=mixed q f.F)
  (a:ℕ)(m:a=(uhu f).card)(b:count f.k 0+count f.k 1+count f.k 3+(regular f).card+a=2097152)
  (c:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card dt B o d e β a):
  0< uhF q ((ufJ f U L+7440*dt+B:ℕ):ℤ) f.WF (mixed q f.F)
   (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card a U.card dt o d e β:=by
 have W:((ufJ f U L+7440*dt+B:ℕ):ℤ)=8144*A48-1+708*((regular f).card:ℤ)+708*a+5580*L+
   1400*(count f.k 3:ℤ)+11378*U.card+7440*dt+B:=by
  have n:(three f).card=count f.k 3:=rfl
  unfold ufJ A48
  omega
 rw[W]
 have F:(f.WF:ℤ)=((f.WF-5242874:ℕ):ℤ)+5242874:=by omega
 rw[F]
 apply u7U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) g height
 ·rcases j with rfl|rfl
  ·exact u7B _ _ _ _ _ _ _ _ _ _ _ _ _ _ b h c
  ·exact u7D _ _ _ _ _ _ _ _ _ _ _ _ _ _ b h c
 ·rcases j with rfl|rfl
  ·exact u7A _ _ _ _ _ _ _ _ _ _ _ _ _ _ b h c
  ·exact u7C _ _ _ _ _ _ _ _ _ _ _ _ _ _ b h c
