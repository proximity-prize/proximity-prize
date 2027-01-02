import ProximityPrize.SubmissionBinaryLower.BlockInfGain51
import ProximityPrize.SubmissionBinaryLower.GainShape68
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
namespace UG.aA3
section
noncomputable def uhu {a b:I->K}{q:ℕ}(f:Model a b q):Finset I:=
 Finset.univ.filter fun i=>f.k i=2/\i ∉ regular f
def A48:ℕ:=1476421
noncomputable def ufJ {a b:I->K}{q:ℕ}(f:Model a b q)(U:Finset I)(L:ℕ):ℕ:=
 9138*A48+392*(regular f).card+392*(uhu f).card+6262*L+2200*(three f).card+10384*(U).card-1
noncomputable def tY {a b:I->K}{q:ℕ}(f:Model a b q)(U:Finset I)(i:I):ℕ:=
 if f.k i=0 then 0
 else if f.k i=1 then (if i∈U then 0 else 4569)
 else if f.k i=2 then 4765
 else 5669
noncomputable def ufg {a b:I->K}{q:ℕ}(f:Model a b q)(i:I):ℕ:=
 if i∈regular f then 196 else if i∈uhu f then 196 else 0
def Ka(q T H m k:ℕ):ℤ:=
 (rankKerD m 2200:ℤ)*(T+1)-q*tH m 2200 -
  ((rankKerD (m-k) 2199:ℤ)*((T:ℤ)-H+1)-q*tH (m-k) 2199)
def uhE(q T H:ℕ)(n₀ n₁ n₃ a b M:ℕ):ℤ:=
 (n₀:ℤ)*Ka q T H 0 0 +
 (n₁:ℤ)*Ka q T H 4569 1 +
 (b:ℤ)*Ka q T H 4765 2 +
 (a:ℤ)*Ka q T H 4765 2 +
 (n₃:ℤ)*Ka q T H 5669 3 +
 (M:ℤ)*(Ka q T H 0 1-Ka q T H 4569 1)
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
   (if i∈m then Ka q T H 4569 1 else 0) +
   (if i∈c then Ka q T H 4765 2 else 0) +
   (if i∈d then Ka q T H 4765 2 else 0) +
   (if i∈n then Ka q T H 5669 3 else 0) +
   (if i∈U then Ka q T H 0 1-Ka q T H 4569 1 else 0):=by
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
  ufJ f U L < ∑ i:I,if i∈Az then 2*DC.al6 (f.k i) (tY f U i) 7700 (9761) (i∈U) else 2*ufg f i:=by
 have d (i:I):
   ((if i∈Az then 2*DC.al6 (f.k i) (tY f U i) 7700 (9761) (i∈U) else 2*ufg f i:ℕ):ℤ) =
    (if i∈regular f then (392:ℤ) else 0) +
    (if i∈uhu f then (392:ℤ) else 0) +
    (if i∈three f then (2200:ℤ) else 0) +
    (if i∈Az then (9138:ℤ)+(if f.k i=0 then 6262 else 0) else 0) +
    (if i∈U then (10384:ℤ) else 0):=by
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
 have m:((∑ i:I,if i∈Az then 2*DC.al6 (f.k i) (tY f U i) 7700 (9761) (i∈U) else 2*ufg f i:ℕ):ℤ) =
   392*((regular f).card:ℤ)+392*((uhu f).card:ℤ)+2200*((three f).card:ℤ)+9138*(Az.card:ℤ) +
   6262*((Az.filter fun i=>f.k i=0).card:ℤ)+10384*((U).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[d,Finset.sum_add_distrib,<- Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 apply Int.ofNat_lt.mp
 rw[m]
 unfold ufJ A48 at *
 omega
def uj2(b c:I->K)(q:ℕ)(S:Finset K)(P:K->K[X])(Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K))(E:Finset K),Q≠0/\Q.natDegree<=22337 /\
  E.card<=2097152*(42*q) /\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=260092400*q) /\
  tG Q wY<=24500000000 /\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0) /\
  (∀ z∈S,(tG Q wY:ℤ) -
   (∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow b c q i):ℤ)) +
   2*(4569:ℤ)*((Az z).card-(A48:ℤ))<=390000000)
def bOk(q:ℕ):aax:=
 ⟨true,1199,8252624250,190,115,427731,12354041687,(if q=1 then 20604568785 else 35033212033),0,0⟩
open ucb
lemma bBT{a b:I->K}{q:ℕ}(f:q=1\/q=2)
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}
  (paid:uj2 a b q S P Az):
  PC a b q S P Az (4580000000000000000*q):=by
 obtain⟨Q,E,qn,qd,exc,ht,wt,van,arE⟩:=paid
 have c:adN a b q (S \ E) P Az (4579999999900000000*q):=
  adN.lineOrder Q 4569 22337 (260092400*q) 24500000000 390000000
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
 (n₀:ℤ)*29648850*((T:ℤ)+17600*H+1)+
 (dt:ℤ)*76761722*((T:ℤ)+2200*H+1)+
 ((dt:ℤ)*1100^2+(M:ℤ)*(10861^2-1100^2))*((T:ℤ)+24537*H+1)
def amx(q o d:ℕ):ℤ:=
 (q:ℤ)*(626239996725310080*o+39473659046448000*d)
def RF(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ a b M dt o d:ℕ):ℤ:=
 let T:=260000000*q
 ((W+1)*(((T:ℤ)+1)*27370369-q*199862652892) -
  (((T:ℤ)+1)*209570952043602600-q*1906115681592013102750)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*27348033-q*199624587578) -
  (((T:ℤ)-H+1)*209321322744003083-q*1903139685222017182928)) -
 2*(uhE q T H n₀ n₁ n₃ a b M +
  (a:ℤ)*(MY 4765 2200 196 13537:ℤ)*((T:ℤ)+2200*H+1) +
  b*(939232*((T:ℤ)+1)+12070166766*H)+agh q H n₀ M dt)-amx q o d
end
section
variable {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
section
lemma u1k(U:Finset I)(S:Finset K)(P:K->K[X])(t:K[X])(p:Data f U S P t)
  (b:p.E.natDegree=U.card)(e:p.D.natDegree+p.E.natDegree<=t.natDegree)
  {β:ℕ}(g:β<=1)(tight:β=0->p.tight=true):
  (Fintype.card (p.aBU 2200 13537 (260000000*q+2200*mixed q f.F) 7700 9761):ℤ)+
   (1-(β:ℤ))*(1658000*t.natDegree+4425000*U.card)*(260000000*q+2200*mixed q f.F+1)
   <= agh q (mixed q f.F) (count f.k 0) U.card t.natDegree:=by
 let H:=mixed q f.F
 let T:=260000000*q
 have c:p.E.natDegree<=t.natDegree:=by omega
 have a:(Fintype.card (DC.akH.upc p.tight 2200 13537 t.natDegree p.E.natDegree):ℤ)+
   (1-(β:ℤ))*(1658000*t.natDegree+4425000*U.card)<=76761722*t.natDegree:=by
  rcases(show β=0\/β=1 by omega) with rfl|rfl
  ·rw[tight rfl]
   rw[show Fintype.card (DC.akH.upc true 2200 13537 t.natDegree p.E.natDegree)=
    Fintype.card (DC.akH.uru 2200 13537 t.natDegree p.E.natDegree) by rfl,
    DC.akH.ehl _ _ c]
   omega
  cases p.tight with
  | false=>
   rw[show Fintype.card (DC.akH.upc false 2200 13537 t.natDegree p.E.natDegree)=
    Fintype.card (DC.akH.a5W 2200 13537 t.natDegree) by rfl,
    DC.akH.fQm]
   omega
  | true=>
   rw[show Fintype.card (DC.akH.upc true 2200 13537 t.natDegree p.E.natDegree)=
    Fintype.card (DC.akH.uru 2200 13537 t.natDegree p.E.natDegree) by rfl,
    DC.akH.ehl _ _ c]
   omega
 have d:=mul_le_mul_of_nonneg_right a
  (show (0:ℤ)<=260000000*q+2200*mixed q f.F+1 by positivity)
 unfold DC.auN.aBU
 rw[Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,
  Fintype.card_prod,Fintype.card_prod,DC.aBP.count,
  Fintype.card_prod,DC.aBP.count,Fintype.card_prod,cRl,Fintype.card_subtype]
 simp only[Fintype.card_fin]
 unfold agh count
 rw[b] at e
 have v:((p.D.natDegree:ℤ)+U.card)<=t.natDegree:=by omega
 have h:=mul_le_mul_of_nonneg_right v
  (show (0:ℤ)<=1100^2*((260000000:ℤ)*q+24537*H+1) by positivity)
 dsimp only[H] at h
 rw[show (7700*(7700+1)/2:ℕ)=29648850 by decide,show (2200/2:ℕ)=1100 by decide]
 push_cast
 rw[b] at d ⊢
 linarith only[h,d]
end
section
noncomputable def amA (U:Finset I)(L dt B:ℕ):=ufJ f U L+8800*dt+B
noncomputable def effective (U:Finset I)(L dt B:ℕ):=amA f U L dt B+2200*(f.WF-1048574)
end
end
open DC.ulB
section
def uky(q H e β:ℕ):ℤ:=
 (197321300+4840000*(β:ℤ))*e*(260000000*q+2200*H+1)
def ula(q H M dt β:ℕ):ℤ:=
 (1-(β:ℤ))*(1658000*dt+4425000*M)*(260000000*q+2200*H+1)
def uhF(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ a b M dt o d e β:ℕ):ℤ:=
 RF q (W+11000*e) WF H n₀ n₁ n₃ a b M dt o d
  + 2*ula q H M dt β-uky q H e β
def ugR(t n₀ n₁ n₃ L M dt B o d e β E:ℕ):Prop:=
 32026389668945+120384519*n₃+8807519647*o+555162605*d <
 100000000*t+138041932*n₀+129266907*n₁+511442709*L+217246502*M+148387888*dt+81674*B+2298235*E+
  (if β=0 then 176774920*e+12129838*dt+32373060*M else 159070331*e)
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
  0 < uhF 1 (9138*A48-1+392*(b:ℤ)+392*a+6262*L+2200*n₃+10384*M+8800*dt+B)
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
  0 < uhF 1 (9138*A48-1+392*(b:ℤ)+392*a+6262*L+2200*n₃+10384*M+8800*dt+B)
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
  0 < uhF 2 (9138*A48-1+392*(b:ℤ)+392*a+6262*L+2200*n₃+10384*M+8800*dt+B)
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
  0 < uhF 2 (9138*A48-1+392*(b:ℤ)+392*a+6262*L+2200*n₃+10384*M+8800*dt+B)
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
 (Fintype.card (p.aBU 2200 13537 (260000000*q+2200*mixed q f.F) 7700 9761):ℤ)
  + ula q (mixed q f.F) U.card t.natDegree β <=
  agh q (mixed q f.F) (count f.k 0) U.card t.natDegree
lemma u8B(j:q=1\/q=2)(l:5242874<=f.WF)(U:Finset I)(L dt B o d e β:ℕ)(h:β<=1)
  (height:mixed q f.F<=42*q)(g:5*q<=mixed q f.F)
  (a:ℕ)(m:a=(uhu f).card)(b:count f.k 0+count f.k 1+count f.k 3+(regular f).card+a=2097152)
  (c:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card dt B o d e β a):
  0< uhF q ((ufJ f U L+8800*dt+B:ℕ):ℤ) f.WF (mixed q f.F)
   (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card a U.card dt o d e β:=by
 have W:((ufJ f U L+8800*dt+B:ℕ):ℤ)=9138*A48-1+392*((regular f).card:ℤ)+392*a+6262*L+
   2200*(count f.k 3:ℤ)+10384*U.card+8800*dt+B:=by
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
