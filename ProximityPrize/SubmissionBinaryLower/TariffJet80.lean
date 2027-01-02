import ProximityPrize.SubmissionBinaryLower.PriceJet80
set_option Elab.async false
set_option linter.all false
section UnitCountShape68
namespace ProximityPrize.SubmissionBinaryLower.DC
open Polynomial ubi ubw ucq
open ucK uck ucz DG
open ufW Fa
open scoped BigOperators Classical
section
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open MX LA KW Fe.Gl
namespace akH
lemma fIZ(f:ℕ->ℕ)(n k r a:ℕ)(e:8*n+k=10785)(bound:∀j∈Finset.range 21671,f j<=5400)
  (b:∀i<10886,f i=0)
  (d:∀i<8*n,f (10886+i)=r*(i/8+1))
  (last:∀i< k,f (10886+(8*n+i))=a):
  (∑i∈Finset.range 21671,(5400-f i))+r*(4*n*(n+1))+k*a=21671*5400:=by
 have g:(∑i∈Finset.range 21671,f i)=r*(4*n*(n+1))+k*a:=by
  rw[show 21671=10886+(8*n+k) by omega,Finset.sum_range_add,
   Finset.sum_eq_zero (s:=Finset.range 10886) (fun i c=>b i (Finset.mem_range.mp c)),
   zero_add,Finset.sum_range_add]
  congr 1
  ·rw[<-ei8,Finset.mul_sum]
   exact Finset.sum_congr rfl (fun i c=>d i (Finset.mem_range.mp c))
  calc
   _ = ∑_∈Finset.range k,a:=Finset.sum_congr rfl (fun i c=>last i (Finset.mem_range.mp c))
   _=_:=by simp
 rw[add_assoc,<-g,<-Finset.sum_add_distrib]
 calc
  _ = ∑_∈Finset.range 21671,(5400:ℕ):=Finset.sum_congr rfl (fun j h=>Nat.sub_add_cancel (bound j h))
  _=_:=by simp
lemma iBA(d l:ℕ)(b:l<=d):
  Fintype.card (uru 2700 10870 d l)=82090800*(d-l)+75425664*l:=by
 have c:(∑i∈Finset.range 21671,(5400-lo50 2700 10870 i))=82090800:=by
  have:=fIZ (lo50 2700 10870) 1079 2153 5 5400 (by decide)
   (by intros;unfold lo50 avl;omega)
   (by intros;unfold lo50 avl;omega) (by intros;unfold lo50 avl;omega)
   (by intros;unfold lo50 avl;omega)
  exact(show ∀u:ℕ,u+5*(4*1079*(1079+1))+2153*5400=21671*5400->u=82090800 by intro u;omega) _ this
 have a:(∑i∈Finset.range 21671,(5400-av9 2700 10870 i))=75425664:=by
  have:=fIZ (av9 2700 10870) 771 4617 7 5400 (by decide)
   (by intros;unfold av9 avl;omega)
   (by intros;unfold av9 avl;omega) (by intros;unfold av9 avl;omega)
   (by intros;unfold av9 avl;omega)
  exact(show ∀u:ℕ,u+7*(4*771*(771+1))+4617*5400=21671*5400->u=75425664 by intro u;omega) _ this
 unfold uru
 rw[Fintype.card_sigma]
 simp only[Fintype.card_fin]
 let f:=fun k:ℕ=>2*2700*d-u6i 2700 10870 k d l
 rw[Fin.sum_univ_eq_sum_range f,<-c,<-a,Finset.sum_mul,Finset.sum_mul,<-Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i a
 unfold f u6i
 have E:lo50 2700 10870 i<=av9 2700 10870 i/\av9 2700 10870 i<=5400:=by
  unfold lo50 av9 avl;omega
 apply Nat.sub_eq_of_eq_add
 rw[show 2*2700=5400 by decide]
 zify [b,E.1,E.2,E.1.trans E.2]
 ring
end akH
end
end
end ProximityPrize.SubmissionBinaryLower.DC
end UnitCountShape68
section UnitTollShape68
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
namespace bdG
section
def A48:ℕ:=1476421
noncomputable def ufJ {a b:I->K}{q:ℕ}(f:Model a b q)(U:Finset I)(L:ℕ):ℕ:=
 7200*A48+464*(regular f).card+5580*L+1400*(three f).card+13400*(U).card-1
noncomputable def tY {a b:I->K}{q:ℕ}(f:Model a b q)(U:Finset I)(i:I):ℕ:=
 if f.k i=0 then 0
 else if f.k i=1 then (if i∈U then 0 else 3600)
 else if f.k i=2 then (if i∈regular f then 3832 else 3600)
 else 4300
noncomputable def ufg {a b:I->K}{q:ℕ}(f:Model a b q)(i:I):ℕ:=
 if i∈regular f then 232 else 0
def Ka(q T H m k:ℕ):ℤ:=
 (rankKerD m 2700:ℤ)*(T+1)-q*tH m 2700 -
  ((rankKerD (m-k) 2699:ℤ)*((T:ℤ)-H+1)-q*tH (m-k) 2699)
def uhE(q T H:ℕ)(n₀ n₁ n₃ a b M:ℕ):ℤ:=
 (n₀:ℤ)*Ka q T H 0 0 +
 (n₁:ℤ)*Ka q T H 3600 1 +
 (b:ℤ)*Ka q T H 3600 2 +
 (a:ℤ)*Ka q T H 3832 2 +
 (n₃:ℤ)*Ka q T H 4300 3 +
 (M:ℤ)*(Ka q T H 0 1-Ka q T H 3600 1)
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
   (if i∈m then Ka q T H 3600 1 else 0) +
   (if i∈c then Ka q T H 3600 2 else 0) +
   (if i∈d then Ka q T H 3832 2 else 0) +
   (if i∈n then Ka q T H 4300 3 else 0) +
   (if i∈U then Ka q T H 0 1-Ka q T H 3600 1 else 0):=by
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
  ufJ f U L < ∑ i:I,if i∈Az then 2*DC.al6 (f.k i) (tY f U i) 6390 (10300) (i∈U) else 2*ufg f i:=by
 have d (i:I):
   ((if i∈Az then 2*DC.al6 (f.k i) (tY f U i) 6390 (10300) (i∈U) else 2*ufg f i:ℕ):ℤ) =
    (if i∈regular f then (464:ℤ) else 0) +
    (if i∈three f then (1400:ℤ) else 0) +
    (if i∈Az then (7200:ℤ)+(if f.k i=0 then 5580 else 0) else 0) +
    (if i∈U then (13400:ℤ) else 0):=by
  have y:=n i
  have a (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  by_cases g:i∈U
  ·have b:=x i g
   have l:=a (by omega)
   have e:=j g
   simp[e,l,three,b,tY,DC.al6,g]
  by_cases e:i∈Az
  ·interval_cases b:f.k i
   ·have l:=a (by decide);simp[e,l,three,b,tY,DC.al6,g]
   ·have l:=a (by decide);simp[e,l,three,b,tY,DC.al6,g]
   ·by_cases hr:i∈regular f<;>simp[e,hr,three,b,tY,DC.al6,g]
   ·have l:=a (by decide);simp[e,l,three,b,tY,DC.al6,g]
  ·have w:i ∉ three f:=fun u=>e (c u)
   by_cases hr:i∈regular f<;>simp[e,hr,w,ufg,g]
 have m:((∑ i:I,if i∈Az then 2*DC.al6 (f.k i) (tY f U i) 6390 (10300) (i∈U) else 2*ufg f i:ℕ):ℤ) =
   464*((regular f).card:ℤ)+1400*((three f).card:ℤ)+7200*(Az.card:ℤ) +
   5580*((Az.filter fun i=>f.k i=0).card:ℤ)+13400*((U).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[d,Finset.sum_add_distrib,<- Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 apply Int.ofNat_lt.mp
 rw[m]
 unfold ufJ A48 at *
 omega
def uj2(b c:I->K)(q:ℕ)(S:Finset K)(P:K->K[X])(Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K))(E:Finset K),Q≠0/\Q.natDegree<=21670 /\
  E.card<=2097152*(42*q) /\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=430113400*q) /\
  tG Q wY<=26000000000 /\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0) /\
  (∀ z∈S,(tG Q wY:ℤ) -
   (∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow b c q i):ℤ)) +
   2*(3600:ℤ)*((Az z).card-(A48:ℤ))<=330000000)
def bOk(q:ℕ):aax:=
 ⟨true,1028,9674406031,172,128,427718,10562290989,(if q=1 then 20128471640 else 35029960066),0,0⟩
open ucb
lemma bBT{a b:I->K}{q:ℕ}(f:q=1\/q=2)
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}
  (paid:uj2 a b q S P Az):
  PC a b q S P Az (4580000000000000000*q):=by
 obtain⟨Q,E,qn,qd,exc,ht,wt,van,arE⟩:=paid
 have c:adN a b q (S \ E) P Az (4579999999900000000*q):=
  adN.lineOrder Q 3600 21670 (430113400*q) 26000000000 330000000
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
private lemma uow:
  oN 1048575 2700 10871 2701 =
   ![3649051,6568291800,0,6887343290039100,13948591998151687275,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma uox:
  oN 1048575 2700 10871 10871 =
   ![25712136,156277357110,0,163868496667822350,1207829421563786700525,0,0,0]:=by
 apply Iq 1048575 2700 10871 2701 4085 0 2700 0 2701 0 0 (by decide) _ _ uow
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma uoy:
  ae3 1048575 2700 10871 =
   (25712136,156277357110,163868496667822350,1207829421563786700525):=by
 rw[uj1,uox];rfl
private lemma uot:
  oN 1048575 2699 10866 2700 =
   ![3646350,6560999100,0,6879696350782950,13927945262160082275,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma uou:
  oN 1048575 2699 10866 10866 =
   ![25690467,156075224694,0,163656545709985617,1205715638159160168819,0,0,0]:=by
 apply Iq 1048575 2699 10866 2700 4083 0 2699 0 2700 0 0 (by decide) _ _ uot
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a
  constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma uov:
  ae3 1048575 2699 10866 =
   (25690467,156075224694,163656545709985617,1205715638159160168819):=by
 rw[uj1,uou];rfl
lemma un8(W q T:ℕ)(h:1048575*10870<=W)(r:q*10870<=T+1):
  (aay 1048575 W 2700 q T 10870 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*25712136-q*156277357110) -
    (((T:ℤ)+1)*163868496667822350-q*1207829421563786700525):=by
 have a:=ulF 1048575 W 2700 q T 10870 1 (by decide) (by decide) h r
 dsimp only at a
 rw[uoy] at a
 dsimp only at a
 zify at a
 linear_combination a
lemma un5(W WF q T H:ℕ)(c:WF<=W)(b:H<=T)
  (h:1048575*10865<=W-WF)(r:q*10865<=T-H+1):
  (aay 1048575 (W-WF) 2699 q (T-H) 10865 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*25690467-q*156075224694) -
    (((T:ℤ)-H+1)*163656545709985617-q*1205715638159160168819):=by
 have a:=ulF 1048575 (W-WF) 2699 q (T-H) 10865 2 (by decide) (by decide) h r
 dsimp only at a
 rw[uov] at a
 dsimp only at a
 zify [c,b] at a
 linear_combination a
end
section
def agh(q H n₀ M dt:ℕ):ℤ:=
 let T:=430000000*q
 (n₀:ℤ)*20419245*((T:ℤ)+15480*H+1)+
 (dt:ℤ)*82090800*((T:ℤ)+2700*H+1)+
 ((dt:ℤ)*1350^2+(M:ℤ)*(11650^2-1350^2))*((T:ℤ)+24370*H+1)
def amx(q o d a:ℕ):ℤ:=
 (q:ℤ)*(703262048713937476+62750296429500000*d+((o:ℤ)+3)*(2*((o:ℤ)+3)+1)*(43000000000+430140000*d))
def RF(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ a b M dt o d:ℕ):ℤ:=
 let T:=430000000*q
 ((W+1)*(((T:ℤ)+1)*25712136-q*156277357110) -
  (((T:ℤ)+1)*163868496667822350-q*1207829421563786700525)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*25690467-q*156075224694) -
  (((T:ℤ)-H+1)*163656545709985617-q*1205715638159160168819)) -
 2*(uhE q T H n₀ n₁ n₃ a b M +
  (a:ℤ)*(MY 3832 2700 232 10870:ℤ)*((T:ℤ)+2700*H+1) +
  agh q H n₀ M dt)-amx q o d (2*n₀+dt)
end
section
lemma ulu:
  rankKerD 0 2700=0/\tH 0 2700=0:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma ult:
  rankKerD 0 2699=0/\tH 0 2699=0:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma ulx:
  rankKerD 3600 2700=25161841350/\tH 3600 2700=86222169325275:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma ulw:
  rankKerD 3599 2699=25139161350/\tH 3599 2699=86117823504525:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma ulv:
  rankKerD 3598 2699=25123373999/\tH 3598 2699=86047907119277:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma ulz:
  rankKerD 3832 2700=28972781578/\tH 3832 2700=103531322971987:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma uly:
  rankKerD 3830 2699=28930711035/\tH 3830 2699=103332037681685:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma ul1:
  rankKerD 4300 2700=37545051700/\tH 4300 2700=145367470843375:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
lemma ul0:
  rankKerD 4297 2699=37475823797/\tH 4297 2699=145011893150833:=
 lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)
end
section
variable {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
section
abbrev Data(U:Finset I)(S:Finset K)(P:K->K[X])(t:K[X]):=
 DC.auN f.F BinaryIRSProfile.domain (linePow u₀ u₁ q) f.k U S P t (mixed q f.F)
lemma u1k(U:Finset I)(S:Finset K)(P:K->K[X])(t:K[X])(p:Data f U S P t)
  (b:p.E.natDegree=U.card)(d:p.D.natDegree+p.E.natDegree<=t.natDegree)
  {β:ℕ}(g:β=0)(tight:β=0->p.tight=true):
  (Fintype.card (p.aBU 2700 10870 (430000000*q+2700*mixed q f.F) 6390 10300):ℤ)+
   (1-(β:ℤ))*(0*t.natDegree+6665136*U.card)*(430000000*q+2700*mixed q f.F+1)
   <= agh q (mixed q f.F) (count f.k 0) U.card t.natDegree:=by
 let H:=mixed q f.F
 let T:=430000000*q
 have e:p.E.natDegree<=t.natDegree:=by omega
 have a:(Fintype.card (DC.akH.upc p.tight 2700 10870 t.natDegree p.E.natDegree):ℤ)+
   (1-(β:ℤ))*(0*t.natDegree+6665136*U.card)<=82090800*t.natDegree:=by
  subst β
  rw[tight rfl]
  rw[show Fintype.card (DC.akH.upc true 2700 10870 t.natDegree p.E.natDegree)=
    Fintype.card (DC.akH.uru 2700 10870 t.natDegree p.E.natDegree) by rfl,
    DC.akH.iBA _ _ e]
  omega
 have c:=mul_le_mul_of_nonneg_right a
  (show (0:ℤ)<=430000000*q+2700*mixed q f.F+1 by positivity)
 unfold DC.auN.aBU
 rw[Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,
  Fintype.card_prod,Fintype.card_prod,DC.aBP.count,
  Fintype.card_prod,DC.aBP.count,Fintype.card_prod,cRl,Fintype.card_subtype]
 simp only[Fintype.card_fin]
 unfold agh count
 rw[b] at d
 have v:((p.D.natDegree:ℤ)+U.card)<=t.natDegree:=by omega
 have h:=mul_le_mul_of_nonneg_right v
  (show (0:ℤ)<=1350^2*((430000000:ℤ)*q+24370*H+1) by positivity)
 dsimp only[H] at h
 rw[show (6390*(6390+1)/2:ℕ)=20419245 by decide,show (2700/2:ℕ)=1350 by decide]
 push_cast
 rw[b] at c ⊢
 linarith only[h,c]
end
section
noncomputable def amA (U:Finset I)(L dt B:ℕ):=ufJ f U L+10800*dt+B
noncomputable def effective (U:Finset I)(L dt B:ℕ):=amA f U L dt B+2700*(f.WF-1048574)
noncomputable def exceptional:=(Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card
lemma part(e:∀i,f.k i<=3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptional f=2097152:=by
 let c:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 have j:(three f).card=count f.k 3:=rfl
 have b:count f.k 0+count f.k 1+count f.k 3+(regular f).card+c.card=2097152:=by
  have l: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
   intro i
   have m:=e i
   have a (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   ·simp[a (by decide)]
   ·simp[a (by decide)]
   ·by_cases hr:i∈regular f<;>simp[hr]
   ·simp[a (by decide)]
  have g:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=>l i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,ahk.ahW] at g
  have d:(Finset.univ.filter fun i:I=>i∈regular f)=regular f:=by ext i;simp
  rw[d] at g
  exact g
 exact b
end
section
noncomputable def high:=Finset.univ.filter fun i:I=>f.k i=2
lemma floor(a:∀i,f.k i<=3):
  2097152=(high f).card+count f.k 0+count f.k 1+count f.k 3/\(high f).card<=2097152:=by
 refine⟨?_,(Finset.card_le_univ _).trans ahk.ahW.le⟩
 have b (i:I):(if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0)+
   (if f.k i=3 then 1 else 0)+(if f.k i=2 then 1 else 0)=1:=by
  have:=a i
  interval_cases v:f.k i<;>simp[v]
 have h:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=>b i)
 simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
  Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,ahk.ahW] at h
 unfold high
 rw[show N=2097152 by decide] at h
 unfold count
 omega
lemma cRK(U:Finset I)(i:I)(a:i∈high f):
  15300<=UL (tY f U i) (f.k i) 2700:=by
 have h:f.k i=2:=(Finset.mem_filter.mp a).2
 simp[tY,UL,h]
 split_ifs<;>decide
