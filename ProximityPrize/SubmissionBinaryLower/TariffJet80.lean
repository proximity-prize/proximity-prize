import ProximityPrize.SubmissionBinaryLower.PriceJet80
set_option Elab.async false
set_option linter.all false
section UnitCountShape68
namespace ProximityPrize.SubmissionBinaryLower.ub7
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
section
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
namespace Fixed
theorem countRows80(f:ℕ→ℕ)(n k r a:ℕ)(size:8*n+k=10785)(bound:∀j∈Finset.range 21671,f j<=5400)
  (start:∀i<10886,f i=0)
  (mid:∀i<8*n,f (10886+i)=r*(i/8+1))
  (last:∀i< k,f (10886+(8*n+i))=a):
  (∑i∈Finset.range 21671,(5400-f i))+r*(4*n*(n+1))+k*a=21671*5400:=by
 have eq:(∑i∈Finset.range 21671,f i)=r*(4*n*(n+1))+k*a:=by
  rw[show 21671=10886+(8*n+k) by omega,Finset.sum_range_add,
   Finset.sum_eq_zero (s:=Finset.range 10886) (fun i hi=>start i (Finset.mem_range.mp hi)),
   zero_add,Finset.sum_range_add]
  congr 1
  ·rw[<-uApl,Finset.mul_sum]
   exact Finset.sum_congr rfl (fun i hi=>mid i (Finset.mem_range.mp hi))
  calc
   _ = ∑_∈Finset.range k,a:=Finset.sum_congr rfl (fun i hi=>last i (Finset.mem_range.mp hi))
   _=_:=by simp
 rw[add_assoc,<-eq,<-Finset.sum_add_distrib]
 calc
  _ = ∑_∈Finset.range 21671,(5400:ℕ):=Finset.sum_congr rfl (fun j hj=>Nat.sub_add_cancel (bound j hj))
  _=_:=by simp
theorem sizeRows80(d l:ℕ)(le:l<=d):
  Fintype.card (uru 2700 10870 d l)=82090800*(d-l)+75425664*l:=by
 have lo:(∑i∈Finset.range 21671,(5400-lo50 2700 10870 i))=82090800:=by
  have:=countRows80 (lo50 2700 10870) 1079 2153 5 5400 (by decide)
   (by intros;unfold lo50 unit50;omega)
   (by intros;unfold lo50 unit50;omega) (by intros;unfold lo50 unit50;omega)
   (by intros;unfold lo50 unit50;omega)
  exact(show ∀u:ℕ,u+5*(4*1079*(1079+1))+2153*5400=21671*5400->u=82090800 by intro u;omega) _ this
 have hi:(∑i∈Finset.range 21671,(5400-hi50 2700 10870 i))=75425664:=by
  have:=countRows80 (hi50 2700 10870) 771 4617 7 5400 (by decide)
   (by intros;unfold hi50 unit50;omega)
   (by intros;unfold hi50 unit50;omega) (by intros;unfold hi50 unit50;omega)
   (by intros;unfold hi50 unit50;omega)
  exact(show ∀u:ℕ,u+7*(4*771*(771+1))+4617*5400=21671*5400->u=75425664 by intro u;omega) _ this
 unfold uru
 rw[Fintype.card_sigma]
 simp only[Fintype.card_fin]
 let f:=fun k:ℕ=>2*2700*d-u6i 2700 10870 k d l
 rw[Fin.sum_univ_eq_sum_range f,<-lo,<-hi,Finset.sum_mul,Finset.sum_mul,<-Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i hi
 unfold f u6i
 have E:lo50 2700 10870 i<=hi50 2700 10870 i/\hi50 2700 10870 i<=5400:=by
  unfold lo50 hi50 unit50;omega
 apply Nat.sub_eq_of_eq_add
 rw[show 2*2700=5400 by decide]
 zify [le,E.1,E.2,E.1.trans E.2]
 ring
end Fixed
end
end
end ProximityPrize.SubmissionBinaryLower.ub7
end UnitCountShape68
section UnitTollShape68
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz udC ueS
open udH uda udR
open ucF (cut)
open udj (regular three interpolate)
open ucg (count)
open ubx (linePow udz)
open udo (CapWitness)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
open uht
namespace Beam80
section
def A48:ℕ:=1476501
noncomputable def ufJ {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(U:Finset I)(L:ℕ):ℕ:=
 7200*A48+464*(regular f).card+5580*L+1400*(three f).card+13400*(U).card-1
noncomputable def ucC {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(U:Finset I)(i:I):ℕ:=
 if f.k i=0 then 0
 else if f.k i=1 then (if i∈U then 0 else 3600)
 else if f.k i=2 then (if i∈regular f then 3832 else 3600)
 else 4300
noncomputable def ufg {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ:=
 if i∈regular f then 232 else 0
def uc6(q T H m k:ℕ):ℤ:=
 (rankKerD m 2700:ℤ)*(T+1)-q*localMoment m 2700 -
  ((rankKerD (m-k) 2699:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 2699)
def uhE(q T H:ℕ)(n₀ n₁ n₃ nᵣ nₑ M:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 0 0 +
 (n₁:ℤ)*uc6 q T H 3600 1 +
 (nₑ:ℤ)*uc6 q T H 3600 2 +
 (nᵣ:ℤ)*uc6 q T H 3832 2 +
 (n₃:ℤ)*uc6 q T H 4300 3 +
 (M:ℤ)*(uc6 q T H 0 1-uc6 q T H 3600 1)
theorem un7{u₀ u₁:I->K}{q:ℕ}
  (f:Model u₀ u₁ q)(U:Finset I)(u1:∀i∈U,f.k i=1)(T H:ℕ)(kcap: ∀ i,f.k i<=3):
  let exc2:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
  (∑ i:I,uc6 q T H (ucC f U i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card (U).card:=by
 dsimp only
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have hpart: ∀ i:I,
   uc6 q T H (ucC f U i) (f.k i) =
   (if i∈s0 then uc6 q T H 0 0 else 0) +
   (if i∈s1 then uc6 q T H 3600 1 else 0) +
   (if i∈s2e then uc6 q T H 3600 2 else 0) +
   (if i∈s2r then uc6 q T H 3832 2 else 0) +
   (if i∈s3 then uc6 q T H 4300 3 else 0) +
   (if i∈U then uc6 q T H 0 1-uc6 q T H 3600 1 else 0):=by
  intro i
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  by_cases hj:i∈U
  ·have hki:=u1 i hj
   have nr:=notreg (by omega)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ucC,hj]
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC,hj]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC,hj]
  ·by_cases hr:i∈regular f<;>simp[s0,s1,s2e,s2r,s3,hki,hr,ucC,hj]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC,hj]
 simp only[hpart,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
end
section
theorem un6{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
  (U:Finset I)(u1:∀i∈U,f.k i=1)(kcap: ∀ i,f.k i<=3)(wfLo:5242874<=f.WF)(wfHi:f.WF<=5623163)
  (L:ℕ)(Az:Finset I)(low:L<=(Az.filter fun i=>f.k i=0).card)(many:A48<=Az.card)(forced:three f⊆Az)(joint:U⊆Az)
  :
  ufJ f U L < ∑ i:I,if i∈Az then 2*ub7.fitted (f.k i) (ucC f U i) 6390 (10300) (i∈U) else 2*ufg f i:=by
 have hsplit (i:I):
   ((if i∈Az then 2*ub7.fitted (f.k i) (ucC f U i) 6390 (10300) (i∈U) else 2*ufg f i:ℕ):ℤ) =
    (if i∈regular f then (464:ℤ) else 0) +
    (if i∈three f then (1400:ℤ) else 0) +
    (if i∈Az then (7200:ℤ)+(if f.k i=0 then 5580 else 0) else 0) +
    (if i∈U then (13400:ℤ) else 0):=by
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  by_cases hj:i∈U
  ·have hki:=u1 i hj
   have nr:=notreg (by omega)
   have hA:=joint hj
   simp[hA,nr,three,hki,ucC,ub7.fitted,hj]
  by_cases hA:i∈Az
  ·interval_cases hki:f.k i
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,ucC,ub7.fitted,hj]
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,ucC,ub7.fitted,hj]
   ·by_cases hr:i∈regular f<;>simp[hA,hr,three,hki,ucC,ub7.fitted,hj]
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,ucC,ub7.fitted,hj]
  ·have n3:i ∉ three f:=fun h3=>hA (forced h3)
   by_cases hr:i∈regular f<;>simp[hA,hr,n3,ufg,hj]
 have hsum:((∑ i:I,if i∈Az then 2*ub7.fitted (f.k i) (ucC f U i) 6390 (10300) (i∈U) else 2*ufg f i:ℕ):ℤ) =
   464*((regular f).card:ℤ)+1400*((three f).card:ℤ)+7200*(Az.card:ℤ) +
   5580*((Az.filter fun i=>f.k i=0).card:ℤ)+13400*((U).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[hsplit,Finset.sum_add_distrib,<- Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 apply Int.ofNat_lt.mp
 rw[hsum]
 unfold ufJ A48 at *
 omega
def uj2(u₀ u₁:I->K)(q:ℕ)(S:Finset K)(P:K->K[X])(Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K))(E:Finset K),Q≠0/\Q.natDegree<=21670 /\
  E.card<=2097152*(42*q) /\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=430113400*q) /\
  ubm Q wY<=26000000000 /\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0) /\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(3600:ℤ)*((Az z).card-(A48:ℤ))<=330000000)
def gateWitness(q:ℕ):CapWitness:=
 ⟨true,1028,9674406031,172,128,427798,10562345293,(if q=1 then 20234654172 else 35189233865),0,0⟩
open ucb
theorem pay47{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}
  (paid:uj2 u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (4580000000000000000*q):=by
 obtain⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (4579999999900000000*q):=
  SliceTicket.lineOrder Q 3600 21670 (430113400*q) 26000000000 330000000
   (gateWitness q) (by rcases hq with rfl|rfl<;>decide+kernel) qn qd ht wt
   (fun z hz=>van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=>by
    have h:=deficit z (Finset.mem_sdiff.mp hz).1
    have ha:A48<=ubx.A:=by decide
    omega)
 refine⟨E,1,fun _=>S \ E,fun _=>4579999999900000000*q,fun _=>Finset.sdiff_subset,?_,fun _=>ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
end
section
private theorem uow:
  affineMoments 1048575 2700 10871 2701 =
   ![3649051,6568291800,0,6887343290039100,13948591998151687275,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uox:
  affineMoments 1048575 2700 10871 10871 =
   ![25712136,156277357110,0,163868496667822350,1207829421563786700525,0,0,0]:=by
 apply udB 1048575 2700 10871 2701 4085 0 2700 0 2701 0 0 (by decide) _ _ uow
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uoy:
  moments 1048575 2700 10871 =
   (25712136,156277357110,163868496667822350,1207829421563786700525):=by
 rw[uj1,uox];rfl
private theorem uot:
  affineMoments 1048575 2699 10866 2700 =
   ![3646350,6560999100,0,6879696350782950,13927945262160082275,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uou:
  affineMoments 1048575 2699 10866 10866 =
   ![25690467,156075224694,0,163656545709985617,1205715638159160168819,0,0,0]:=by
 apply udB 1048575 2699 10866 2700 4083 0 2699 0 2700 0 0 (by decide) _ _ uot
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uov:
  moments 1048575 2699 10866 =
   (25690467,156075224694,163656545709985617,1205715638159160168819):=by
 rw[uj1,uou];rfl
theorem un8(W q T:ℕ)(h:1048575*10870<=W)(r:q*10870<=T+1):
  (linearDimension 1048575 W 2700 q T 10870 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*25712136-q*156277357110) -
    (((T:ℤ)+1)*163868496667822350-q*1207829421563786700525):=by
 have ss:=ulF 1048575 W 2700 q T 10870 1 (by decide) (by decide) h r
 dsimp only at ss
 rw[uoy] at ss
 dsimp only at ss
 zify at ss
 linear_combination ss
theorem un5(W WF q T H:ℕ)(hW:WF<=W)(hT:H<=T)
  (h:1048575*10865<=W-WF)(r:q*10865<=T-H+1):
  (linearDimension 1048575 (W-WF) 2699 q (T-H) 10865 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*25690467-q*156075224694) -
    (((T:ℤ)-H+1)*163656545709985617-q*1205715638159160168819):=by
 have cs:=ulF 1048575 (W-WF) 2699 q (T-H) 10865 2 (by decide) (by decide) h r
 dsimp only at cs
 rw[uov] at cs
 dsimp only at cs
 zify [hW,hT] at cs
 linear_combination cs
end
section
def slot(q H n₀ M dt:ℕ):ℤ:=
 let T:=430000000*q
 (n₀:ℤ)*20419245*((T:ℤ)+15480*H+1)+
 (dt:ℤ)*82090800*((T:ℤ)+2700*H+1)+
 ((dt:ℤ)*1350^2+(M:ℤ)*(11650^2-1350^2))*((T:ℤ)+24370*H+1)
def graphBill(q o d n77:ℕ):ℤ:=
 (q:ℤ)*(703262048713937476+62750296429500000*d+2*(o:ℤ)*(2*(o:ℤ)+1)*(43000000000+430140000*d))
def ueB(q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ nᵣ nₑ M dt o d:ℕ):ℤ:=
 let T:=430000000*q
 ((W+1)*(((T:ℤ)+1)*25712136-q*156277357110) -
  (((T:ℤ)+1)*163868496667822350-q*1207829421563786700525)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*25690467-q*156075224694) -
  (((T:ℤ)-H+1)*163656545709985617-q*1205715638159160168819)) -
 2*(uhE q T H n₀ n₁ n₃ nᵣ nₑ M +
  (nᵣ:ℤ)*(feeRows 3832 2700 232 10870:ℤ)*((T:ℤ)+2700*H+1) +
  slot q H n₀ M dt)-graphBill q o d (2*n₀+dt)
end
section
theorem ulu:
  rankKerD 0 2700=0/\localMoment 0 2700=0:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem ult:
  rankKerD 0 2699=0/\localMoment 0 2699=0:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem ulx:
  rankKerD 3600 2700=25161841350/\localMoment 3600 2700=86222169325275:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem ulw:
  rankKerD 3599 2699=25139161350/\localMoment 3599 2699=86117823504525:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem ulv:
  rankKerD 3598 2699=25123373999/\localMoment 3598 2699=86047907119277:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem ulz:
  rankKerD 3832 2700=28972781578/\localMoment 3832 2700=103531322971987:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem uly:
  rankKerD 3830 2699=28930711035/\localMoment 3830 2699=103332037681685:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem ul1:
  rankKerD 4300 2700=37545051700/\localMoment 4300 2700=145367470843375:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
theorem ul0:
  rankKerD 4297 2699=37475823797/\localMoment 4297 2699=145011893150833:=
 ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)
end
section
variable {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
section
abbrev Data(U:Finset I)(S:Finset K)(P:K->K[X])(t:K[X]):=
 ub7.FixedData f.F BinaryIRSProfile.domain (linePow u₀ u₁ q) f.k U S P t (mixed q f.F)
theorem u1k(U:Finset I)(S:Finset K)(P:K->K[X])(t:K[X])(p:Data f U S P t)
  (ed:p.E.natDegree=U.card)(dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
  {β:ℕ}(bl:β=0)(tight:β=0->p.tight=true):
  (Fintype.card (p.Charge 2700 10870 (430000000*q+2700*mixed q f.F) 6390 10300):ℤ)+
   (1-(β:ℤ))*(0*t.natDegree+6665136*U.card)*(430000000*q+2700*mixed q f.F+1)
   <= slot q (mixed q f.F) (count f.k 0) U.card t.natDegree:=by
 let H:=mixed q f.F
 let T:=430000000*q
 have le:p.E.natDegree<=t.natDegree:=by omega
 have cap:(Fintype.card (ub7.Fixed.upc p.tight 2700 10870 t.natDegree p.E.natDegree):ℤ)+
   (1-(β:ℤ))*(0*t.natDegree+6665136*U.card)<=82090800*t.natDegree:=by
  subst β
  rw[tight rfl]
  rw[show Fintype.card (ub7.Fixed.upc true 2700 10870 t.natDegree p.E.natDegree)=
    Fintype.card (ub7.Fixed.uru 2700 10870 t.natDegree p.E.natDegree) by rfl,
    ub7.Fixed.sizeRows80 _ _ le]
  omega
 have pc:=mul_le_mul_of_nonneg_right cap
  (show (0:ℤ)<=430000000*q+2700*mixed q f.F+1 by positivity)
 unfold ub7.FixedData.Charge
 rw[Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,
  Fintype.card_prod,Fintype.card_prod,ub7.Mandatory.count,
  Fintype.card_prod,ub7.Mandatory.count,Fintype.card_prod,box_card,Fintype.card_subtype]
 simp only[Fintype.card_fin]
 unfold slot count
 rw[ed] at dd
 have v:((p.D.natDegree:ℤ)+U.card)<=t.natDegree:=by omega
 have h:=mul_le_mul_of_nonneg_right v
  (show (0:ℤ)<=1350^2*((430000000:ℤ)*q+24370*H+1) by positivity)
 dsimp only[H] at h
 rw[show (6390*(6390+1)/2:ℕ)=20419245 by decide,show (2700/2:ℕ)=1350 by decide]
 push_cast
 rw[ed] at pc ⊢
 linarith only[h,pc]
end
section
noncomputable def workload (U:Finset I)(L dt B:ℕ):=ufJ f U L+10800*dt+B
noncomputable def effective (U:Finset I)(L dt B:ℕ):=workload f U L dt B+2700*(f.WF-1048574)
noncomputable def exceptional:=(Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card
theorem part(kcap:∀i,f.k i<=3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptional f=2097152:=by
 let exc2:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 have h3eq:(three f).card=count f.k 3:=rfl
 have hpart:count f.k 0+count f.k 1+count f.k 3+(regular f).card+exc2.card=2097152:=by
  have hp: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
   intro i
   have hk:=kcap i
   have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   ·simp[notreg (by decide)]
   ·simp[notreg (by decide)]
   ·by_cases hr:i∈regular f<;>simp[hr]
   ·simp[notreg (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=>hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at hs
  have hreg:(Finset.univ.filter fun i:I=>i∈regular f)=regular f:=by ext i;simp
  rw[hreg] at hs
  exact hs
 exact hpart
end
section
noncomputable def high:=Finset.univ.filter fun i:I=>f.k i=2
theorem floor(kcap:∀i,f.k i<=3):
  2097152=(high f).card+count f.k 0+count f.k 1+count f.k 3/\(high f).card<=2097152:=by
 refine⟨?_,(Finset.card_le_univ _).trans BinaryLargeGap.index_card.le⟩
 have hp (i:I):(if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0)+
   (if f.k i=3 then 1 else 0)+(if f.k i=2 then 1 else 0)=1:=by
  have:=kcap i
  interval_cases v:f.k i<;>simp[v]
 have h:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=>hp i)
 simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
  Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at h
 unfold high
 rw[show N=2097152 by decide] at h
 unfold count
 omega
theorem high_ord(U:Finset I)(i:I)(hi:i∈high f):
  15300<=resultantOrder (ucC f U i) (f.k i) 2700:=by
 have h:f.k i=2:=(Finset.mem_filter.mp hi).2
 simp[ucC,resultantOrder,h]
 split_ifs<;>decide
end
end
end Beam80
end ProximityPrize.SubmissionBinaryLower.ueX
end UnitTollShape68
