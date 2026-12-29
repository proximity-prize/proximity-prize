import ProximityPrize.SubmissionBinaryLower.FourthRoofWr48
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthCloseCost47
import ProximityPrize.SubmissionBinaryLower.PackOfFourthTVal47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveLoss47
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucD.Taper77
open Polynomial ubi ucn Tip52
open scoped Classical BigOperators
set_option maxHeartbeats 2600000
set_option maxRecDepth 6200
local notation (priority := high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2]
private theorem take (d:Deck L) (e:Deck L):
 (d.overlay e).cost=d.cost+e.cost+2*(∑ k∈e.keys,weight d k*e.wt k):=by
 rw[Deck.u7x]
 simp only[weight,ite_mul,zero_mul]
private theorem two (P:L[X]) (y z:L):keyMatches [y,z] P↔P.eval 0=y/\P.coeff 1=z:=by
 rw[us6]
 simp only[keyMatches,List.length_singleton,Fin.forall_fin_one,Fin.val_zero,
  u2w,zero_add]
 simp[eq_comm]
private theorem one (P:L[X]) (y:L):keyMatches [y] P↔P.eval 0=y:=by
 simp[keyMatches,coeff_zero_eq_eval_zero]
private noncomputable def headDeck (y:L) (a:ℕ) (ha:10000<=a/\5 ∣ a):Deck L where
 keys:={[y]}
 wt:=fun _ => a
 pos:=by intro k hk;simp at hk;subst k;simp
 unit:=fun _ _ => ha
private theorem head (d:Deck L) (y:L) (sm:weight d [y]<=10000) :
 ∃ e:Deck L,e.cost ≤ d.cost+2450250000/\[y]∈e.keys/\44000 ≤ e.wt [y]/\
  ∀ P:L[X],d.reward P+(if P.eval 0=y then 40500 else 0) ≤ e.reward P/\
   e.count P<=d.count P+2:=by
 let a:=if [y]∈d.keys then 40500 else 44000
 have ha:10000<=a/\5 ∣ a:=by unfold a;split <;> decide
 refine ⟨d.overlay (headDeck y a ha),?_,Finset.mem_union.mpr (.inr (by simp[headDeck])),?_,?_⟩
 ·rw [take]
  simp only [Deck.cost,headDeck,Finset.sum_singleton]
  unfold a
  unfold weight at *
  split_ifs at * <;> omega
 ·by_cases h:[y]∈d.keys
  ·have hn:=(d.unit _ h).1
   simp [Deck.overlay,headDeck,a,h]
   omega
  simp[Deck.overlay,headDeck,a,h]
 intro P
 constructor
 ·rw [Deck.u49]
  apply Nat.add_le_add_left
  simp only [Deck.reward,headDeck,Finset.sum_singleton,one]
  unfold a
  split_ifs <;> omega
 refine (Deck.u48 _ _ _).trans (Nat.add_le_add_left ?_ _)
 simp only [Deck.count,headDeck,Finset.sum_singleton]
 split <;> decide
private noncomputable def twin (y w:L) (c:List L) (len:2<=c.length):Deck L where
 keys:={[y],c,[y,w]}
 wt:=fun k=>if k=[y] then 27000 else 13500
 pos:=by
  intro k hk
  simp at hk
  rcases hk with rfl|rfl|rfl
  ·simp
  ·intro h;simp[h] at len
  ·simp
 unit:=by intro k _;split<;>exact ⟨by decide,by decide⟩
private theorem branch (f h:BiPoly L) (x y:L) (fc:f.natDegree<=5) (hc:h.natDegree=4)
 (fo:OrdinaryOrder (shiftBi x y f) 2) (ho:OrdinaryOrder (shiftBi x y h) 2)
 (ex:¬OrdinaryOrder (shiftBi x y f) 3\/¬OrdinaryOrder (shiftBi x y h) 3)
 (hodd:∀j:ℕ,j%2=1->(shiftBi x y h).coeff j=0)
 (fodd:∀a b:ℕ,a%2=1->b%2=1->((shiftBi x y f).coeff b).coeff a=0)
 (fe:∀j,(shiftBi x y f).coeff (2*j+1)=((shiftBi x y h).coeff (2*j)).derivative)
 (V:Finset L) (size:V.card=2) (d:Deck L)
 (weight_eq:∀k:List L,k.head?=some y->weight d k=0\/weight d k=10000\/weight d k=20000)
 (F:L[X]->Prop)
 (graph:∀P,F P->h.eval P≠0/\f.eval P=h.eval P*P.derivative)
 (raw:∀P,F P->d.reward (taylor x P)=10000*rootMultiplicity x (h.eval P))
 (full:∀z∈V,∃P,F P/\(taylor x P).eval 0=y/\(taylor x P).coeff 1=z)
 (hit:∀P,F P->(taylor x P).eval 0=y->(taylor x P).coeff 1∈V):
 ∃e:Deck L,e.cost<=d.cost+2450250000/\[y]∈e.keys/\44000<=e.wt [y]/\∀P,F P->
  d.reward (taylor x P)+(if (taylor x P).eval 0=y then 40500 else 0)<=e.reward (taylor x P)/\
  e.count (taylor x P)<=d.count (taylor x P)+2:=by
 by_cases sm:weight d [y]<=10000
 ·obtain ⟨e,c,k,w,pay⟩:=head d y sm
  exact ⟨e,c,k,w,fun P _=>pay (taylor x P)⟩
 have lo:=weight_eq [y] rfl
 have main70:weight d [y]=20000:=by omega
 have v (P:L[X]) (hp:F P) (py:(taylor x P).eval 0=y) {z:L} (pz:(taylor x P).coeff 1=z)
  (i:ℕ) (budget:10000*i<weight d [y]+weight d [y,z]):(taylor x (h.eval P)).coeff i=0:=by
  have a:=uApj d py pz
  rw[raw P hp] at a
  have ne:=(graph P hp).1
  have lb:i+1<=rootMultiplicity x (h.eval P):=by omega
  have b:=(le_rootMultiplicity_iff ne).mp lb
  obtain ⟨c,e⟩:=b
  apply X_pow_dvd_iff.mp _ _ (show i < i+1 by omega)
  rw[e,taylor_mul,taylor_pow]
  simp[taylor_apply,add_comm]
 obtain ⟨z,w,ne,eq,larger⟩:∃z w:L,z≠w/\V={z,w}/\weight d [y,w]<=weight d [y,z]:=by
  obtain ⟨z,w,ne,eq⟩:=Finset.card_eq_two.mp size
  obtain a|a:=le_total (weight d [y,w]) (weight d [y,z])
  ·exact ⟨z,w,ne,eq,a⟩
  ·exact ⟨w,z,ne.symm,eq.trans (Finset.pair_comm z w),a⟩
 have zc:=weight_eq [y,z] rfl
 have wc:=weight_eq [y,w] rfl
 obtain ⟨c,len,neq,cap,atZ,onZ⟩:∃c:List L,2<=c.length/\c≠[y,w]/\
  2*weight d [y]+weight d c+weight d [y,w]<=50000/\
  (∀Q:L[X],keyMatches c Q->Q.coeff 1=z)/\
  ∀Q,F Q->(taylor x Q).eval 0=y->(taylor x Q).coeff 1=z->keyMatches c (taylor x Q):=by
  by_cases easy:2*weight d [y]+weight d [y,z]+weight d [y,w]<=50000
  ·exact ⟨[y,z],le_rfl,by simp[ne],easy,fun Q h=>((two _ _ _).mp h).2,fun Q _ hy hz=>(two _ _ _).mpr ⟨hy,hz⟩⟩
  obtain ⟨P,hp,py,pz⟩:=full z (by simp[eq])
  obtain ⟨W,hw,wy,wz⟩:=full w (by simp[eq])
  have n:(taylor x P).coeff 1≠(taylor x W).coeff 1:=by rwa [pz,wz]
  obtain ⟨r,u⟩:=uDfv f h x y fc hc fo ho ex hodd fodd fe py wy (graph P hp).2
   (graph W hw).2 n (v P hp py pz 2 (by omega))
  have h0:weight d [y]=20000/\weight d [y,z]=20000/\weight d [y,w]=0:=by
   have hw0:weight d [y]+weight d [y,w]<=20000:=by
    by_contra! hg
    exact r (v W hw wy wz 2 (by omega))
   omega
  have br:=uApj d py pz
  rw[raw P hp] at br
  obtain ⟨c,len,cost,atZ,common⟩:=key60 (lc:=10000) (by decide) _ py pz (raw P hp) (by omega) h0.1 h0.2.1 weight_eq
  have neq:c≠[y,w]:=by intro a;rw[a] at len;simp at len
  refine ⟨c,by omega,neq,by omega,atZ,?_⟩
  intro Q hq qy qz
  apply common
  have conv (S:L[X]) (hs:F S):(shiftBi x y f).eval (taylor x S-C y)=(shiftBi x y h).eval (taylor x S-C y)*(taylor x S-C y).derivative:=by
   rw[unu,unu,(graph S hs).2,taylor_mul,taylor_derivative,derivative_sub,derivative_C,sub_zero]
  rw[<-sub_sub_sub_cancel_right (taylor x Q) (taylor x P) (C y)]
  apply meet60 _ _ ((uo8 f x y).le.trans fc) ((uo8 h x y).le.trans (by omega))
   hodd fe _ _ (conv P hp) (conv Q hq)
  ·simp[py]
  ·simp[qy]
  ·simpa [coeff_sub,pz,qz] using u
  ·rw[unu,uqU]
   exact (le_rootMultiplicity_iff (graph P hp).1).mp le_rfl
 have a:c≠[y]:=by intro e;rw[e] at len;simp at len
 refine ⟨d.overlay (twin y w c len),?_,Finset.mem_union.mpr (Or.inr (by simp[twin])),?_,?_⟩
 ·rw[take]
  unfold Deck.cost
  simp[twin,a,Ne.symm a,neq]
  omega
 ·simp only[Deck.overlay,twin,Finset.mem_insert,Finset.mem_singleton,true_or,↓reduceIte]
  unfold weight at main70
  omega
 intro P hp
 have choose:(taylor x P).eval 0=y->(taylor x P).coeff 1=z\/(taylor x P).coeff 1=w:=by
  intro h
  simpa [eq] using hit P hp h
 constructor
 ·rw[Deck.u49]
  apply Nat.add_le_add_left
  unfold Deck.reward
  by_cases h:(taylor x P).eval 0=y
  ·rcases choose h with r|r
   ·simp[twin,a,Ne.symm a,neq,h,one,two,onZ P hp h r];omega
   ·simp[twin,a,Ne.symm a,neq,h,one,two,r];omega
  ·simp[h]
 refine (Deck.u48 _ _ _).trans (Nat.add_le_add_left ?_ _)
 change (∑k∈({[y],c,[y,w]}:Finset (List L)),if keyMatches k (taylor x P) then 1 else 0)<=_
 rw[Finset.sum_insert (by simp[Ne.symm a]),Finset.sum_insert (by simp[neq]),Finset.sum_singleton]
 by_cases h:keyMatches c (taylor x P)
 ·have r:=(atZ _ h).trans_ne ne
  rw[if_pos h,if_neg (fun v=>r ((two _ _ _).mp v).2)]
  split<;>decide
 ·rw[if_neg h]
  split_ifs<;>decide
private theorem event44 [Infinite L] {r:L[X]} (E:ChartEvents r 0) (y:L) (k m:ℕ)
 (low:k<=1) (shape:m=2*k-1\/m=2*k)
 (first:∀e∈E.entries,e.1=[y]->e.2<=m)
 (second:(E.entries.map (fun e =>if e.1.length=2/\e.1.head?=some y then e.2 else 0)).sum<=m)
 (U:Finset L) (size:U.card<=m+1)
 (other:¬(m=2/\U.card=2))
 (rich:m=2->3<=U.card->∀z∈U,∃P:L[X],
  P.eval 0=y/\P.coeff 1=z/\eventReward E.entries P<=2):
 ∃ d:Deck L,d.cost<=10000^2*eventCost E.entries+(if k=0 then 40500^2/2 else 2468250000)/\
 [y]∈d.keys/\(k=1->44000<=d.wt [y])/\
 ∀ P:L[X],(m≠1->P.eval 0=y->P.coeff 1∈U)->
  10000*eventReward E.entries P+(if P.eval 0=y then 40500 else 0)<=d.reward P/\d.count P<=eventReward E.entries P+2:=by
 obtain ⟨d,c,rwds,keys,wts⟩:=u8R E.entries E.distinct E.positive E.nonemptyKey
 by_cases sm:k=1/\Tip52.weight d [y]<=10000
 ·obtain ⟨e,price,ekey,ewt,pay⟩:=head d y sm.2
  refine ⟨e,by rw[sm.1,if_neg (by decide),<-c];exact price.trans (Nat.add_le_add_left (by decide:2450250000<=2468250000) _),ekey,fun _=>ewt,?_⟩
  intro P _
  obtain ⟨h,r⟩:=pay P
  rw[(rwds P).1] at h
  exact ⟨h,r.trans (Nat.add_le_add_right (rwds P).2 _)⟩
 let a:=if m=1 then 40500 else if U.card<=1 then (if k=0 then 20250 else 24000) else 27000
 let b:=if U.card<=1 then (if k=0 then 20250 else 16500) else 13500
 let V:=if m=1 then ∅ else U
 have ha:10000<=a/\5∣a:=by unfold a;split_ifs<;>exact ⟨by decide,by decide⟩
 have hb:10000<=b/\5∣b:=by unfold b;split_ifs<;>exact ⟨by decide,by decide⟩
 refine ⟨d.overlay (Deck.tip y a V b ha hb),?_,Finset.mem_union.mpr (Or.inr (Finset.mem_insert_self _ _)),?_,?_⟩
 ·have hx:m=2->3<=V.card->2*b<=a/\∀z∈V,∃P:L[X],
   P.eval 0=y/\P.coeff 1=z/\d.reward P<=2*10000:=by
   intro mm q
   have vu:V=U:=by simp[V,mm]
   rw[vu] at q ⊢
   refine ⟨by simp[a,b,mm,show ¬ U.card<=1 by omega],?_⟩
   intro z hz
   obtain ⟨P,py,pz,pr⟩:=rich mm q z hz
   exact ⟨P,py,pz,by rw[(rwds P).1];omega⟩
  refine (Deck.xob E y m first second d c keys wts a V b ha hb hx).trans ?_
  apply Nat.add_le_add_left
  have choices:(k=0/\m=0)\/(k=1/\m=1)\/(k=1/\m=2):=by omega
  by_cases unn:[y]∈d.keys <;>
   rcases choices with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
   norm_num[V,a,b,unn]<;>(try split_ifs)<;>omega
 ·intro h1
  have big:10000<Tip52.weight d [y]:=by exact lt_of_not_ge (fun h=>sm ⟨h1,h⟩)
  have unn:[y]∈d.keys:=by
   by_contra bad
   simp[Tip52.weight,bad] at big
  obtain ⟨u,hu⟩:=(keys _).mp unn
  have hu0:d.wt [y]=10000*u:=wts _ hu
  simp only[Tip52.weight,if_pos unn] at big
  simp only[Deck.overlay,Deck.tip,Finset.mem_insert,true_or,↓reduceIte,if_pos unn]
  unfold a;split_ifs<;>omega
 ·intro P sl
  have z:=Deck.xCV y a V b ha hb P
  obtain ⟨earn,count⟩:=rwds P
  refine ⟨?_,(Deck.u48 _ _ _).trans (Nat.add_le_add count z.2)⟩
  rw[Deck.u49,earn,z.1]
  apply Nat.add_le_add_left
  by_cases h:P.eval 0=y
  ·by_cases j:m=1
   ·simp[a,j,h]
   ·have mem:P.coeff 1∈V:=by simpa [V,j] using sl j h
    simp only[h,mem,true_and,if_true]
    unfold a b
    split_ifs<;>omega
  ·simp[h]
variable [Infinite L]
theorem low44 (B:ℕ) (f h:BiPoly L) (x y:L)
 (fc:f.natDegree<=5) (hc:h.natDegree=4)
 (prim:residue (shiftBi x 0 f)≠0\/residue (shiftBi x 0 h)≠0) (rn:resultant f h 5 4≠0)
 (k m:ℕ) (low:k<=1) (shape:m=2*k-1\/m=2*k)
 (fo:OrdinaryOrder (shiftBi x y f) m) (ho:OrdinaryOrder (shiftBi x y h) m)
 (exactm:¬OrdinaryOrder (shiftBi x y f) (m+1)\/¬OrdinaryOrder (shiftBi x y h) (m+1))
 (hodd:∀j:ℕ,j%2=1->(shiftBi x y h).coeff j=0)
 (fodd:∀a b:ℕ,a%2=1->b%2=1->((shiftBi x y f).coeff b).coeff a=0)
 (fe:∀j,(shiftBi x y f).coeff (2*j+1)=((shiftBi x y h).coeff (2*j)).derivative):
 ∃ d:Deck L,d.cost<=10000^2*(rootMultiplicity x (resultant f h 5 4)) +
  (if k=0 then 40500^2/2 else 2468250000)/\
 [y]∈d.keys/\(k=1->44000<=d.wt [y])/\
 ∀ P:L[X],h.eval P≠0->f.eval P=h.eval P*P.derivative->
  rootMultiplicity x (h.eval P)<=B->
  10000*rootMultiplicity x (h.eval P)+(if P.eval x=y then 40500 else 0)<=d.reward (taylor x P)/\
   d.count (taylor x P)<=rootMultiplicity x (h.eval P)+2:=by
 obtain ⟨E,one,two,earn⟩:=uCWI B f h x fc hc prim rn y m exactm
 obtain ⟨U,sz,slope⟩:=uCWQ f h x y k m low shape fo ho exactm hodd fodd
 let V:=U.filter fun z=>∃P:L[X],(taylor x P).eval 0=y/\(taylor x P).coeff 1=z/\
  h.eval P≠0/\f.eval P=h.eval P*P.derivative/\rootMultiplicity x (h.eval P)<=B
 have vu:V.card<=U.card:=Finset.card_filter_le _ _
 have rich:m=2->3<=V.card->∀z∈V,∃P:L[X],
  P.eval 0=y/\P.coeff 1=z/\eventReward E.entries P<=2:=by
  intro mm cnt z hz
  obtain ⟨_,P,py,pz,hn,gr,le⟩:=Finset.mem_filter.mp hz
  refine ⟨taylor x P,py,pz,?_⟩
  rw[earn P hn gr le]
  exact ((slope P gr (by omega) py).2 mm (cnt.trans vu) hn).trans mm.le
 have tn:taylor x (resultant f h 5 4)≠0:=
  fun z =>rn ((taylorEquiv x).injective (by simpa using z))
 have cap:eventCost E.entries<=rootMultiplicity x (resultant f h 5 4):=by
  rw[<-FGc _ _ rn,le_rootMultiplicity_iff tn,C_0,sub_zero]
  simpa only [zero_add] using E.spend
 by_cases pair:m=2/\V.card=2
 ·obtain ⟨rfl,szV⟩:=pair
  obtain ⟨d,c,raw,keys,wts⟩:=u8R E.entries E.distinct E.positive E.nonemptyKey
  have ws (s:List L) (hy:s.head?=some y):
   Tip52.weight d s=0\/Tip52.weight d s=10000\/Tip52.weight d s=20000:=by
   unfold Tip52.weight
   by_cases h:s∈d.keys
   ·obtain ⟨n,hn⟩:=(keys _).mp h
    have wt:d.wt s=10000*n:=wts (s,n) hn
    have le:n<=2:=one (s,n) hn hy
    rw[ite_eq_left h,wt]
    omega
   ·exact Or.inl (ite_eq_right h)
  let F (P:L[X]):Prop:=h.eval P≠0/\f.eval P=h.eval P*P.derivative/\rootMultiplicity x (h.eval P)<=B
  have full (z:L) (hz:z∈V):∃P,F P/\(taylor x P).eval 0=y/\(taylor x P).coeff 1=z:=by
   obtain ⟨_,P,py,pz,hp⟩:=Finset.mem_filter.mp hz
   exact ⟨P,hp,py,pz⟩
  have hit (P:L[X]) (hp:F P) (py:(taylor x P).eval 0=y):(taylor x P).coeff 1∈V:=
   Finset.mem_filter.mpr ⟨(slope P hp.2.1 (by decide) py).1,P,py,rfl,hp⟩
  have value (P:L[X]) (hp:F P):d.reward (taylor x P)=10000*rootMultiplicity x (h.eval P):=by
   rw[(raw _).1,earn P hp.1 hp.2.1 hp.2.2]
  obtain ⟨e,price,ekey,ewt,pay⟩:=branch f h x y fc hc fo ho exactm hodd fodd fe V szV d ws F
   (fun _ hp=>⟨hp.1,hp.2.1⟩) value full hit
  refine ⟨e,?_,ekey,fun _=>ewt,?_⟩
  ·rw[c] at price
   rw[ite_eq_right (show k≠0 by omega)]
   exact price.trans (Nat.add_le_add (Nat.mul_le_mul_left _ cap) (by decide))
  intro P pn eq b
  have hp:F P:=⟨pn,eq,b⟩
  obtain ⟨reward,count⟩:=pay P hp
  rw[value P hp,show (taylor x P).eval 0=P.eval x by simp[taylor_apply]] at reward
  have cnt:=(raw (taylor x P)).2
  rw[earn P pn eq b] at cnt
  exact ⟨reward,count.trans (Nat.add_le_add_right cnt _)⟩
 obtain ⟨d,cost,dkey,dwt,reward⟩:=event44 E y k m low shape
  (fun e he first=>one e he (by rw[first];rfl)) two V (vu.trans sz) pair rich
 refine ⟨d,?_,dkey,dwt,?_⟩
 ·exact cost.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ cap) _)
 ·intro P pn eq b
  have r:=reward (taylor x P) (fun mm py=>Finset.mem_filter.mpr
   ⟨(slope P eq mm py).1,P,py,rfl,pn,eq,b⟩)
  rw[earn P pn eq b,show (taylor x P).eval 0=P.eval x by simp[taylor_apply]] at r
  exact r
end ProximityPrize.SubmissionBinaryLower.ucD.Taper77
end
noncomputable section
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace LinearJet.Pencil.Reduced
namespace uez
def uro (D:ubN) (e:ℕ):Prop:=
 (Mi D 1).natDegree+2*(wY+e)+(D.gj 2).natDegree+4*(wY+e)+wY<=2*D.W_F+1/\
 (Mi D 2).natDegree+4*(wY+e)+(D.gj 2).natDegree+4*(wY+e)+wY+uhK D e<=2*D.W_F+1
theorem VGD (u:v.Equiv w) (pin:Pin f w g P Az) (hq:q=1\/q=2)
 (pa:udK.ueG S 84 f.a)
 {z:K} (hz:z∈S) (h0:z=u.z\/z∈u.V) (h:safe v g z) {e:ℕ} (de:excess v z=e)
 (data:uj3 (pin.d z hz).D e):
 uro (pin.d z hz).D e:=by
 let D:ubN:=(pin.d z hz).D
 have t:=data.1
 have t1:=data.2.1
 have a:(D.gj 2).natDegree+4*(wY+e)+wY+uhK D e<=D.W_F+1:=by
  have d:=min_le_left (D.W_F-((D.gj 2).natDegree+4*e+5242874))
   (2097152+D.W_F-((D.gj 1).natDegree+2*e+2+5242874))
  change (D.gj 2).natDegree+4*e+5242874<=D.W_F at t
  clear*-t
  unfold uhK wY
  omega
 have b:(D.gj 1).natDegree+2*(wY+e)+wY+uhK D e<=D.W_F+1:=by
  change (D.gj 1).natDegree+2*e+2+5242874<=2097152+D.W_F at t1
  clear*-t1
  unfold uhK wY
  omega
 have c:(D.gj 0).natDegree+0+wY+0<=D.W_F+1:=by simpa using (u07 data 0).1
 by_cases zero:e=0
 ·have j1:=(uvy D 1)
  have j2:=(uvy D 2)
  change uro D e
  unfold uro
  simp only[Fin.val_one,Fin.val_two] at j1 j2
  clear*-a j1 j2 zero
  omega
 have good:p.Good z:=h0.elim (fun h=>h.symm ▸ u.hz) (u.good z)
 let T:=p.r z*v.t
 have tn:T≠0:=mul_ne_zero good.rn v.tn
 have vn:v.V≠0:=by
  intro n
  unfold excess at de
  rw[n,natDegree_zero] at de
  omega
 have vd:v.V.natDegree=T.natDegree+wY+e:=by
  unfold T
  rw[natDegree_mul good.rn v.tn]
  unfold excess at de
  omega
 obtain ⟨U,sz,rd,sm⟩:=uAlV u pin hq pa h0 good
 obtain ⟨p0,p1,p2⟩:=jeD U sz _ _ _ _ _ _ _ _ _ _ sm
 have wide:4*(wY+e)<=g.WF:=by
  have:=h.1
  have lo:=(pin.d z hz).D.hWF_lo
  rw[(pin.d z hz).weight] at lo
  clear*-lo this de
  simp only[wY] at *
  omega
 obtain ⟨co,bo,ao⟩:=uAkX _ _ _ _ _ _ _ _ _ _ tn rfl rd vn vd wide p0 p1 p2
 obtain ⟨q0,q1,q2⟩:=xOX U sz _ _ _ _ _ _ _ _ _ _ sm
 have m0:(w.M0 z).natDegree<=g.WF:=by
  rw[pin.m0 z hz,<-(pin.d z hz).weight]
  simpa using uvy D 0
 obtain ⟨c1,b1,a1⟩:=uA86 _ _ _ _ _ _ _ _ _ _ (wY+e) _ tn rfl rd vn (by simpa only [add_assoc] using vd) wide m0 q0 q1 q2
 rw[<-(pin.d z hz).weight] at co bo ao c1 b1 a1 wide
 rw[pin.c z hz] at co c1
 rw[pin.b z hz] at bo b1
 rw[pin.a z hz] at ao a1
 rw[pin.m1 z hz] at c1
 rw[pin.m2 z hz] at b1
 constructor
 ·simpa only [zero_add,add_zero] using uA87 T (p.r₁*v.t) v.V (Mi D 1) (D.gj 2) (D.gj 0) D.W_F wY e T.natDegree 0 0
   tn rfl rd vn vd D.ucc (by clear*-a;omega) c (by change 4*(wY+e)<=D.W_F at wide;clear*-wide;omega)
   (by simpa only [add_zero] using co) ao a1 (by simpa only [add_zero] using c1)
 have last:=uA87 T (p.r₁*v.t) v.V (Mi D 2) (D.gj 2) (D.gj 1) D.W_F wY e T.natDegree (2*(wY+e)) (uhK D e) tn rfl rd vn vd D.ucc a b
  (by change 4*(wY+e)<=D.W_F at wide;clear*-wide;omega) bo ao a1 b1
 change (Mi D 2).natDegree+4*(wY+e)+(D.gj 2).natDegree+4*(wY+e)+wY+uhK D e<=2*D.W_F+1
 clear*-last
 omega
end uez
end LinearJet.Pencil.Reduced
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucP
open ucB ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 3000000
set_option maxRecDepth 6400
local notation "K" =>BinaryIRSProfile.Field
local notation "E" =>FractionRing K[X]
local notation (priority:=high) "X" =>Polynomial.X
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem mn:planeMap Ndom≠0:=nz _ (fun e=>by
 have d:=udu
 rw[e,natDegree_zero] at d
 omega)
open ub2 ub2.ubr ub2.ubr.LinearJet.Pencil.Reduced.uez
theorem uAi1 {D:ubN} (S:ubh D) {ix:ℕ} (H:uj3 D ix)
 {p q r:K[X]} (det_ne:p^2+q*r≠0)
 (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
 (r2:r^2=(D.gj 1*D.gj 0).derivative):
 ((p^2+q*r).natDegree:ℤ)+max (2*(ix:ℤ)) (max 0 (spatialDegree (planeValue S)-wY))<=
  2*(D.W_F:ℤ)+1-6*wY-3*ix:=by
 let ε:=max (2*(ix:ℤ)) (max 0 (spatialDegree (planeValue S)-wY))
 change ((p^2+q*r).natDegree:ℤ)+ε<=_
 have eps (u:K[X]) (i j:Fin 3) (un:u≠0) (sq:u^2=(D.gj i*D.gj j).derivative):=
  uA9x S H i j u un sq
 have pBound:p=0\/(2*(p.natDegree:ℤ)+ε<=2*(D.W_F:ℤ)+1-6*wY-3*ix):=by
  by_cases z:p=0
  ·exact Or.inl z
  right
  have h:=eps p 2 0 z p2
  change 2*(p.natDegree:ℤ)+2*(2:ℤ)*ix+2*(0:ℤ)*ix+ε<=2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(0:ℤ)*wY-2*wY+ix at h
  linarith only[h]
 have qrBound:q*r=0\/(((q.natDegree:ℤ)+r.natDegree)+ε<=2*(D.W_F:ℤ)+1-6*wY-3*ix):=by
  by_cases z:q*r=0
  ·exact Or.inl z
  right
  have hq:=eps q 2 1 (left_ne_zero_of_mul z) q2
  have hr:=eps r 1 0 (right_ne_zero_of_mul z) r2
  change 2*(q.natDegree:ℤ)+2*(2:ℤ)*ix+2*(1:ℤ)*ix+ε<=2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY+ix at hq
  change 2*(r.natDegree:ℤ)+2*(1:ℤ)*ix+2*(0:ℤ)*ix+ε<=2*(D.W_F:ℤ)+1-2*(1:ℤ)*wY-2*(0:ℤ)*wY-2*wY+ix at hr
  linarith only[hq,hr]
 have sumBound:((p^2+q*r).natDegree:ℤ)+ε<=2*(D.W_F:ℤ)+1-6*wY-3*ix:=by
  rcases pBound with z|h<;>rcases qrBound with e|k
  ·exact False.elim (det_ne (by rw[z,e,zero_pow (by decide:(2:ℕ)≠0),zero_add]))
  ·rw[z,zero_pow (by decide:(2:ℕ)≠0),zero_add]
   have b:((q*r).natDegree:ℤ)<=(q.natDegree:ℤ)+r.natDegree:=by exact_mod_cast natDegree_mul_le
   linarith only[b,k]
  ·rw[e,add_zero,natDegree_pow]
   push_cast
   linarith only[h]
  ·have l:((p^2+q*r).natDegree:ℤ)<=max (2*(p.natDegree:ℤ)) ((q.natDegree:ℤ)+r.natDegree):=by
    exact_mod_cast (natDegree_add_le _ _).trans (max_le_max (by rw[natDegree_pow]) natDegree_mul_le)
   have le:((p^2+q*r).natDegree:ℤ)+ε<=
    max (2*(p.natDegree:ℤ)) ((q.natDegree:ℤ)+r.natDegree)+ε:=
    add_le_add l le_rfl
   rw[<-max_add_add_right] at le
   exact le.trans (max_le h k)
 exact sumBound
theorem uCaz {D:ubN} (S:ubh D) {ix:ℕ} (H:uj3 D ix)
 {p q r:K[X]} (nonzero:((planeMap p)^2+planeMap q*planeMap r)/(planeMap Ndom)^2≠0)
 (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
 (r2:r^2=(D.gj 1*D.gj 0).derivative):
 spatialDegree (((planeMap p)^2+planeMap q*planeMap r)/(planeMap Ndom)^2)+
  max (2*(ix:ℤ)) (max 0 (spatialDegree (planeValue S)-wY))+3*ix+5<=2*((D.W_F:ℤ)+1-5*wY):=by
 have eq:((planeMap p)^2+planeMap q*planeMap r)/(planeMap Ndom)^2=
  planeMap (p^2+q*r)/(planeMap Ndom)^2:=by simp only[map_add,map_mul,map_pow]
 have det_ne:p^2+q*r≠0:=fun h=>nonzero (by rw[eq,h,map_zero,zero_div])
 have cap:=uAi1 S H det_ne p2 q2 r2
 rw[eq,ufz (nz _ det_ne) (pow_ne_zero _ mn),udA mn,
  spatialDegree_algebraMap,spatialDegree_algebraMap,udu]
 have w:(2:ℤ)*wY+2=2097152:=by decide
 push_cast
 linarith only[cap,w]
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
section
set_option maxHeartbeats 600000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucD.Jet49
open Polynomial ubi ucn
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
open u3Y
variable [Infinite L]
theorem Curve.mint44 [Infinite L] (g:Curve L) (n B:ℕ) (a:g.Core n) (hp:g.Prim) (an:g.a≠0)
 (rn:resultant g.f g.h 5 4≠0) {bon:ℕ} (permit:Curve.Fit54 g n B bon):
 ∃d:Deck L,Rate d n ((resultant g.f g.h 5 4).rootMultiplicity 0) (bon)/\
  (3<=n->n<=4->[0]∈d.keys/\d.wt [0]=70500)/\
  (n=5->[0]∈d.keys/\d.wt [0]=100000)/\
  (1<=n->n<=2->[0]∈d.keys/\44000<=d.wt [0])/\
  ∀s:g.Sect B,d.reward s.P=10000*s.r+(if s.P.eval 0=0 then (if n=5 then 50000 else 40500) else 0)/\
   d.count s.P+(if s.P.eval 0=0 then 2 else 0)<=s.r+(if n<=2 then 4 else 0):=by
 obtain ⟨m,mz⟩:=uqR L
 obtain ⟨f⟩:=uAE7 g m mz an rn
 have hn:g.h≠0:=by intro z;apply rn;rw[z,resultant_zero_right];simp
 let p:=g.plant B hp
 by_cases e:n=4
 ·subst n
  obtain ⟨d,c,k,w,j⟩:=ink4 a hp B hn m f permit
  refine ⟨d,?_,fun _ _=>⟨k,w⟩,fun h=>False.elim ((by decide:(4:ℕ)≠5) h),fun _ h=>False.elim ((by decide:¬(4:ℕ)<=2) h),?_⟩
  ·exact inkN4 d _ c
  intro s
  simpa using j s
 by_cases h:n=5
 ·subst n
  obtain ⟨d,c,k,w,j⟩:=ink a p 50000 ⟨by decide,by decide⟩ m f hn permit
  refine ⟨d,?_,fun _ l=>False.elim ((by decide:¬(5:ℕ)<=4) l),fun _=>⟨k,w⟩,fun _ l=>False.elim ((by decide:¬(5:ℕ)<=2) l),?_⟩
  ·exact inkN5 d _ c
  intro s
  obtain ⟨v,u⟩:=j s
  exact ⟨v,inkT 5 _ _ _ (Or.inr rfl) u⟩
 obtain ⟨d,c,k,w,j⟩:=ink a p 40500 ⟨by decide,by decide⟩ m f hn permit
 have top:=a.top
 refine ⟨d,?_,?_,fun hn5=>False.elim (h hn5),fun l _=>⟨k,by omega⟩,?_⟩
 ·exact inkN0 d n _ (by omega) c
 ·intro l hi
  have e:n=3:=by omega
  rw[e] at w
  exact ⟨k,w⟩
 intro s
 obtain ⟨v,u⟩:=j s
 rw[ite_eq_right h]
 exact ⟨v,inkT _ _ _ _ (Or.inl (by omega)) u⟩
structure Shift (p q:BiPoly L) (x y:L):Prop where
 pc:p.natDegree<=5
 qc:q.natDegree=4
 rn:resultant p q 5 4≠0
 prim:residue (shiftBi x 0 p)≠0\/residue (shiftBi x 0 q)≠0
 he:∀j,j%2=1->(shiftBi x y q).coeff j=0
 fe:∀j,(shiftBi x y p).coeff (2*j+1)=((shiftBi x y q).coeff (2*j)).derivative
namespace Shift
variable {p q:BiPoly L} {x y:L} (s:Shift p q x y)
def VwY (p q:BiPoly L) (x y:L) (n B bon:ℕ):Prop:=
 ∀g:Curve L,g.f=shiftBi x y p->g.h=shiftBi x y q->Curve.Fit54 g n B bon
include s in
theorem choose:
 ∃g:Curve L,g.f=shiftBi x y p/\g.h=shiftBi x y q/\g.a≠0/\g.Prim/\
  resultant g.f g.h 5 4≠0/\
  (resultant g.f g.h 5 4).rootMultiplicity 0=(resultant p q 5 4).rootMultiplicity x:=by
 obtain ⟨g,gf,gh,an⟩:=Curve.from_pair _ _ ((uo8 p x y).le.trans s.pc)
  ((uo8 q x y).trans s.qc) s.he s.fe
 have v:resultant g.f g.h 5 4=taylor x (resultant p q 5 4):=by
  rw[gf,gh,zIG p q x y s.pc s.qc]
 have z (u:BiPoly L) (n:residue (shiftBi x 0 u)≠0):residue (shiftBi x y u)≠0:=by
  rw[urd] at n ⊢
  intro w
  have d:u.map (evalRingHom x)=0:=(taylorEquiv y).injective (by simpa using w)
  exact n (by rw[d];simp)
 exact ⟨g,gf,gh,an,by rw[Curve.Prim,gf,gh];exact s.prim.imp (z p) (z q),
  by rw[v];exact fun a=>s.rn ((taylorEquiv x).injective (by simpa using a)),
  by rw[v];exact u2b s.rn x⟩
theorem zvU (g:Curve L) (gf:g.f=shiftBi x y p) (gh:g.h=shiftBi x y q)
 {B:ℕ} (P:L[X]) (h:q.eval P≠0) (e:p.eval P=q.eval P*P.derivative)
 (b:(q.eval P).rootMultiplicity x<=B):
 ∃t:g.Sect B,t.P=taylor x P-C y/\t.r=(q.eval P).rootMultiplicity x:=by
 let R:=taylor x P-C y
 have eq:g.h.eval R=taylor x (q.eval P):=by rw[gh];exact unu _ _ _ _
 have un:g.h.eval R≠0:=by
  rw[eq]
  exact fun z=>h ((taylorEquiv x).injective (by simpa using z))
 have sol:g.f.eval R=g.h.eval R*R.derivative:=by
  rw[eq,gf];unfold R
  rw[unu,e,taylor_mul,taylor_derivative,derivative_sub,derivative_C,sub_zero]
 have r:(g.h.eval R).rootMultiplicity 0=(q.eval P).rootMultiplicity x:=by
  rw[eq];exact u2b h x
 exact ⟨⟨R,un,sol,r.le.trans b⟩,rfl,r⟩
theorem uDAM (g:Curve L) (gh:g.h=shiftBi x y q) (r:ℕ):
 upW x r (q.coeff 4) (q.coeff 2)=upW 0 r g.a g.b:=by
 have h (j:ℕ):(g.h.comp (X+C (C y))).coeff j=taylor x (q.coeff j):=by
  rw[gh,shiftBi,comp_assoc,add_comp,C_comp,X_comp,<-add_assoc,add_right_comm,
   CharTwo.add_self_eq_zero,zero_add,comp_X,coeff_map]
  simp[taylor_apply,add_comm]
 have h4:=h 4
 have h2:=h 2
 have sq0:(X+C (C y))^2=X^2+(C (C y))^2:=CharTwo.add_sq _ _
 have q4:(X+C (C y))^4=X^4+(C (C y))^4:=add_pow_char_pow _ _ 2 2
 simp only[Curve.h,add_comp,mul_comp,pow_comp,C_comp,X_comp,sq0,q4,
  coeff_add,coeff_C_mul,coeff_X_pow,<-C_pow,coeff_C] at h4 h2
 norm_num at h4 h2
 have rot (P:L[X]):(taylor x P).rootMultiplicity 0=P.rootMultiplicity x:=by
  by_cases z:P=0
  ·simp[z]
  exact u2b z x
 have iff0 (P:L[X]):taylor x P=0↔P=0:=
  ⟨fun e=>(taylorEquiv x).injective (by simpa using e),fun e=>by simp[e]⟩
 simp only[upW,h4,h2,iff0,rot]
include s in
theorem base (B:ℕ) {bon:ℕ} (check:VwY p q x y 0 B bon):
 ∃d:Deck L,5*d.cost+10000^2*bon<=10000^2*(4*(resultant p q 5 4).rootMultiplicity x+25)/\
  ∀P:L[X],q.eval P≠0->p.eval P=q.eval P*P.derivative->
   (q.eval P).rootMultiplicity x<=B->
   d.reward (taylor x P)=10000*(q.eval P).rootMultiplicity x/\
   d.count (taylor x P)<=(q.eval P).rootMultiplicity x:=by
 obtain ⟨g,gf,gh,an,hp,rn,h⟩:=s.choose
 obtain ⟨d,v,f⟩:=raw51 g hp B an rn (check g gf gh)
 obtain ⟨a,c,_,_,m⟩:=translate d y
 refine ⟨a,by rwa [c,<-h],?_⟩
 intro P qn e b
 obtain ⟨t,r,u⟩:=zvU g gf gh P qn e b
 rw[(m _).1,(m _).2,<-r,<-u]
 exact f t
include s in
theorem make (n B:ℕ) (nn:n<=5)
 (pf:OrdinaryOrder (shiftBi x y p) n) (ph:OrdinaryOrder (shiftBi x y q) n)
 (ex:¬OrdinaryOrder (shiftBi x y p) (n+1)\/¬OrdinaryOrder (shiftBi x y q) (n+1)) {bon:ℕ} (check:VwY p q x y n B bon):
 ∃d:Deck L,Rate d n ((resultant p q 5 4).rootMultiplicity x) (bon)/\
  (3<=n->n<=4->[y]∈d.keys/\d.wt [y]=70500)/\
  (n=5->[y]∈d.keys/\d.wt [y]=100000)/\
  (1<=n->n<=2->[y]∈d.keys/\40500<=d.wt [y])/\
  ∀P:L[X],q.eval P≠0->p.eval P=q.eval P*P.derivative->
   (q.eval P).rootMultiplicity x<=B->
   d.reward (taylor x P)=10000*(q.eval P).rootMultiplicity x+
    (if P.eval x=y then (if n=5 then 50000 else 40500) else 0)/\
   d.count (taylor x P)+(if P.eval x=y then 2 else 0)<=
    (q.eval P).rootMultiplicity x+(if n<=2 then 4 else 0):=by
 obtain ⟨g,gf,gh,an,hp,rn,h⟩:=s.choose
 have a:g.Core n:=⟨by rw[gf];exact pf,by rw[gh];exact ph,by rw[gf,gh];exact ex,nn⟩
 obtain ⟨d,v,j,j5,j1,f⟩:=g.mint n B a hp an rn (check g gf gh)
 obtain ⟨a,c,k,w,m⟩:=translate d y
 refine ⟨a,by rw[Rate,c,<-h];exact v,fun i l=>⟨k (j i l).1,w.trans (j i l).2⟩,
  fun h5=>⟨k (j5 h5).1,w.trans (j5 h5).2⟩,fun i l=>⟨k (j1 i l).1,by rw[w];exact (j1 i l).2⟩,?_⟩
 intro P qn e b
 obtain ⟨t,r,u⟩:=zvU g gf gh P qn e b
 have y0:t.P.eval 0=0↔P.eval x=y:=by
  simp[r,taylor_apply,eval_comp,sub_eq_zero]
 have z:=f t
 rw[if_congr y0 rfl rfl,if_congr y0 rfl rfl] at z
 rw[(m _).1,(m _).2,<-r,<-u]
 exact z
include s in
theorem make44 (n B:ℕ) (nn:n<=5)
 (pf:OrdinaryOrder (shiftBi x y p) n) (ph:OrdinaryOrder (shiftBi x y q) n)
 (ex:¬OrdinaryOrder (shiftBi x y p) (n+1)\/¬OrdinaryOrder (shiftBi x y q) (n+1)) {bon:ℕ} (check:VwY p q x y n B bon):
 ∃d:Deck L,Rate d n ((resultant p q 5 4).rootMultiplicity x) (bon)/\
  (3<=n->n<=4->[y]∈d.keys/\d.wt [y]=70500)/\
  (n=5->[y]∈d.keys/\d.wt [y]=100000)/\
  (1<=n->n<=2->[y]∈d.keys/\44000<=d.wt [y])/\
  ∀P:L[X],q.eval P≠0->p.eval P=q.eval P*P.derivative->
   (q.eval P).rootMultiplicity x<=B->
   d.reward (taylor x P)=10000*(q.eval P).rootMultiplicity x+
    (if P.eval x=y then (if n=5 then 50000 else 40500) else 0)/\
   d.count (taylor x P)+(if P.eval x=y then 2 else 0)<=
    (q.eval P).rootMultiplicity x+(if n<=2 then 4 else 0):=by
 obtain ⟨g,gf,gh,an,hp,rn,h⟩:=s.choose
 have a:g.Core n:=⟨by rw[gf];exact pf,by rw[gh];exact ph,by rw[gf,gh];exact ex,nn⟩
 obtain ⟨d,v,j,j5,j1,f⟩:=g.mint44 n B a hp an rn (check g gf gh)
 obtain ⟨a,c,k,w,m⟩:=translate d y
 refine ⟨a,by rw[Rate,c,<-h];exact v,fun i l=>⟨k (j i l).1,w.trans (j i l).2⟩,
  fun h5=>⟨k (j5 h5).1,w.trans (j5 h5).2⟩,fun i l=>⟨k (j1 i l).1,by rw[w];exact (j1 i l).2⟩,?_⟩
 intro P qn e b
 obtain ⟨t,r,u⟩:=zvU g gf gh P qn e b
 have y0:t.P.eval 0=0↔P.eval x=y:=by
  simp[r,taylor_apply,eval_comp,sub_eq_zero]
 have z:=f t
 rw[if_congr y0 rfl rfl,if_congr y0 rfl rfl] at z
 rw[(m _).1,(m _).2,<-r,<-u]
 exact z
end Shift
end ProximityPrize.SubmissionBinaryLower.ucD.Jet49
end
end
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucD.Jet49
open Polynomial ubi ucn
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
open u3Y
variable [Infinite L]
namespace Shift
variable {p q:BiPoly L} {x:L} (s:Shift p q x 0)
theorem uB7c (g:Curve L) (gf:g.f=shiftBi x 0 p) (gh:g.h=shiftBi x 0 q) (r:ℕ):
 uoT x r (q.coeff 4) (q.coeff 2) (p.coeff 2)=uoT 0 r g.a g.b g.v:=by
 have shift (h:BiPoly L) (i:ℕ):(shiftBi x 0 h).coeff i=taylor x (h.coeff i):=by
  simp[shiftBi,taylor_apply,add_comm]
 have h4:=shift q 4
 have h2:=shift q 2
 have v2:=shift p 2
 rw[<-gh] at h4 h2
 rw[<-gf] at v2
 simp only[Curve.h,Curve.f,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at h4 h2 v2
 norm_num at h4 h2 v2
 have rot (P:L[X]):(taylor x P).rootMultiplicity 0=P.rootMultiplicity x:=by
  by_cases z:P=0
  ·simp[z]
  exact u2b z x
 have iff0 (P:L[X]):taylor x P=0↔P=0:=
  ⟨fun e=>(taylorEquiv x).injective (by simpa using e),fun e=>by simp[e]⟩
 simp only[uoT,h4,h2,v2,ne_eq,iff0,rot]
include s in
theorem uBUu (B:ℕ) (big:25<=(resultant p q 5 4).rootMultiplicity x):
 ∃d:Deck L,d.cost+20000000*uoT x ((resultant p q 5 4).rootMultiplicity x)
  (q.coeff 4) (q.coeff 2) (p.coeff 2)<=10000^2*(resultant p q 5 4).rootMultiplicity x/\
  ∀P:L[X],q.eval P≠0->p.eval P=q.eval P*P.derivative->
   (q.eval P).rootMultiplicity x<=B->
   d.reward (taylor x P)=10000*(q.eval P).rootMultiplicity x/\
   d.count (taylor x P)<=(q.eval P).rootMultiplicity x:=by
 obtain ⟨g,gf,gh,an,hp,rn,h⟩:=s.choose
 obtain ⟨d,v,f⟩:=rawD53 g hp B an rn (by rwa [h])
 refine ⟨d,by rwa [uB7c g gf gh,<-h],?_⟩
 intro P qn e b
 obtain ⟨t,r,u⟩:=zvU g gf gh P qn e b
 rw[map_zero,sub_zero] at r
 rw[<-r,<-u]
 exact f t
end Shift
end ProximityPrize.SubmissionBinaryLower.ucD.Jet49
end
end
set_option maxHeartbeats 2000000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucD.Jet49
open Polynomial ubi ucn
open scoped Classical BigOperators
local notation (priority:=high) "X" =>Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
structure At (p q:BiPoly L) (k n:ℕ):Prop where
 fp:OrdinaryOrder p n
 fq:OrdinaryOrder q n
 ex:¬OrdinaryOrder p (n+1)\/¬OrdinaryOrder q (n+1)
 shape:n=2*k-1\/n=2*k
 cap:n<=5
theorem FXK {p q:BiPoly L} (a:OrdinaryOrder p 3) (b:OrdinaryOrder q 3)
 (u:¬OrdinaryOrder p 5\/¬OrdinaryOrder q 5):∃n,At p q 2 n:=by
 by_cases z:OrdinaryOrder p 4/\OrdinaryOrder q 4
 ·exact ⟨4,z.1,z.2,u,Or.inr rfl,by decide⟩
 exact ⟨3,a,b,not_and_or.mp z,Or.inl rfl,by decide⟩
theorem xyj {p q:BiPoly L} (a:OrdinaryOrder q 5) (b:¬OrdinaryOrder q 6)
 (u:OrdinaryOrder (corrected p q) 7):At p q 3 5:=by
 refine ⟨?_,a,Or.inr b,Or.inl rfl,by decide⟩
 intro i j ij
 have t:=u (i+1) j (by omega)
 rw[corrected,coeff_add,coeff_C_mul,coeff_add,coeff_X_mul] at t
 cases j with
 | zero=>simpa using t
 | succ j=>rw[coeff_X_mul,a (i+1) j (by omega),add_zero] at t;exact t
def bump (r k:ℕ):=20000000*(r-(45+21*(if k<=1 then 1 else 0)))
theorem xwe (d:Deck L) (r k n:ℕ) {e:ℕ} (rate:Rate d n r e) (cap:45+21*(if k<=1 then 1 else 0)<=r+e+(if n=3 then 8 else 0))
 (low:k<=3) (shape:n=2*k-1\/n=2*k) (t:n<=5):
 d.cost+bump (r+e+(if n=3 then 8 else 0)) k+3050000000*(if k=0 then 1 else 0)+1420000000*(if k=1 then 1 else 0)<=
  10000^2*r+3870250000+3229750000*(if 3<=k then 1 else 0):=by
 have a:(n=0)↔k=0:=by omega
 have b:(n=1\/n=2)↔k=1:=by omega
 have v:n=5↔3<=k:=by omega
 have l:n<=2↔k<=1:=by omega
 simp only[Rate,a,b,v,l] at rate
 unfold bump
 set i:=if k=0 then 1 else 0
 set j:=if k=1 then 1 else 0
 set w:=if 3<=k then 1 else 0
 set z:=if k<=1 then 1 else 0
 omega
theorem xxZ (r d c k n:ℕ) (low:k<=3) (shape:n=2*k-1\/n=2*k) (t:n<=5)
 (v:Prop) [Decidable v] (ft:k=3->v)
 (e:d=10000*r+(if v then (if n=5 then 50000 else 40500) else 0))
 (a:c+(if v then 2 else 0)<=r+(if n<=2 then 4 else 0)):
 10000*r+40500*(if v then 1 else 0)+9500*(if 3<=k then 1 else 0)<=d/\
 c+2*(if v then 1 else 0)<=r+4*((if k=0 then 1 else 0)+(if k=1 then 1 else 0)):=by
 by_cases z:v
 ·simp only[z,ite_true] at *
  split_ifs at *<;> omega
 have h:k≠3:=mt ft z
 simp only[z,ite_false] at *
 split_ifs at *<;> omega
theorem Shift.strong [Infinite L] {p q:BiPoly L} {x y:L} (s:Shift p q x y) (B k n:ℕ)
 (a:At (shiftBi x y p) (shiftBi x y q) k n) (low:k<=3)
 {bon:ℕ} (cap:45+21*(if k<=1 then 1 else 0)<=(resultant p q 5 4).rootMultiplicity x+bon+(if n=3 then 8 else 0))
 (force:k=3->∀P:L[X],p.eval P=q.eval P*P.derivative->P.eval x=y) (check:Shift.VwY p q x y n B bon):
 ∃d:Deck L,d.cost+bump ((resultant p q 5 4).rootMultiplicity x+bon+(if n=3 then 8 else 0)) k+
  3050000000*(if k=0 then 1 else 0)+1420000000*(if k=1 then 1 else 0)<=
  10000^2*(resultant p q 5 4).rootMultiplicity x+3870250000+3229750000*(if 3<=k then 1 else 0)/\
  (k=2->[y]∈d.keys/\d.wt [y]=70500)/\
  (k=3->[y]∈d.keys/\d.wt [y]=100000)/\
  (k=1->[y]∈d.keys/\40500<=d.wt [y])/\
  ∀P:L[X],q.eval P≠0->p.eval P=q.eval P*P.derivative->
   (q.eval P).rootMultiplicity x<=B->
   10000*(q.eval P).rootMultiplicity x+40500*(if P.eval x=y then 1 else 0)+
    9500*(if 3<=k then 1 else 0)<=d.reward (taylor x P)/\
   d.count (taylor x P)+2*(if P.eval x=y then 1 else 0)<=
    (q.eval P).rootMultiplicity x+4*((if k=0 then 1 else 0)+(if k=1 then 1 else 0)):=by
 obtain ⟨d,r,j,j5,j1,h⟩:=s.make n B a.cap a.fp a.fq a.ex check
 have sh:=a.shape
 have ac:=a.cap
 refine ⟨d,xwe d _ k n r cap low sh ac,fun v=>j (by omega) (by omega),
  fun v=>j5 (by omega),fun v=>j1 (by omega) (by omega),?_⟩
 intro P qn e b
 obtain ⟨z,u⟩:=h P qn e b
 exact xxZ _ _ _ k n low sh a.cap _ (fun h=>force h P e) z u
theorem Shift.strong44 [Infinite L] {p q:BiPoly L} {x y:L} (s:Shift p q x y) (B k n:ℕ)
 (a:At (shiftBi x y p) (shiftBi x y q) k n) (low:k<=3)
 {bon:ℕ} (cap:45+21*(if k<=1 then 1 else 0)<=(resultant p q 5 4).rootMultiplicity x+bon+(if n=3 then 8 else 0))
 (force:k=3->∀P:L[X],p.eval P=q.eval P*P.derivative->P.eval x=y) (check:Shift.VwY p q x y n B bon):
 ∃d:Deck L,d.cost+bump ((resultant p q 5 4).rootMultiplicity x+bon+(if n=3 then 8 else 0)) k+
  3050000000*(if k=0 then 1 else 0)+1420000000*(if k=1 then 1 else 0)<=
  10000^2*(resultant p q 5 4).rootMultiplicity x+3870250000+3229750000*(if 3<=k then 1 else 0)/\
  (k=2->[y]∈d.keys/\d.wt [y]=70500)/\
  (k=3->[y]∈d.keys/\d.wt [y]=100000)/\
  (k=1->[y]∈d.keys/\44000<=d.wt [y])/\
  ∀P:L[X],q.eval P≠0->p.eval P=q.eval P*P.derivative->
   (q.eval P).rootMultiplicity x<=B->
   10000*(q.eval P).rootMultiplicity x+40500*(if P.eval x=y then 1 else 0)+
    9500*(if 3<=k then 1 else 0)<=d.reward (taylor x P)/\
   d.count (taylor x P)+2*(if P.eval x=y then 1 else 0)<=
    (q.eval P).rootMultiplicity x+4*((if k=0 then 1 else 0)+(if k=1 then 1 else 0)):=by
 obtain ⟨d,r,j,j5,j1,h⟩:=s.make44 n B a.cap a.fp a.fq a.ex check
 have sh:=a.shape
 have ac:=a.cap
 refine ⟨d,xwe d _ k n r cap low sh ac,fun v=>j (by omega) (by omega),
  fun v=>j5 (by omega),fun v=>j1 (by omega) (by omega),?_⟩
 intro P qn e b
 obtain ⟨z,u⟩:=h P qn e b
 exact xxZ _ _ _ k n low sh a.cap _ (fun h=>force h P e) z u
end ProximityPrize.SubmissionBinaryLower.ucD.Jet49
end
end
section
section UnitFourthJetCell49
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ucn ubi ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 ubQ.ub2 ubQ.ub2.ubr
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
noncomputable section
variable {D:ubN}
set_option maxRecDepth 18000
open Jet49
section
open ubQ ubQ.uct ucB u3Y
namespace Lit54
local notation "EL" =>FractionRing L[X]
local notation "j" =>(algebraMap L[X] EL)
local notation "ext" =>(extend ι)
local notation "∂" =>rationalDerivative
variable {x y:L} {p q:BiPoly L} {g:Curve L} {u:K[X]}
theorem scal (u:K[X]) (un:j (u.map ι)≠0) (Q:L[X]) (p:BiPoly K) {d:ℕ} (hd:p.natDegree<=d):
 j ((ujl p u d).eval Q)=j (u.map ι)^d*form p (j Q/j (u.map ι)):=by
 have dl:(ujl p u d).natDegree<d+1:=by
  apply Nat.lt_succ_of_le
  apply natDegree_map_le.trans
  unfold S47.sc
  apply (natDegree_C_mul_le _ _).trans
  rw[natDegree_scaleRoots]
  exact hd
 have df:((p.map planeMap).map ext).natDegree<d+1:=
  Nat.lt_succ_of_le (natDegree_map_le.trans (natDegree_map_le.trans hd))
 rw[form,eval_eq_sum_range' dl,eval_eq_sum_range' df,map_sum,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i hi
 have le:i<=d:=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
 rw[ujl,map_mul,map_pow,coeff_map,uoC u hd,coe_mapRingHom,
  Polynomial.map_mul,Polynomial.map_pow,map_mul,map_pow,coeff_map,coeff_map,extend_algebraMap]
 rw[div_pow,show j (u.map ι)^d=j (u.map ι)^(d-i)*j (u.map ι)^i by rw[<-pow_add,Nat.sub_add_cancel le]]
 field_simp
<;>ring
theorem shifted (g:Curve L) (gf:g.f=shiftBi x y p) (gh:g.h=shiftBi x y q):
 g.a=taylor x (q.coeff 4)/\g.b=taylor x (q.coeff 2)/\
 g.v+g.b.derivative*C y=taylor x (p.coeff 2):=by
 have h (p:BiPoly L) (k:ℕ):((shiftBi x y p).comp (X+C (C y))).coeff k=taylor x (p.coeff k):=by
  rw[shiftBi,comp_assoc,add_comp,C_comp,X_comp,<-add_assoc,add_right_comm,
   CharTwo.add_self_eq_zero,zero_add,comp_X,coeff_map]
  simp[taylor_apply,add_comm]
 have h4:=h q 4
 have h2:=h q 2
 have v2:=h p 2
 rw[<-gh] at h4 h2
 rw[<-gf] at v2
 have sq0:(X+C (C y))^2=X^2+(C (C y))^2:=CharTwo.add_sq _ _
 have q4:(X+C (C y))^4=X^4+(C (C y))^4:=add_pow_char_pow _ _ 2 2
 simp only[Curve.h,add_comp,mul_comp,pow_comp,C_comp,X_comp,sq0,q4,
  coeff_add,coeff_C_mul,coeff_X_pow,<-C_pow,coeff_C] at h4 h2
 norm_num at h4 h2
 have tr:(X+C (C y))^3=(X^2+(C (C y))^2)*(X+C (C y)):=by rw[<-sq0];ring
 have fi:(X+C (C y))^5=(X^4+(C (C y))^4)*(X+C (C y)):=by rw[<-q4];ring
 simp only[Curve.f,add_comp,mul_comp,pow_comp,C_comp,X_comp,tr,fi,sq0,q4,
  add_mul,mul_add,coeff_add,coeff_C_mul,coeff_mul_C,coeff_X_pow,coeff_X,<-C_pow,coeff_C,
  coeff_mul_X] at v2
 norm_num at v2
 exact ⟨h4,h2,(add_comm _ _).trans v2⟩
theorem sca (D:ubN) (u:K[X]):
 (H47 D u).coeff 4=(D.gj 2).map ι/\
 (H47 D u).coeff 2=(D.gj 1).map ι*(u.map ι)^2/\
 (F47 D u).coeff 2=(D.f0.coeff 2).map ι*(u.map ι)^3:=by
 have ha:D.f1.coeff 4=D.gj 2:=D.ukh 2
 have hb:D.f1.coeff 2=D.gj 1:=D.ukh 1
 simp only[H47,F47,ujl,coeff_map,uoC _ D.uhq.le,
  uoC _ D.uj0,ha,hb,coe_mapRingHom,show (4:ℕ)-4=0 by decide,
  pow_zero,mul_one,Polynomial.map_mul,Polynomial.map_pow]
 exact ⟨trivial,trivial,trivial⟩
theorem scq (D:ubN) {u:K[X]} (ud:u.derivative=0) (un:j (u.map ι)≠0) (Q:L[X]):
 j ((F47 D u).coeff 2+((H47 D u).coeff 2*Q).derivative)=
 j (u.map ι)^3*quad D (j Q/j (u.map ι)):=by
 have dt:∂ (j (u.map ι)^3)=0:=by
  rw[<-map_pow,ufU,derivative_pow,derivative_map,ud]
  simp
 rw[(sca D u).2.1,(sca D u).2.2,quad,extend_algebraMap,extend_algebraMap,map_add,
  map_mul,map_pow,<-ufU,map_mul,map_mul,map_pow]
 rw[show j ((D.gj 1).map ι)*j (u.map ι)^2*j Q=
  j (u.map ι)^3*(j ((D.gj 1).map ι)*(j Q/j (u.map ι))) by field_simp]
 rw[ugO,dt,zero_mul,zero_add]
 ring
theorem xbx (D:ubN) {u:K[X]} (ud:u.derivative=0) (un:j (u.map ι)≠0)
 (Q:L[X]) (hn:(H47 D u).eval Q≠0) (eq:(F47 D u).eval Q=(H47 D u).eval Q*Q.derivative):
 let P:=j Q/j (u.map ι)
 form D.f1 P≠0/\form D.f0 P=form D.f1 P*∂ P:=by
 have dt:∂ (j (u.map ι))=0:=by rw[ufU,derivative_map,ud,Polynomial.map_zero,map_zero]
 have sn:j ((H47 D u).eval Q)≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] EL)).mpr hn
 have e:=congrArg j eq
 rw[F47,H47,map_mul,scal u un Q _ D.uj0,scal u un Q _ D.uhq.le] at e
 rw[H47,scal u un Q _ D.uhq.le] at sn
 refine ⟨right_ne_zero_of_mul sn,?_⟩
 rw[uv7 _ _ un,dt,ufU,mul_zero,add_zero]
 field_simp at e ⊢
 exact e
local notation "ν" =>ubQ.ord
theorem rot (x:L) (p:L[X]):(taylor x p).rootMultiplicity 0=p.rootMultiplicity x:=by
 by_cases pn:p=0
 ·simp[pn]
 exact u2b pn x
theorem qEN (x:L) {p:L[X]} (pn:p≠0):taylor x p≠0:=
 fun z=>pn ((taylorEquiv x).injective (by simpa using z))
theorem ar (gh:g.h=shiftBi x y (H47 D u)) (gf:g.f=shiftBi x y (F47 D u)):
 g.a.rootMultiplicity 0=((D.gj 2).map ι).rootMultiplicity x:=by
 rw[(shifted g gf gh).1,(sca D u).1,rot]
theorem Dform (gf:g.f=shiftBi x y p) (gh:g.h=shiftBi x y q)
 (P Q:L[X]) (e:P=taylor x Q-C y):
 g.D P=taylor x (p.coeff 2+(q.coeff 2*Q).derivative):=by
 obtain ⟨_,hb,hv⟩:=shifted g gf gh
 rw[Curve.D,e,map_add,taylor_derivative,taylor_mul,<-hv,<-hb,
  mul_sub,derivative_sub,show (g.b*C y).derivative=g.b.derivative*C y+g.b*(C y).derivative from derivative_mul,derivative_C,mul_zero,add_zero,
  sub_eq_add_neg,CharTwo.neg_eq]
 ac_rfl
theorem wxf {c:L[X]} (cv:c.eval x≠0) {t:EL} (tn:t≠0)
 {p:L[X]} {k:ℕ} (sc:j p=j c^k*t):p≠0/\(p.rootMultiplicity x:ℤ)=ν x t:=by
 have cn:j c≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] EL)).mpr
  (show c≠0 from fun z=>cv (by rw[z,eval_zero]))
 have nz:¬IsRoot c x:=cv
 refine ⟨?_,?_⟩
 ·intro z
  rw[z,map_zero] at sc
  exact mul_ne_zero (pow_ne_zero k cn) tn sc.symm
 rw[<-ord_algebraMap x p,sc,ord_mul x (pow_ne_zero k cn) tn,ord_pow x cn,ord_algebraMap x c,
  rootMultiplicity_eq_zero nz]
 simp
theorem transfer (gf:g.f=shiftBi x y (F47 D u)) (gh:g.h=shiftBi x y (H47 D u))
 (ud:u.derivative=0) (cv:(u.map ι).eval x≠0) {B O:ℕ} (valid:Valid D x O):g.uct B O:=by
 intro t
 let Q:=(taylorEquiv x).symm (t.P+C y)
 have e:t.P=taylor x Q-C y:=by
  change t.P=taylorEquiv x ((taylorEquiv x).symm (t.P+C y))-C y
  rw[AlgEquiv.apply_symm_apply,add_sub_cancel_right]
 have hx:g.h.eval t.P=taylor x ((H47 D u).eval Q):=by rw[gh,e,unu]
 have hn:(H47 D u).eval Q≠0:=by
  intro z
  have a:=t.good
  rw[hx,z,map_zero] at a
  exact a rfl
 have eq:(F47 D u).eval Q=(H47 D u).eval Q*Q.derivative:=by
  have sol:=t.eq
  rw[hx,gf,e,unu,derivative_sub,derivative_C,sub_zero,<-taylor_derivative,<-taylor_mul] at sol
  exact (taylorEquiv x).injective sol
 have un:j (u.map ι)≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] EL)).mpr
  (show u.map ι≠0 from fun z=>cv (by rw[z,eval_zero]))
 let P:=j Q/j (u.map ι)
 obtain ⟨sn,sp⟩:=xbx D ud un Q hn eq
 have ro:(t.r:ℤ)=ν x (form D.f1 P):=by
  rw[Curve.Sect.r,hx,rot]
  exact (wxf cv sn (scal u un Q _ D.uhq.le)).2
 rcases valid.2.2 P sn sp with a|b|⟨qn,qd⟩
 ·left;omega
 ·right;left
  have bv:(Curve.Sect.b g B:ℤ)=ν x (extend (algebraMap K L) (planeMap (D.gj 1))):=by
   have bn:(D.gj 1).map ι≠0:=fun z=>valid.2.1 ((Polynomial.map_injective ι ι.injective) (by simpa using z))
   have hu:(u.map ι)≠0:=fun z=>cv (by rw[z,eval_zero])
   have nt:¬IsRoot ((u.map ι)^2) x:=by rw[IsRoot,eval_pow];exact pow_ne_zero _ cv
   have nz:=mul_ne_zero bn (pow_ne_zero 2 hu)
   rw[Curve.Sect.b,(shifted g gf gh).2.1,(sca D u).2.1,ordB,ite_eq_right (qEN x nz),
    rot,rootMultiplicity_mul nz,rootMultiplicity_eq_zero nt,add_zero,ucj]
  omega
 right;right
 obtain ⟨dn,dl⟩:=wxf cv qn (scq D ud un Q)
 rw[Curve.Sect.d,Dform gf gh t.P Q e,ordB,ite_eq_right (qEN x dn),rot]
 exact_mod_cast dl.trans_lt qd
theorem grant (D:ubN) {u:K[X]} (ud:u.derivative=0) (cv:(u.map ι).eval x≠0)
 {B n:ℕ} (nn:n<=uw5 D x+1)
 (fc:(F47 D u).natDegree<=5) (hc:(H47 D u).natDegree=4):
 let R:=(resultant (F47 D u) (H47 D u) 5 4).rootMultiplicity x
 Shift.VwY (F47 D u) (H47 D u) x y n B
  (max (upW x R ((H47 D u).coeff 4) ((H47 D u).coeff 2)) (amount D x R)):=by
 intro R g gf gh
 have rs:(resultant g.f g.h 5 4).rootMultiplicity 0=R:=by
  rw[gf,gh,zIG _ _ x y fc hc,rot]
 have h:=Shift.uDAM g gh R
 rw[h]
 by_cases l:amount D x R<=upW 0 R g.a g.b
 ·left;rw[rs,max_eq_left l]
 rw[max_eq_right (le_of_not_ge l)]
 rcases uBTk D x R with t|⟨w,c⟩|⟨O,pos,w,q⟩
 ·omega
 ·have h:=w.1
  exact .inr (.inl ⟨transfer gf gh ud cv w,by omega,by rw[rs];exact c⟩)
 right;right
 have h:=w.1
 refine ⟨O,by omega,transfer gf gh ud cv w,?_⟩
 have bn:(D.gj 1).map ι≠0:=fun z=>w.2.1 ((Polynomial.map_injective ι ι.injective) (by simpa using z))
 have hu:(u.map ι)≠0:=fun z=>cv (by rw[z,eval_zero])
 have nt:¬IsRoot ((u.map ι)^2) x:=by rw[IsRoot,eval_pow];exact pow_ne_zero _ cv
 have nz:=mul_ne_zero bn (pow_ne_zero 2 hu)
 rw[rs,Curve.uzP,ar gh gf,(shifted g gf gh).2.1,(sca D u).2.1,ite_eq_right (qEN x nz),
  rot,rootMultiplicity_mul nz,rootMultiplicity_eq_zero nt,add_zero]
 exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 15 (min_le_min le_rfl (le_max_right _ _))) _) q
theorem grid {D:ubN} {i:I} {n:ℕ} (v:n<=5) (k:D.k i<=3)
 (sh:n=2*D.k i-1\/n=2*D.k i):n<=uw5 D (ι (BinaryIRSProfile.domain i))+1:=by
 have node:=ulo (ι (BinaryIRSProfile.domain i)) ⟨i,rfl⟩
 rw[ucj] at node
 rw[uw5,upg D i _ rfl,@u3I D i _ rfl]
 split_ifs<;>omega
end Lit54
end
section
theorem um1.uD1p {i:I} {u:K[X]} (e:um1 i u) (ct:ChartNative47 D) (k:D.k i<=3):
 ∃n,Jet49.At (shiftBi (x i) (y D i) (F47 D u)) (shiftBi (x i) (y D i) (H47 D u)) (D.k i) n:=by
 obtain ⟨nf,nh⟩:=e.near D (y D i)
 by_cases lo:D.k i<=1
 ·obtain ⟨n,shape,fo,ho,exactm⟩:=ct.low i lo
  exact ⟨n,(nf.ord (m:=n) (by omega)).mpr fo,(nh.ord (m:=n) (by omega)).mpr ho,
   exactm.imp (fun t o=>t ((nf.ord (by omega)).mp o)) (fun t o=>t ((nh.ord (by omega)).mp o)),
   shape,by omega⟩
 by_cases k2:D.k i=2
 ·obtain ⟨_,fo,ho,_,ex⟩:=ct.two i k2
  rw[k2]
  exact FXK ((nf.ord (by decide:3<=8)).mpr fo) ((nh.ord (by decide:3<=8)).mpr ho)
   (ex.imp (fun t o=>t ((nf.ord (by decide)).mp o)) (fun t o=>t ((nh.ord (by decide)).mp o)))
 have k3:D.k i=3:=by omega
 obtain ⟨ho,he,ko⟩:=ct.three i k3
 rw[k3]
 exact ⟨5,xyj ((nh.ord (by decide:5<=8)).mpr ho) (fun v=>he ((nh.ord (by decide)).mp v))
  (((nf.corr nh).ord (by decide:7<=8)).mpr ko)⟩
def qlE (D:ubN) (v:L) (threshold:ℕ):=
 20000000*max (cash51 v ((D.gj 2).map ι) ((D.gj 1).map ι) (rootMultiplicity v (uho D)) threshold)
  (ubQ.uct.cash D v (rootMultiplicity v (uho D)) threshold)
theorem uBFZ (D:ubN) (v:L) {u:K[X]} (cv:(u.map ι).eval v≠0) (R:ℕ):
 upW v R ((H47 D u).coeff 4) ((H47 D u).coeff 2)=
 upW v R ((D.gj 2).map ι) ((D.gj 1).map ι):=by
 have ha:D.f1.coeff 4=D.gj 2:=D.ukh 2
 have hb:D.f1.coeff 2=D.gj 1:=D.ukh 1
 have un:(u.map ι)^2≠0:=pow_ne_zero _ (fun h=>cv (by rw[h,eval_zero]))
 have nt:¬IsRoot ((u.map ι)^2) v:=by rw[IsRoot,eval_pow];exact pow_ne_zero _ cv
 rw[H47,ujl,coeff_map,coeff_map,uoC _ D.uhq.le,
  uoC _ D.uhq.le,ha,hb,coe_mapRingHom,
  show (4:ℕ)-4=0 by decide,pow_zero,mul_one,Polynomial.map_mul,Polynomial.map_pow,show (4:ℕ)-2=2 by decide]
 by_cases z:(D.gj 1).map ι=0
 ·simp[z,upW]
 have nz:=mul_ne_zero z un
 simp only[upW,ite_eq_right nz,ite_eq_right z,rootMultiplicity_mul nz,rootMultiplicity_eq_zero nt,add_zero]
theorem um1.wwd {i:I} {u:K[X]} (e:um1 i u) (ct:ChartNative47 D)
 (k:D.k i<=3) (B:ℕ):
 ∃d c,wxm D i u B d c/\
  d.cost+qlE D (x i) (45+21*(if D.k i<=1 then 1 else 0))+3050000000*zero D i+1420000000*one D i<=
  10000^2*rootMultiplicity (x i) (uho D)+3870250000+3229750000*three D i+200000*c:=by
 by_cases big:45+21*(if D.k i<=1 then 1 else 0)<=rootMultiplicity (x i) (uho D)+
  ubQ.uct.amount D (x i) (rootMultiplicity (x i) (uho D)) +
  ubQ.uct.credit75 D (x i) (45+21*(if D.k i<=1 then 1 else 0))
 ·obtain ⟨fc,hc⟩:=e.upper D
  obtain ⟨rn,rr⟩:=e.res ct
  have p:=e.parity D (y D i)
  have prim:=ct.prim (x i)
  rw[<-(e.near D 0).1.res,<-(e.near D 0).2.res] at prim
  have h:Shift (F47 D u) (H47 D u) (x i) (y D i):=⟨fc,hc,rn,prim,p.hodd,p.fe⟩
  obtain ⟨n,a⟩:=e.uD1p ct k
  have cred:ubQ.uct.credit75 D (x i) (45+21*(if D.k i<=1 then 1 else 0))<=(if n=3 then 8 else 0):=by
   unfold ubQ.uct.credit75
   by_cases z0:D.k i<=1
   ·rw[if_pos z0,if_neg (by omega)];omega
   rw[if_neg z0]
   split
   case isFalse =>omega
   case isTrue yes =>
    obtain ⟨g,gf,gh,_⟩:=h.choose
    have hb:=(Curve.h_cuts (g:=g) (n:=n) (by rw[gh];exact a.fq)).2.1
    rw[(Lit54.shifted g gf gh).2.1,(Lit54.sca D u).2.1] at hb
    have bn:((D.gj 1).map ι)≠0:=by
     intro z
     have val:rootMultiplicity (x i) ((D.gj 1).map ι)=1:=yes.1
     simp [z] at val
    have cv:(u.map ι).eval (x i)≠0:=by rw[e.unit];exact one_ne_zero
    have nt:¬IsRoot ((u.map ι)^2) (x i):=by rw[IsRoot,eval_pow];exact pow_ne_zero _ cv
    have nz:=mul_ne_zero bn (pow_ne_zero 2 (show u.map ι ≠0 by intro z;exact cv (by rw[z,eval_zero])))
    have le:=(cut_ord (Lit54.qEN (x i) nz)).mp hb
    rw[Lit54.rot,rootMultiplicity_mul nz,rootMultiplicity_eq_zero nt,add_zero] at le
    have y:rootMultiplicity (x i) ((D.gj 1).map ι)=1:=yes.1
    have z:=yes.2
    have sh:=a.shape
    clear*-le y sh z0 z
    split_ifs at *<;>omega
  obtain ⟨d,c,m,m3,m1,w⟩:=h.strong B _ _ a k (by
   rw[rr]
   exact big.trans (Nat.add_le_add (Nat.add_le_add_left (le_max_right _ _) _) cred)) (e.force ct)
   (Lit54.grant D e.eig (by rw[e.unit];exact one_ne_zero) (Lit54.grid a.cap k a.shape) fc hc)
  rw[rr,uBFZ D (x i) (by rw[e.unit];exact one_ne_zero)] at c
  have pay:d.cost+qlE D (x i) (45+21*(if D.k i<=1 then 1 else 0))+3050000000*zero D i+
   1420000000*one D i<=10000^2*rootMultiplicity (x i) (uho D)+3870250000+3229750000*three D i+200000*0:=by
   rw[mul_zero,add_zero]
   rw[qlE,cash51,ubQ.uct.cash]
   unfold bump at c
   simp only[zero,one,three,flag]
   have basic (r due m n c e:ℕ) (hc:c<=e):max (r-due+(if due<=r then m else 0)) (r+n+c-due)<=r+max m n+e-due:=by
    split<;>omega
   refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (basic _ _ _ _ _ _ cred)) _) _) _) ?_
   split_ifs at c ⊢<;>omega
  refine ⟨d,0,⟨rfl,?_,fun v=>m (Finset.mem_filter.mp v).2,m3,m1,?_⟩,pay⟩
  ·exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_right _ _) _) _) pay
  intro P pn eq b
  rw[add_zero]
  have v:=w P pn eq b
  simp only[zero,one,three,hit,flag]
  split_ifs at v ⊢<;>exact v
 obtain ⟨d,c,r⟩:=e.build ct k B
 refine ⟨d,c,r,?_⟩
 have h:rootMultiplicity (x i) (uho D)<45+21*(if D.k i<=1 then 1 else 0):=by omega
 rw[qlE,(uAD1).2 h,ubQ.uct.cash,Nat.sub_eq_zero_of_le (le_of_not_ge big),max_self,mul_zero,add_zero]
 exact r.spend
private def Mark44 (D:ubN) (i:I) (u:K[X]) (B:ℕ):Prop:=
 ∃(d:Deck L) (c:ℕ),c=0/\
  (i∈regular D->[y D i]∈d.keys/\d.wt [y D i]=70500)/\
  (D.k i=3->[y D i]∈d.keys/\d.wt [y D i]=100000)/\
  (D.k i=1->[y D i]∈d.keys/\44000<=d.wt [y D i])/\
  (∀ P:L[X],(H47 D u).eval P≠0->(F47 D u).eval P=(H47 D u).eval P*P.derivative->
   rootMultiplicity (x i) ((H47 D u).eval P)<=B->
   10000*rootMultiplicity (x i) ((H47 D u).eval P)+40500*hit D P i+9500*three D i+c<=
    d.reward (taylor (x i) P)/\
   d.count (taylor (x i) P)+2*hit D P i<=
    rootMultiplicity (x i) ((H47 D u).eval P)+4*(zero D i+one D i))/\
  d.cost+qlE D (x i) (45+21*(if D.k i<=1 then 1 else 0))+3050000000*zero D i+1402000000*one D i<=
  10000^2*rootMultiplicity (x i) (uho D)+3870250000+3229750000*three D i+200000*c
private theorem lowCost44 {r c:ℕ} (h:c<=10000^2*r+2468250000) :
 c+1402000000<=10000^2*r+3870250000:=by omega
private theorem um1.lowMark44 {i:I} {u:K[X]} (e:um1 i u) (ct:ChartNative47 D)
 (B:ℕ) (hit1:D.k i=1)
 (due:qlE D (x i) (45+21*(if D.k i<=1 then 1 else 0))=0) :
 Mark44 D i u B:=by
 unfold Mark44
 obtain ⟨fc,hc⟩:=e.upper D
 obtain ⟨rn,rr⟩:=e.res ct
 have p:=e.parity D (y D i)
 obtain ⟨nf,nh⟩:=e.near D (y D i)
 have prim:=ct.prim (x i)
 rw[<-(e.near D 0).1.res,<-(e.near D 0).2.res] at prim
 have lo:D.k i<=1:=hit1.le
 obtain ⟨m,shape,fo,ho,exactm⟩:=ct.low i lo
 obtain ⟨d,c,dkey,dwt,r⟩:=Taper77.low44 B _ _ _ _ fc hc prim rn (D.k i) m lo shape
  ((nf.ord (by omega:m<=8)).mpr fo) ((nh.ord (by omega:m<=8)).mpr ho)
  (exactm.imp (fun t o=>t ((nf.ord (by omega)).mp o)) (fun t o=>t ((nh.ord (by omega)).mp o)))
  p.hodd p.fodd p.fe
 rw[rr,if_neg (by omega)] at c
 refine ⟨d,0,rfl,fun z=>False.elim (by have:=(Finset.mem_filter.mp z).2;omega),
  fun h3=>False.elim (by omega),fun h=>⟨dkey,dwt h⟩,?_,?_⟩
 ·intro P pn eq cap
  obtain ⟨earn,cnt⟩:=r P pn eq cap
  clear * - earn cnt hit1
  simp only[hit,zero,one,three,flag,hit1] at earn cnt ⊢
  split_ifs at earn cnt ⊢<;>omega
 ·have z:zero D i=0:=by simp only [zero,flag,hit1];decide
  have o:one D i=1:=by simp only [one,flag,hit1,if_true]
  have th:three D i=0:=by simp only [three,flag,hit1];decide
  rw [due,z,o,th,mul_zero,mul_zero,mul_zero,add_zero,add_zero,add_zero,add_zero,mul_one]
  exact lowCost44 c
private theorem um1.highMark44 {i:I} {u:K[X]} (e:um1 i u) (ct:ChartNative47 D)
 (k:D.k i<=3) (B:ℕ)
 (big:45+21*(if D.k i<=1 then 1 else 0)<=rootMultiplicity (x i) (uho D)+
  ubQ.uct.amount D (x i) (rootMultiplicity (x i) (uho D)) +
  ubQ.uct.credit75 D (x i) (45+21*(if D.k i<=1 then 1 else 0))):Mark44 D i u B:=by
 unfold Mark44
 obtain ⟨fc,hc⟩:=e.upper D
 obtain ⟨rn,rr⟩:=e.res ct
 have p:=e.parity D (y D i)
 have prim:=ct.prim (x i)
 rw[<-(e.near D 0).1.res,<-(e.near D 0).2.res] at prim
 have h:Shift (F47 D u) (H47 D u) (x i) (y D i):=⟨fc,hc,rn,prim,p.hodd,p.fe⟩
 obtain ⟨n,a⟩:=e.uD1p ct k
 have cred:ubQ.uct.credit75 D (x i) (45+21*(if D.k i<=1 then 1 else 0))<=(if n=3 then 8 else 0):=by
  unfold ubQ.uct.credit75
  by_cases z0:D.k i<=1
  ·rw[if_pos z0,if_neg (by omega)];omega
  rw[if_neg z0]
  split
  case isFalse =>omega
  case isTrue yes =>
   obtain ⟨g,gf,gh,_⟩:=h.choose
   have hb:=(Curve.h_cuts (g:=g) (n:=n) (by rw[gh];exact a.fq)).2.1
   rw[(Lit54.shifted g gf gh).2.1,(Lit54.sca D u).2.1] at hb
   have bn:((D.gj 1).map ι)≠0:=by
    intro z
    have val:rootMultiplicity (x i) ((D.gj 1).map ι)=1:=yes.1
    simp [z] at val
   have cv:(u.map ι).eval (x i)≠0:=by rw[e.unit];exact one_ne_zero
   have nt:¬IsRoot ((u.map ι)^2) (x i):=by rw[IsRoot,eval_pow];exact pow_ne_zero _ cv
   have nz:=mul_ne_zero bn (pow_ne_zero 2 (show u.map ι ≠0 by intro z;exact cv (by rw[z,eval_zero])))
   have le:=(cut_ord (Lit54.qEN (x i) nz)).mp hb
   rw[Lit54.rot,rootMultiplicity_mul nz,rootMultiplicity_eq_zero nt,add_zero] at le
   have y:rootMultiplicity (x i) ((D.gj 1).map ι)=1:=yes.1
   have z:=yes.2
   have sh:=a.shape
   clear*-le y sh z0 z
   split_ifs at *<;>omega
 obtain ⟨d,c,m,m3,m1,w⟩:=h.strong44 B _ _ a k (by
  rw[rr]
  exact big.trans (Nat.add_le_add (Nat.add_le_add_left (le_max_right _ _) _) cred)) (e.force ct)
  (Lit54.grant D e.eig (by rw[e.unit];exact one_ne_zero) (Lit54.grid a.cap k a.shape) fc hc)
 rw[rr,uBFZ D (x i) (by rw[e.unit];exact one_ne_zero)] at c
 have pay:d.cost+qlE D (x i) (45+21*(if D.k i<=1 then 1 else 0))+3050000000*zero D i+
  1420000000*one D i<=10000^2*rootMultiplicity (x i) (uho D)+3870250000+3229750000*three D i+200000*0:=by
  rw[mul_zero,add_zero]
  rw[qlE,cash51,ubQ.uct.cash]
  unfold bump at c
  simp only[zero,one,three,flag]
  have basic (r due m n c e:ℕ) (hc:c<=e):max (r-due+(if due<=r then m else 0)) (r+n+c-due)<=r+max m n+e-due:=by
   split<;>omega
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left
   (Nat.mul_le_mul_left _ (basic _ _ _ _ _ _ cred)) _) _) _) ?_
  split_ifs at c ⊢<;>omega
 refine ⟨d,0,rfl,fun v=>m (Finset.mem_filter.mp v).2,m3,m1,?_,Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide:1402000000<=1420000000)) _) pay⟩
 intro P pn eq b
 rw[add_zero]
 have v:=w P pn eq b
 simp only[zero,one,three,hit,flag]
 split_ifs at v ⊢<;>exact v
private theorem um1.wwd44 {i:I} {u:K[X]} (e:um1 i u) (ct:ChartNative47 D)
 (k:D.k i<=3) (B:ℕ):Mark44 D i u B:=by
 by_cases hit1:D.k i=1
 ·by_cases big:45+21*(if D.k i<=1 then 1 else 0)<=rootMultiplicity (x i) (uho D)+
   ubQ.uct.amount D (x i) (rootMultiplicity (x i) (uho D)) +
   ubQ.uct.credit75 D (x i) (45+21*(if D.k i<=1 then 1 else 0))
  ·exact e.highMark44 ct k B big
  have due:qlE D (x i) (45+21*(if D.k i<=1 then 1 else 0))=0:=by
   have h:rootMultiplicity (x i) (uho D)<45+21*(if D.k i<=1 then 1 else 0):=by omega
   rw[qlE,(uAD1).2 h,ubQ.uct.cash,Nat.sub_eq_zero_of_le (le_of_not_ge big),max_self,mul_zero]
  exact e.lowMark44 ct B hit1 due
 obtain ⟨d,c,r,spend⟩:=e.wwd ct k B
 exact ⟨d,c,r.cz,r.mark,r.mark3,fun h=>False.elim (hit1 h),r.earn,
  Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide:1402000000<=1420000000)) _) spend⟩
theorem uDAW {D:ubN} (ct:ChartNative47 D) (i:I) (cap:D.k i<=3)
 (V:Finset K) (P Q:K->K[X])
 (qn:∀y∈V,(Q y).eval (BinaryIRSProfile.domain i)≠0)
 (g:∀y∈V,liftC D (P y) (Q y)=0/\weI D (P y) (Q y)≠0):
 ∃(d:Deck L) (c:ℕ) (u:L[X]) (z:K->Polynomial L),c=0/\u.eval (x i)=1/\
 d.cost+qlE D (x i) (45+21*(if D.k i<=1 then 1 else 0))+3050000000*zero D i+1420000000*one D i<=
  10000^2*rootMultiplicity (x i) (uho D)+3870250000+3229750000*three D i+200000*c/\
 (i∈regular D->[y D i]∈d.keys/\d.wt [y D i]=70500)/\
 (D.k i=3->[y D i]∈d.keys/\d.wt [y D i]=100000)/\
 (D.k i=1->[y D i]∈d.keys/\40500<=d.wt [y D i])/\
 ∀j∈V,z j*(Q j).map ι=u*(P j).map ι/\
  (let m:=rootMultiplicity (x i) ((weI D (P j) (Q j)).map ι)
   10000*m+40500*hit D (z j) i+9500*three D i+c<=d.reward (taylor (x i) (z j))/\
   d.count (taylor (x i) (z j))+2*hit D (z j) i<=m+4*(zero D i+one D i)):=by
 obtain ⟨u,e,m⟩:=uDzL i V Q qn
 choose! b hb using fun j h=>show ∃b,u=Q j*b from m j h
 let w (j:K):=rootMultiplicity (x i) ((weI D (P j) (Q j)).map ι)
 obtain ⟨d,c,r,cost⟩:=e.wwd ct cap (V.sup w)
 refine ⟨d,c,u.map ι,fun j=>(b j*P j).map ι,r.cz,e.unit,cost,r.mark,r.mark3,r.mark1,?_⟩
 intro j h
 obtain ⟨eq,n,t⟩:=e.sect (hb j h) (g j h)
 constructor
 ·simp only[hb j h,Polynomial.map_mul]
  ring
 ·dsimp only
  rw[<-t]
  exact r.earn _ n eq (t.le.trans (Finset.le_sup (f:=w) h))
private theorem uDAW44 {D:ubN} (ct:ChartNative47 D) (i:I) (cap:D.k i<=3)
 (V:Finset K) (P Q:K->K[X])
 (qn:∀y∈V,(Q y).eval (BinaryIRSProfile.domain i)≠0)
 (g:∀y∈V,liftC D (P y) (Q y)=0/\weI D (P y) (Q y)≠0):
 ∃(d:Deck L) (c:ℕ) (u:L[X]) (z:K->Polynomial L),c=0/\u.eval (x i)=1/\
 d.cost+qlE D (x i) (45+21*(if D.k i<=1 then 1 else 0))+3050000000*zero D i+1402000000*one D i<=
  10000^2*rootMultiplicity (x i) (uho D)+3870250000+3229750000*three D i+200000*c/\
 (i∈regular D->[y D i]∈d.keys/\d.wt [y D i]=70500)/\
 (D.k i=3->[y D i]∈d.keys/\d.wt [y D i]=100000)/\
 (D.k i=1->[y D i]∈d.keys/\44000<=d.wt [y D i])/\
 ∀j∈V,z j*(Q j).map ι=u*(P j).map ι/\
  (let m:=rootMultiplicity (x i) ((weI D (P j) (Q j)).map ι)
   10000*m+40500*hit D (z j) i+9500*three D i+c<=d.reward (taylor (x i) (z j))/\
   d.count (taylor (x i) (z j))+2*hit D (z j) i<=m+4*(zero D i+one D i)):=by
 obtain ⟨u,e,m⟩:=uDzL i V Q qn
 choose! b hb using fun j h=>show ∃b,u=Q j*b from m j h
 let w (j:K):=rootMultiplicity (x i) ((weI D (P j) (Q j)).map ι)
 obtain ⟨d,c,cz,mk,m3,m1,r,cost⟩:=e.wwd44 ct cap (V.sup w)
 refine ⟨d,c,u.map ι,fun j=>(b j*P j).map ι,cz,e.unit,cost,mk,m3,m1,?_⟩
 intro j h
 obtain ⟨eq,n,t⟩:=e.sect (hb j h) (g j h)
 constructor
 ·simp only[hb j h,Polynomial.map_mul]
  ring
 ·dsimp only
  rw[<-t]
  exact r _ n eq (t.le.trans (Finset.le_sup (f:=w) h))
end
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end UnitFourthJetCell49
section UnitGroupOfFourthProjectiveGrid47
section
namespace ProximityPrize.SubmissionBinaryLower.uht
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ucB (planeMap planeValue)
open ubi ubw ucZ ubY
open ubx (A ufs)
open udD (G_val)
open udR ucF uby
open uqb
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
open ucb ubQ ucg
open ucK
open udj (regular three)
open ubx (linePow)
end ProximityPrize.SubmissionBinaryLower.uht
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 350000
local notation "L₀" =>AlgebraicClosure K
local notation "ι₀" =>algebraMap K L₀
open ucD ube ubw N47
open ubr
namespace ugW
noncomputable section
def zmap (x:L₀):K[X]→+* L₀:=(evalRingHom x).comp (mapRingHom N47.ι)
theorem zapply (x:L₀) (p:K[X]):zmap x p=(p.map N47.ι).eval x:=rfl
theorem zcop (p q:K[X]):IsCoprime p q↔∀x:L₀,zmap x p≠0\/zmap x q≠0:=by
 rw[Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L₀]
 simp only[aeval_def,eval₂_eq_eval_map,zapply]
theorem FAF (D:ubN):D.f0.eval D.P+D.P.derivative*D.f1.eval D.P=0:=by
 have hF0:D.f0.eval D.P+D.P.derivative*D.f1.eval D.P=0:=by
  have hFdeg:D.F.natDegree<=1:=by
   unfold F
   refine (natDegree_sum_le _ _).trans (Finset.sup_le fun e _ => ?_)
   dsimp only[Function.comp_apply]
   have hm:=(uew wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
   refine natDegree_mul_le.trans ?_
   have h1:(cC (D.f_coord e)).natDegree=0:=by unfold cC;simp
   have h2:(ucS (A:=K) e.1).natDegree<=e.1.1+e.1.2.1:=by
    unfold ucS cR cY cX
    refine natDegree_mul_le.trans ?_
    have hb:((C X ^ 2:ContactPoly K) ^ e.1.2.2.1).natDegree=0:=by
     rw[<- map_pow,<- map_pow,natDegree_C]
    rw[hb,add_zero]
    refine natDegree_mul_le.trans ?_
    have ha:((C (C X) ^ 2:ContactPoly K) ^ e.1.2.2.2).natDegree=0:=by
     rw[<- map_pow,<- map_pow,natDegree_C]
    rw[ha,add_zero]
    refine natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow_le _) ?_)
    refine natDegree_pow_le.trans ?_
    have hlin:(C X+C (C X)*X:ContactPoly K).natDegree<=1:=
     (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
    exact (Nat.mul_le_mul_left _ hlin).trans (by omega)
   omega
  have hFexp:D.F=C D.f0+C D.f1*X:=by
   apply Polynomial.ext;intro m;cases m with
   | zero =>simp[f0,f1]
   | succ m' =>cases m' with
    | zero =>simp[f0,f1]
    | succ m'' =>
     rw[coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hFdeg (by omega))]
     simp[coeff_C,coeff_mul_X]
  have hv:evalContact D.F D.P=0:=by
   unfold ubN.F
   exact D.hFvan
  rw[hFexp] at hv
  simp only[evalContact,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
   eval_add,eval_mul,eval_C,eval_X,Polynomial.coe_evalRingHom] at hv
  simpa [mul_comm] using hv
 exact hF0
theorem zWS (ct:ChartNative47 D) (x:L₀):
 D.f0.map (zmap x)≠0\/D.f1.map (zmap x)≠0:=by
 have t:=ct.prim x
 rw[urd,urd] at t
 simpa only [zmap,f,h,Polynomial.map_map,taylor_zero] using t
theorem h0 (D:ubN):
 D.f1=C (D.gj 2)*X^4+C (D.gj 1)*X^2+C (D.gj 0):=by
 rw[D.umE,Fin.sum_univ_three]
 norm_num
 ring
theorem f0 (D:ubN):
 D.f0=C (Mi D 0)+C (Mi D 1)*X^2+C (Mi D 2)*X^4+
 C (D.gj 0).derivative*X+C (D.gj 1).derivative*X^3+C (D.gj 2).derivative*X^5:=by
 apply Polynomial.funext
 intro q
 rw[<-jZJ]
 simp[wnC]
theorem Fgc (ct:ChartNative47 D) (x:L₀)
 (an:zmap x (D.gj 2)=0) (bn:zmap x (D.gj 1)=0) (cn:zmap x (D.gj 0)=0)
 (ad:zmap x (D.gj 2).derivative=0) (bd:zmap x (D.gj 1).derivative=0)
 (m1:zmap x (Mi D 1)=0) (m2:zmap x (Mi D 2)=0):
 zmap x (D.gj 0).derivative≠0:=by
 intro cd
 have hh:D.f1.map (zmap x)=0:=by rw[h0];simp[an,bn,cn]
 have ff:D.f0.map (zmap x)=C (zmap x (Mi D 0)):=by rw[f0];simp[ad,bd,cd,m1,m2]
 have e:=congrArg (zmap x) (FAF D)
 rw[map_add,map_mul,map_zero,<-eval_map_apply,<-eval_map_apply,ff,hh,
  eval_zero,mul_zero,add_zero,eval_C] at e
 apply (zWS ct x).resolve_right (not_not.mpr hh)
 rw[ff,e,C_0]
end
end ugW
end
section
set_option maxHeartbeats 1550000
local notation "L₀" =>AlgebraicClosure K
local notation "ι₀" =>algebraMap K L₀
open ucD ube ubw N47
section
open ubr
namespace ugW
noncomputable section
structure Normal (D:ubN) (t:K[X]) where
 G:K[X]
 A:K[X]
 B:K[X]
 C₀:K[X]
 tn:t≠0
 gt:G∣t
 gn:G≠0
 reduced:∀x:L₀,zmap x t=0->zmap x A≠0\/zmap x B≠0\/zmap x C₀≠0
 a:D.gj 2=t^4*(G*A)
 b:D.gj 1=t^2*(G*B)
 c:D.gj 0=G*C₀
 m2:t^2*G^2∣Mi D 2
 m1:G^2∣Mi D 1
 VSa:IsCoprime G G.derivative
private theorem sqfac {g p:K[X]} (cp:IsCoprime g g.derivative) (dg:g∣p)
 (fp:p.derivative=0):g^2∣p:=by
 obtain ⟨a,rfl⟩:=dg
 rw[derivative_mul] at fp
 have div:g∣g.derivative*a:=by
  refine ⟨-a.derivative,?_⟩
  rw[mul_neg]
  exact eq_neg_of_add_eq_zero_left fp
 rw[pow_two]
 exact mul_dvd_mul_left _ (cp.dvd_of_dvd_mul_left div)
private theorem van {x:L₀} {p q:K[X]} (a:zmap x p=0) (h:p∣q):zmap x q=0:=by
 obtain ⟨r,rfl⟩:=h
 rw[map_mul,a,zero_mul]
variable {t:K[X]}
private theorem zgcd {x:L₀} {p q:K[X]} (a:zmap x p=0) (b:zmap x q=0):
 zmap x (EuclideanDomain.gcd p q)=0:=by
 rw[EuclideanDomain.gcd_eq_gcd_ab,map_add,map_mul,map_mul,a,b]
 ring
theorem uAi7 (ct:ChartNative47 D) (tp:uh7 D t):Nonempty (Normal D t):=by
 obtain ⟨m2,m1,a,b,ea,eb,_⟩:=tp.charges
 let g:=EuclideanDomain.gcd t (EuclideanDomain.gcd a (EuclideanDomain.gcd b (D.gj 0)))
 have gt:g∣t:=EuclideanDomain.gcd_dvd_left _ _
 have right:g∣EuclideanDomain.gcd a (EuclideanDomain.gcd b (D.gj 0)):=
  EuclideanDomain.gcd_dvd_right _ _
 have right':g∣EuclideanDomain.gcd b (D.gj 0):=
  right.trans (EuclideanDomain.gcd_dvd_right _ _)
 have gn:g≠0:=ne_zero_of_dvd_ne_zero tp.tn gt
 obtain ⟨A,hA⟩:=right.trans (EuclideanDomain.gcd_dvd_left _ _)
 obtain ⟨B,hB⟩:=right'.trans (EuclideanDomain.gcd_dvd_left _ _)
 obtain ⟨C₀,hC⟩:=right'.trans (EuclideanDomain.gcd_dvd_right _ _)
 have nz (x:L₀) (h:zmap x t=0) (c:zmap x (D.gj 0)=0):zmap x (D.gj 0).derivative≠0:=by
  refine Fgc ct x ?_ ?_ c ?_ ?_ (van h m1) (van h ((dvd_pow_self _ (by decide:3≠0)).trans m2))
  ·rw[ea,map_mul,map_pow,h];simp
  ·rw[eb,map_mul,map_pow,h];simp
  ·rw[ea,derivative_mul,ufG,zero_mul,zero_add,map_mul,map_pow,h];simp
  ·rw[eb,derivative_mul,uc9,zero_mul,zero_add,map_mul,map_pow,h];simp
 have cop:IsCoprime g g.derivative:=by
  apply (zcop _ _).mpr
  intro x
  by_cases h:zmap x g=0
  ·right
   have n:=nz x (van h gt) (van h ⟨_,hC⟩)
   rw[hC,derivative_mul,map_add,map_mul,map_mul,h,zero_mul,add_zero] at n
   exact left_ne_zero_of_mul n
  ·exact Or.inl h
 have m1':g^2∣Mi D 1:=sqfac cop (gt.trans m1) (uif _)
 have m2':t^2*g^2∣Mi D 2:=by
  obtain ⟨s,e⟩:=m2
  rw[pow_succ,mul_assoc] at e
  have d:derivative (Mi D 2)=0:=uif _
  rw[e,derivative_mul,uc9,zero_mul,zero_add] at d
  rw[e]
  exact mul_dvd_mul_left _ (sqfac cop (gt.trans (dvd_mul_right _ _))
   ((mul_eq_zero.mp d).resolve_left (pow_ne_zero _ tp.tn)))
 refine ⟨⟨g,A,B,C₀,tp.tn,gt,gn,?_,by rw[ea,hA],by rw[eb,hB],hC,m2',m1',cop⟩⟩
 intro x h
 by_contra! no
 have ha:zmap x a=0:=by rw[hA,map_mul,no.1,mul_zero]
 have hb:zmap x b=0:=by rw[hB,map_mul,no.2.1,mul_zero]
 have hc:zmap x (D.gj 0)=0:=by rw[hC,map_mul,no.2.2,mul_zero]
 have hg:zmap x g=0:=zgcd h (zgcd ha (zgcd hb hc))
 have n:=nz x h hc
 rw[hC,derivative_mul,map_add,map_mul,map_mul,hg,no.2.2,mul_zero,zero_mul,zero_add] at n
 exact n rfl
end
end ugW
end
section
open ubr ubr.S47
namespace ugW.Normal
noncomputable section
variable {t:K[X]} (n:Normal D t)
def form (a b:K[X]):=n.A*a^4+n.B*a^2*b^2+n.C₀*b^4
theorem hform (a b:K[X]):
 weI D a (b*t)=t^4*n.G*n.form a b:=by
 rw[weI,n.a,n.b,n.c,form]
 ring
end
end ugW.Normal
end
end
section
set_option maxHeartbeats 350000
local notation "L₀" =>AlgebraicClosure K
local notation "ι₀" =>algebraMap K L₀
open ucD ube ubw N47
open ubr
namespace ugW.Normal
noncomputable section
variable {t:K[X]} (n:Normal D t)
variable {U:Finset K} {P S:K-> K[X]}
def zJx (x:L₀):=C (zmap x n.A)*X^4+C (zmap x n.B)*X^2+C (zmap x n.C₀)
theorem xAO (x:L₀):(n.zJx x).natDegree<=4:=by
 unfold zJx
 apply (natDegree_add_le _ _).trans
 refine max_le ((natDegree_add_le _ _).trans ?_) (by simp)
 exact max_le (natDegree_mul_le.trans (by simp)) (natDegree_mul_le.trans (by simp))
theorem jrV {x:L₀} (tx:zmap x t=0):n.zJx x≠0:=by
 intro eq
 have a:=congrArg (fun r:L₀[X]=>r.coeff 4) eq
 have b:=congrArg (fun r:L₀[X]=>r.coeff 2) eq
 have c:=congrArg (fun r:L₀[X]=>r.coeff 0) eq
 norm_num[zJx,coeff_C_mul,coeff_X_pow] at a b c
 exact (n.reduced x tx).elim (· a) (fun u=>u.elim (· b) (· c))
theorem xbE {x:L₀} {p s:K[X]} (sn:zmap x s≠0) (v:zmap x (n.form p s)=0):
 (n.zJx x).eval (zmap x p/zmap x s)=0:=by
 simp only[form,map_add,map_mul,map_pow] at v
 simp only[zJx,eval_add,eval_mul,eval_C,eval_X,eval_pow]
 field_simp
 linear_combination v
/- In characteristic two the quartic is a quadratic in the square,
    and squaring is injective. Count distinct roots before trimming. -/
set_option maxHeartbeats 600000 in
private theorem twoRoots77 {F:Type*} [Field F] [CharP F 2] (a b c:F)
 (hn:C a*X^4+C b*X^2+C c ≠ (0:F[X])) :
 (C a*X^4+C b*X^2+C c).roots.toFinset.card<=2:=by
 let p:=C a*X^4+C b*X^2+C c
 let q:=C a*X^2+C b*X+C c
 have pq:q.comp (X^2)=p:=by
  simp only [p,q,add_comp,mul_comp,pow_comp,C_comp,X_comp,<-pow_mul]
 have hq:q ≠ 0:=by
  intro e
  apply hn
  change p=0
  rw [<-pq,e,zero_comp]
 have inj:Function.Injective (fun y:F => y^2):=by
  intro y z h
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim id (fun e => e.trans (CharTwo.neg_eq _))
 have sub:p.roots.toFinset.image (fun y => y^2) ⊆ q.roots.toFinset:=by
  intro y hy
  obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
  have ev:=(mem_roots hn).mp (Multiset.mem_toFinset.mp hz)
  change p.eval z=0 at ev
  rw [<-pq,eval_comp,eval_pow,eval_X] at ev
  exact Multiset.mem_toFinset.mpr ((mem_roots hq).mpr ev)
 change p.roots.toFinset.card<=2
 rw [<-Finset.card_image_of_injective _ inj]
 refine (Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_))
 unfold q
 exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
  (max_le (natDegree_mul_le.trans (by simp)) (natDegree_mul_le.trans (by simp)))) (by simp))
theorem trim77 (U:Finset K) (P S:K->K[X])
 (cop:∀i∈U,IsCoprime (S i) t)
 (pair:∀i∈U,∀j∈U,i≠j->IsCoprime t (P i*S j+P j*S i)):
 ∃V⊆U,U.card<=V.card+2*t.natDegree/\
  ∀y∈V,IsCoprime t (n.form (P y) (S y)):=by
 let roots:=(t.map N47.ι).roots.toFinset
 let bad (x:L₀):=U.filter fun y=>zmap x (n.form (P y) (S y))=0
 have tn:t.map N47.ι≠0:=(Polynomial.map_ne_zero_iff N47.ι.injective).mpr n.tn
 have bound (x:L₀) (hx:x∈roots):(bad x).card<=2:=by
  have tx:zmap x t=0:=(mem_roots tn).mp (Multiset.mem_toFinset.mp hx)
  let ratio (i:K):=zmap x (P i)/zmap x (S i)
  have sn (i:K) (hi:i∈bad x):zmap x (S i)≠0:=
   ((zcop _ _).mp (cop i (Finset.mem_filter.mp hi).1) x).resolve_right (not_not.mpr tx)
  have inj:Set.InjOn ratio ↑(bad x):=by
   intro i hi j hj eq
   by_contra ne
   have hh:=((zcop _ _).mp (pair i (Finset.mem_filter.mp hi).1 j
    (Finset.mem_filter.mp hj).1 ne) x).resolve_left (not_not.mpr tx)
   apply hh
   rw[map_add,map_mul,map_mul,(div_eq_div_iff (sn i hi) (sn j hj)).mp eq]
   exact CharTwo.add_self_eq_zero _
  have sub:(bad x).image ratio⊆(n.zJx x).roots.toFinset:=by
   intro r hr
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hr
   exact Multiset.mem_toFinset.mpr ((mem_roots (n.jrV tx)).mpr
    (n.xbE (sn i hi) (Finset.mem_filter.mp hi).2))
  rw[<-Finset.card_image_of_injOn inj]
  exact (Finset.card_le_card sub).trans
   (twoRoots77 _ _ _ (n.jrV tx))
 have count:roots.card<=t.natDegree:=(Multiset.toFinset_card_le _).trans
  ((card_roots' _).trans natDegree_map_le)
 have cut:(roots.biUnion bad).card<=2*t.natDegree:=
  (Finset.card_biUnion_le.trans (Finset.sum_le_sum bound)).trans (by
   rw[Finset.sum_const,Nat.nsmul_eq_mul,mul_comm]
   exact Nat.mul_le_mul_left _ count)
 refine ⟨U \ roots.biUnion bad,Finset.sdiff_subset,?_,?_⟩
 ·have c:U.card<=(U \ roots.biUnion bad).card+(roots.biUnion bad).card:=
   Finset.card_le_card_sdiff_add_card
  omega
 intro i hi
 obtain ⟨hu,ne⟩:=Finset.mem_sdiff.mp hi
 apply (zcop _ _).mpr
 intro x
 by_cases tx:zmap x t=0
 ·right
  intro hz
  exact ne (Finset.mem_biUnion.mpr ⟨x,Multiset.mem_toFinset.mpr ((mem_roots tn).mpr tx),
   Finset.mem_filter.mpr ⟨hu,hz⟩⟩)
 ·exact Or.inl tx
theorem trim (U:Finset K) (P S:K->K[X])
 (cop:∀i∈U,IsCoprime (S i) t)
 (pair:∀i∈U,∀j∈U,i≠j->IsCoprime t (P i*S j+P j*S i)):
 ∃V⊆U,U.card<=V.card+4*t.natDegree/\
  ∀y∈V,IsCoprime t (n.form (P y) (S y)):=by
 obtain ⟨V,sub,bound,cop'⟩:=n.trim77 U P S cop pair
 exact ⟨V,sub,by omega,cop'⟩
include n in
theorem uDyo (U:Finset K) (P S:K->K[X])
 (pair:∀i∈U,∀j∈U,i≠j->IsCoprime t (P i*S j+P j*S i)):
 ∃V⊆U,U.card<=V.card+1*t.natDegree/\
  ∀y∈V,IsCoprime t (P y):=by
 let roots:=(t.map N47.ι).roots.toFinset
 let bad (x:L₀):=U.filter fun y=>zmap x (P y)=0
 have tn:t.map N47.ι≠0:=(Polynomial.map_ne_zero_iff N47.ι.injective).mpr n.tn
 have bound (x:L₀) (hx:x∈roots):(bad x).card<=1:=by
  have tx:zmap x t=0:=(mem_roots tn).mp (Multiset.mem_toFinset.mp hx)
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra ne
  obtain ⟨mi,zi⟩:=Finset.mem_filter.mp hi
  obtain ⟨mj,zj⟩:=Finset.mem_filter.mp hj
  have nz:=((zcop _ _).mp (pair i mi j mj ne) x).resolve_left (not_not.mpr tx)
  apply nz
  rw[map_add,map_mul,map_mul,zi,zj,zero_mul,zero_mul,add_zero]
 have count:roots.card<=t.natDegree:=(Multiset.toFinset_card_le _).trans
  ((card_roots' _).trans natDegree_map_le)
 have cut:(roots.biUnion bad).card<=1*t.natDegree:=
  (Finset.card_biUnion_le.trans (Finset.sum_le_sum bound)).trans (by
   rw[Finset.sum_const,Nat.nsmul_eq_mul,mul_comm]
   exact Nat.mul_le_mul_left _ count)
 refine ⟨U \ roots.biUnion bad,Finset.sdiff_subset,?_,?_⟩
 ·have c:U.card<=(U \ roots.biUnion bad).card+(roots.biUnion bad).card:=
   Finset.card_le_card_sdiff_add_card
  omega
 intro i hi
 obtain ⟨hu,ne⟩:=Finset.mem_sdiff.mp hi
 apply (zcop _ _).mpr
 intro x
 by_cases tx:zmap x t=0
 ·right
  intro hz
  exact ne (Finset.mem_biUnion.mpr ⟨x,Multiset.mem_toFinset.mpr ((mem_roots tn).mpr tx),
   Finset.mem_filter.mpr ⟨hu,hz⟩⟩)
 ·exact Or.inl tx
end
end ugW.Normal
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
open ube ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] Ndom
open ubQ.ub2.ugW (zcop zmap zapply)
section
def u3g (D:ubN) (t g:K[X]):Prop:=
 IsCoprime g g.derivative/\
 t^19*g^6∣D.ResY/\∀i:I,D.k i=1->t.eval (BinaryIRSProfile.domain i)=0->
  t^19*g^6*(X-C (BinaryIRSProfile.domain i))^6∣D.ResY
structure udI (D:ubN) (U:Finset K) (P S:K-> K[X]) (r t u g:K[X]) (ix loss:ℕ):Prop where
 rn:r≠0
 tn:t≠0
 un:u≠0
 gn:g≠0
 ur:u∣r^98000
 gt:g∣t
 rt:IsCoprime r t
 rc:IsCoprime r Ndom
 clear:∀ i:I,2<=D.k i->t.eval (BinaryIRSProfile.domain i)≠0
 res:r^20*u^9∣D.ResY
 trs:u3g D t g
 gc:g∣D.gj 0
 base:∀y∈U,S y≠0/\(S y).natDegree<=r.natDegree/\
  IsCoprime (S y) Ndom/\IsCoprime (S y) (D.gj 2)/\IsCoprime (S y) t/\IsCoprime (S y) r
 cop:∀y∈U,IsCoprime (P y) (S y)
 deg:∀y∈U,(P y).natDegree<=1048575+(S y).natDegree+t.natDegree+ix
 graph:∀y∈U,liftC D (P y) (S y*t)=0/\weI D (P y) (S y*t)≠0
 rm:∀y∈U,∃M:K[X],weI D (P y) (S y*t)=r^4*u*M/\IsCoprime M r
 tm:∀y∈U,∃M:K[X],weI D (P y) (S y*t)=t^4*g*M/\IsCoprime M t
 many:∀y∈U,1478981<=(uff D (P y) (S y*t) t).card+loss
 pair:∀y∈U,∀z∈U,y≠z->
  P y*S z+P z*S y≠0/\r∣P y*S z+P z*S y
theorem usH {p:K[X]} (h:IsCoprime p Ndom) (i:I):
 p.eval (BinaryIRSProfile.domain i)≠0:=by
 obtain ⟨a,b,e⟩:=h
 have v:=congrArg (fun q:K[X]=>q.eval (BinaryIRSProfile.domain i)) e
 intro z
 have l:Ndom.eval (BinaryIRSProfile.domain i)=0:=by exact ucP.ujw i
 simp[z,l] at v
theorem uAAk (p q:K[X]) (qn:q≠0):
 ∃a b d:K[X],p=d*a/\q=d*b/\IsCoprime a b:=by
 let d:=EuclideanDomain.gcd p q
 obtain ⟨a,pa⟩:=EuclideanDomain.gcd_dvd_left p q
 obtain ⟨b,qb⟩:=EuclideanDomain.gcd_dvd_right p q
 have dn:d≠0:=left_ne_zero_of_mul (qb ▸ qn:d*b≠0)
 have e:=EuclideanDomain.gcd_eq_gcd_ab p q
 refine ⟨a,b,d,pa,qb,EuclideanDomain.gcdA p q,EuclideanDomain.gcdB p q,?_⟩
 apply mul_left_cancel₀ dn
 rw[mul_one]
 change d*_=d
 linear_combination -(EuclideanDomain.gcdA p q)*pa-(EuclideanDomain.gcdB p q)*qb-e
theorem xOu (D:ubN) (d p q:K[X]):
 weI D (d*p) (d*q)=d^4*weI D p q:=by
 unfold weI
 ring
end
section
variable {U:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix loss:ℕ}
theorem qBm {a b d M r:K[X]} (dn:d≠0) (c:IsCoprime d r) (cc:IsCoprime d b)
 (e:d^4*a=r^4*b*M) (mc:IsCoprime M r):
 ∃m:K[X],a=r^4*b*m/\IsCoprime m r:=by
 have cop:IsCoprime (d^4) (r^4*b):=(c.pow_right.mul_right cc).pow_left
 obtain ⟨m,em⟩:=cop.dvd_of_dvd_mul_left (show d^4∣r^4*b*M from ⟨a,e.symm⟩)
 refine ⟨m,?_,mc.of_isCoprime_of_dvd_left ⟨d^4,em.trans (mul_comm _ _)⟩⟩
 apply mul_left_cancel₀ (pow_ne_zero 4 dn)
 rw[e,em]
 ring
end
section
variable {U:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix loss:ℕ}
section
structure uc7 where
 d:Deck L
 live:K->Prop
 word:K->L[X]
namespace uc7
noncomputable section
variable (a:uc7)
def scored (i:K) (k:List L):Prop:=a.live i/\keyMatches k (a.word i)
def value (i:K) (k:List L):ℤ:=
 (if a.scored i k then 100000 else 0)-(a.d.wt k:ℤ)
def credit (i:K):ℕ:=if a.live i then a.d.reward (a.word i) else 0
def both (i j:K):=a.d.keys.filter fun k=>a.scored i k/\a.scored j k
def cnt (i j:K):=(a.both i j).card
theorem self (i:K):a.cnt i i=if a.live i then a.d.count (a.word i) else 0:=by
 unfold cnt both Deck.count
 rw[Finset.card_filter]
 by_cases q:a.live i<;>simp[scored,q]
theorem points (i:K):
 a.credit i=∑k∈a.d.keys,if a.scored i k then a.d.wt k else 0:=by
 unfold credit Deck.reward
 by_cases q:a.live i<;>simp[scored,q]
theorem trace (i j:K):
 (∑k∈a.d.keys,a.value i k*a.value j k)=
  (a.d.cost:ℤ)+10000000000*(a.cnt i j:ℤ)-100000*((a.credit i:ℤ)+(a.credit j:ℤ)):=by
 rw[points,points]
 unfold Deck.cost cnt both
 rw[Finset.card_filter]
 push_cast
 simp only[Finset.mul_sum,<-Finset.sum_add_distrib,<-Finset.sum_sub_distrib]
 refine Finset.sum_congr rfl fun k _=>?_
 by_cases p:a.scored i k<;>by_cases q:a.scored j k<;>simp[value,p,q]<;>ring
theorem bound (i j:K) (m:ℕ)
 (test:∀k:ℕ,a.live i->a.live j->X^k∣a.word i-a.word j->k<=m):
 a.cnt i j<=m:=by
 let code (k:List L):=k.length-1
 have pos (k:List L) (hk:k∈a.both i j):0< k.length:=
  List.length_pos_iff.mpr (a.d.pos _ (Finset.mem_filter.mp hk).1)
 have inj:Set.InjOn code ↑(a.both i j):=by
  intro k hk l hl eq
  have pk:=pos k hk
  have pl:=pos l hl
  have ak:=(Finset.mem_filter.mp hk).2.1.2
  have al:=(Finset.mem_filter.mp hl).2.1.2
  unfold code at eq
  refine List.ext_get (by omega) ?_
  intro z hk hl
  exact (ak ⟨z,hk⟩).symm.trans (al ⟨z,hl⟩)
 have sub:(a.both i j).image code⊆Finset.range m:=by
  intro z hz
  obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hz
  obtain ⟨⟨li,ak⟩,lj,bk⟩:=(Finset.mem_filter.mp hk).2
  have ub:=test k.length li lj (X_pow_dvd_iff.mpr fun w hw=>by
   rw[coeff_sub,sub_eq_zero]
   exact (ak ⟨w,hw⟩).trans (bk ⟨w,hw⟩).symm)
  have pk:=pos k hk
  unfold code
  rw[Finset.mem_range]
  omega
 unfold cnt
 rw[<-Finset.card_image_of_injOn inj]
 exact (Finset.card_le_card sub).trans_eq (Finset.card_range _)
def blank:uc7:=
 ⟨⟨∅,fun _=>0,by simp,by simp⟩,fun _=>False,fun _=>0⟩
@[simp] theorem zSV:blank.d.cost=0:=by simp[blank,Deck.cost]
@[simp] theorem zDD (i:K):blank.credit i=0:=by simp[credit,blank]
@[simp] theorem zyJ (i j:K):blank.cnt i j=0:=by simp[cnt,both,blank,scored]
end
end uc7
end
section
theorem uBFR (D:ubN) (u:K[X]):
 resultant (F47 D u) (H47 D u) 5 4=(u.map ι)^20*uho D:=by
 have m:=S47.scaled D u 0
 rw[taylor_zero,taylor_zero] at m
 unfold F47 H47 ujl
 rw[resultant_map_map,m]
 unfold uho f h
 rw[resultant_map_map,map_mul,map_pow]
 rfl
theorem uDKM (D:ubN) (u:K[X]):
 (F47 D u).natDegree<=5/\(H47 D u).natDegree=4:=by
 constructor
 ·apply natDegree_map_le.trans
  unfold S47.sc
  apply (natDegree_C_mul_le _ _).trans
  rw[natDegree_scaleRoots]
  exact D.uj0
 ·unfold H47 ujl
  rw[S47.hsc,natDegree_map_eq_of_injective (map_injective ι ι.injective),
   natDegree_scaleRoots,D.uhq]
theorem uBFS {u Q P b:K[X]} (un:u≠0) (der:u.derivative=0) (e:u=Q*b) (g:liftC D P Q=0/\weI D P Q≠0):
 let zz:=(b*P).map ι
 (F47 D u).eval zz=(H47 D u).eval zz*zz.derivative/\
 (H47 D u).eval zz≠0/\
 (H47 D u).eval zz=(b.map ι)^4*(weI D P Q).map ι:=by
 have c:liftC D (b*P) u=0:=by rw[e,mul_comm Q,Vx7,g.1,mul_zero]
 have h:weI D (b*P) u=b^4*weI D P Q:=by rw[e];unfold weI;ring
 have v:wnC D (b*P) u=weI D (b*P) u*(b*P).derivative:=by
  rw[liftC,der,mul_zero,add_zero] at c
  apply mul_left_cancel₀ un
  rw[show u*(weI D (b*P) u*(b*P).derivative)=(b*P).derivative*u*weI D (b*P) u by ring]
  rw[eq_neg_of_add_eq_zero_left c,CharTwo.neg_eq]
 have bn:b.map ι≠0:=(Polynomial.map_ne_zero_iff ι.injective).mpr (right_ne_zero_of_mul (e ▸ un:Q*b≠0))
 have gn:(weI D P Q).map ι≠0:=by
  intro z
  exact g.2 ((Polynomial.map_injective ι ι.injective) (by rwa [Polynomial.map_zero]))
 have t:=mul_ne_zero (pow_ne_zero 4 bn) gn
 dsimp only[F47,H47,ujl]
 have se (p:BiPoly K):(p.map (mapRingHom ι)).eval ((b*P).map ι)=(p.eval (b*P)).map ι:=
  eval_map_apply (f:=mapRingHom ι) (x:=b*P) (p:=p)
 rw[se,se,S47.fval _ un,S47.hval _ un,v,h,derivative_map,Polynomial.map_mul,Polynomial.map_mul,
  Polynomial.map_pow]
 exact ⟨rfl,t,rfl⟩
theorem uCX5 (G:BiPoly K) (u:K[X]) (d:ℕ) (cap:G.natDegree<=d) (j:ℕ):
 (ujl G u d).coeff j=(G.coeff j).map ι*(u.map ι)^(d-j):=by
 unfold ujl S47.sc
 rw[coeff_map,coeff_C_mul,coeff_scaleRoots]
 by_cases b:G.natDegree< j
 ·rw[coeff_eq_zero_of_natDegree_lt b,zero_mul,mul_zero]
  simp
 rw[mul_left_comm,<-pow_add,show d-G.natDegree+(G.natDegree-j)=d-j by omega]
 simp only[coe_mapRingHom,Polynomial.map_mul,Polynomial.map_pow]
theorem uBFY {G:BiPoly K} {u:K[X]} {d:ℕ} (cap:G.natDegree<=d)
 (v:L) (un:(u.map ι).eval v≠0)
 (prim:residue (shiftBi v 0 (G.map (mapRingHom ι)))≠0):
 residue (shiftBi v 0 (ujl G u d))≠0:=by
 rw[urd,taylor_zero] at prim ⊢
 intro h
 apply prim
 ext j
 have e:=congrArg (fun p:L[X]=>p.coeff j) h
 rw[coeff_map,uCX5 _ _ _ cap,coe_evalRingHom,eval_mul,eval_pow,coeff_zero] at e
 rw[coeff_map,coeff_map,coe_evalRingHom,coe_mapRingHom,coeff_zero]
 exact (mul_eq_zero.mp e).resolve_right (pow_ne_zero _ un)
theorem uAr9 (U:Finset K) (Q:K->K[X]) (qn:∀y∈U,Q y≠0):
 ∃ (u:K[X]) (b:K->K[X]),u≠0/\u.derivative=0/\(∀y∈U,u=Q y*b y)/\
  ∀x:L,(∀y∈U,((Q y).map ι).eval x≠0)->(u.map ι).eval x≠0:=by
 let c:=∏j∈U,Q j
 have cn:c≠0:=Finset.prod_ne_zero_iff.mpr qn
 choose! b hb using fun j (hj:j∈U)=>show Q j∣c^2 from
  dvd_pow (Finset.dvd_prod_of_mem Q hj) (by decide)
 refine ⟨c^2,b,pow_ne_zero _ cn,?_,hb,?_⟩
 ·rw[sq,derivative_mul,mul_comm c,CharTwo.add_self_eq_zero]
 ·intro x nz
  change zmap x ((∏j∈U,Q j)^2)≠0
  rw[map_pow,map_prod]
  exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr nz)
end
namespace udI
noncomputable section
variable (a:udI D U P S r t u g ix loss)
section
def q (t:K[X]) (S:K->K[X]) (j:K):=S j*t
def hval (D:ubN) (P S:K->K[X]) (t:K[X]) (j:K):=weI D (P j) (S j*t)
def dif (P S:K->K[X]) (i j:K):=P i*S j+P j*S i
def cover (S:K->K[X]) (t:K[X]) (ix:ℕ) (j:K):=(S j).natDegree+t.natDegree+ix
def width (S:K->K[X]) (t:K[X]) (ix:ℕ) (i j:K):=
 1048575+(S i).natDegree+(S j).natDegree+t.natDegree+ix
def ord (v:L) (p:K[X]):=rootMultiplicity v (p.map ι)
def zg8 (D:ubN) (P S:K->K[X]) (t:K[X]) (j:K) (i:I):=
 flag (i∈uff D (P j) (S j*t) t)
theorem mapped {p:K[X]} (pn:p≠0):p.map ι≠0:=(Polynomial.map_ne_zero_iff ι.injective).mpr pn
theorem wsm (v:L) {p q:K[X]} (n:p*q≠0):ord v (p*q)=ord v p+ord v q:=by
 have m:=mapped n
 unfold ord
 rw[Polynomial.map_mul] at m ⊢
 exact rootMultiplicity_mul m
theorem ord_pow (v:L) {p:K[X]} (pn:p≠0) (k:ℕ):ord v (p^k)=k*ord v p:=by
 induction k with
 | zero =>simp[ord]
 | succ k ih =>
  rw[pow_succ,wsm v (mul_ne_zero (pow_ne_zero _ pn) pn),ih,Nat.succ_mul]
theorem ws2 {v:L} {p:K[X]} (h:zmap v p≠0):ord v p=0:=rootMultiplicity_eq_zero h
theorem zjq (v:L) {p q:K[X]} (qn:q≠0) (d:p∣q):ord v p<=ord v q:=by
 obtain ⟨k,rfl⟩:=d
 rw[wsm v qn]
 omega
include a
theorem qn {j:K} (hj:j∈U):q t S j≠0:=mul_ne_zero (a.base j hj).1 a.tn
theorem hn {j:K} (hj:j∈U):hval D P S t j≠0:=(a.graph j hj).2
theorem dn {i j:K} (hi:i∈U) (hj:j∈U) (ne:i≠j):dif P S i j≠0:=(a.pair i hi j hj ne).1
theorem dd {i j:K} (hi:i∈U) (hj:j∈U):
 (dif P S i j).natDegree<=width S t ix i j:=by
 unfold dif width
 have p:=a.deg i hi
 have s:=a.deg j hj
 apply (natDegree_add_le _ _).trans
 exact max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))
theorem uA8u {i j:K} (hi:i∈U) (hj:j∈U) (ne:i≠j)
 {v:L} {c z w:L[X]} (cn:c.eval v≠0)
 (ez:z*(S i*t).map ι=c*(P i).map ι)
 (ew:w*(S j*t).map ι=c*(P j).map ι)
 (l:ℕ) (dv:X^l∣taylor v z-taylor v w):l<=ord v (dif P S i j):=by
 have hn:c≠0:=by intro e;simp[e] at cn
 have cn':¬IsRoot c v:=cn
 have pn:=mapped (a.dn hi hj ne)
 have nn:=mul_ne_zero hn pn
 have eq:c*(dif P S i j).map ι=(z-w)*((S i).map ι*(S j).map ι*t.map ι):=by
  rw[dif,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul]
  rw[Polynomial.map_mul] at ez ew
  rw[CharTwo.sub_eq_add]
  linear_combination -(S j).map ι*ez-(S i).map ι*ew
 have h:l<=rootMultiplicity v (c*(dif P S i j).map ι):=by
  rw[le_rootMultiplicity_iff nn,eq]
  apply dvd_mul_of_dvd_left
  rw[<-uqU]
  simpa only [map_sub] using dv
 rw[rootMultiplicity_mul nn,rootMultiplicity_eq_zero cn',zero_add] at h
 exact h
end
section
include a
theorem pole (v:L) (tt:zmap v t≠0) (i:K) (hi:i∈U) (e:zmap v (S i*t)=0):
 ord v (hval D P S t i)=0:=by
 have sm:zmap v (S i)=0:=(mul_eq_zero.mp ((map_mul _ _ _).symm.trans e)).resolve_right tt
 have sn:=(zcop _ _).mp (a.cop i hi) v
 have pn:=sn.resolve_right (not_not.mpr sm)
 have an:=((zcop _ _).mp (a.base i hi).2.2.2.1 v).resolve_left (not_not.mpr sm)
 apply ws2
 unfold hval weI
 simp only[map_add,map_mul,map_pow] at e ⊢
 simp[sm,pn,an]
end
section
include a
theorem qcK (i:I) (j:K) (ht:t.eval (BinaryIRSProfile.domain i)≠0)
 (hj:j∈U) {c z:L[X]} (one:c.eval (x i)=1)
 (e:z*(S j*t).map ι=c*(P j).map ι):
 hit D z i=zg8 D P S t j i:=by
 let d:=BinaryIRSProfile.domain i
 have sm:(S j*t).eval d≠0:=by
  rw[eval_mul]
  exact mul_ne_zero (usH (a.base _ hj).2.2.1 i) ht
 have f:=(congrArg (fun q:L[X]=>q.eval (x i)) e)
 rw[eval_mul,eval_mul,one,one_mul] at f
 change z.eval (x i)*((S j*t).map ι).eval (ι d)=((P j).map ι).eval (ι d) at f
 rw[eval_map_apply,eval_map_apply] at f
 have iff1:z.eval (x i)=y D i↔(P j).eval d=D.y i*(S j*t).eval d:=by
  refine ⟨fun h=>ι.injective ?_,fun h=>?_⟩
  ·rw[map_mul,<-f,h]
  ·apply mul_right_cancel₀ ((map_ne_zero_iff ι ι.injective).mpr sm)
   rw[f,h,map_mul]
 simp[hit,zg8,uff,ht,iff1,d]
theorem jdv (ct:ChartNative47 D) (i:I) (cap:D.k i<=3) (ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃ (d:uc7) (c:ℕ),c=0/\
 d.d.cost+qlE D (x i) (45+21*(if D.k i<=1 then 1 else 0))+3050000000*zero D i+1420000000*one D i<=
  10000^2*rootMultiplicity (x i) (uho D)+3870250000+3229750000*three D i+200000*c/\
 (i∈regular D->[y D i]∈d.d.keys/\d.d.wt [y D i]=70500/\∀j∈U,
  (70500:ℤ)^2<=d.value j [y D i]*d.value j [y D i]+4100000000*(zg8 D P S t j i:ℤ))/\
 ((D.k i=3->[y D i]∈d.d.keys/\d.d.wt [y D i]=100000/\∀j∈U,d.scored j [y D i]->i∈uff D (P j) (S j*t) t)/\
  (D.k i=1->[y D i]∈d.d.keys/\40500<=d.d.wt [y D i]/\∀j∈U,d.scored j [y D i]->i∈uff D (P j) (S j*t) t))/\
 (∀j∈U,10000*ord (x i) (hval D P S t j)+40500*zg8 D P S t j i+9500*three D i+c<=d.credit j/\
  d.cnt j j+2*zg8 D P S t j i<=ord (x i) (hval D P S t j)+4*(zero D i+one D i))/\
 (∀j∈U,∀k∈U,j≠k->d.cnt j k<=ord (x i) (dif P S j k)):=by
 have qn (j:K) (hj:j∈U):(q t S j).eval (BinaryIRSProfile.domain i)≠0:=by
  rw[q,eval_mul]
  exact mul_ne_zero (usH (a.base _ hj).2.2.1 i) ht
 obtain ⟨d,c,b,z,cz,un,cost,mark,mark3,mark1,earn⟩:=uDAW ct i cap U P (q t S) qn a.graph
 let w:uc7:=⟨d,fun _=>True,fun j=>taylor (x i) (z j)⟩
 have fitOf (j:K) (hj:j∈U) (sc:w.scored j [y D i]):i∈uff D (P j) (S j*t) t:=by
  have ev:(z j).eval (x i)=y D i:=by
   have h:=sc.2
   simp[keyMatches,w,coeff_zero_eq_eval_zero,taylor_apply] at h
   exact h
  have gh:=a.qcK i j ht hj un (earn j hj).1
  unfold hit zg8 flag at gh
  rw[ite_eq_left ev] at gh
  by_contra h
  simp[h] at gh
 refine ⟨w,c,cz,cost,?_,⟨fun h3=>⟨(mark3 h3).1,(mark3 h3).2,fitOf⟩,fun h1=>⟨(mark1 h1).1,(mark1 h1).2,fitOf⟩⟩,?_,?_⟩
 ·intro reg
  obtain ⟨key,wt⟩:=mark reg
  refine ⟨key,wt,?_⟩
  intro j hj
  have eq:w.scored j [y D i]↔(z j).eval (x i)=y D i:=by
   change True/\keyMatches [y D i] (taylor (x i) (z j))↔_
   simp[keyMatches,coeff_zero_eq_eval_zero,taylor_apply]
  have val:w.value j [y D i]=
   (if (z j).eval (x i)=y D i then 100000 else 0)-70500:=by
   unfold uc7.value
   rw[eq,show w.d.wt [y D i]=70500 from wt]
   rfl
  rw[val,<-a.qcK i j ht hj un (earn j hj).1]
  unfold hit flag
  split_ifs<;>decide
 ·intro j hj
  obtain ⟨e,paid⟩:=earn j hj
  rw[uc7.self,<-a.qcK i j ht hj un e]
  simpa only [w,uc7.credit,ite_true,ord,hval,q] using paid
 ·intro j hj k hk ne
  apply w.bound
  intro n _ _ dv
  have bn:b.eval (x i)≠0:=by rw[un];exact one_ne_zero
  exact a.uA8u hj hk ne bn (earn j hj).1 (earn k hk).1 n dv
private theorem jdv44 (ct:ChartNative47 D) (i:I) (cap:D.k i<=3) (ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃ (d:uc7) (c:ℕ),c=0/\
 d.d.cost+qlE D (x i) (45+21*(if D.k i<=1 then 1 else 0))+3050000000*zero D i+1402000000*one D i<=
  10000^2*rootMultiplicity (x i) (uho D)+3870250000+3229750000*three D i+200000*c/\
 (i∈regular D->[y D i]∈d.d.keys/\d.d.wt [y D i]=70500/\∀j∈U,
  (70500:ℤ)^2<=d.value j [y D i]*d.value j [y D i]+4100000000*(zg8 D P S t j i:ℤ))/\
 ((D.k i=3->[y D i]∈d.d.keys/\d.d.wt [y D i]=100000/\∀j∈U,d.scored j [y D i]->i∈uff D (P j) (S j*t) t)/\
  (D.k i=1->[y D i]∈d.d.keys/\44000<=d.d.wt [y D i]/\∀j∈U,d.scored j [y D i]->i∈uff D (P j) (S j*t) t))/\
 (∀j∈U,10000*ord (x i) (hval D P S t j)+40500*zg8 D P S t j i+9500*three D i+c<=d.credit j/\
  d.cnt j j+2*zg8 D P S t j i<=ord (x i) (hval D P S t j)+4*(zero D i+one D i))/\
 (∀j∈U,∀k∈U,j≠k->d.cnt j k<=ord (x i) (dif P S j k)):=by
 have qn (j:K) (hj:j∈U):(q t S j).eval (BinaryIRSProfile.domain i)≠0:=by
  rw[q,eval_mul]
  exact mul_ne_zero (usH (a.base _ hj).2.2.1 i) ht
 obtain ⟨d,c,b,z,cz,un,cost,mark,mark3,mark1,earn⟩:=uDAW44 ct i cap U P (q t S) qn a.graph
 let w:uc7:=⟨d,fun _=>True,fun j=>taylor (x i) (z j)⟩
 have fitOf (j:K) (hj:j∈U) (sc:w.scored j [y D i]):i∈uff D (P j) (S j*t) t:=by
  have ev:(z j).eval (x i)=y D i:=by
   have h:=sc.2
   simp[keyMatches,w,coeff_zero_eq_eval_zero,taylor_apply] at h
   exact h
  have gh:=a.qcK i j ht hj un (earn j hj).1
  unfold hit zg8 flag at gh
  rw[ite_eq_left ev] at gh
  by_contra h
  simp[h] at gh
 refine ⟨w,c,cz,cost,?_,⟨fun h3=>⟨(mark3 h3).1,(mark3 h3).2,fitOf⟩,fun h1=>⟨(mark1 h1).1,(mark1 h1).2,fitOf⟩⟩,?_,?_⟩
 ·intro reg
  obtain ⟨key,wt⟩:=mark reg
  refine ⟨key,wt,?_⟩
  intro j hj
  have eq:w.scored j [y D i]↔(z j).eval (x i)=y D i:=by
   change True/\keyMatches [y D i] (taylor (x i) (z j))↔_
   simp[keyMatches,coeff_zero_eq_eval_zero,taylor_apply]
  have val:w.value j [y D i]=
   (if (z j).eval (x i)=y D i then 100000 else 0)-70500:=by
   unfold uc7.value
   rw[eq,show w.d.wt [y D i]=70500 from wt]
   rfl
  rw[val,<-a.qcK i j ht hj un (earn j hj).1]
  unfold hit flag
  split_ifs<;>decide
 ·intro j hj
  obtain ⟨e,paid⟩:=earn j hj
  rw[uc7.self,<-a.qcK i j ht hj un e]
  simpa only [w,uc7.credit,ite_true,ord,hval,q] using paid
 ·intro j hj k hk ne
  apply w.bound
  intro n _ _ dv
  have bn:b.eval (x i)≠0:=by rw[un];exact one_ne_zero
  exact a.uA8u hj hk ne bn (earn j hj).1 (earn k hk).1 n dv
end
end
end udI
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
end UnitGroupOfFourthProjectiveGrid47
section UnitPackOfFourthWeightedSlack47
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
open ube ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] Ndom
open ubQ.ub2.ugW (zcop zmap zapply)
variable {U:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix loss:ℕ}
theorem uDKU {v:L} {u:K[X]} (e:u.derivative=0) (D:ubN) (c:L):
 zwG (shiftBi v c (F47 D u)) (shiftBi v c (H47 D u)):=by
 have pow (n:ℕ):derivative (u^n)=0:=by simp[derivative_pow,e]
 have vx:dXBi (F47 D u)=0/\(H47 D u).derivative=0/\(F47 D u).derivative=dXBi (H47 D u):=by
  apply uAmq
  ·intro j
   rw[F47,ujl,coeff_map,uoC _ D.uj0,coe_mapRingHom,
    derivative_map,derivative_mul,(uwX D j).2.1,pow]
   simp
  ·intro j
   rw[F47,H47,ujl,ujl,coeff_map,coeff_map,uoC _ D.uj0,
    uoC _ D.uhq.le,coe_mapRingHom,derivative_map,
    derivative_mul,(uwX D j).1,pow,mul_zero,add_zero,show 5-(2*j+1)=4-2*j by omega]
  ·intro j
   rw[H47,ujl,coeff_map,uoC _ D.uhq.le,(uwX D j).2.2,zero_mul,map_zero]
 have z:shiftBi v c 0=0:=by simp[shiftBi]
 apply uAjB
 ·rw[(uht.wzH _ _ _).1,vx.1,z]
 ·rw[(uht.wzH _ _ _).2,vx.2.1,z]
 ·rw[(uht.wzH _ _ _).2,(uht.wzH _ _ _).1,vx.2.2]
open Jet49
theorem uCdX (B:ℕ) (f h:BiPoly L) (x:L)
 (fc:f.natDegree<=5) (hc:h.natDegree=4)
 (prim:residue (shiftBi x 0 f)≠0\/residue (shiftBi x 0 h)≠0)
 (rn:resultant f h 5 4≠0) (p:zwG (shiftBi x 0 f) (shiftBi x 0 h)) {bon:ℕ}
 (permit:Shift.VwY f h x 0 0 B
  (max (upW x (rootMultiplicity x (resultant f h 5 4)) (h.coeff 4) (h.coeff 2)) bon)):
 ∃d:Deck L,d.cost+20000000*max (max (cash51 x (h.coeff 4) (h.coeff 2) (rootMultiplicity x (resultant f h 5 4)) 25)
  (rootMultiplicity x (resultant f h 5 4)+bon-25)) (uoT x (rootMultiplicity x (resultant f h 5 4)) (h.coeff 4) (h.coeff 2) (f.coeff 2))<=10000^2*rootMultiplicity x (resultant f h 5 4)/\
  ∀P:L[X],h.eval P≠0->f.eval P=h.eval P*P.derivative->
   rootMultiplicity x (h.eval P)<=B->
   10000*rootMultiplicity x (h.eval P)<=d.reward (taylor x P)/\
   d.count (taylor x P)<=rootMultiplicity x (h.eval P):=by
 by_cases big:25<=rootMultiplicity x (resultant f h 5 4)+bon
 ·have s:Shift f h x 0:=⟨fc,hc,rn,prim,p.hodd,p.fe⟩
  by_cases high:25<=rootMultiplicity x (resultant f h 5 4)/\max (cash51 x (h.coeff 4) (h.coeff 2) (rootMultiplicity x (resultant f h 5 4)) 25)
   (rootMultiplicity x (resultant f h 5 4)+bon-25)<=
   uoT x (rootMultiplicity x (resultant f h 5 4)) (h.coeff 4) (h.coeff 2) (f.coeff 2)
  ·rw[max_eq_right high.2]
   obtain ⟨d,c,r⟩:=s.uBUu B high.1
   refine ⟨d,c,?_⟩
   intro P hn eq cap
   obtain ⟨rw,m⟩:=r P hn eq cap
   exact ⟨rw.ge,m⟩
  have zz:uoT x (rootMultiplicity x (resultant f h 5 4)) (h.coeff 4) (h.coeff 2) (f.coeff 2)<=
   max (cash51 x (h.coeff 4) (h.coeff 2) (rootMultiplicity x (resultant f h 5 4)) 25) (rootMultiplicity x (resultant f h 5 4)+bon-25):=by
   by_cases b:25<=rootMultiplicity x (resultant f h 5 4)
   ·exact le_of_not_ge (fun le=>high ⟨b,le⟩)
   simp only[uoT,b,false_and,ite_false,Nat.zero_le]
  rw[max_eq_left zz]
  obtain ⟨d,c,r⟩:=s.base B permit
  refine ⟨d,by unfold cash51;split<;>omega,?_⟩
  intro P hn eq cap
  obtain ⟨rw,m⟩:=r P hn eq cap
  exact ⟨rw.ge,m⟩
 have nb:¬25<=rootMultiplicity x (resultant f h 5 4):=by omega
 have cz (a b c:L[X]):uoT x (rootMultiplicity x (resultant f h 5 4)) a b c=0:=by
  simp only[uoT,nb,false_and,ite_false]
 rw[(uAD1).2 (lt_of_not_ge nb),Nat.sub_eq_zero_of_le (le_of_not_ge big),cz,max_self,max_self,mul_zero]
 simp only[add_zero]
 exact uCdW B f h x fc hc prim rn
noncomputable def qAJ (D:ubN) (v:L):ℕ:=
 20000000*max
  (max (cash51 v ((D.gj 2).map ι) ((D.gj 1).map ι) (rootMultiplicity v (uho D)) 25)
   (uct.cash D v (rootMultiplicity v (uho D)) 25))
  (uoT v (rootMultiplicity v (uho D)) ((D.gj 2).map ι) ((D.gj 1).map ι)
   ((D.f0.coeff 2).map ι))
theorem uDKQ (D:ubN) (v:L) {u:K[X]} (cv:(u.map ι).eval v≠0) (R:ℕ):
 uoT v R ((H47 D u).coeff 4) ((H47 D u).coeff 2) ((F47 D u).coeff 2)=
 uoT v R ((D.gj 2).map ι) ((D.gj 1).map ι) ((D.f0.coeff 2).map ι):=by
 have ha:D.f1.coeff 4=D.gj 2:=D.ukh 2
 have hb:D.f1.coeff 2=D.gj 1:=D.ukh 1
 have part (a:L[X]) (k:ℕ):rootMultiplicity v (a*(u.map ι)^k)=rootMultiplicity v a/\
  (a*(u.map ι)^k=0↔a=0):=by
  have un:(u.map ι)^k≠0:=pow_ne_zero _ (fun h=>cv (by rw[h,eval_zero]))
  have nt:¬IsRoot ((u.map ι)^k) v:=by rw[IsRoot,eval_pow];exact pow_ne_zero _ cv
  by_cases an:a=0
  ·simp[an]
  have nz:=mul_ne_zero an un
  simp only[rootMultiplicity_mul nz,rootMultiplicity_eq_zero nt,add_zero,nz,an,iff_self,and_self]
 simp only[H47,F47,ujl,coeff_map,uoC _ D.uhq.le,
  uoC _ D.uj0,ha,hb,coe_mapRingHom,show (4:ℕ)-4=0 by decide,
  pow_zero,mul_one,Polynomial.map_mul,Polynomial.map_pow]
 simp only[uoT,ne_eq,(part _ _).2,(part _ _).1]
namespace udI
noncomputable section
variable (a:udI D U P S r t u g ix loss)
include a
theorem uCdU (ct:ChartNative47 D) (v:L) (tt:zmap v t≠0):
 ∃d:uc7,d.d.cost+qAJ D v<=10000^2*rootMultiplicity v (uho D)/\
  (∀i∈U,10000*ord v (hval D P S t i)<=d.credit i/\d.cnt i i<=ord v (hval D P S t i))/\
  (∀i∈U,∀j∈U,i≠j->d.cnt i j<=ord v (dif P S i j)):=by
 let V:=U.filter fun i=>zmap v (S i*t)≠0
 have sub:V⊆U:=Finset.filter_subset _ _
 obtain ⟨c,b,cn,der,eq,nz⟩:=uAr9 V (q t S) (fun _ hi=>a.qn (sub hi))
 have cv:(c.map ι).eval v≠0:=nz v (fun _ hi=>(Finset.mem_filter.mp hi).2)
 have w:=uDKM D c
 have hh:residue (shiftBi v 0 (F47 D c))≠0\/residue (shiftBi v 0 (H47 D c))≠0:=
  (ct.prim v).imp (uBFY D.uj0 v cv) (uBFY D.uhq.le v cv)
 have rn:resultant (F47 D c) (H47 D c) 5 4≠0:=by
  rw[uBFR]
  exact mul_ne_zero (pow_ne_zero _ (mapped cn)) ct.rn
 have nt:¬IsRoot ((c.map ι)^20) v:=by rw[IsRoot,eval_pow];exact pow_ne_zero _ cv
 let m (i:K):=ord v (hval D P S t i)
 obtain ⟨d,fee,gain⟩:=uCdX (V.sup m) (F47 D c) (H47 D c) v w.1 w.2 hh rn (uDKU der D 0)
  (Lit54.grant D der cv (Nat.zero_le _) w.1 w.2)
 rw[uBFR,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (mapped cn)) ct.rn),
  rootMultiplicity_eq_zero nt,zero_add,cash51,uBFZ D v cv,uDKQ D v cv] at fee
 let z (i:K):=(b i*P i).map ι
 let e:uc7:=⟨d,(·∈V),fun i=>taylor v (z i)⟩
 refine ⟨e,by rw[qAJ,cash51,uct.cash];simpa only[show uct.credit75 D v 25=0 by unfold uct.credit75;split_ifs<;>omega,add_zero] using fee,?_,?_⟩
 ·intro i hi
  rw[uc7.self]
  by_cases vi:i∈V
  ·obtain ⟨g,n,h⟩:=uBFS cn der (eq i vi) (a.graph i hi)
   have ev:((b i).map ι).eval v≠0:=by
    intro ze
    rw[eq i vi,Polynomial.map_mul,eval_mul,ze,mul_zero] at cv
    exact cv rfl
   have nb:¬IsRoot (((b i).map ι)^4) v:=by rw[IsRoot,eval_pow];exact pow_ne_zero _ ev
   have mv:rootMultiplicity v ((H47 D c).eval (z i))=ord v (hval D P S t i):=by
    unfold z
    rw[h,rootMultiplicity_mul (h ▸ n),rootMultiplicity_eq_zero nb,zero_add]
    rfl
   have gh:=gain (z i) n g (mv.le.trans (Finset.le_sup (f:=m) vi))
   rw[mv] at gh
   simpa only [e,uc7.credit,if_pos vi] using gh
  ·have ze:zmap v (S i*t)=0:=by
    by_contra no
    exact vi (Finset.mem_filter.mpr ⟨hi,no⟩)
   simp[a.pole v tt i hi ze,e,vi]
 ·intro i hi j hj ne
  apply e.bound
  intro k li lj dv
  have e0 (h:K) (hh:h∈V):z h*(S h*t).map ι=(c.map ι)*(P h).map ι:=by
   unfold z
   rw[eq h hh]
   simp only[q,Polynomial.map_mul]
   ring
  exact a.uA8u hi hj ne cv (e0 i li) (e0 j lj) k dv
end
end udI
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
section
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
section
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
open ube ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] Ndom
open ubQ.ub2.ugW (zcop zmap zapply)
variable {U:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix loss:ℕ}
namespace udI
noncomputable section
variable (a:udI D U P S r t u g ix loss)
section
def fee (r t u g:K[X]) (v:L):=
 20*ord v r+9*ord v u+19*ord v t+6*ord v g
def take (r t u g:K[X]) (v:L):=
 4*ord v r+ord v u+4*ord v t+ord v g
def zDp (r t:K[X]) (v:L):Prop:=zmap v r≠0/\zmap v t≠0
include a
theorem rzero (v:L) (hr:zmap v r≠0):ord v r=0/\ord v u=0:=by
 have hd:=zjq v (pow_ne_zero _ a.rn) a.ur
 rw[ord_pow v a.rn,ws2 hr] at hd
 exact ⟨ws2 hr,by omega⟩
theorem tzero (v:L) (ht:zmap v t≠0):ord v t=0/\ord v g=0:=by
 have hd:=zjq v a.tn a.gt
 rw[ws2 ht] at hd
 exact ⟨ws2 ht,by omega⟩
theorem empty (v:L) (h:zDp r t v):
 fee r t u g v=0/\take r t u g v=0/\ord v r=0:=by
 obtain ⟨ra,ub⟩:=a.rzero v h.1
 obtain ⟨ta,gb⟩:=a.tzero v h.2
 simp[fee,take,ra,ub,ta,gb]
theorem covered (v:L) (e:¬zDp r t v):
 fee r t u g v<=rootMultiplicity v (uho D)/\
 ∀j∈U,ord v (hval D P S t j)=take r t u g v:=by
 have re:rootMultiplicity v (uho D)=ord v D.ResY:=by
  unfold uho ord h f
  rw[resultant_map_map]
  rfl
 rw[re]
 unfold fee take
 by_cases hr:zmap v r=0
 ·have tn:=((zcop _ _).mp a.rt v).resolve_left (not_not.mpr hr)
  obtain ⟨to',go⟩:=a.tzero v tn
  rw[to',go]
  constructor
  ·have h:=zjq v D.ResY_ne_zero a.res
   rw[wsm v (mul_ne_zero (pow_ne_zero _ a.rn) (pow_ne_zero _ a.un)),
    ord_pow v a.rn,ord_pow v a.un] at h
   omega
  intro i hi
  obtain ⟨M,eq,c⟩:=a.rm _ hi
  have m:=((zcop _ _).mp c v).resolve_right (not_not.mpr hr)
  have n:=a.hn hi
  unfold hval at n ⊢
  rw[eq] at n ⊢
  rw[wsm _ n,wsm _ (left_ne_zero_of_mul n),ord_pow v a.rn,ws2 m]<;>omega
 ·have tt:zmap v t=0:=by by_contra ht;exact e ⟨hr,ht⟩
  obtain ⟨ro,uo⟩:=a.rzero v hr
  rw[ro,uo]
  constructor
  ·have h:=zjq v D.ResY_ne_zero a.trs.2.1
   rw[wsm v (mul_ne_zero (pow_ne_zero _ a.tn) (pow_ne_zero _ a.gn)),
    ord_pow v a.tn,ord_pow v a.gn] at h
   omega
  intro i hi
  obtain ⟨M,eq,c⟩:=a.tm _ hi
  have m:=((zcop _ _).mp c v).resolve_right (not_not.mpr tt)
  have n:=a.hn hi
  unfold hval at n ⊢
  rw[eq] at n ⊢
  rw[wsm _ n,wsm _ (left_ne_zero_of_mul n),ord_pow v a.tn,ws2 m]<;>omega
end
section
def pilot (D:ubN) (t:K[X]) (i:I):=
 flag (D.k i=1/\t.eval (BinaryIRSProfile.domain i)=0)
theorem qlf (D:ubN) (t:K[X]):
 (∑i,pilot D t i)=ucL D t:=by
 unfold pilot ucL
 exact zwr _
def wwd (D:ubN) (r t u:K[X]) (v:L):=
 20000000*(uhB D r (t^2*u) v-(ord v u+9*ord v t))
private theorem Xjt (D:ubN) (v:L):
 rootMultiplicity v (uho D)=ord v D.ResY:=by
 unfold uho ord h f
 rw[resultant_map_map]
 rfl
theorem uA24 {D:ubN} {v:L} {r due t:ℕ} (h:t<=due):
 uct.cash D v r due<=uct.cash D v r t:=by
 unfold uct.cash uct.credit75
 split_ifs<;>omega
theorem uCcT (D:ubN) (r t u:K[X]) (i:I) (closed:ord (x i) (t^2*u)=0):
 wwd D r t u (x i)<=qlE D (x i) (45+21*(if D.k i<=1 then 1 else 0)):=by
 have node:=ulo (x i) ⟨i,rfl⟩
 rw[ucj] at node
 have lo:=u3I (D:=D) (x:=x i) (j:=i) rfl
 unfold wwd uhB qlE
 rw[Xjt,lo]
 unfold ord ι at closed ⊢
 rw[closed,show ∀R c i,u02 R c 0 i=0 from fun _ _ _=>rfl]
 have nn:rootMultiplicity (x i) (Ndom.map (algebraMap K L))≠0:=by omega
 simp only[nn,and_false,ite_false,max_eq_right (Nat.zero_le _)]
 apply Nat.mul_le_mul_left
 apply le_trans (Nat.sub_le _ _)
 apply max_le_max
 ·apply Jet49.uAzi
  split_ifs<;>omega
 split
 ·apply uA24
  split_ifs<;>omega
 exact Nat.zero_le _
theorem uCcI (D:ubN) (r t u:K[X]) (v:L) (closed:ord v (t^2*u)=0):
 wwd D r t u v<=qAJ D v:=by
 unfold wwd uhB qAJ
 rw[Xjt]
 unfold ord ι at closed ⊢
 rw[closed,show ∀R c i,u02 R c 0 i=0 from fun _ _ _=>rfl]
 apply Nat.mul_le_mul_left
 apply le_trans (Nat.sub_le _ _)
 rw[max_assoc]
 apply max_le_max
 ·apply Jet49.uAzi
  omega
 rw[max_comm]
 apply max_le_max
 ·split
  ·apply uA24
   omega
  exact Nat.zero_le _
 split<;>omega
include a
theorem uArx (v:L) (h:zDp r t v):ord v (t^2*u)=0:=by
 rw[wsm v (mul_ne_zero (pow_ne_zero 2 a.tn) a.un),ord_pow v a.tn,
  (a.rzero v h.1).2,(a.tzero v h.2).1]
theorem VSa (v:L):ord v g<=1:=by
 have sep:g.Separable:=a.trs.1
 exact rootMultiplicity_le_one_of_separable (sep.map (f:=algebraMap K L)) v
theorem uAsd (v:L)
 (e:fee r t u g v<=rootMultiplicity v (uho D)):
 wwd D r t u v+10000^2*fee r t u g v<=10000^2*rootMultiplicity v (uho D):=by
 have pole:=wsm v (mul_ne_zero (pow_ne_zero 2 a.tn) a.un)
 rw[ord_pow v a.tn] at pole
 have tg:=zjq v a.tn a.gt
 have sg:=a.VSa v
 unfold wwd
 rw[show (10000:ℕ)^2=20000000*5 by decide,mul_assoc,mul_assoc,<-Nat.mul_add]
 apply Nat.mul_le_mul_left
 unfold uhB
 rw[Xjt] at e ⊢
 unfold fee at e ⊢
 unfold ord ι at *
 rw[show ∀ x y d:ℕ,max x y-d=max (x-d) (y-d) from by intros;omega,<- max_add_add_right,max_le_iff]
 constructor
 ·apply Jet49.uCNJ (by omega) (by omega) e
 rw[show ∀ x y d:ℕ,max x y-d=max (x-d) (y-d) from by intros;omega,<- max_add_add_right,max_le_iff]
 constructor
 case right =>
  split
  ·have h:=uct.cash_le D v (R:=rootMultiplicity v (D.ResY.map (algebraMap K L)))
    (due:=25+20*rootMultiplicity v (Ndom.map (algebraMap K L))+21*(ucY D v).toNat) (by omega)
   omega
  omega
 split
 ·have:=Jet49.uBjB v (rootMultiplicity v (D.ResY.map (algebraMap K L)))
   ((D.gj 2).map (algebraMap K L)) ((D.gj 1).map (algebraMap K L))
   ((D.f0.coeff 2).map (algebraMap K L))
  omega
 unfold u02
 split<;>omega
omit a in
private theorem uCNI {v:L} {b c:L[X]} {R due toll debit fee:ℕ}
 (d:debit+7<=toll) (f:fee+34<=due+debit) (e:fee+6<=R):
 Jet49.uqw v b c R due toll-debit+5*fee+7<=5*R:=by
 by_cases h:R<due
 ·rw[Jet49.uqw,(Jet49.uAD1).2 h]
  omega
 unfold Jet49.uqw
 omega
theorem uCn9 (i:I) (hk:D.k i=1) (ht:t.eval (BinaryIRSProfile.domain i)=0)
 (rn:zmap (x i) r≠0):
 wwd D r t u (x i)+10000^2*fee r t u g (x i)+20000000*7<=
  10000^2*rootMultiplicity (x i) (uho D):=by
 let h:=X-C (BinaryIRSProfile.domain i)
 have hn:h≠0:=X_sub_C_ne_zero _
 have hd:0<ord (x i) h:=by
  change 0<rootMultiplicity (ι (BinaryIRSProfile.domain i)) (h.map ι)
  rw[<-eq_rootMultiplicity_map ι.injective]
  exact (rootMultiplicity_pos hn).mpr (by simp[h,IsRoot])
 have t0:=zjq (x i) a.tn (show h∣t from dvd_iff_isRoot.mpr ht)
 have tg:=zjq (x i) a.tn a.gt
 have sg:=a.VSa (x i)
 obtain ⟨ro,uo⟩:=a.rzero (x i) rn
 have e:=zjq (x i) D.ResY_ne_zero (a.trs.2.2 i hk ht)
 have n:=mul_ne_zero (pow_ne_zero 19 a.tn) (pow_ne_zero 6 a.gn)
 rw[wsm _ (mul_ne_zero n (pow_ne_zero 6 hn)),wsm _ n,
  ord_pow _ a.tn,ord_pow _ a.gn,ord_pow _ hn] at e
 have pole:=wsm (x i) (mul_ne_zero (pow_ne_zero 2 a.tn) a.un)
 rw[ord_pow _ a.tn] at pole
 unfold wwd
 rw[show (10000:ℕ)^2=20000000*5 by decide,mul_assoc,mul_assoc,<-Nat.mul_add,<-Nat.mul_add]
 apply Nat.mul_le_mul_left
 unfold uhB
 rw[Xjt]
 unfold fee
 unfold ord ι at *
 rw[show ∀ x y d:ℕ,max x y-d=max (x-d) (y-d) from by intros;omega,<- max_add_add_right,<- max_add_add_right,max_le_iff]
 constructor
 ·apply uCNI<;>omega
 have lo:=u3I (D:=D) (x:=x i) (j:=i) rfl
 rw[if_neg (by omega),if_neg (by omega),max_eq_left (Nat.zero_le _),lo,hk,if_pos (by decide)]
 unfold u02
 split<;>omega
theorem uCDV (ct:ChartNative47 D) (i:I) (cap:D.k i<=3):
 ∃ (d:uc7) (c:ℕ),c=0/\(t.eval (BinaryIRSProfile.domain i)=0->d=uc7.blank)/\
 d.d.cost+wwd D r t u (x i)+10000^2*fee r t u g (x i)+3050000000*zero D i+1420000000*one D i+2580250000*pilot D t i<=
  10000^2*rootMultiplicity (x i) (uho D)+3870250000+3229750000*three D i+200000*c/\
 (i∈regular D->[y D i]∈d.d.keys/\d.d.wt [y D i]=70500/\∀j∈U,
  (70500:ℤ)^2<=d.value j [y D i]*d.value j [y D i]+4100000000*(zg8 D P S t j i:ℤ))/\
 (t.eval (BinaryIRSProfile.domain i)≠0->
  (D.k i=3->[y D i]∈d.d.keys/\d.d.wt [y D i]=100000/\∀j∈U,d.scored j [y D i]->i∈uff D (P j) (S j*t) t)/\
  (D.k i=1->[y D i]∈d.d.keys/\40500<=d.d.wt [y D i]/\∀j∈U,d.scored j [y D i]->i∈uff D (P j) (S j*t) t))/\
 (∀j∈U,10000*ord (x i) (hval D P S t j)+40500*zg8 D P S t j i+9500*three D i+c<=
  d.credit j+10000*take r t u g (x i)/\
  d.cnt j j+2*zg8 D P S t j i<=ord (x i) (hval D P S t j)+4*(zero D i+one D i))/\
 (∀j∈U,∀k∈U,j≠k->d.cnt j k+ord (x i) r<=ord (x i) (dif P S j k)):=by
 have zx (p:K[X]):zmap (x i) p=ι (p.eval (BinaryIRSProfile.domain i)):=eval_map_apply ι _
 have rn:zmap (x i) r≠0:=by rw[zx];exact (map_ne_zero_iff ι ι.injective).mpr (usH a.rc i)
 by_cases tn:t.eval (BinaryIRSProfile.domain i)≠0
 ·have tt:zmap (x i) t≠0:=by rw[zx];exact (map_ne_zero_iff ι ι.injective).mpr tn
  obtain ⟨f0,g0,h0⟩:=a.empty (x i) ⟨rn,tt⟩
  simp only[f0,g0,h0,mul_zero,add_zero]
  simp only[show pilot D t i=0 by simp[pilot,flag,tn],mul_zero,add_zero]
  obtain ⟨d,c,cz,b,m,m13,e,p⟩:=a.jdv ct i cap tn
  exact ⟨d,c,cz,fun z=>False.elim (tn z),by have:=uCcT D r t u i (a.uArx _ ⟨rn,tt⟩);omega,m,fun _=>m13,e,p⟩
 ·have ht:¬zDp r t (x i):=by intro hu;apply hu.2;rw[zx,not_not.mp tn,map_zero]
  have low:D.k i<=1:=Nat.le_of_not_gt fun h=>tn (a.clear i h)
  obtain ⟨qcz,cm⟩:=a.covered (x i) ht
  have th:three D i=0:=by unfold three flag;split_ifs<;>omega
  refine ⟨uc7.blank,0,rfl,fun _=>rfl,?_,?_,fun h=>False.elim (tn h),?_,?_⟩
  ·have h:=a.uAsd _ qcz
   rw[uc7.zSV,th]
   have hs:D.k i=1->wwd D r t u (x i)+10000^2*fee r t u g (x i)+20000000*7<=
    10000^2*rootMultiplicity (x i) (uho D):=
    fun hk=>a.uCn9 i hk (not_not.mp tn) rn
   unfold zero one pilot flag
   have:=not_not.mp tn
   split_ifs<;>omega
  ·intro reg
   have:=(Finset.mem_filter.mp reg).2
   omega
  ·intro j hj
   have get:zg8 D P S t j i=0:=by simp[zg8,uff,tn,flag]
   rw[get,th,uc7.zyJ,uc7.zDD,cm j hj]
   omega
  ·intro j hj k hk ne
   rw[uc7.zyJ,ws2 rn,zero_add]
   exact Nat.zero_le _
private theorem uCDV44 (ct:ChartNative47 D) (i:I) (cap:D.k i<=3):
 ∃ (d:uc7) (c:ℕ),c=0/\(t.eval (BinaryIRSProfile.domain i)=0->d=uc7.blank)/\
 d.d.cost+wwd D r t u (x i)+10000^2*fee r t u g (x i)+3050000000*zero D i+1402000000*one D i+2598250000*pilot D t i<=
  10000^2*rootMultiplicity (x i) (uho D)+3870250000+3229750000*three D i+200000*c/\
 (i∈regular D->[y D i]∈d.d.keys/\d.d.wt [y D i]=70500/\∀j∈U,
  (70500:ℤ)^2<=d.value j [y D i]*d.value j [y D i]+4100000000*(zg8 D P S t j i:ℤ))/\
 (t.eval (BinaryIRSProfile.domain i)≠0->
  (D.k i=3->[y D i]∈d.d.keys/\d.d.wt [y D i]=100000/\∀j∈U,d.scored j [y D i]->i∈uff D (P j) (S j*t) t)/\
  (D.k i=1->[y D i]∈d.d.keys/\44000<=d.d.wt [y D i]/\∀j∈U,d.scored j [y D i]->i∈uff D (P j) (S j*t) t))/\
 (∀j∈U,10000*ord (x i) (hval D P S t j)+40500*zg8 D P S t j i+9500*three D i+c<=
  d.credit j+10000*take r t u g (x i)/\
  d.cnt j j+2*zg8 D P S t j i<=ord (x i) (hval D P S t j)+4*(zero D i+one D i))/\
 (∀j∈U,∀k∈U,j≠k->d.cnt j k+ord (x i) r<=ord (x i) (dif P S j k)):=by
 have zx (p:K[X]):zmap (x i) p=ι (p.eval (BinaryIRSProfile.domain i)):=eval_map_apply ι _
 have rn:zmap (x i) r≠0:=by rw[zx];exact (map_ne_zero_iff ι ι.injective).mpr (usH a.rc i)
 by_cases tn:t.eval (BinaryIRSProfile.domain i)≠0
 ·have tt:zmap (x i) t≠0:=by rw[zx];exact (map_ne_zero_iff ι ι.injective).mpr tn
  obtain ⟨f0,g0,h0⟩:=a.empty (x i) ⟨rn,tt⟩
  simp only[f0,g0,h0,mul_zero,add_zero]
  simp only[show pilot D t i=0 by simp[pilot,flag,tn],mul_zero,add_zero]
  obtain ⟨d,c,cz,b,m,m13,e,p⟩:=a.jdv44 ct i cap tn
  exact ⟨d,c,cz,fun z=>False.elim (tn z),by have:=uCcT D r t u i (a.uArx _ ⟨rn,tt⟩);omega,m,fun _=>m13,e,p⟩
 ·have ht:¬zDp r t (x i):=by intro hu;apply hu.2;rw[zx,not_not.mp tn,map_zero]
  have low:D.k i<=1:=Nat.le_of_not_gt fun h=>tn (a.clear i h)
  obtain ⟨qcz,cm⟩:=a.covered (x i) ht
  have th:three D i=0:=by unfold three flag;split_ifs<;>omega
  refine ⟨uc7.blank,0,rfl,fun _=>rfl,?_,?_,fun h=>False.elim (tn h),?_,?_⟩
  ·have h:=a.uAsd _ qcz
   rw[uc7.zSV,th]
   have hs:D.k i=1->wwd D r t u (x i)+10000^2*fee r t u g (x i)+20000000*7<=
    10000^2*rootMultiplicity (x i) (uho D):=
    fun hk=>a.uCn9 i hk (not_not.mp tn) rn
   unfold zero one pilot flag
   have:=not_not.mp tn
   split_ifs<;>omega
  ·intro reg
   have:=(Finset.mem_filter.mp reg).2
   omega
  ·intro j hj
   have get:zg8 D P S t j i=0:=by simp[zg8,uff,tn,flag]
   rw[get,th,uc7.zyJ,uc7.zDD,cm j hj]
   omega
  ·intro j hj k hk ne
   rw[uc7.zyJ,ws2 rn,zero_add]
   exact Nat.zero_le _
theorem uAu2 (ct:ChartNative47 D) (v:L):
 ∃d:uc7,(zmap v t=0->d=uc7.blank)/\d.d.cost+wwd D r t u v+10000^2*fee r t u g v<=10000^2*rootMultiplicity v (uho D)/\
  (∀i∈U,10000*ord v (hval D P S t i)<=d.credit i+10000*take r t u g v/\
   d.cnt i i<=ord v (hval D P S t i))/\
  (∀i∈U,∀j∈U,i≠j->d.cnt i j+ord v r<=ord v (dif P S i j)):=by
 by_cases h:zDp r t v
 ·obtain ⟨f0,g0,h0⟩:=a.empty v h
  simp only[f0,g0,h0,mul_zero,add_zero]
  obtain ⟨d,b,e,p⟩:=a.uCdU ct v h.2
  exact ⟨d,fun z=>False.elim (h.2 z),by have:=uCcI D r t u v (a.uArx _ h);omega,e,p⟩
 obtain ⟨qcz,cm⟩:=a.covered v h
 refine ⟨uc7.blank,fun _=>rfl,?_,?_,?_⟩
 ·rw[uc7.zSV,zero_add]
  exact a.uAsd _ qcz
 ·intro j hj
  rw[uc7.zyJ,uc7.zDD,cm j hj]
  omega
 ·intro j hj k hk ne
  rw[uc7.zyJ,zero_add]
  exact zjq v (a.dn hj hk ne) (a.pair j hj k hk ne).2
def wks (D:ubN) (P S:K->K[X]) (t:K[X]) (j:K) (C:Finset I) (i:I):=
 flag (i∈(uff D (P j) (S j*t) t)\C)
omit a in
theorem uDJ9 (C:Finset I):(∑i,flag (i∈C))=C.card:=by
 simp only[zwr,Finset.filter_mem_eq_inter,Finset.univ_inter]
theorem FAw (ct:ChartNative47 D) (i:I) (cap:D.k i<=3) (C:Finset I) (lo:∀j∈C,D.k j=0):
 ∃ (d:uc7) (c:ℕ),c=0/\(t.eval (BinaryIRSProfile.domain i)=0->d=uc7.blank)/\
 (i∈C->∀j∈U,d.cnt j j<=ord (x i) (hval D P S t j))/\
 d.d.cost+wwd D r t u (x i)+10000^2*fee r t u g (x i)+3050000000*zero D i+1420000000*one D i+2580250000*pilot D t i+820250000*flag (i∈C)<=
  10000^2*rootMultiplicity (x i) (uho D)+3870250000+3229750000*three D i+200000*c/\
 (i∈regular D->[y D i]∈d.d.keys/\d.d.wt [y D i]=70500/\∀j∈U,
  (70500:ℤ)^2<=d.value j [y D i]*d.value j [y D i]+4100000000*(wks D P S t j C i:ℤ))/\
 (t.eval (BinaryIRSProfile.domain i)≠0->
  (D.k i=3->[y D i]∈d.d.keys/\d.d.wt [y D i]=100000/\∀j∈U,d.scored j [y D i]->i∈uff D (P j) (S j*t) t)/\
  (D.k i=1->[y D i]∈d.d.keys/\40500<=d.d.wt [y D i]/\∀j∈U,d.scored j [y D i]->i∈uff D (P j) (S j*t) t))/\
 (∀j∈U,10000*ord (x i) (hval D P S t j)+40500*wks D P S t j C i+9500*three D i+c<=
  d.credit j+10000*take r t u g (x i)/\
  d.cnt j j+2*wks D P S t j C i<=ord (x i) (hval D P S t j)+4*(zero D i+one D i))/\
 (∀j∈U,∀k∈U,j≠k->d.cnt j k+ord (x i) r<=ord (x i) (dif P S j k)):=by
 by_cases ci:i∈C
 ·have k:=lo i ci
  obtain ⟨d,dry,w,m,p⟩:=a.uAu2 ct (x i)
  have e:∀j,wks D P S t j C i=0:=by intro j;simp[wks,flag,ci]
  have zero0:zero D i=1:=by simp[zero,flag,k]
  have one0:one D i=0:=by simp[one,flag,k]
  have three0:three D i=0:=by simp[three,flag,k]
  have pilot0:pilot D t i=0:=by simp[pilot,flag,k]
  have ci0:flag (i∈C)=1:=by simp[flag,ci]
  simp only[e,zero0,one0,three0,pilot0,ci0]
  refine ⟨d,0,rfl,?_,fun _ j hj=>(m j hj).2,by omega,?_,fun _=>⟨fun h3=>by omega,fun h1=>by omega⟩,?_,p⟩
  ·intro h;apply dry;rw[show zmap (x i) t=ι (t.eval (BinaryIRSProfile.domain i)) from eval_map_apply ι _,h,map_zero]
  ·intro hi
   have:=(Finset.mem_filter.mp hi).2
   omega
  ·intro j hj
   obtain ⟨a,b⟩:=m j hj
   constructor<;>omega
 ·have e:∀j,wks D P S t j C i=zg8 D P S t j i:=by intro j;simp[wks,zg8,ci]
  have ci0:flag (i∈C)=0:=by simp[flag,ci]
  simp only[e,ci0,mul_zero,add_zero]
  obtain ⟨d,c,cz,dry,e⟩:=a.uCDV ct i cap
  exact ⟨d,c,cz,dry,fun v=>False.elim (ci v),e⟩
private theorem FAw44 (ct:ChartNative47 D) (i:I) (cap:D.k i<=3) (C:Finset I) (lo:∀j∈C,D.k j=0):
 ∃ (d:uc7) (c:ℕ),c=0/\(t.eval (BinaryIRSProfile.domain i)=0->d=uc7.blank)/\
 (i∈C->∀j∈U,d.cnt j j<=ord (x i) (hval D P S t j))/\
 d.d.cost+wwd D r t u (x i)+10000^2*fee r t u g (x i)+3050000000*zero D i+1402000000*one D i+2598250000*pilot D t i+820250000*flag (i∈C)<=
  10000^2*rootMultiplicity (x i) (uho D)+3870250000+3229750000*three D i+200000*c/\
 (i∈regular D->[y D i]∈d.d.keys/\d.d.wt [y D i]=70500/\∀j∈U,
  (70500:ℤ)^2<=d.value j [y D i]*d.value j [y D i]+4100000000*(wks D P S t j C i:ℤ))/\
 (t.eval (BinaryIRSProfile.domain i)≠0->
  (D.k i=3->[y D i]∈d.d.keys/\d.d.wt [y D i]=100000/\∀j∈U,d.scored j [y D i]->i∈uff D (P j) (S j*t) t)/\
  (D.k i=1->[y D i]∈d.d.keys/\44000<=d.d.wt [y D i]/\∀j∈U,d.scored j [y D i]->i∈uff D (P j) (S j*t) t))/\
 (∀j∈U,10000*ord (x i) (hval D P S t j)+40500*wks D P S t j C i+9500*three D i+c<=
  d.credit j+10000*take r t u g (x i)/\
  d.cnt j j+2*wks D P S t j C i<=ord (x i) (hval D P S t j)+4*(zero D i+one D i))/\
 (∀j∈U,∀k∈U,j≠k->d.cnt j k+ord (x i) r<=ord (x i) (dif P S j k)):=by
 by_cases ci:i∈C
 ·have k:=lo i ci
  obtain ⟨d,dry,w,m,p⟩:=a.uAu2 ct (x i)
  have e:∀j,wks D P S t j C i=0:=by intro j;simp[wks,flag,ci]
  have zero0:zero D i=1:=by simp[zero,flag,k]
  have one0:one D i=0:=by simp[one,flag,k]
  have three0:three D i=0:=by simp[three,flag,k]
  have pilot0:pilot D t i=0:=by simp[pilot,flag,k]
  have ci0:flag (i∈C)=1:=by simp[flag,ci]
  simp only[e,zero0,one0,three0,pilot0,ci0]
  refine ⟨d,0,rfl,?_,fun _ j hj=>(m j hj).2,by omega,?_,fun _=>⟨fun h3=>by omega,fun h1=>by omega⟩,?_,p⟩
  ·intro h;apply dry;rw[show zmap (x i) t=ι (t.eval (BinaryIRSProfile.domain i)) from eval_map_apply ι _,h,map_zero]
  ·intro hi
   have:=(Finset.mem_filter.mp hi).2
   omega
  ·intro j hj
   obtain ⟨a,b⟩:=m j hj
   constructor<;>omega
 ·have e:∀j,wks D P S t j C i=zg8 D P S t j i:=by intro j;simp[wks,zg8,ci]
  have ci0:flag (i∈C)=0:=by simp[flag,ci]
  simp only[e,ci0,mul_zero,add_zero]
  obtain ⟨d,c,cz,dry,e⟩:=a.uCDV44 ct i cap
  exact ⟨d,c,cz,dry,fun v=>False.elim (ci v),e⟩
end
section
def zGc (D:ubN) (ix:ℕ):Prop:=
 ∀ c:K[X],c≠0->
  (∀p:L[X],p.natDegree<=1048575+ix+c.natDegree->
   ((H47 D c).eval p).natDegree<=H D+4*(ix+c.natDegree))/\
  ∃ (d:Deck L) (v:ℕ),v<=4*ix/\
   d.cost+9*10000^2*v<=10000^2*(R D+20*ix-(uho D).natDegree)/\
   ∀ p:L[X],p.natDegree<=1048575+ix+c.natDegree->
    (H47 D c).eval p≠0->(F47 D c).eval p=(H47 D c).eval p*p.derivative->
    let m:=H D+4*(ix+c.natDegree)-((H47 D c).eval p).natDegree
    10000*m<=d.reward (reflect (1048575+ix+c.natDegree) p)+10000*v/\
    d.count (reflect (1048575+ix+c.natDegree) p)<=m
def wkd (D:ubN) (S:K->K[X]) (t:K[X]) (ix:ℕ) (j:K):=
 H D+4*cover S t ix j
include a
theorem xFW {i j:K} (hi:i∈U) (hj:j∈U) (ne:i≠j)
 {c:K[X]} (cn:c≠0) {z w:L[X]}
 (ez:z*(S i*t).map ι=c.map ι*(P i).map ι)
 (ew:w*(S j*t).map ι=c.map ι*(P j).map ι)
 (dz:z.natDegree<=1048575+ix+c.natDegree) (dw:w.natDegree<=1048575+ix+c.natDegree)
 (l:ℕ) (dv:X^l∣reflect (1048575+ix+c.natDegree) z-reflect (1048575+ix+c.natDegree) w):
 l<=width S t ix i j-(dif P S i j).natDegree:=by
 let k:=1048575+ix+c.natDegree
 have pn:=mapped (a.dn hi hj ne)
 have nn:=mul_ne_zero (mapped cn) pn
 have eq:c.map ι*(dif P S i j).map ι=(z-w)*((S i).map ι*(S j).map ι*t.map ι):=by
  rw[dif,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul]
  rw[Polynomial.map_mul] at ez ew
  rw[CharTwo.sub_eq_add]
  linear_combination -(S j).map ι*ez-(S i).map ι*ew
 have dn:=left_ne_zero_of_mul (eq ▸ nn:(z-w)*((S i).map ι*(S j).map ι*t.map ι)≠0)
 have rn:reflect k (z-w)≠0:=fun h=>dn (reflect_eq_zero_iff.mp h)
 have dd:=(natDegree_sub_le z w).trans (max_le dz dw)
 have h:l<=rootMultiplicity 0 (reflect k (z-w)):=by
  apply (le_rootMultiplicity_iff rn).mpr
  rw[C_0,sub_zero,reflect_sub]
  exact dv
 rw[uuo _ _ dn dd] at h
 have p:=congrArg natDegree eq
 have si:=mapped (a.base i hi).1
 have sj:=mapped (a.base j hj).1
 have st:=mapped a.tn
 rw[natDegree_mul (mapped cn) pn,natDegree_mul dn (mul_ne_zero (mul_ne_zero si sj) st),
  natDegree_mul (mul_ne_zero si sj) st,natDegree_mul si sj] at p
 simp only[natDegree_map] at p
 unfold width
 omega
theorem uCOJ (ready:zGc D ix):
 ∃ (d:uc7) (v:ℕ),v<=4*ix/\
  d.d.cost+9*10000^2*v<=10000^2*(R D+20*ix-(uho D).natDegree)/\
  (∀i∈U,(hval D P S t i).natDegree<=wkd D S t ix i/\
   10000*(wkd D S t ix i-(hval D P S t i).natDegree)<=d.credit i+10000*v/\
   d.cnt i i<=wkd D S t ix i-(hval D P S t i).natDegree)/\
  (∀i∈U,∀j∈U,i≠j->d.cnt i j<=width S t ix i j-(dif P S i j).natDegree):=by
 obtain ⟨c,b,cn,der,eq,_⟩:=uAr9 U (q t S) (fun _ hi=>a.qn hi)
 obtain ⟨height,d,v,cap,fee,earn⟩:=ready c cn
 let z (i:K):=(b i*P i).map ι
 let k:=1048575+ix+c.natDegree
 let w:uc7:=⟨d,fun _=>True,fun i=>reflect k (z i)⟩
 have bn (i:K) (hi:i∈U):b i≠0:=right_ne_zero_of_mul
  (show q t S i*b i≠0 from (eq i hi) ▸ cn)
 have bd (i:K) (hi:i∈U):c.natDegree=(S i).natDegree+t.natDegree+(b i).natDegree:=by
  rw[eq i hi,natDegree_mul (a.qn hi) (bn i hi),q,natDegree_mul (a.base _ hi).1 a.tn]
 have zd (i:K) (hi:i∈U):(z i).natDegree<=k:=by
  unfold z k
  rw[natDegree_map,bd i hi]
  have:=a.deg i hi
  exact natDegree_mul_le.trans (by omega)
 refine ⟨w,v,cap,fee,?_,?_⟩
 ·intro i hi
  obtain ⟨gr,n,e⟩:=uBFS cn der (eq i hi) (a.graph i hi)
  have h:=earn (z i) (zd i hi) n gr
  have sc:=height _ (zd i hi)
  have dd:((H47 D c).eval (z i)).natDegree=4*(b i).natDegree+(hval D P S t i).natDegree:=by
   unfold z
   have n₀:=mapped (a.hn hi)
   change (weI D (P i) (q t S i)).map ι≠0 at n₀
   rw[e,natDegree_mul (pow_ne_zero 4 (mapped (bn i hi))) n₀,natDegree_pow,natDegree_map,natDegree_map]
   rfl
  dsimp only at h
  rw[dd] at h sc
  have be:=bd i hi
  unfold wkd cover
  rw[uc7.self]
  simp only[w,uc7.credit,ite_true,k]
  omega
 ·intro i hi j hj ne
  apply w.bound
  intro l _ _ dv
  have e (i:K) (hi:i∈U):z i*(S i*t).map ι=c.map ι*(P i).map ι:=by
   unfold z
   rw[eq i hi]
   simp only[q,Polynomial.map_mul]
   ring
  exact a.xFW hi hj ne cn (e i hi) (e j hj) (zd i hi) (zd j hj) l dv
end
end
end udI
end
section
open Polynomial ucn ubi ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 ubQ.ub2 ubQ.ub2.ubr
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
noncomputable section
variable {D:ubN}
open ukp (wdegBi urX)
section
section base
variable {F:Type*} [Field F]
theorem u3J (p:BiPoly F) (w r:ℕ):
 WeightedCap w r p↔wdegBi w p<=r:=by
 rw[ukp.wdegBi,Finset.sup_le_iff]
 simp only[WeightedCap,Polynomial.mem_support_iff]
theorem uApV {p:BiPoly F} (pn:p≠0) (w r:ℕ) (eq:wdegBi w p=r):
 ∃ j,(p.coeff j)≠0/\(p.coeff j).natDegree+j*w=r:=by
 subst r
 have ne:p.support.Nonempty:=Finset.nonempty_iff_ne_empty.mpr (mt Polynomial.support_eq_empty.mp pn)
 obtain ⟨j,hj,e⟩:=Finset.exists_mem_eq_sup p.support ne (fun j=>(p.coeff j).natDegree+j*w)
 exact ⟨j,Polynomial.mem_support_iff.mp hj,e.symm⟩
theorem jU6 {p:BiPoly F} (w r:ℕ)
 (cap:WeightedCap w r p) (pr:residue (infinityChart w r p)≠0):
 ∃ j,(p.coeff j)≠0/\(p.coeff j).natDegree+j*w=r:=by
 by_contra! h
 apply pr
 ext j
 rw[residue,coeff_map,usI,coeff_zero]
 change (reflect (r-j*w) (p.coeff j)).eval 0=0
 by_cases z:p.coeff j=0
 ·rw[z,reflect_eq_zero_iff.mpr rfl,eval_zero]
 have low:(p.coeff j).natDegree< r-j*w:=by
  have:=cap j z
  have:=h j z
  omega
 rw[<-coeff_zero_eq_eval_zero,coeff_reflect,revAt_le (by omega:0<=r-j*w),Nat.sub_zero]
 exact coeff_eq_zero_of_natDegree_lt low
end base
end
section
section large
variable {p:BiPoly K} {d:ℕ} (u:K[X]) (hp:p.natDegree<= d)
include hp
theorem uA2w (j:ℕ):
 (ujl p u d).coeff j=(p.map (mapRingHom ι)).coeff j*(u.map ι)^(d-j):=by
 rw[ujl,coeff_map,uoC _ hp j,coeff_map,map_mul,map_pow]
 rfl
theorem uAhn (ix:ℕ) {w r:ℕ} (cap:WeightedCap w r (p.map (mapRingHom ι))):
 WeightedCap (w+ix+u.natDegree) (r+d*(ix+u.natDegree)) (ujl p u d):=by
 intro j jn
 rw[uA2w u hp] at jn ⊢
 have n:=left_ne_zero_of_mul jn
 have jle:j<=d:=(le_natDegree_of_ne_zero n).trans (natDegree_map_le.trans hp)
 have a:=cap j n
 rw[natDegree_mul n (right_ne_zero_of_mul jn),natDegree_pow,natDegree_map]
 have z:=Nat.mul_le_mul_right ix jle
 have y:=Nat.mul_le_mul_right u.natDegree jle
 rw[mul_add,mul_add,mul_add,Nat.sub_mul]
 omega
theorem Xm6 (un:u≠0) (ix w j:ℕ) (n:(p.map (mapRingHom ι)).coeff j≠0):
 ((p.map (mapRingHom ι)).coeff j).natDegree+j*w+j*ix+d*u.natDegree<=
 wdegBi (w+ix+u.natDegree) (ujl p u d):=by
 have jle:j<=d:=(le_natDegree_of_ne_zero n).trans (natDegree_map_le.trans hp)
 have y:=Nat.mul_le_mul_right u.natDegree jle
 have vn:(u.map ι)^(d-j)≠0:=pow_ne_zero _ (map_ne_zero un)
 have t:=((u3J (ujl p u d) (w+ix+u.natDegree) _).mpr le_rfl) j
 rw[uA2w u hp] at t
 specialize t (mul_ne_zero n vn)
 rw[natDegree_mul n vn,natDegree_pow,natDegree_map,mul_add,mul_add,Nat.sub_mul] at t
 omega
end large
end
section
theorem uD1a (ct:ChartNative47 D) (u:K[X]) (_un:u≠0) (ix:ℕ) (_small:ix<=10000):
 ∀P:L[X],P.natDegree<=1048575+ix+u.natDegree->
 ((H47 D u).eval P).natDegree<=H D+4*(ix+u.natDegree):=by
 intro P pd
 exact u7G _ _ _ _ pd (uAhn u D.uhq.le ix ct.hw)
end
end
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
end UnitPackOfFourthWeightedSlack47
section UnitGroupOfFourthQuinticBase47
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ucn ubi ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 ubQ.ub2 ubQ.ub2.ubr
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
noncomputable section
variable {D:ubN}
open ukp (wdegBi urX)
theorem uAi0 (D:ubN)
 (tail:WeightedCap 1048575 (D.W_F-1048576) D.f0.divX)
 (slope:WeightedCap 1048575 (D.W_F-1048575) D.f1):
 (D.f0.coeff 0).natDegree<D.W_F:=by
 have hp:D.P.natDegree<=1048575:=D.hPdeg
 have low:5242875<=D.W_F+1:=D.hWF_lo
 have a:=u7G _ _ _ _ hp tail
 have b:=u7G _ _ _ _ hp slope
 have c:=natDegree_derivative_le D.P
 have e:D.f0.coeff 0=(D.f0.divX.eval D.P)*D.P+D.P.derivative*(D.f1.eval D.P):=by
  have top:=ugW.FAF D
  have q:=congrArg (fun p:K[X][X]=>p.eval D.P) (divX_mul_X_add D.f0)
  simp only[eval_add,eval_mul,eval_C,eval_X] at q
  rw[<-q] at top
  linear_combination CharTwo.add_self_eq_zero (D.f0.coeff 0)-top
 rw[e]
 apply lt_of_le_of_lt (natDegree_add_le _ _)
 have f:=natDegree_mul_le (p:=D.f0.divX.eval D.P) (q:=D.P)
 have h:=natDegree_mul_le (p:=D.P.derivative) (q:=D.f1.eval D.P)
 omega
theorem uD1e (ct:ChartNative47 D) (u:K[X]) (un:u≠0) (ix v:ℕ)
 (wf:v+wdegBi (1048575+ix+u.natDegree) (F47 D u)<=D.W_F+5*(ix+u.natDegree))
 (wh:v+wdegBi (1048575+ix+u.natDegree) (H47 D u)<=H D+4*(ix+u.natDegree)):
 v<=4*ix:=by
 unfold F47 at wf
 unfold H47 at wh
 by_contra! hi
 have low:5242875<=D.W_F+1:=D.hWF_lo
 have cap:WeightedCap 1048575 (D.W_F-1048575) D.f1:=by
  intro j jn
  have n:(D.f1.map (mapRingHom ι)).coeff j≠0:=by
   rw[coeff_map]
   exact map_ne_zero jn
  have lw:=Xm6 u D.uhq.le un ix 1048575 j n
  rw[coeff_map,show mapRingHom ι (D.f1.coeff j)=(D.f1.coeff j).map ι from rfl,natDegree_map] at lw
  unfold N47.H at wh
  omega
 have tail:WeightedCap 1048575 (D.W_F-1048576) D.f0.divX:=by
  intro j jn
  rw[coeff_divX] at jn ⊢
  have n:(D.f0.map (mapRingHom ι)).coeff (j+1)≠0:=by
   rw[coeff_map]
   exact map_ne_zero jn
  have lw:=Xm6 u D.uj0 un ix 1048575 _ n
  rw[coeff_map,show mapRingHom ι (D.f0.coeff (j+1))=(D.f0.coeff (j+1)).map ι from rfl,natDegree_map,
   add_mul,add_mul,one_mul,one_mul] at lw
  omega
 rcases ct.inf with t|t
 ·obtain ⟨j,jn,eq⟩:=jU6 _ _ ct.fw t
  have lw:=Xm6 u D.uj0 un ix 1048575 j jn
  unfold f at eq
  by_cases h:j=0
  ·subst j
   have:=uAi0 D tail cap
   rw[coeff_map,show mapRingHom ι (D.f0.coeff 0)=(D.f0.coeff 0).map ι from rfl,natDegree_map] at eq
   omega
  have b:ix<=j*ix:=by simpa using Nat.mul_le_mul_right ix (show 1<=j by omega)
  omega
 ·obtain ⟨j,jn,eq⟩:=jU6 _ _ ct.hw t
  have lw:=Xm6 u D.uhq.le un ix 1048575 j jn
  unfold h at eq
  omega
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
section
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
section
open Polynomial ucn ubi ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 ubQ.ub2 ubQ.ub2.ubr
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
noncomputable section
variable {D:ubN}
open ukp (wdegBi urX)
section
theorem uD1X (w W H D:ℕ) (f h:BiPoly L)
 (wpos:0< w) (balanceW:W=H+(w-1)) (balance:W*4+H*5=D+w*(5*4))
 (fc:f.natDegree<=5) (hc:h.natDegree=4)
 (fw:WeightedCap w W f) (hw:WeightedCap w H h)
 (rn:resultant f h 5 4≠0):
 ∃ (d:Deck L) (v:ℕ),v+wdegBi w f<=W/\v+wdegBi w h<=H/\
  d.cost+9*10000^2*v<=10000^2*(D-(resultant f h 5 4).natDegree)/\
  ∀P:L[X],P.natDegree<=w->h.eval P≠0->f.eval P=h.eval P*P.derivative->
   10000*(H-(h.eval P).natDegree)<=d.reward (reflect w P)+10000*v/\
   d.count (reflect w P)<=H-(h.eval P).natDegree:=by
 let v:=min (W-wdegBi w f) (H-wdegBi w h)
 have wf:=(u3J f w W).mp fw
 have wh:=(u3J h w H).mp hw
 have vf:v+wdegBi w f<=W:=by unfold v;omega
 have vh:v+wdegBi w h<=H:=by unfold v;omega
 have nf:WeightedCap w (W-v) f:=(u3J f _ _).mpr (by omega)
 have nh:WeightedCap w (H-v) h:=(u3J h _ _).mpr (by omega)
 have pr:residue (infinityChart w (W-v) f)≠0\/residue (infinityChart w (H-v) h)≠0:=by
  obtain t|t:=le_total (W-wdegBi w f) (H-wdegBi w h)
  ·have n:f≠0:=by intro e;apply rn;rw[e,resultant_zero_left];simp
   exact Or.inl (uAUQ _ _ _ (uApV n _ _ (by unfold v;omega)))
  ·have n:h≠0:=by intro e;apply rn;rw[e,resultant_zero_right];simp
   exact Or.inr (uAUQ _ _ _ (uApV n _ _ (by unfold v;omega)))
 have top:=nh h.natDegree (by
  rw[coeff_natDegree,ne_eq,leadingCoeff_eq_zero]
  intro e
  simp[e] at hc)
 rw[hc] at top
 have bal:(W-v)*4+(H-v)*5=D-9*v+w*(5*4):=by omega
 have rd:=(urX w (W-v) (H-v) 5 4 f h
  ((u3J f _ _).mp nf) ((u3J h _ _).mp nh) fc hc.le)
 obtain ⟨d,c,r⟩:=uCOK H w (W-v) (H-v) (D-9*v) f h wpos (by omega)
  bal fc hc.le nf nh rn (by omega) pr
 refine ⟨d,v,vf,vh,by omega,?_⟩
 intro P pd hn eq
 have lim:=u7G _ _ h P pd nh
 obtain ⟨x,y⟩:=r P pd hn eq (by omega)
 constructor<;>omega
end
section
theorem uBQI (u:K[X]) (D:ubN):
 resultant (F47 D u) (H47 D u) 5 4=(u.map ι)^20*uho D:=by
 have m:=S47.scaled D u 0
 rw[taylor_zero,taylor_zero] at m
 unfold F47 H47 ujl
 rw[resultant_map_map,m]
 unfold uho f h
 rw[resultant_map_map,map_mul,map_pow]
 rfl
theorem uD1g (u:K[X]) (D:ubN):
 (F47 D u).natDegree<=5/\(H47 D u).natDegree=4:=by
 constructor
 ·apply natDegree_map_le.trans
  unfold S47.sc
  apply (natDegree_C_mul_le _ _).trans
  rw[natDegree_scaleRoots]
  exact D.uj0
 ·unfold H47 ujl
  rw[S47.hsc,natDegree_map_eq_of_injective (map_injective ι ι.injective),
   natDegree_scaleRoots,D.uhq]
theorem uD1b (ct:ChartNative47 D) (u:K[X]) (un:u≠0) (ix:ℕ) (small:ix<=10000)
 (_ha:(D.gj 2).natDegree+4*ix+5242874<=D.W_F)
 (_hb:(D.gj 1).natDegree+2*ix+2+5242874<=2097152+D.W_F):
 ∃ (d:Deck L) (v:ℕ),v<=4*ix/\
 d.cost+9*10000^2*v<=10000^2*(R D+20*ix-(uho D).natDegree)/\
 ∀P:L[X],P.natDegree<=1048575+ix+u.natDegree->(H47 D u).eval P≠0->
 (F47 D u).eval P=(H47 D u).eval P*P.derivative->
 let m:=H D+4*(ix+u.natDegree)-((H47 D u).eval P).natDegree
 10000*m<=d.reward (reflect (1048575+ix+u.natDegree) P)+10000*v/\
 d.count (reflect (1048575+ix+u.natDegree) P)<=m:=by
 have low:5242875<=D.W_F+1:=D.hWF_lo
 obtain ⟨fc,hc⟩:=uD1g u D
 have up:(u.map ι)^20≠0:=pow_ne_zero _ (map_ne_zero un)
 have rn:resultant (F47 D u) (H47 D u) 5 4≠0:=by
  rw[uBQI]
  exact mul_ne_zero up ct.rn
 obtain ⟨d,v,vf,vh,b,earn⟩:=uD1X (1048575+ix+u.natDegree)
  (D.W_F+5*(ix+u.natDegree)) (H D+4*(ix+u.natDegree))
  (R D+20*(ix+u.natDegree)) _ _ (by omega) (by unfold N47.H;omega)
  (by unfold N47.R N47.H;omega) fc hc
  (uAhn u D.uj0 ix ct.fw)
  (uAhn u D.uhq.le ix ct.hw) rn
 refine ⟨d,v,uD1e ct u un ix v vf vh,?_,earn⟩
 rw[uBQI,natDegree_mul up (show uho D≠0 from ct.rn),
  natDegree_pow,natDegree_map] at b
 omega
end
end
end
section
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
open ube ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] Ndom
open ubQ.ub2.ugW (zcop zmap zapply)
variable {U:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix loss:ℕ}
namespace udI
noncomputable section
variable (a:udI D U P S r t u g ix loss)
section
def stones (U:Finset K) (D:ubN) (P S:K->K[X]) (r t u g:K[X]):Finset K[X]:=
 insert r (insert t (insert u (insert g (insert D.ResY (U.image (hval D P S t))))))
def site (pool0:Finset K[X]):Finset L:=
 (Finset.univ.image x) ∪ pool0.biUnion (fun p=>(p.map ι).roots.toFinset)
def away (M:Finset L):=M \ (Finset.univ.image x)
def places (M:Finset L):Finset (Option L):=insert none (M.image some)
theorem wu5 (M:Finset L) (sub:Finset.univ.image x⊆M) (f:L->ℕ):
 (∑v∈M,f v)=(∑i,f (x i))+(∑v∈away M,f v):=by
 rw[<-Finset.sum_image wfr.injOn,away,add_comm,Finset.sum_sdiff sub]
theorem wg4 (M:Finset L) (f:Option L->ℕ):
 (∑v∈places M,f v)=f none+(∑v∈M,f (some v)):=by
 rw[places,Finset.sum_insert (by simp),Finset.sum_image (show Function.Injective (some:L->Option L) from
  fun _ _ h=>Option.some.inj h).injOn]
theorem qko (B:Finset L) (p:L[X]) (inc:p.roots.toFinset⊆B):
 (∑z∈B,rootMultiplicity z p)=p.natDegree:=by
 simp_rw[<-count_roots]
 rw[<-Finset.sum_subset inc]
 ·rw[Multiset.toFinset_sum_count_eq,(IsAlgClosed.splits p).natDegree_eq_card_roots]
 ·intro z _ hz
  exact Multiset.count_eq_zero.mpr (fun hm=>hz (Multiset.mem_toFinset.mpr hm))
theorem upto (B:Finset L) (p:L[X]):
 (∑z∈B,rootMultiplicity z p)<=p.natDegree:=by
 let V:=B∪p.roots.toFinset
 rw[<-qko V p Finset.subset_union_right]
 exact Finset.sum_le_sum_of_subset Finset.subset_union_left
theorem zwZ (B:Finset L) (p:K[X]):
 (∑z∈B,ord z p)<=p.natDegree:=(upto B _).trans_eq (natDegree_map ι)
theorem whole (pool0:Finset K[X]) {p:K[X]} (hp:p∈pool0):
 (∑z∈site pool0,ord z p)=p.natDegree:=by
 have inc:(p.map ι).roots.toFinset⊆site pool0:=
  fun z hz=>Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨p,hp,hz⟩))
 exact (qko _ _ inc).trans (natDegree_map _)
structure Ground (M:Finset L) (U:Finset K) (D:ubN) (P S:K-> K[X]) (r t u g:K[X]):Prop where
 grid:Finset.univ.image x⊆M
 cash:(D.ResY.map ι).roots.toFinset⊆M
 dr:(∑v∈M,ord v r)=r.natDegree
 spend:(∑v∈M,fee r t u g v)=20*r.natDegree+9*u.natDegree+19*t.natDegree+6*g.natDegree
 debit:(∑v∈M,take r t u g v)=4*r.natDegree+u.natDegree+4*t.natDegree+g.natDegree
 hdeg:∀j∈U,(∑v∈M,ord v (hval D P S t j))=(hval D P S t j).natDegree
theorem ground:∃M:Finset L,Ground M U D P S r t u g:=by
 let V:=stones U D P S r t u g
 have a0:=whole V (show r∈V by simp[V,stones])
 have b0:=whole V (show t∈V by simp[V,stones])
 have c0:=whole V (show u∈V by simp[V,stones])
 have d0:=whole V (show g∈V by simp[V,stones])
 refine ⟨site V,Finset.subset_union_left,?_,a0,?_,?_,?_⟩
 ·intro j hj
  exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨D.ResY,by simp[V,stones],hj⟩))
 ·simp only[fee,Finset.sum_add_distrib,<-Finset.mul_sum,a0,b0,c0,d0]
 ·simp only[take,Finset.sum_add_distrib,<-Finset.mul_sum,a0,b0,c0,d0]
 intro j hj
 apply whole
 exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
  (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj)))))
theorem uAhO (ct:ChartNative47 D) (sm:ix<=10000)
 (ha:(D.gj 2).natDegree+4*ix+5242874<=D.W_F)
 (hb:(D.gj 1).natDegree+2*ix+2+5242874<=2097152+D.W_F):zGc D ix:=
 fun c cn=>⟨uD1a ct c cn ix sm,uD1b ct c cn ix sm ha hb⟩
end
section
structure Ledger (U:Finset K) (D:ubN) (P S:K-> K[X]) (r t u g:K[X]) (ix:ℕ) (C:Finset I) where
 d:Option L->uc7
 c:I->ℕ
 cz:∀i,c i=0
 dry:∀i,t.eval (BinaryIRSProfile.domain i)=0->d (some (x i))=uc7.blank
 low:∀i∈C,∀j∈U,(d (some (x i))).cnt j j<=ord (x i) (hval D P S t j)
 l:ℕ
 lc:l<=4*ix
 inf:(d none).d.cost+9*10000^2*l<=10000^2*(R D+20*ix-(uho D).natDegree)
 ina:∀i∈U,(hval D P S t i).natDegree<=wkd D S t ix i/\
  10000*(wkd D S t ix i-(hval D P S t i).natDegree)<=(d none).credit i+10000*l/\
  (d none).cnt i i<=wkd D S t ix i-(hval D P S t i).natDegree
 inp:∀i∈U,∀j∈U,i≠j->(d none).cnt i j<=width S t ix i j-(dif P S i j).natDegree
 spend:∀i,(d (some (x i))).d.cost+wwd D r t u (x i)+10000^2*fee r t u g (x i)+3050000000*zero D i+1420000000*one D i+2580250000*pilot D t i+820250000*flag (i∈C)<=
  10000^2*rootMultiplicity (x i) (uho D)+3870250000+3229750000*three D i+200000*c i
 mark:∀i,i∈regular D->[y D i]∈(d (some (x i))).d.keys/\(d (some (x i))).d.wt [y D i]=70500/\∀j∈U,
  (70500:ℤ)^2<=(d (some (x i))).value j [y D i]*(d (some (x i))).value j [y D i]+4100000000*(wks D P S t j C i:ℤ)
 mark13:∀i,t.eval (BinaryIRSProfile.domain i)≠0->
  (D.k i=3->[y D i]∈(d (some (x i))).d.keys/\(d (some (x i))).d.wt [y D i]=100000/\
   ∀j∈U,(d (some (x i))).scored j [y D i]->i∈uff D (P j) (S j*t) t)/\
  (D.k i=1->[y D i]∈(d (some (x i))).d.keys/\40500<=(d (some (x i))).d.wt [y D i]/\
   ∀j∈U,(d (some (x i))).scored j [y D i]->i∈uff D (P j) (S j*t) t)
 earn:∀i,∀j∈U,10000*ord (x i) (hval D P S t j)+40500*wks D P S t j C i+9500*three D i+c i<=
  (d (some (x i))).credit j+10000*take r t u g (x i)/\
  (d (some (x i))).cnt j j+2*wks D P S t j C i<=ord (x i) (hval D P S t j)+4*(zero D i+one D i)
 atp:∀i,∀j∈U,∀k∈U,j≠k->(d (some (x i))).cnt j k+ord (x i) r<=ord (x i) (dif P S j k)
 out:∀v∉Finset.univ.image x,(d (some v)).d.cost+wwd D r t u v+10000^2*fee r t u g v<=10000^2*rootMultiplicity v (uho D)/\
  (∀i∈U,10000*ord v (hval D P S t i)<=(d (some v)).credit i+10000*take r t u g v/\
   (d (some v)).cnt i i<=ord v (hval D P S t i))/\
  (∀i∈U,∀j∈U,i≠j->(d (some v)).cnt i j+ord v r<=ord v (dif P S i j))
structure Taper44 (U:Finset K) (D:ubN) (P S:K-> K[X]) (r t u g:K[X]) (ix:ℕ) (C:Finset I) where
 d:Option L->uc7
 c:I->ℕ
 cz:∀i,c i=0
 dry:∀i,t.eval (BinaryIRSProfile.domain i)=0->d (some (x i))=uc7.blank
 low:∀i∈C,∀j∈U,(d (some (x i))).cnt j j<=ord (x i) (hval D P S t j)
 l:ℕ
 lc:l<=4*ix
 inf:(d none).d.cost+9*10000^2*l<=10000^2*(R D+20*ix-(uho D).natDegree)
 ina:∀i∈U,(hval D P S t i).natDegree<=wkd D S t ix i/\
  10000*(wkd D S t ix i-(hval D P S t i).natDegree)<=(d none).credit i+10000*l/\
  (d none).cnt i i<=wkd D S t ix i-(hval D P S t i).natDegree
 inp:∀i∈U,∀j∈U,i≠j->(d none).cnt i j<=width S t ix i j-(dif P S i j).natDegree
 spend:∀i,(d (some (x i))).d.cost+wwd D r t u (x i)+10000^2*fee r t u g (x i)+3050000000*zero D i+1402000000*one D i+2598250000*pilot D t i+820250000*flag (i∈C)<=
  10000^2*rootMultiplicity (x i) (uho D)+3870250000+3229750000*three D i+200000*c i
 mark:∀i,i∈regular D->[y D i]∈(d (some (x i))).d.keys/\(d (some (x i))).d.wt [y D i]=70500/\∀j∈U,
  (70500:ℤ)^2<=(d (some (x i))).value j [y D i]*(d (some (x i))).value j [y D i]+4100000000*(wks D P S t j C i:ℤ)
 mark13:∀i,t.eval (BinaryIRSProfile.domain i)≠0->
  (D.k i=3->[y D i]∈(d (some (x i))).d.keys/\(d (some (x i))).d.wt [y D i]=100000/\
   ∀j∈U,(d (some (x i))).scored j [y D i]->i∈uff D (P j) (S j*t) t)/\
  (D.k i=1->[y D i]∈(d (some (x i))).d.keys/\44000<=(d (some (x i))).d.wt [y D i]/\
   ∀j∈U,(d (some (x i))).scored j [y D i]->i∈uff D (P j) (S j*t) t)
 earn:∀i,∀j∈U,10000*ord (x i) (hval D P S t j)+40500*wks D P S t j C i+9500*three D i+c i<=
  (d (some (x i))).credit j+10000*take r t u g (x i)/\
  (d (some (x i))).cnt j j+2*wks D P S t j C i<=ord (x i) (hval D P S t j)+4*(zero D i+one D i)
 atp:∀i,∀j∈U,∀k∈U,j≠k->(d (some (x i))).cnt j k+ord (x i) r<=ord (x i) (dif P S j k)
 out:∀v∉Finset.univ.image x,(d (some v)).d.cost+wwd D r t u v+10000^2*fee r t u g v<=10000^2*rootMultiplicity v (uho D)/\
  (∀i∈U,10000*ord v (hval D P S t i)<=(d (some v)).credit i+10000*take r t u g v/\
   (d (some v)).cnt i i<=ord v (hval D P S t i))/\
  (∀i∈U,∀j∈U,i≠j->(d (some v)).cnt i j+ord v r<=ord v (dif P S i j))
private theorem assemble {α β γ:Type} [Fintype α] (x:α->β) (wfr:Function.Injective x) (de:γ) (q0:α->γ) (q1:β->γ):
 ∃d:Option β->γ,d none=de/\(∀i,d (some (x i))=q0 i)/\(∀v∉Finset.univ.image x,d (some v)=q1 v):=by
 let onF (v:β):γ:=if h:∃i,x i=v then q0 h.choose else q1 v
 have onX (i:α):onF (x i)=q0 i:=by
  simp only[onF,dite_eq_left (show ∃j,x j=x i from ⟨i,rfl⟩)]
  exact congrArg q0 (wfr (Exists.choose_spec (show ∃j,x j=x i from ⟨i,rfl⟩)))
 let d:Option β->γ:=fun v=>Option.elim v de onF
 refine ⟨d,rfl,onX,?_⟩
 intro v hv
 have hh:¬∃i,x i=v:=by simpa using hv
 simp only[d,Option.elim,onF,dite_eq_right hh]
include a
theorem ledger (ct:ChartNative47 D) (cap:∀i,D.k i<=3) (ready:zGc D ix) (C:Finset I) (lo:∀j∈C,D.k j=0):
 Nonempty (Ledger U D P S r t u g ix C):=by
 obtain ⟨de,l,lc,inf,ina,inp⟩:=a.uCOJ ready
 choose q0 c cz dry low sp mk mk13 er ap using fun i=>a.FAw ct i (cap i) C lo
 choose q1 _ out using fun v=>a.uAu2 ct v
 obtain ⟨d,hd,hx,hy⟩:=assemble x wfr de q0 q1
 refine ⟨d,c,cz,?_,?_,l,lc,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·intro i;rw[hx];exact dry i
 ·intro i;rw[hx];exact low i
 ·rw[hd];exact inf
 ·rw[hd];exact ina
 ·rw[hd];exact inp
 ·intro i;rw[hx];exact sp i
 ·intro i;rw[hx];exact mk i
 ·intro i;rw[hx];exact mk13 i
 ·intro i;rw[hx];exact er i
 ·intro i;rw[hx];exact ap i
 ·intro v hv;rw[hy v hv];exact out v
theorem taper44 (ct:ChartNative47 D) (cap:∀i,D.k i<=3) (ready:zGc D ix) (C:Finset I) (lo:∀j∈C,D.k j=0):
 Nonempty (Taper44 U D P S r t u g ix C):=by
 obtain ⟨de,l,lc,inf,ina,inp⟩:=a.uCOJ ready
 choose q0 c cz dry low sp mk mk13 er ap using fun i=>a.FAw44 ct i (cap i) C lo
 choose q1 _ out using fun v=>a.uAu2 ct v
 obtain ⟨d,hd,hx,hy⟩:=assemble x wfr de q0 q1
 refine ⟨d,c,cz,?_,?_,l,lc,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·intro i;rw[hx];exact dry i
 ·intro i;rw[hx];exact low i
 ·rw[hd];exact inf
 ·rw[hd];exact ina
 ·rw[hd];exact inp
 ·intro i;rw[hx];exact sp i
 ·intro i;rw[hx];exact mk i
 ·intro i;rw[hx];exact mk13 i
 ·intro i;rw[hx];exact er i
 ·intro i;rw[hx];exact ap i
 ·intro v hv;rw[hy v hv];exact out v
end
section
variable {M:Finset L}
namespace Taper44
variable {C:Finset I} (b:Taper44 U D P S r t u g ix C) (w:Ground M U D P S r t u g)
section
def funds (M:Finset L):=∑v∈places M,(b.d v).d.cost
def reward (M:Finset L) (i:K):=∑v∈places M,(b.d v).credit i
def tally (M:Finset L) (i j:K):=∑v∈places M,(b.d v).cnt i j
def charge:=∑i,b.c i
def good (D:ubN) (P S:K->K[X]) (t:K[X]) (j:K) (C:Finset I):=((uff D (P j) (S j*t) t)\C).card
theorem fits_sum (D:ubN) (P S:K->K[X]) (t:K[X]) (j:K):
 (∑i,wks D P S t j C i)=good D P S t j C:=by
 simp only[wks,zwr,good,Finset.filter_mem_eq_inter,Finset.univ_inter]
include w
theorem zcJ (ct:ChartNative47 D):
 b.funds M+20000000*back49 D r t u+10000^2*(20*r.natDegree+9*u.natDegree+19*t.natDegree+6*g.natDegree+9*b.l)+
  3050000000*D.n0+1402000000*D.n1+2598250000*ucL D t+820250000*C.card<=
 10000^2*(R D+20*ix)+3870250000*2097152+3229750000*D.n3+200000*b.charge:=by
 have grid:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>b.spend i
 have far0:=Finset.sum_le_sum (s:=away M) fun v hv=>(b.out v (Finset.mem_sdiff.mp hv).2).1
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum,qK8,qRQ,qOl,qlf,uDJ9,Finset.sum_const,
  Finset.card_univ,BinaryIRSProfile.card_index,smul_eq_mul] at grid far0
 have ub:=upto M (uho D)
 have pay:=w.spend
 have deg:(uho D).natDegree<=R D:=ct.rd
 have inf:=b.inf
 rw[funds,charge,wg4,wu5 M w.grid]
 have cash:20000000*back49 D r t u<=∑v∈M,wwd D r t u v:=by
  simp only[wwd,<-Finset.mul_sum]
  apply Nat.mul_le_mul_left
  unfold back49
  have rr:ujD D r (t^2*u)<=∑v∈M,uhB D r (t^2*u) v:=
   Finset.sum_le_sum_of_subset w.cash
  have le (a b:ℕ):a<=a-b+b:=by omega
  have de:=Finset.sum_le_sum (s:=M) fun v _=>le
   (uhB D r (t^2*u) v) (ord v u+9*ord v t)
  simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at de
  have ut:=zwZ M u
  have tt:=zwZ M t
  omega
 rw[wu5 M w.grid] at ub pay cash
 omega
theorem right (j:K) (hj:j∈U):
 10000*wkd D S t ix j+40500*good D P S t j C+9500*D.n3+b.charge<=
  b.reward M j+10000*(4*r.natDegree+u.natDegree+4*t.natDegree+g.natDegree+b.l)/\
 b.tally M j j+2*good D P S t j C<=wkd D S t ix j+4*(D.n0+D.n1):=by
 have g1:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>(b.earn i j hj).1
 have g2:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>(b.earn i j hj).2
 have f1:=Finset.sum_le_sum (s:=away M) fun v hv=>((b.out v (Finset.mem_sdiff.mp hv).2).2.1 j hj).1
 have f2:=Finset.sum_le_sum (s:=away M) fun v hv=>((b.out v (Finset.mem_sdiff.mp hv).2).2.1 j hj).2
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum,qK8,qRQ,qOl,fits_sum] at g1 g2 f1
 have pay:=w.debit
 have ub:=w.hdeg j hj
 obtain ⟨hl,inf,bnd⟩:=b.ina j hj
 rw[wu5 M w.grid] at ub pay
 constructor
 ·rw[charge,reward,wg4,wu5 M w.grid]
  omega
 ·rw[tally,wg4,wu5 M w.grid]
  omega
include a
theorem pair (j:K) (hj:j∈U) (k:K) (hk:k∈U) (ne:j≠k):
 b.tally M j k+r.natDegree<=width S t ix j k:=by
 have g1:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>b.atp i j hj k hk ne
 have f1:=Finset.sum_le_sum (s:=away M) fun v hv=>(b.out v (Finset.mem_sdiff.mp hv).2).2.2 j hj k hk ne
 simp only[Finset.sum_add_distrib] at g1 f1
 have pay:=w.dr
 have ub:=zwZ M (dif P S j k)
 have inf:=b.inp j hj k hk ne
 have deg:=a.dd hj hk
 rw[wu5 M w.grid] at ub pay
 rw[tally,wg4,wu5 M w.grid]
 omega
end
end Taper44
namespace Ledger
variable {C:Finset I} (b:Ledger U D P S r t u g ix C) (w:Ground M U D P S r t u g)
section
def funds (M:Finset L):=∑v∈places M,(b.d v).d.cost
def reward (M:Finset L) (i:K):=∑v∈places M,(b.d v).credit i
def tally (M:Finset L) (i j:K):=∑v∈places M,(b.d v).cnt i j
def charge:=∑i,b.c i
def good (D:ubN) (P S:K->K[X]) (t:K[X]) (j:K) (C:Finset I):=((uff D (P j) (S j*t) t)\C).card
theorem fits_sum (D:ubN) (P S:K->K[X]) (t:K[X]) (j:K):
 (∑i,wks D P S t j C i)=good D P S t j C:=by
 simp only[wks,zwr,good,Finset.filter_mem_eq_inter,Finset.univ_inter]
include w
theorem zcJ (ct:ChartNative47 D):
 b.funds M+20000000*back49 D r t u+10000^2*(20*r.natDegree+9*u.natDegree+19*t.natDegree+6*g.natDegree+9*b.l)+
  3050000000*D.n0+1420000000*D.n1+2580250000*ucL D t+820250000*C.card<=
 10000^2*(R D+20*ix)+3870250000*2097152+3229750000*D.n3+200000*b.charge:=by
 have grid:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>b.spend i
 have far0:=Finset.sum_le_sum (s:=away M) fun v hv=>(b.out v (Finset.mem_sdiff.mp hv).2).1
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum,qK8,qRQ,qOl,qlf,uDJ9,Finset.sum_const,
  Finset.card_univ,BinaryIRSProfile.card_index,smul_eq_mul] at grid far0
 have ub:=upto M (uho D)
 have pay:=w.spend
 have deg:(uho D).natDegree<=R D:=ct.rd
 have inf:=b.inf
 rw[funds,charge,wg4,wu5 M w.grid]
 have cash:20000000*back49 D r t u<=∑v∈M,wwd D r t u v:=by
  simp only[wwd,<-Finset.mul_sum]
  apply Nat.mul_le_mul_left
  unfold back49
  have rr:ujD D r (t^2*u)<=∑v∈M,uhB D r (t^2*u) v:=
   Finset.sum_le_sum_of_subset w.cash
  have le (a b:ℕ):a<=a-b+b:=by omega
  have de:=Finset.sum_le_sum (s:=M) fun v _=>le
   (uhB D r (t^2*u) v) (ord v u+9*ord v t)
  simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at de
  have ut:=zwZ M u
  have tt:=zwZ M t
  omega
 rw[wu5 M w.grid] at ub pay cash
 omega
theorem right (j:K) (hj:j∈U):
 10000*wkd D S t ix j+40500*good D P S t j C+9500*D.n3+b.charge<=
  b.reward M j+10000*(4*r.natDegree+u.natDegree+4*t.natDegree+g.natDegree+b.l)/\
 b.tally M j j+2*good D P S t j C<=wkd D S t ix j+4*(D.n0+D.n1):=by
 have g1:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>(b.earn i j hj).1
 have g2:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>(b.earn i j hj).2
 have f1:=Finset.sum_le_sum (s:=away M) fun v hv=>((b.out v (Finset.mem_sdiff.mp hv).2).2.1 j hj).1
 have f2:=Finset.sum_le_sum (s:=away M) fun v hv=>((b.out v (Finset.mem_sdiff.mp hv).2).2.1 j hj).2
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum,qK8,qRQ,qOl,fits_sum] at g1 g2 f1
 have pay:=w.debit
 have ub:=w.hdeg j hj
 obtain ⟨hl,inf,bnd⟩:=b.ina j hj
 rw[wu5 M w.grid] at ub pay
 constructor
 ·rw[charge,reward,wg4,wu5 M w.grid]
  omega
 ·rw[tally,wg4,wu5 M w.grid]
  omega
include a
theorem pair (j:K) (hj:j∈U) (k:K) (hk:k∈U) (ne:j≠k):
 b.tally M j k+r.natDegree<=width S t ix j k:=by
 have g1:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>b.atp i j hj k hk ne
 have f1:=Finset.sum_le_sum (s:=away M) fun v hv=>(b.out v (Finset.mem_sdiff.mp hv).2).2.2 j hj k hk ne
 simp only[Finset.sum_add_distrib] at g1 f1
 have pay:=w.dr
 have ub:=zwZ M (dif P S j k)
 have inf:=b.inp j hj k hk ne
 have deg:=a.dd hj hk
 rw[wu5 M w.grid] at ub pay
 rw[tally,wg4,wu5 M w.grid]
 omega
end
section
def sites (M:Finset L):=active (places M) fun v=>(b.d v).d
def row (j:K) (k:Coord L):=(b.d k.1).value j k.2
def bad (D:ubN):=D.n0+D.n1+D.n3
theorem jBV (ar:Area D):bad D<=112561:=ar.exc
theorem gs (M:Finset L) (i j:K):
 gram (b.sites M) b.row i j=(b.funds M:ℤ)+10000000000*(b.tally M i j:ℤ)-
  100000*((b.reward M i:ℤ)+(b.reward M j:ℤ)):=by
 unfold gram sites active row funds tally reward
 rw[Finset.sum_sigma]
 push_cast
 simp only[uc7.trace,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum]
include w
theorem sub:targets D⊆b.sites M:=by
 intro k hk
 obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hk
 have hm:x i∈M:=w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
 have ss:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hm)
 exact Finset.mem_sigma.mpr ⟨ss,(b.mark i hi).1⟩
omit w in
theorem diag (j:K) (hj:j∈U) (lim:good D P S t j C<=1480000):
 0xf78d973ff3000-5000000000*(bad D:ℤ)<=gram (targets D) b.row j j:=by
 have sz:=wvs D
 have g:=Finset.sum_le_sum (s:=regular D) fun i hi=>(b.mark i hi).2.2 j hj
 have hits:(∑i∈regular D,wks D P S t j C i)<=good D P S t j C:=by
  rw[<-fits_sum]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
 have hits':(∑i∈regular D,(wks D P S t j C i:ℤ))<=1480000:=by
  exact_mod_cast hits.trans lim
 rw[Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,<-Finset.mul_sum] at g
 unfold gram targets
 rw[Finset.sum_image (zoo D).injOn,bad]
 change _<=∑i∈regular D,(b.d (some (x i))).value j [y D i]*(b.d (some (x i))).value j [y D i]
 omega
end
section
set_option maxHeartbeats 3500000
def zCT (D:ubN) (t:K[X]):=Finset.univ.filter fun i:I =>
 D.k i≠0/\t.eval (BinaryIRSProfile.domain i)≠0
def qjT (D:ubN) (t:K[X]):=(zCT D t).image (target D)
def qYk (k:Coord L):ℤ:=(b.d k.1).d.wt k.2
def qvC (j:K) (k:Coord L):ℤ:=if (b.d k.1).scored j k.2 then 1 else 0
def wuS (p:ℤ) (j:K) (k:Coord L):ℤ:=
 100*b.row j k-p*(b.qYk k-(if k∈qjT D t then 70500 else 0))
def zNC (p:ℤ) (j k:K) (x:Coord L):ℤ:=
 2*p*(100+p)*70500*b.qYk x-p^2*70500^2-
 100*p*70500*100000*(b.qvC j x+b.qvC k x)
theorem jJv (M:Finset L) (j:K):
 (∑k∈b.sites M,b.qYk k^2)=(b.funds M:ℤ)/\
 (∑k∈b.sites M,b.qvC j k*b.qYk k)=(b.reward M j:ℤ):=by
 unfold sites active funds reward
 rw[Finset.sum_sigma,Finset.sum_sigma]
 simp only[Deck.cost,uc7.points,qYk,qvC]
 push_cast
 constructor
 ·rfl
 apply Finset.sum_congr rfl
 intro v _
 apply Finset.sum_congr rfl
 intro x _
 split<;>simp
theorem zYN (cap:∀i,D.k i<=3) (i:I) (hi:i∈zCT D t):
 [y D i]∈(b.d (some (x i))).d.keys/\
 (D.k i=1->40500<=b.qYk (target D i))/\
 (D.k i=2->b.qYk (target D i)=70500)/\
 (D.k i=3->b.qYk (target D i)=100000):=by
 obtain ⟨nh,ht⟩:=(Finset.mem_filter.mp hi).2
 have:=cap i
 change _/\(_->40500<=((b.d (some (x i))).d.wt [y D i]:ℤ))/\
  (_->((b.d (some (x i))).d.wt [y D i]:ℤ)=70500)/\(_->((b.d (some (x i))).d.wt [y D i]:ℤ)=100000)
 rcases (show D.k i=1\/D.k i=2\/D.k i=3 by omega) with h|h|h
 ·obtain ⟨m,q,_⟩:=(b.mark13 i ht).2 h
  exact ⟨m,by omega⟩
 ·obtain ⟨m,q,_⟩:=b.mark i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  exact ⟨m,by omega⟩
 ·obtain ⟨m,q,_⟩:=(b.mark13 i ht).1 h
  exact ⟨m,by omega⟩
theorem zj2 (cap:∀i,D.k i<=3) (lo:∀i∈C,D.k i=0)
 (j:K) (hj:j∈U) (i:I) (hi:i∈zCT D t):
 b.qvC j (target D i)<=(wks D P S t j C i:ℤ):=by
 obtain ⟨nh,ht⟩:=(Finset.mem_filter.mp hi).2
 have:=cap i
 change (if (b.d (some (x i))).scored j [y D i] then (1:ℤ) else 0)<=_
 split
 ·next sc=>
   have nc:i∉C:=fun hh=>nh (lo i hh)
   have good:i∈uff D (P j) (S j*t) t:=by
    rcases (show D.k i=1\/D.k i=2\/D.k i=3 by omega) with h|h|h
    ·exact ((b.mark13 i ht).2 h).2.2 j hj sc
    ·obtain ⟨_,wt,q⟩:=b.mark i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
     have bd:=q j hj
     rw[uc7.value,wt,ite_eq_left sc] at bd
     by_contra ne
     have fail:wks D P S t j C i=0:=ite_eq_right fun ht=>ne (Finset.mem_sdiff.mp ht).1
     rw[fail] at bd
     norm_num at bd
    ·exact ((b.mark13 i ht).1 h).2.2 j hj sc
   have z:wks D P S t j C i=1:=ite_eq_left (Finset.mem_sdiff.mpr ⟨good,nc⟩)
   omega
 ·omega
include w in
theorem Fsc (cap:∀i,D.k i<=3) (p:ℤ) (j k:K):
 gram (b.sites M) (b.wuS p) j k +
 (∑i∈zCT D t,b.zNC p j k (target D i))=
 10000*gram (b.sites M) b.row j k+p*(200+p)*(b.funds M:ℤ)-
 100*p*100000*((b.reward M j:ℤ)+b.reward M k):=by
 have sub:qjT D t⊆b.sites M:=by
  intro y' hx
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hx
  have hm:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
   ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
  exact Finset.mem_sigma.mpr ⟨hm,(b.zYN cap i hi).1⟩
 have eq:(∑i∈zCT D t,b.zNC p j k (target D i))=
  ∑x∈b.sites M,if x∈qjT D t then b.zNC p j k x else 0:=by
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sub,qjT,
   Finset.sum_image (zoo D).injOn]
 rw[eq,<-(b.jJv M j).1,<-(b.jJv M j).2,<-(b.jJv M k).2]
 unfold gram
 simp only[Finset.mul_sum,<-Finset.sum_add_distrib,<-Finset.sum_sub_distrib]
 apply Finset.sum_congr rfl
 intro x _
 have v (j:K):b.row j x=100000*b.qvC j x-b.qYk x:=by
  unfold row uc7.value qvC qYk
  split<;>ring
 unfold wuS zNC
 rw[v,v]
 split<;>ring
def zfq (p m:ℤ):=2*p*(100+p)*70500*m-p^2*70500^2
include a in
theorem xiR (p:ℤ) (j:K):
 gram (targets D) (b.wuS p) j j=10000*gram (targets D) b.row j j:=by
 rw[gram,gram,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro k hk
 obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hk
 have e:D.k i=2:=(Finset.mem_filter.mp hi).2
 have tags:target D i∈qjT D t:=Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
  ⟨Finset.mem_univ _,by omega,a.clear i (by omega)⟩,rfl⟩
 have wt:b.qYk (target D i)=70500:=by
  change ((b.d (some (x i))).d.wt [y D i]:ℤ)=_
  rw[(b.mark i hi).2.1];rfl
 rw[wuS,ite_eq_left tags,wt]
 ring
include a in
theorem Vxn (cap:∀i,D.k i<=3) (lo:∀i∈C,D.k i=0)
 (j:K) (hj:j∈U) (k:K) (hk:k∈U) (p:ℤ) (hp:0<=p):
 zfq p 70500*(2097152-(D.n0:ℤ)-D.n1-D.n3)+
 zfq p 40500*((D.n1:ℤ)-ucL D t)+zfq p 100000*D.n3-
 100*p*70500*100000*((good D P S t j C:ℤ)+good D P S t k C)<=
 ∑i∈zCT D t,b.zNC p j k (target D i):=by
 have step (i:I):
  zfq p 70500*(1-(zero D i:ℤ)-one D i-three D i)+
  zfq p 40500*((one D i:ℤ)-pilot D t i)+zfq p 100000*three D i-
  100*p*70500*100000*((wks D P S t j C i:ℤ)+wks D P S t k C i)<=
  if i∈zCT D t then b.zNC p j k (target D i) else 0:=by
   have hc:=cap i
   have e:=a.clear i
   split
   ·next hi=>
     have z:=(Finset.mem_filter.mp hi).2
     obtain ⟨_,m,n,v⟩:=b.zYN cap i hi
     have q:=mul_le_mul_of_nonneg_left
      (add_le_add (b.zj2 cap lo j hj i hi) (b.zj2 cap lo k hk i hi))
      (show 0<=100*p*70500*100000 by positivity)
     have u:1<=D.k i:=by omega
     interval_cases hn:D.k i
     ·have l:=mul_le_mul_of_nonneg_left (m rfl) (show 0<=2*p*(100+p)*70500 by positivity)
      norm_num[zero,one,three,pilot,flag,hn,z.2,zNC,zfq]
      linarith only[q,l]
     ·norm_num[zero,one,three,pilot,flag,hn,z.2,zNC,zfq,n rfl]
      linarith only[q]
     ·norm_num[zero,one,three,pilot,flag,hn,z.2,zNC,zfq,v rfl]
      linarith only[q]
   ·next hi=>
     have nn:0<=100*p*70500*100000*((wks D P S t j C i:ℤ)+wks D P S t k C i):=by positivity
     simp only[zCT,Finset.mem_filter,Finset.mem_univ,true_and] at hi
     by_cases z:D.k i=0
     ·simpa [zero,one,three,pilot,flag,z] using nn
     have dry:t.eval (BinaryIRSProfile.domain i)=0:=by by_contra h;exact hi ⟨z,h⟩
     have oo:D.k i=1:=by by_contra h;exact e (by omega) dry
     simpa [zero,one,three,pilot,flag,oo,dry] using nn
 have q:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>step i
 simp only[<-Finset.sum_filter,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,
  <-Nat.cast_sum,qK8,qRQ,qOl,qlf,fits_sum,Finset.sum_const,Finset.card_univ,
  BinaryIRSProfile.card_index,nsmul_eq_mul,mul_one] at q
 simpa only[Finset.filter_mem_eq_inter,Finset.univ_inter,Nat.cast_ofNat] using q
def wg8 (D:ubN) (r t u:K[X]) (ix dr:ℕ) (p:ℤ):ℤ:=
 if p=11/\42000<bad D then 0 else max 0 (if p=8 then -2888591360+10240*((D.W_F:ℤ)-5242874)+3328*((back49 D r t u:ℤ)+u.natDegree+9*t.natDegree)-183040*D.n0-129184*D.n1-26050*D.n3-307200*r.natDegree+226048*t.natDegree-13568*u.natDegree+266240*ix-32224*ucL D t-136490*((D.n0:ℤ)-dr)
 else -3279745040+11110*((D.W_F:ℤ)-5242874)+4642*((back49 D r t u:ℤ)+u.natDegree+9*t.natDegree)-255310*D.n0-186901*D.n1-32751*D.n3-415800*r.natDegree+318472*t.natDegree-15752*u.natDegree+371360*ix-38236*ucL D t-190381*((D.n0:ℤ)-dr))
def wlT (D:ubN) (r t u:K[X]) (ix dr:ℕ) (p:ℤ):=
 if 0<wg8 D r t u ix dr p then p else 0
include a w in
theorem zoq (ct:ChartNative47 D) (cap:∀i,D.k i<=3) (lo:∀i∈C,D.k i=0)
 (cl:C.card<=D.n0) (j:K) (hj:j∈U) (k:K) (hk:k∈U) (p:ℤ) (hp:p=8\/p=11):
 gram (b.sites M) (b.wuS (wlT D r t u ix C.card p)) j k<=
 10000*(gram (b.sites M) b.row j k-1000*wg8 D r t u ix C.card p+
 (if p=11/\42000<bad D then 0 else 330000000)*(max 0 ((good D P S t j C:ℤ)-1476740)+max 0 ((good D P S t k C:ℤ)-1476740))):=by
 unfold wlT
 split
 ·next pos=>
   have raw:=b.Fsc w cap p j k
   have paid:=b.Vxn a cap lo j hj k hk p (by omega)
   have sp:=b.zcJ w ct
   have rj:=(b.right w j hj).1
   have rk:=(b.right w k hk).1
   have sz:=D.hWF_lo
   norm_num[wY] at sz
   unfold R N47.H at sp
   unfold wkd cover N47.H at rj rk
   have lc:=b.lc
   have gd:=natDegree_le_of_dvd a.gt a.tn
   unfold wg8 at pos ⊢
   have cz:b.charge=0:=by simp[charge,b.cz]
   by_cases test:p=11/\42000<bad D
   ·rw[if_pos test] at pos;omega
   rw[if_neg test] at pos
   simp only[if_neg test]
   clear*-hp pos raw paid sp rj rk sz lc gd cl cz
   rcases hp with rfl|rfl<;>simp only[zfq,if_pos rfl,if_neg (by decide:(11:ℤ)≠8)] at paid pos ⊢<;>lia
 ·next neg=>
   have raw:=b.Fsc w cap 0 j k
   simp [zNC] at raw
   split<;>omega
end
section
def rate (D:ubN) (r t u:K[X]) (ix loss:ℕ) (s:ℤ) (drop:ℕ):Prop:=
 331056028000000-1100000000*((D.W_F:ℤ)-5242874)-3050000000*(D.n0:ℤ)-1420000000*(D.n1:ℤ)+
  1329750000*(D.n3:ℤ)+
  7000000*((D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+
  8000000000*(r.natDegree:ℤ)+9500000000*(t.natDegree:ℤ)+8400000000*(ix:ℤ)+
  1100000000*((uhK D ix:ℤ)+(u.natDegree:ℤ))+8100000000*(loss:ℤ)<=
  s*10000000000+2580250000*(ucL D t:ℤ)+820250000*(drop:ℤ)+20000000*(back49 D r t u:ℤ)+1000*wg8 D r t u ix drop 8
def bill (M:Finset L) (j:K):ℤ:=
 (b.funds M:ℤ)+10000000000*((width S t ix j j:ℤ)-(r.natDegree:ℤ))-200000*(b.reward M j:ℤ)
variable {s:ℤ} (ct:ChartNative47 D) (ok:rate D r t u ix loss s C.card)
variable (fm:∀j∈U,1478981<= good D P S t j C+loss)
include a w ct ok fm
theorem wxu (j:K) (hj:j∈U):
 b.bill M j+8100000000*((good D P S t j C:ℤ)+(loss:ℤ)-1478981)<=
  s*10000000000-7000000*(bad D:ℤ)+1000*wg8 D r t u ix C.card 8:=by
 have sp:=b.zcJ w ct
 have er:=(b.right w j hj).1
 have sz:=D.hWF_lo
 norm_num[wY] at sz
 unfold R N47.H at sp
 unfold wkd cover N47.H at er
 have lc:=b.lc
 have gd:=natDegree_le_of_dvd a.gt a.tn
 have sd:=(a.base j hj).2.1
 unfold rate at ok
 unfold bill bad width
 omega
theorem side (cap:∀i,D.k i<=3) (loC:∀i∈C,D.k i=0) (cl:C.card<=D.n0) (wide:2241<=loss) (j:K) (hj:j∈U) (k:K) (hk:k∈U) (ne:j≠k):
 gram (b.sites M) (b.wuS (wlT D r t u ix C.card 8)) j k<=10000*(s*10000000000-7000000*(bad D:ℤ))/\
 (s<=516->1480000< good D P S t j C->1480000< good D P S t k C->
  gram (b.sites M) (b.wuS (wlT D r t u ix C.card 8)) j k<=-0x2386f26fc10000):=by
 have jp:=b.wxu a w ct ok fm j hj
 have kp:=b.wxu a w ct ok fm k hk
 have js:1478981<=good D P S t j C+loss:=fm j hj
 have ks:1478981<=good D P S t k C+loss:=fm k hk
 have pair:=b.pair a w j hj k hk ne
 unfold bill width at jp kp
 unfold width at pair
 have ad:=b.zoq a w ct cap loC cl j hj k hk 8 (by decide)
 rw[gs] at ad
 clear*-ad jp kp js ks pair wide
 split at ad<;>omega
end
end Ledger
end
end
end udI
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
end UnitGroupOfFourthQuinticBase47
section UnitGroupOfFourthTangentCoeff47
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace LinearJet.Pencil.Reduced
open unc
variable {B:K-> K[X]}
namespace Equiv
variable (u:v.Equiv w) {U:Finset K}
open ucD.uc3
section
theorem VQw {y a:K} (hy:y∈u.V) (ha:a∈u.V)
 (e:u.wes y=u.wes a):u.wnV y a=0:=by
 apply (mul_eq_zero.mp (show u.denom u.z*u.wnV y a=0 by
  rw[<-u.detspec,(u.tags hy ha).mp e,CharTwo.add_self_eq_zero])).resolve_left u.dn0
theorem uAr5 (hq:q=1\/q=2) {y a:K} (ne:y≠a):IsUnit (C (y^q)+C (a^q)):=by
 have one:=uoh hq ne
 have e:(C (y^q)+C (a^q))^2=zc47 q y-zc47 q a:=by
  rw[sub_eq_add_neg,CharTwo.neg_eq,add_pow_char _ _ 2];rfl
 rw[<-e,sq] at one
 exact isUnit_of_mul_isUnit_left one
theorem uAbA (hq:q=1\/q=2) {y a:K} (hy:y∈u.V) (ha:a∈u.V)
 (e:u.wes y=u.wes a) (ne:y≠a):
 v.t.natDegree=0/\v.V.natDegree<=1048575+(p.r u.z).natDegree:=by
 have d:=u.VQw hy ha e
 have h:(C (y^q)+C (a^q))*v.V=w.P y*u.denom a+w.P a*u.denom y:=
  (eq_neg_of_add_eq_zero_right d).trans (CharTwo.neg_eq _)
 have iu:=uAr5 hq ne
 have dv:v.t∣v.V:=by
  obtain ⟨b,hb⟩:=isUnit_iff_exists_inv.mp iu
  have ht:v.t∣(C (y^q)+C (a^q))*v.V:=by
   rw[h]
   exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  have t:=dvd_mul_of_dvd_left ht b
  rwa [mul_right_comm,hb,one_mul] at t
 have td:=(unit47 v.tn).mp (v.cop.isUnit_of_dvd' dvd_rfl dv)
 refine ⟨td,?_⟩
 have k:=u.u2I hy
 have l:=u.u2I ha
 have b:v.V.natDegree<=((C (y^q)+C (a^q))*v.V).natDegree:=by
  by_cases n:v.V=0
  ·simp[n]
  rw[natDegree_mul iu.ne_zero n]
  omega
 rw[h] at b
 apply b.trans
 refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
 ·exact natDegree_mul_le.trans (Nat.add_le_add (w.pd _ (u.good y hy).mem) (by omega))
 ·exact natDegree_mul_le.trans (Nat.add_le_add (w.pd _ (u.good a ha).mem) (by omega))
end
section
def umv (a y:K):=u.denom a*w.P y+v.u a y
theorem uAlr (a y b:K):
 u.umv a y*u.denom b+u.umv a b*u.denom y=u.denom a*u.wnV y b:=by
 let c:=fun r:K=>C (r^q)
 change ((p.r₀+c a*p.r₁)*v.t*w.P y+(c a+c y)*v.V)*((p.r₀+c b*p.r₁)*v.t)+
  ((p.r₀+c a*p.r₁)*v.t*w.P b+(c a+c b)*v.V)*((p.r₀+c y*p.r₁)*v.t)=
  (p.r₀+c a*p.r₁)*v.t*(w.P y*((p.r₀+c b*p.r₁)*v.t)+w.P b*((p.r₀+c y*p.r₁)*v.t)+(c y+c b)*v.V)
 linear_combination (p.r₀*c a+p.r₁*c y*c b)*v.V*v.t*CharTwo.two_eq_zero (R:=K[X])
theorem uBF6 (a y:K):
 p.r a*v.t*u.numer y+v.u u.z a*u.denom y=u.denom u.z*u.umv a y:=by
 let c:=fun r:K=>C (r^q)
 change (p.r₀+c a*p.r₁)*v.t*((p.r₀+c u.z*p.r₁)*v.t*w.P y+(c u.z+c y)*v.V)+
  (c u.z+c a)*v.V*((p.r₀+c y*p.r₁)*v.t)=
  (p.r₀+c u.z*p.r₁)*v.t*((p.r₀+c a*p.r₁)*v.t*w.P y+(c a+c y)*v.V)
 linear_combination (p.r₀*c u.z+p.r₁*c a*c y)*v.V*v.t*CharTwo.two_eq_zero (R:=K[X])
theorem uDLW (hq:q=1\/q=2) {y b:K} (hy:y∈u.V) (hb:b∈u.V)
 (e:u.wes y=u.wes b) (ne:y≠b) (a:K):
 ∃A:K[X],u.umv a y=u.denom y*A:=by
 obtain ⟨td,_⟩:=u.uAbA hq hy hb e ne
 have t:∀r:K[X],IsCoprime v.t r:=by
  obtain ⟨l,h⟩:=isUnit_iff_exists_inv.mp ((unit47 v.tn).mpr td)
  exact fun r=>⟨l,0,by rw[zero_mul,add_zero,mul_comm,h]⟩
 have cop:IsCoprime (u.denom y) (u.denom b):=
  ((p.zS7 hq ne).mul_left (t _)).mul_right (t _).symm
 have z:=u.uAlr a y b
 rw[u.VQw hy hb e,mul_zero] at z
 apply cop.dvd_of_dvd_mul_right
 rw[(eq_neg_of_add_eq_zero_left z).trans (CharTwo.neg_eq _)]
 exact dvd_mul_left _ _
end
end Equiv
namespace usj
variable {T:Type*} [DecidableEq T] (tag:K-> T) (U:Finset K)
def group (a:T):=U.filter (fun y=>tag y=a)
def hits (m:ℕ):=(U.image tag).filter (fun a=>m<=(group tag U a).card)
def keep (m:ℕ):=(hits tag U m).biUnion (group tag U)
theorem select (m:ℕ) (tilt:K->ℕ):
 ∃W⊆U,Set.InjOn tag W/\W.card=(hits tag U m).card/\
  ∀y∈W,m<=(group tag U (tag y)).card/\∀b∈group tag U (tag y),tilt y<=tilt b:=by
 let L:=hits tag U m
 have pick (a:T) (h:a∈L):
  ∃y∈group tag U a,∀b∈group tag U a,tilt y<=tilt b:=by
  obtain ⟨y,hy,e⟩:=Finset.mem_image.mp (Finset.mem_filter.mp h).1
  exact Finset.exists_min_image _ _ ⟨y,Finset.mem_filter.mpr ⟨hy,e⟩⟩
 choose! rep hrep minrep using pick
 have eq (a:T) (h:a∈L):tag (rep a)=a:=(Finset.mem_filter.mp (hrep a h)).2
 refine ⟨L.image rep,?_,?_,?_,?_⟩
 ·intro y h
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp h
  exact (Finset.mem_filter.mp (hrep a ha)).1
 ·intro y hy z hz e
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hy
  obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hz
  rw[eq a ha,eq b hb] at e
  exact congrArg rep e
 ·apply Finset.card_image_of_injOn
  intro a ha b hb e
  rw[<-eq a ha,e,eq b hb]
 ·intro y h
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp h
  rw[eq a ha]
  exact ⟨(Finset.mem_filter.mp ha).2,minrep a ha⟩
theorem qfN (m:ℕ):
 keep tag U m⊆U/\(keep tag U m).image tag ⊆ hits tag U m/\
 (keep tag U m).card=∑a∈hits tag U m,(group tag U a).card:=by
 refine ⟨?_,?_,Finset.card_biUnion ?_⟩
 ·intro y h
  obtain ⟨a,_,hh⟩:=Finset.mem_biUnion.mp h
  exact (Finset.mem_filter.mp hh).1
 ·intro a h
  obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp h
  obtain ⟨b,hb,m⟩:=Finset.mem_biUnion.mp hy
  rw[(Finset.mem_filter.mp m).2]
  exact hb
 ·intro a ha b hb ne
  apply Finset.disjoint_left.mpr
  intro y h1 h2
  exact ne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
theorem sizes:
 ∑a∈U.image tag,(group tag U a).card=U.card:=by
 simpa [group] using Finset.sum_fiberwise_of_maps_to
  (s:=U) (t:=U.image tag) (g:=tag) (fun y hy=>Finset.mem_image_of_mem tag hy) (fun _=>1:K->ℕ)
end usj
namespace Equiv
variable (u:v.Equiv w) {U:Finset K}
open ucD.uc3
section
theorem uDLX (x:Pin f w g P Az) {a y:K} (ha:a∈u.V) (hy:y∈u.V)
 {A:K[X]} (move:u.umv a y=u.denom y*A):
 let d:=(x.d a (u.good a ha).mem).D
 d.f0.eval A=d.f1.eval A*A.derivative/\d.f1.eval A≠0:=by
 dsimp only
 constructor
 ·have E:=u.pull a ha (u.numer y) (u.denom y)
  rw[u.wvz x hy,mul_zero,u.uBF6 a y,move,<-mul_assoc,
   show p.r u.z*v.t*u.denom y=u.denom u.z*u.denom y*1 by rw[mul_one];rfl,
   p.zmp] at E
  have d:=(mul_eq_zero.mp ((mul_eq_zero.mp E).resolve_left
   (pow_ne_zero 2 (j.hn u.z u.hz.mem)))).resolve_left
   (pow_ne_zero 6 (mul_ne_zero u.dn0 (u.dn hy)))
  rw[x.cform p a (u.good a ha).mem,xgK] at d
  rw[mul_comm _ A.derivative]
  exact (eq_neg_of_add_eq_zero_left d).trans (CharTwo.neg_eq _)
 ·have nn:=w.fn y (u.good y hy).mem
  change unc.graph w y≠0 at nn
  rw[zJ7 p w (u.good y hy).mem] at nn
  have n:=(mul_ne_zero (mul_ne_zero (pow_ne_zero 4 (u.good a ha).rn) (pow_ne_zero 4 v.tn))
   (right_ne_zero_of_mul nn))
  have e:v.u y a=v.u a y:=by unfold LinearJet.Pencil.Reduced.u;rw[add_comm]
  rw[<-v.zmA y a _ _,e,mul_one,
   show p.r a*v.t*w.P y+v.u a y=u.denom y*A from move,
   show p.r y*v.t*1=u.denom y*1 from rfl,zAA] at n
  rw[<-xqW,<-x.hform p a (u.good a ha).mem]
  exact mul_ne_zero (j.hn a (u.good a ha).mem) (right_ne_zero_of_mul n)
theorem uDLV {a y:K} (ha:a∈u.V) (hy:y∈u.V)
 (cap:v.V.natDegree<=1048575+(p.r u.z).natDegree) {A:K[X]} (move:u.umv a y=u.denom y*A):
 A.natDegree<=1048575:=by
 by_cases n:A=0
 ·simp[n]
 have bd:(u.umv a y).natDegree<=1048575+(u.denom y).natDegree:=by
  unfold umv
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  ·have h:=w.pd _ (u.good y hy).mem
   apply natDegree_mul_le.trans
   rw[u.u2I ha,u.u2I hy]
   omega
  ·change ((C (a^q)+C (y^q))*v.V).natDegree<=_
   rw[<-map_add]
   apply natDegree_mul_le.trans
   rw[natDegree_C,u.u2I hy]
   omega
 rw[move,natDegree_mul (u.dn hy) n] at bd
 omega
end
section
def u1x (_u:v.Equiv w) (_g:Model u₀ u₁ q) (i:I):=
 let c:=BinaryIRSProfile.domain i
 (p.r₀.eval c*u₁ i+p.r₁.eval c*u₀ i)*v.t.eval c+v.V.eval c
def zfr (_x:Pin f w g P Az) (y:K):Finset I:=
 (Az y).filter (fun i=>u.u1x g i≠0)
theorem Vju (g:Model u₀ u₁ q) (a y:K) (i:I):
 let c:=BinaryIRSProfile.domain i
 (u.denom a).eval c*(u₀ i+y^q*u₁ i)+(v.u a y).eval c+
  (u.denom y).eval c*(u₀ i+a^q*u₁ i)=(a^q+y^q)*u.u1x g i:=by
 let c:=BinaryIRSProfile.domain i
 change ((p.r₀+C (a^q)*p.r₁)*v.t).eval c*(u₀ i+y^q*u₁ i)+((C (a^q)+C (y^q))*v.V).eval c+
  ((p.r₀+C (y^q)*p.r₁)*v.t).eval c*(u₀ i+a^q*u₁ i)=_
 simp only[eval_add,eval_mul,eval_C,u1x]
 change _=(a^q+y^q)*((p.r₀.eval c*u₁ i+p.r₁.eval c*u₀ i)*v.t.eval c+v.V.eval c)
 linear_combination (p.r₀.eval c*u₀ i+p.r₁.eval c*a^q*y^q*u₁ i)*v.t.eval c*CharTwo.two_eq_zero (R:=K)
theorem uAkY (hq:q=1\/q=2) {y a:K} (ne:y≠a):y^q+a^q≠0:=by
 intro e
 have n:=(uAr5 hq ne).ne_zero
 rw[<-map_add,e,map_zero] at n
 exact n rfl
theorem VcV (td:v.t.natDegree=0) {y:K} (sn:IsCoprime (p.r y) Ndom)
 (i:I):(u.denom y).eval (BinaryIRSProfile.domain i)≠0:=by
 rw[denom,eval_mul]
 apply mul_ne_zero
 ·intro e
  obtain ⟨a,b,c⟩:=sn
  have t:=congrArg (fun p:K[X]=>p.eval (BinaryIRSProfile.domain i)) c
  simp only[eval_add,eval_mul,e,ujw,mul_zero,add_zero,eval_one,zero_ne_one] at t
 ·obtain ⟨a,b⟩:=isUnit_iff_exists_inv.mp ((unit47 v.tn).mpr td)
  intro e
  have t:=congrArg (fun p:K[X]=>p.eval (BinaryIRSProfile.domain i)) b
  simp only[eval_mul,e,zero_mul,eval_one,zero_ne_one] at t
theorem uBle (x:Pin f w g P Az) (hq:q=1\/q=2) (ch:Chosen u g B)
 (all:∀y∈U,u.Admit B g y) (sz:6<=U.card) (td:v.t.natDegree=0)
 (i:I) (hk:1<=g.k i):u.u1x g i=0:=by
 let a:=u.z+1
 have ne:a≠u.z:=by simp[a]
 have z:=u.rigid x hq (U:=U) (fun y hy=>(all y hy).mem) sz i hk
  (fun y hy=>u.VcV td (all y hy).sn i) (u.VcV td ch.rn i) a
 have e:=u.Vju g a u.z i
 have sw:v.u a u.z=v.u u.z a:=by unfold LinearJet.Pencil.Reduced.u;rw[add_comm]
 dsimp only at e
 rw[sw,z,mul_comm (u₀ i+a^q*u₁ i),CharTwo.add_self_eq_zero] at e
 exact (mul_eq_zero.mp e.symm).resolve_left (uAkY hq ne)
end
section
theorem uuh (x:Pin f w g P Az) {y:K} (hy:y∈u.V) (i:I) (h:i∈Az y):
 (w.P y).eval (BinaryIRSProfile.domain i)=u₀ i+y^q*u₁ i:=by
 let d:=x.d y (u.good y hy).mem
 rw[x.msg y (u.good y hy).mem,d.D.hagree i (by rwa [d.fitSet]),d.received]
theorem uBUd (x:Pin f w g P Az) (hq:q=1\/q=2)
 {a y:K} (ha:a∈u.V) (hy:y∈u.V) (e:u.wes a=u.wes y) (ne:a≠y):
 Disjoint (u.zfr x a) (u.zfr x y):=by
 rw[Finset.disjoint_left]
 intro i hi hj
 obtain ⟨ia,n⟩:=Finset.mem_filter.mp hi
 obtain ⟨iy,_⟩:=Finset.mem_filter.mp hj
 have E:=congrArg (fun p:K[X]=>p.eval (BinaryIRSProfile.domain i)) (u.VQw ha hy e)
 simp only[wnV,eval_add,eval_zero,eval_mul,u.uuh x ha i ia,u.uuh x hy i iy] at E
 have eq:=u.Vju g a y i
 dsimp only at eq
 have z:(a^q+y^q)*u.u1x g i=0:=by linear_combination E-eq
 exact n ((mul_eq_zero.mp z).resolve_left (uAkY hq ne))
noncomputable def wzo (g:Model u₀ u₁ q):=Finset.univ.filter fun i=>u.u1x g i≠0
theorem uDLj (x:Pin f w g P Az) {a y:K} (ha:a∈u.V) (hy:y∈u.V)
 (sn:IsCoprime (p.r y) Ndom) (td:v.t.natDegree=0)
 {A:K[X]} (move:u.umv a y=u.denom y*A):
 1476740<=((uff (x.d a (u.good a ha).mem).D A 1 1)\u.wzo g).card+(u.zfr x y).card:=by
 let d:=x.d y (u.good y hy).mem
 have n:1476740<=(Az y).card:=by rw[<-d.fitSet];have:=d.D.hAz_card;unfold ubx.A at this;omega
 have sub:Az y ⊆ uff (x.d a (u.good a ha).mem).D A 1 1 \u.wzo g ∪u.zfr x y:=by
  intro i hi
  by_cases t:u.u1x g i=0
  ·refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,?_⟩,by simp[wzo,t]⟩)
   rw[eval_one,mul_one,(x.d a (u.good a ha).mem).received]
   apply mul_left_cancel₀ (u.VcV td sn i)
   have eq:=u.Vju g a y i
   dsimp only at eq
   rw[t,mul_zero] at eq
   rw[<-eval_mul,<-move,umv,eval_add,eval_mul,u.uuh x hy i hi]
   exact (eq_neg_of_add_eq_zero_left eq).trans (CharTwo.neg_eq _)
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,t⟩)
 exact n.trans ((Finset.card_le_card sub).trans (Finset.card_union_le _ _))
end
section
open usj
private theorem qGt {D:Type*} [DecidableEq D] (T:Finset K) (A:K->Finset D) (G:Finset D)
 (pd:(T:Set K).PairwiseDisjoint A)
 (hb:∀y∈T,A y⊆G) (v m:ℕ) (hm:m<=T.card)
 (mn:∀y∈T,v<=(A y).card):m*v<=G.card:=by
 have sub:T.biUnion A⊆G:=by
  intro i hi
  obtain ⟨b,hb',h⟩:=Finset.mem_biUnion.mp hi
  exact hb b hb' h
 calc
  m*v<=T.card*v:=Nat.mul_le_mul_right _ hm
  _=∑_b∈T,v:=(Finset.sum_const_nat (fun _ _=>rfl)).symm
  _<=∑b∈T,(A b).card:=Finset.sum_le_sum mn
  _=(T.biUnion A).card:=(Finset.card_biUnion pd).symm
  _<=G.card:=Finset.card_le_card sub
theorem uBUe (x:Pin f w g P Az) (hq:q=1\/q=2) (all:∀y∈U,u.Admit B g y) (y:K):
 ((group u.wes U (u.wes y)):Set K).PairwiseDisjoint (u.zfr x):=by
 intro b hb c hc ne
 change b∈U.filter (fun z=>u.wes z=u.wes y) at hb
 change c∈U.filter (fun z=>u.wes z=u.wes y) at hc
 obtain ⟨mb,eb⟩:=Finset.mem_filter.mp hb
 obtain ⟨mc,ec⟩:=Finset.mem_filter.mp hc
 exact u.uBUd x hq (all b mb).mem (all c mc).mem (eb.trans ec.symm) ne
theorem uAZv (x:Pin f w g P Az) (hq:q=1\/q=2) (ch:Chosen u g B)
 (all:∀y∈U,u.Admit B g y) (sz:6<=U.card) (td:v.t.natDegree=0)
 {a y:K} (ha:a∈u.V) (m:ℕ)
 (hit:m<=(group u.wes U (u.wes y)).card)
 (minimal:∀b∈group u.wes U (u.wes y),(u.zfr x y).card<=(u.zfr x b).card):
 m*(u.zfr x y).card<=(u.wzo g).card/\(u.wzo g).card<=(x.d a (u.good a ha).mem).D.n0/\
  (∀i∈u.wzo g,(x.d a (u.good a ha).mem).D.k i=0):=by
 let T:=group u.wes U (u.wes y)
 have pd:=u.uBUe x hq all y
 let G:=Finset.univ.filter fun i:I=>g.k i=0
 have hb:∀y∈T,u.zfr x y⊆u.wzo g:=by
  intro b hb i h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩
 have g0:u.wzo g ⊆ G:=by
  intro i h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Classical.byContradiction fun n=>
   (Finset.mem_filter.mp h).2 (u.uBle x hq ch all sz td i (Nat.one_le_iff_ne_zero.mpr n))⟩
 have e:(x.d a (u.good a ha).mem).D.n0=G.card:=by unfold n0;rw[(x.d a (u.good a ha).mem).orders]
 refine ⟨qGt T (u.zfr x) (u.wzo g) pd hb (u.zfr x y).card m hit minimal,
  (Finset.card_le_card g0).trans e.symm.le,?_⟩
 intro i hi
 rw[(x.d a (u.good a ha).mem).orders]
 exact (Finset.mem_filter.mp (g0 hi)).2
end
section
theorem uDLY (a:K) (ha:a∈u.V) (Q:K->K[X])
 (all:∀y∈U,y∈u.V) (inj:Set.InjOn u.wes U)
 (move:∀y∈U,u.umv a y=u.denom y*Q y):Set.InjOn Q U:=by
 intro y hy b hb e
 apply inj hy hb
 by_contra n
 have E:=u.uAlr a y b
 rw[move y hy,move b hb,e,mul_right_comm (u.denom y),
  mul_right_comm (u.denom b) (Q b),mul_comm (u.denom b) (u.denom y),CharTwo.add_self_eq_zero] at E
 exact mul_ne_zero (u.dn ha) (u.detne (all y hy) (all b hb) n) E.symm
end
end Equiv
end LinearJet.Pencil.Reduced
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace LinearJet.Pencil.Reduced
open unc
variable {B:K-> K[X]}
namespace Equiv
section
variable (u:v.Equiv w) {U:Finset K}
open ucD.uc3
theorem uAlq (x:Pin f w g P Az) {a y:K} (ha:a∈u.V) (hy:y∈u.V):
 p.con w a (u.umv a y) (u.denom y)=0:=by
 have E:=u.pull a ha (u.numer y) (u.denom y)
 rw[u.wvz x hy,mul_zero,u.uBF6 a y] at E
 exact (mul_eq_zero.mp ((mul_eq_zero.mp (show
  j.h u.z^2*(u.denom u.z^6*p.con w a (u.umv a y) (u.denom y))=0 by
  rw[<-p.zmp]
  exact E)).resolve_left (pow_ne_zero 2 (j.hn u.z u.hz.mem)))).resolve_left (pow_ne_zero 6 u.dn0)
theorem uAhh (a₀:K) (hq:q=1\/q=2) (rt:IsCoprime (p.r a₀) v.t) {a b:K} (ne:a≠b):
 IsCoprime v.t (u.umv a₀ a*p.r b-u.umv a₀ b*p.r a):=by
 have ee:u.umv a₀ a*p.r b-u.umv a₀ b*p.r a=p.r a₀*u.wnV a b:=by
  apply mul_right_cancel₀ v.tn
  rw[sub_eq_add_neg,CharTwo.neg_eq,add_mul,mul_assoc,mul_assoc]
  exact (u.uAlr a₀ a b).trans (by unfold denom;ring)
 rw[ee]
 apply rt.symm.mul_right
 have h:IsUnit (C (a^q)+C (b^q)):=by
  have e:=(uoh hq ne)
  unfold zc47 at e
  rw[sub_eq_add_neg,CharTwo.neg_eq,<-add_pow_char _ _ 2,pow_two] at e
  exact isUnit_of_mul_isUnit_left e
 have c:IsCoprime v.t (C (a^q)+C (b^q)):=by
  obtain ⟨x,hx⟩:=isUnit_iff_exists_inv.mp h
  exact ⟨0,x,by rw[zero_mul,zero_add,mul_comm,hx]⟩
 have e:u.wnV a b=(C (a^q)+C (b^q))*v.V+v.t*(w.P a*p.r b+w.P b*p.r a):=by
  unfold wnV denom
  change _+((C (a^q)+C (b^q))*v.V)=_
  ring
 rw[e]
 exact (c.mul_right v.cop).add_mul_left_right _
theorem uA2i (x:Pin f w g P Az) {a₀:K} (h₀:a₀∈u.V) (hq:q=1\/q=2) (rt:IsCoprime (p.r a₀) v.t):
 v.t^3∣w.M2 a₀/\v.t∣w.M1 a₀/\∃A B:K[X],f.a a₀=v.t^4*A/\f.H*f.b a₀=v.t^2*B/\
  v.t∣v.t.derivative*A/\v.t∣v.t.derivative*B/\v.t∣v.t.derivative*f.c a₀:=by
 let d:=x.d a₀ (u.good a₀ h₀).mem
 obtain ⟨A,pa⟩:v.t^4∣f.a a₀:=by rw[j.ea _ (u.good a₀ h₀).mem];exact dvd_mul_of_dvd_right v.at4 _
 obtain ⟨B,pb⟩:v.t^2∣f.H*f.b a₀:=by
  rw[p.br _ (u.good a₀ h₀).mem]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (FSi v) _) _) _
 have l:7<=u.V.card:=le_trans (by decide) u.size
 let e:Fin 7 ↪ ↥u.V:=(Fin.castLEEmb l).trans (Fintype.equivFinOfCardEq (Fintype.card_coe u.V)).symm.toEmbedding
 let z:=fun l:Fin 7=>(e l).val
 let m:=fun l:Fin 7=>u.umv a₀ (z l)
 let n:=fun l:Fin 7=>p.r (z l)
 have cop (i l:Fin 7) (h:i≠l):IsCoprime (v.t^5) (m l*n i-m i*n l):=by
  exact (u.uAhh a₀ hq rt (fun w=>h (e.injective (Subtype.ext w.symm)))).pow_left
 have ok (i:Fin 7):=T47.divis d.D v.t A B m n i
  ((x.a a₀ (u.good a₀ h₀).mem).symm.trans pa) ((x.b a₀ (u.good a₀ h₀).mem).symm.trans pb)
  ((x.cform p a₀ (u.good a₀ h₀).mem _ _).symm.trans (u.uAlq x h₀ (e i).property))
 have sols:=T47.solve m n _ _ cop ok
 have one (R:K[X]) (h:v.t^5∣v.t^4*R):v.t∣R:=
  (mul_dvd_mul_iff_left (pow_ne_zero 4 v.tn)).mp (by rwa [<-pow_succ])
 refine ⟨?_,?_,A,B,pa,pb,one _ (sols 5),one _ (sols 3),?_⟩
 ·rw[x.m2 a₀ (u.good a₀ h₀).mem]
  exact (mul_dvd_mul_iff_left (pow_ne_zero 2 v.tn)).mp (by rw[<-pow_add];exact sols 4)
 ·rw[x.m1 a₀ (u.good a₀ h₀).mem]
  exact one _ (sols 2)
 ·rw[x.c a₀ (u.good a₀ h₀).mem]
  exact one _ (sols 1)
end
section
variable {U:Finset K}
theorem jXS (hq:q=1\/q=2) (win:ResidualWindow g) (a b:ℕ) (T:Finset K):
 udK.ueG T 84 (fun z=>((g.F.coeff a).coeff b).map (evalRingHom z)):=by
 intro k
 refine ⟨((g.F.coeff a).coeff b).coeff k,?_,?_⟩
 ·by_cases zero:((g.F.coeff a).coeff b).coeff k=0
  ·simp[zero]
  have h:=(ujW q (42*q) g.F).mp win.height a b k zero
  rcases hq with rfl|rfl<;>omega
 ·intro z hz
  rw[Polynomial.coeff_map]
  rfl
theorem u4g {z:K} {V:K[X]} {A:Finset I} (d:NativeAt g z V A) (j:Fin 3):
 d.D.gj j=((g.F.coeff 1).coeff (2*j.val)).map (evalRingHom z)/\
 Mi d.D j=((g.F.coeff 0).coeff (2*j.val)).map (evalRingHom z):=by
 constructor
 ·have eq:d.D.f1=(ubu g.F z).coeff 1:=by rw[<-d.contact];unfold ubN.f1;rfl
  rw[<-d.D.ukh,eq]
  simp only[ubu,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
 ·have eq:d.D.f0=(ubu g.F z).coeff 0:=by rw[<-d.contact];unfold ubN.f0;rfl
  rw[Mi,<-d.D.uvp,eq]
  simp only[ubu,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
end
end Equiv
end LinearJet.Pencil.Reduced
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
namespace ProximityPrize.SubmissionBinaryLower.udj
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH ueF
open udC hiding Aux
open ug8 ukL umH urJ
open ucV uf4 udR ucF uby
open udH uda
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
theorem uA0C {A:Type*} [Fintype A] {w W WF s q T H J JB:ℕ}
 (hw:1< w) (hs:1<=s) (hH:H<=T) (hJB:W/(w-1)<=JB)
 (x:I->K) (y:I->K[X]) (hy:∀ i,(y i).natDegree<=q)
 (orders primaryOrder:I->ℕ) (reg:R->I) (bad:B->I) (regularDepth:R->ℕ) (exceptionalDepth:B->ℕ)
 (fc:KerDIdx w WF 1->K[X]) (F:ContactPoly (Polynomial K))
 (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
 (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
 (hirrK:Irreducible (liftCRat F))
 (total:totalDegree F=5)
 (fdeg:∀ j,(F.coeff j).natDegree<=5)
 (ord:∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
 (exactOrd:∀ i,∃ a b,a+b=orders i/\twCoeff (localized (x i) (y i) fc) a b≠0)
 (a L:B->Fibre K) (db:B->ℕ)
 (hd:∀ i,db i<=JB) (hLne:∀ i,L i≠0)
 (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
 (extra:Global K w W s q T→ₗ[K] (A->K))
 (surplus:(∑ i,Fintype.card (Seeds (primaryOrder i) s q T))+
  (∑ r,Fintype.card (ubo.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)))+
  Fintype.card (ExceptionalRows B s JB T H exceptionalDepth)+Fintype.card A+
  Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
  Fintype.card (TotalSlots w W s q T J)+
   (∑ i,Fintype.card (Seeds (primaryOrder i-orders i) (s-1) q (T-H)))+
   Fintype.card (ExceptionalColumns B s JB T H exceptionalDepth db)):
 ∃ (u:Global K w W s q T) (v:Aux K primaryOrder orders s 1 q T H),
  resultant F (source q T u) 1 s≠0/\totalDegree (source q T u)<=J/\
  (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
   localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i))/\
  (∀ r:R,∀ l< regularDepth r,∀ j,2*primaryOrder (reg r)+3*s<=2*l+j->j<=J+4*s->
   ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)/\
  (∀ r:B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
   (localSource (x (bad r)) (y (bad r)) u))/\extra u=0:=by
 classical
 let U:=TotalSlots w W s q T J->K
 let V:=Aux K primaryOrder orders s 1 q T H
 let C:=ExceptionalColumns B s JB T H exceptionalDepth db->K
 let bx:=x ∘ bad
 let byv:=y ∘ bad
 let bf (r:B):=localized (bx r) (byv r) fc
 let L₁:(U×V)→ₗ[K](Global K w W s q T×V):=
  ((udH.extend w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let sourceRead:=(udH.extend w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let primaryRows:=(primary primaryOrder orders x y fc).comp
  (L₁.comp (LinearMap.fst K (U×V) C))
 let regularRows:((U×V)×C)→ₗ[K]((r:R)->ubo.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)->K):=
  LinearMap.pi (fun i =>
   (ubo.equations F (x (reg i)) (y (reg i)) (primaryOrder (reg i)) (regularDepth i) J (T+s*H)).comp sourceRead)
 let zread (i:B):C→ₗ[K] ACols K s JB T H (db i) (exceptionalDepth i):=
  LinearMap.pi fun j =>LinearMap.pi fun t =>LinearMap.proj ⟨i,j,t⟩
 let btests (i:B):((U×V)×C)→ₗ[K] Eqs K s JB T H (exceptionalDepth i):=
  (ug8.tests (bf i) (a i) (L i) (localSource (bx i) (byv i))).comp
   (sourceRead.prod ((zread i).comp (LinearMap.snd K (U×V) C)))
 let BRows:((U×V)×C)→ₗ[K](ExceptionalRows B s JB T H exceptionalDepth->K):=
  LinearMap.pi fun r =>(LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
 let rows:=primaryRows.prod (regularRows.prod (BRows.prod (extra.comp sourceRead)))
 have bz (uvz:(U×V)×C) (h:BRows uvz=0) (i:B):btests i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let out:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have hw0:0< w:=by omega
 have hfc:=heq ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (3*(j+1)) 5 H:=
  uAHy (by omega) _ _ (hy (bad r)) fc F heq height fdeg j
 have unique:∀ u,rows u=0->out u=0->u=0:=by
  rintro ⟨⟨u,v⟩,z⟩ eq eu
  have p:primary primaryOrder orders x y fc (udH.extend w W s q T J u,v)=0:=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:udH.extend w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=zero_aux primaryOrder orders x y fc hw0 hs hH hy hfc ord exactOrd
   (udH.extend w W s q T J u,v) p uu
  have ez:BRows ((u,v),z)=0:=congrArg (fun p =>p.2.2.1) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
   have e:sourceRead ((u,v),z)=0:=uu
   have et:=bz ((u,v),z) ez i
   change ug8.tests (bf i) (a i) (L i) g
    (sourceRead ((u,v),z),zread i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Bounds ((g 0).coeff j) (s+3*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact (in_box _ _ _ _).mp (Submodule.zero_mem _)
   have h:=ug8.unique_aux (bf i) (a i) (L i) g (0,zread i z)
    hH (hd i) (hLne i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz:
  Module.finrank K (Rows K primaryOrder s q T ×
   (((r:R)->ubo.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)->K)×((ExceptionalRows B s JB T H exceptionalDepth->K)×(A->K))))+
   Module.finrank K (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F)
    (J-5)->K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only [Nat.add_assoc,Nat.cast_id] using surplus
 have sz':Module.finrank K (Rows K primaryOrder s q T ×
  (((r:R)->ubo.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)->K)×((ExceptionalRows B s JB T H exceptionalDepth->K)×(A->K))))+
  Module.finrank K (TotalSlots w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F)
   (J-totalDegree F)->K)<Module.finrank K ((U×V)×C):=by
  rw[slope,total]
  exact sz
 obtain ⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=uAAh rows out
  (totalMultiples F w W s q T J) unique sz'
 let U':=udH.extend w W s q T J u
 have hp:primary primaryOrder orders x y fc (U',v)=0:=congrArg Prod.fst zero
 have proper:=uAWX F w W s q T J hw0 hirr (by omega) inv hirrK u notBad
 refine ⟨U',v,slope ▸ proper,u5o hw0 u,?_,?_,?_,?_⟩
 ·exact uyy primaryOrder orders x y fc hw0 hs hH hy hfc (U',v) hp
 ·have er:regularRows ((u,v),z)=0:=congrArg (fun p =>p.2.1) zero
  intro i l hl j lo hi
  have eo:ubo.equations F (x (reg i)) (y (reg i)) (primaryOrder (reg i)) (regularDepth i) J (T+s*H) U'=0:=
   congrFun er i
  exact ubo.tests_zero F (x (reg i)) (y (reg i)) (primaryOrder (reg i)) (regularDepth i) J H hw0
   (hy (reg i)) height U' eo l j hl lo hi
 ·have eb:BRows ((u,v),z)=0:=congrArg (fun p =>p.2.2.1) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
  change ug8.tests (bf i) (a i) (L i) g (U',zread i z)=0 at e
  have gr j:Bounds ((g U').coeff j) (s+3*j) JB T:=
   (uAW8 hw (bx i) (byv i) (hy (bad i)) U' j).mono le_rfl hJB le_rfl
  exact ug8.detects (bf i) (a i) (L i) g (U',zread i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
 ·exact congrArg (fun p =>p.2.2.2) zero
end ProximityPrize.SubmissionBinaryLower.udj
namespace ProximityPrize.SubmissionBinaryLower.uht
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 5200
local notation (priority:=high) "X" =>Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
theorem qY7 (P:BiPoly K) (z:K) (i b:ℕ):
 ((P.comp (X+C (C z*X))).coeff b).coeff i=
  ∑ j∈Finset.range (i+1),(j+b).choose b*(P.coeff (j+b)).coeff (i-j)*z^j:=by
 let D:=(hasseDeriv b P).natDegree
 rw[<-taylor_apply,taylor_coeff,eval_eq_sum_range' (n:=D+(i+1)) (by unfold D;omega),
  Polynomial.finsetSum_coeff]
 have sub:Finset.range (i+1) ⊆ Finset.range (D+(i+1)):=
  Finset.range_mono (by omega)
 refine Eq.trans (Finset.sum_subset sub ?_).symm ?_
 ·intro j _ hj
  have le:¬ j<=i:=by rw[Finset.mem_range] at hj;omega
  rw[mul_pow,<-mul_assoc,coeff_mul_X_pow',ite_eq_right le]
 ·apply Finset.sum_congr rfl
  intro j hj
  have le:j<=i:=by rw[Finset.mem_range] at hj;omega
  rw[mul_pow,<-mul_assoc,coeff_mul_X_pow',ite_eq_left le,hasseDeriv_coeff,
   <- map_pow,<- map_natCast (C:K→+*K[X]),mul_comm _ (C (z^j)),coeff_C_mul,coeff_C_mul]
  ring
def wt8 (A B:K[X]) (P:BiPoly (Polynomial K)) (i b:ℕ):K[X]:=
 ∑ j∈Finset.range (i+1),(j+b).choose b*(P.coeff (j+b)).coeff (i-j)*A^j*B^(i-j)
theorem uC8n (A B:K[X]) (P:BiPoly (Polynomial K)) (i b:ℕ) (z:K)
 (hn:B.eval z≠0) (clr:wt8 A B P i b=0):
 ((((P.map (mapRingHom (evalRingHom z))).comp
  (X+C (C (A.eval z/B.eval z)*X))).coeff b).coeff i)=0:=by
 apply mul_right_cancel₀ (pow_ne_zero i hn)
 rw[zero_mul,qY7,Finset.sum_mul,<- eval_zero (x:=z),<-clr]
 unfold wt8
 rw[eval_finsetSum]
 apply Finset.sum_congr rfl
 intro j hj
 have le:j<=i:=by rw[Finset.mem_range] at hj;omega
 rw[coeff_map,coe_mapRingHom,coeff_map,coe_evalRingHom,div_pow,mul_assoc,
  show B.eval z^i=B.eval z^j*B.eval z^(i-j) from by rw[<-pow_add,Nat.add_sub_of_le le],
  <-mul_assoc (A.eval z^j/B.eval z^j),div_mul_cancel₀ _ (pow_ne_zero _ hn)]
 simp only[eval_mul,eval_pow,eval_natCast]
 ring
end
end ProximityPrize.SubmissionBinaryLower.uht
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace LinearJet.Pencil.Reduced
open unc
variable {B:K-> K[X]}
namespace Equiv
variable (u:v.Equiv w) {U:Finset K}
open ucD.uc3
open upD
theorem uCRc {z:K} {V:K[X]} {A:Finset I} (d:NativeAt g z V A)
 (i:I) (hk:g.k i=1) {t:K[X]} (et:t.eval (BinaryIRSProfile.domain i)=0)
 (a:t^2∣d.D.gj 2) (b:t^2∣d.D.gj 1)
 (m2:t∣Mi d.D 2) (m1:t∣Mi d.D 1) (T:Finset K) (sz:6<=T.card):i∈A:=by
 let c:=BinaryIRSProfile.domain i
 have vanish (F:K[X]) (h:t^2∣F):F.eval c=0/\F.derivative.eval c=0:=by
  obtain ⟨R,rfl⟩:=h
  rw[derivative_mul,uc9]
  simp[c,et]
 have mm (F:K[X]) (h:t∣F):F.eval c=0:=by
  obtain ⟨R,rfl⟩:=h
  rw[eval_mul,et,zero_mul]
 have hit:=zo1 d.D i (by rw[d.orders,hk])
 have cz:(d.D.gj 0).eval c=0:=by
  have e:(weI d.D (C (d.D.y i)) 1).eval c=0:=by rw[xqW,evalbi,eval_C];exact hit.2
  simpa [weI,eval_mul,eval_add,eval_pow,(vanish _ a).1,(vanish _ b).1] using e
 have s (W:K[X]):(liftC d.D W 1).eval c=(Mi d.D 0).eval c+(d.D.gj 0).derivative.eval c*W.eval c:=by
  simp only[liftC,weI,wnC,eval_add,eval_mul,eval_pow,eval_one,
   (vanish _ a).1,(vanish _ b).1,(vanish _ a).2,(vanish _ b).2,mm _ m1,mm _ m2,cz]
  ring
 have r:(liftC d.D (C (d.D.y i)) 1).eval c=0:=
  (zeC d.D i _).mp hit _ eval_C
 have actual:(liftC d.D d.D.P 1).eval c=0:=by
  have e:liftC d.D d.D.P 1=0:=by
   have hv:evalContact d.D.F d.D.P=0:=by
    unfold ubN.F
    exact d.D.hFvan
   rw[N47.u8o d] at hv
   simp only[evalContact,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
    eval_add,eval_mul,eval_C,eval_X,Polynomial.coe_evalRingHom] at hv
   rw[xgK];simpa [mul_comm] using hv
  rw[e,eval_zero]
 rw[s,eval_C] at r
 rw[s] at actual
 have nz:(d.D.gj 0).derivative.eval c≠0:=by
  intro eq
  obtain ⟨W,hw⟩:=witness d i T sz
  apply hw
  rw[s,eq,zero_mul,add_zero]
  simpa [eq] using r
 rw[<-d.fitSet,d.fullFits]
 apply mul_left_cancel₀ nz
 exact add_left_cancel (actual.trans r.symm)
end Equiv
end LinearJet.Pencil.Reduced
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
open ube ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] Ndom
open ubQ.ub2.ugW (zcop zmap zapply)
variable {U:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix loss:ℕ}
namespace udI
noncomputable section
variable (a:udI D U P S r t u g ix loss)
theorem zUa (ct:ChartNative47 D):zGc D 0:=by
 have gl:∀j:Fin 3,D.gj j≠0->
  (D.gj j).natDegree+2*j.val*1048575<=N47.H D:=by
  intro j n
  have eq:(h D).coeff (2*j.val)=(D.gj j).map ι:=by
   rw[h,coeff_map,D.ukh]
   rfl
  have m:(h D).coeff (2*j.val)≠0:=eq.symm ▸ (map_ne_zero n (f:=ι))
  have lw:=ct.hw _ m
  rw[eq,natDegree_map] at lw
  exact lw
 have w:5242875<=D.W_F+1:=D.hWF_lo
 apply uAhO ct (by decide)
 ·have two:=gl 2 D.ucc
  change (D.gj 2).natDegree+4*1048575<=D.W_F-1048574 at two
  omega
 by_cases n:D.gj 1=0
 ·rw[n,natDegree_zero]
  omega
 have one:=gl 1 n
 change (D.gj 1).natDegree+2*1048575<=D.W_F-1048574 at one
 omega
theorem scalar (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree<=1048575)
 (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative/\D.f1.eval (P y)≠0)
 (fits:∀y∈U,1478981<=(uff D (P y) 1 1).card+loss):
 udI D U P (fun _=>1) 1 1 1 1 0 loss:=by
 refine ⟨one_ne_zero,one_ne_zero,one_ne_zero,one_ne_zero,one_dvd _,one_dvd _,
  isCoprime_one_left,isCoprime_one_left,by simp,by simp,by simp[u3g,isCoprime_one_left],one_dvd _,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·intro j hj
  exact ⟨one_ne_zero,le_rfl,isCoprime_one_left,isCoprime_one_left,isCoprime_one_left,isCoprime_one_left⟩
 ·exact fun _ _=>isCoprime_one_right
 ·simpa only [natDegree_one,add_zero] using deg
 ·intro j hj
  obtain ⟨e,n⟩:=graph j hj
  rw[one_mul,xgK,xqW,e,mul_comm (P j).derivative,CharTwo.add_self_eq_zero]
  exact ⟨rfl,n⟩
 ·exact fun j _=>⟨weI D (P j) (1*1),by simp,isCoprime_one_right⟩
 ·exact fun j _=>⟨weI D (P j) (1*1),by simp,isCoprime_one_right⟩
 ·simpa only [one_mul] using fits
 ·intro j hj k hk ne
  rw[mul_one,mul_one,<-CharTwo.sub_eq_add]
  exact ⟨sub_ne_zero.mpr (inj.ne hj hk ne),one_dvd _⟩
end
end udI
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
end UnitGroupOfFourthTangentCoeff47
section UnitFourthPoleTests48
section
namespace ProximityPrize.SubmissionBinaryLower.uht
open Polynomial ubi ubw ucq
section
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
local notation (priority:=high) "X" =>Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
section
private theorem uAPb {F:ContactPoly (Polynomial K)} {q h:ℕ}
 (hf:mixed q F<=h) (k:ℕ):WtLE 0 q 1 h (F.coeff k):=by
 intro a b l hc
 let p:=((F.coeff k).coeff b).coeff a
 have hcoeff:p.coeff l≠0:=hc
 have hp:p≠0:=fun e=>hcoeff (by simp[e])
 have lo:=le_natDegree_of_ne_zero hcoeff
 have hi:=(ujW q h F).mp hf k b a hp
 change p.natDegree+q*(b+k)<=_ at hi
 simp only[zero_mul,zero_add,one_mul];rw[Nat.mul_add] at hi;omega
def fibre (F:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (k:ℕ):K[X]:=
 ((uiq x y (F.coeff k)).coeff 0).coeff 0
private theorem seedW {P:BiPoly (Polynomial K)} {q h:ℕ} (x:K) (y:K[X])
 (hy:y.natDegree<=q) (hp:WtLE 0 q 1 h P) (i j:ℕ):
 (((uiq x y P).coeff j).coeff i).natDegree<=h:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro l hl
 by_contra hn
 have hh:=ut7.uw4 P x y q h hp hy i j l hn
 simp only[zero_mul,zero_add,one_mul] at hh
 omega
theorem zLd {F:ContactPoly (Polynomial K)} {q h:ℕ} (x:K) (y:K[X])
 (hy:y.natDegree<=q) (hf:mixed q F<=h) (k:ℕ):(fibre F x y k).natDegree<=h:=
 seedW x y hy (uAPb hf k) 0 0
variable {w W s q T H:ℕ}
end
section
variable {w W s q T H:ℕ}
abbrev Box (d cap:ℕ):=(Σ p:Fin d,Fin (p.val+1)) × Fin (cap+1)
theorem zGW (d cap:ℕ):Fintype.card (Box d cap)=d*(d+1)/2*(cap+1):=by
 rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma]
 congr 1
 simp only[Fintype.card_fin,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
  smul_eq_mul,mul_one]
 rw[Fin.sum_univ_eq_sum_range (fun i:ℕ=>i),Finset.sum_range_id]
 cases d
 ·decide
 rename_i n
 rw[Nat.add_sub_cancel]
 have h:(n+1)*(n+1+1)=(n+1)*n+2*(n+1):=by ring
 omega
end
end
end
section
open ucK uck ucz ubo ujb
open udC ukL ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
local notation (priority:=high) "X" =>Polynomial.X
open uda ucT.Weighted umc up3
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R]
end
section
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
local notation (priority:=high) "X" =>Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
section
open uda udC udH ucT.Weighted
end
section
open ucD
end
section
end
section
open ucn ucD
theorem zJ1 (x:K) (P:K[X]) (f:BiPoly K):
 ((shiftBi x (P.eval x) f).coeff 0).coeff 0=(f.eval P).eval x:=by
 let Q:=P.comp (C x+X)-C (P.eval x)
 have q:Q.eval 0=0:=by simp[Q,eval_comp]
 have r:=congrArg (fun p:K[X]=>p.eval 0) (Fz4 x (P.eval x) P f)
 change ((shiftBi x _ f).eval Q).eval 0=_ at r
 have b (R:BiPoly K):(R.eval Q).eval 0=(R.map (evalRingHom 0)).eval (Q.eval 0):=
  (Polynomial.eval_map_apply (f:=evalRingHom 0) (p:=R) Q).symm
 rw[b,q,<-coeff_zero_eq_eval_zero,
  coeff_map,coe_evalRingHom,<-coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero] at r
 exact r
open ucZ ucb ubY
open ubx (linePow udz)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "F" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
variable {u₀ u₁:I-> F} {q:ℕ} {g:Model u₀ u₁ q}
variable {z:F} {P:F[X]} {A:Finset I} (d:NativeAt g z P A)
private theorem FGZ:d.D.F.natDegree<=1:=by
 rw[d.contact]
 exact natDegree_map_le.trans g.slope.le
private theorem u8o:d.D.F=C d.D.f0+C d.D.f1*X:=by
 apply Polynomial.ext
 intro j
 rcases j with _|⟨j⟩
 ·simp[ubN.f0,ubN.f1]
 rcases j with _|⟨j⟩
 ·simp[ubN.f0,ubN.f1,coeff_mul_X]
 rw[coeff_eq_zero_of_natDegree_lt ((FGZ d).trans_lt (by omega))]
 simp[coeff_mul_X]
set_option maxHeartbeats 270000 in
include d in
theorem wxi (i:I) (hk:g.k i=0) (hit:i∈A):
 (fibre g.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0:=by
 let x:=BinaryIRSProfile.domain i
 have fit:d.D.P.eval x=d.D.y i:=(d.fullFits i).mp (d.fitSet.symm ▸ hit)
 have fity:(linePow u₀ u₁ q i).eval z=d.D.y i:=by rw[udz,d.received]
 unfold fibre
 rw[<-zxY,xR0,<-d.contact,fity]
 rw[<-ubN.f1]
 intro hn
 rw[<-fit,zJ1] at hn
 have hv:=d.D.hFvan
 rw[<-ubN.F] at hv
 rw[u8o d] at hv
 simp only[evalContact,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
  eval_add,eval_mul,eval_C,eval_X,Polynomial.coe_evalRingHom] at hv
 have fz:=congrArg (fun p:F[X]=>p.eval x) hv
 rw[eval_add,eval_mul,hn,zero_mul,add_zero,eval_zero] at fz
 apply d.exactOrder i
 rw[d.orders,hk]
 apply uAix (k:=0) x (d.D.y i) d.D.f_coord d.D.f0 d.D.f1 (by simpa only [ubN.F] using u8o d)
 ·intro j k jk
  rw[show j=0 by omega,show k=0 by omega,<-fit,zJ1]
  exact fz
 ·intro j k jk
  rw[show j=0 by omega,show k=0 by omega,<-fit,zJ1]
  exact hn
end
end
end
end ProximityPrize.SubmissionBinaryLower.uht
end
namespace ProximityPrize.SubmissionBinaryLower.ub7
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 5200
local notation (priority:=high) "X" =>Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
section
structure Graph (K:Type) [Field K] (q d:ℕ) where
 A:K[X]
 B:K[X]
 S:Finset K
 hq:q=1\/q=2
 hd:0< d
 ad:A.natDegree<=d
 bd:B.natDegree<=d
 da:A.derivative=0
 db:B.derivative=0
 rd: ∀z∈S,(A+C (z^q)*B).natDegree=d
 pr: ∀z∈S,IsCoprime (A+C (z^q)*B) B
 cp: ∀z∈S,∀y∈S,z≠y->IsCoprime (A+C (z^q)*B) (A+C (y^q)*B)
namespace Graph
variable {q d:ℕ} (g:Graph K q d)
def r (z:K):=g.A+C (z^q)*g.B
theorem dr (z:K):(g.r z).derivative=0:=by
 rw[r,derivative_add,derivative_C_mul,g.da,g.db,mul_zero,add_zero]
theorem nz (z:K) (hz:z∈g.S):g.r z≠0:=by
 have hh:0<(g.r z).natDegree:=(g.rd z hz).symm ▸ g.hd
 exact fun e=>by simp[e] at hh
theorem zvR (P:K[X]) (pd:P.natDegree< g.S.card*d)
 (div:∀z∈g.S,g.r z∣P):P=0:=by
 by_contra pn
 have dvd:(∏z∈g.S,g.r z)∣P:=by
  apply Finset.prod_dvd_of_coprime _ div
  exact fun z hz y hy e=>g.cp z hz y hy e
 have cap:=natDegree_le_of_dvd dvd pn
 rw[natDegree_prod _ _ g.nz] at cap
 have size:=(Finset.sum_le_sum (s:=g.S)
  (f:=fun _=>d) (g:=fun z=>(g.r z).natDegree) (fun z hz=>(g.rd z hz).symm.le)).trans cap
 simp only[Finset.sum_const,nsmul_eq_mul] at size
 exact pd.not_ge size
theorem uCTC (P Q:K[X]) {e:ℕ} (size:d+2*e< g.S.card*d)
 (pd:P.natDegree<=e) (qd:Q.natDegree<=e) (q1:q=1->Q=0)
 (div:∀z∈g.S,g.r z∣P+C z*Q):P=0/\Q=0:=by
 have red (qq:Q=0):P=0/\Q=0:=by
  refine ⟨g.zvR _ (by omega) ?_,qq⟩
  exact fun z hz=>by simpa [qq] using div z hz
 rcases g.hq with h|h
 ·exact red (q1 h)
 let W:=g.B*P^2+g.A*Q^2
 have ident (z:K):W-g.r z*Q^2=g.B*(P+C z*Q)^2:=by
  unfold W r
  rw[show z^q=z^2 by rw[h],map_pow,add_pow_char _ _ 2,mul_pow]
  linear_combination -(g.B*(C z)^2*Q^2)*(CharTwo.two_eq_zero (R:=K[X]))
 have hy:W=0:=by
  apply g.zvR
  ·apply lt_of_le_of_lt _ size
   unfold W
   refine natDegree_add_le_of_degree_le ?_ ?_
   ·apply natDegree_mul_le.trans
    rw[natDegree_pow]
    have:=g.bd
    omega
   ·apply natDegree_mul_le.trans
    rw[natDegree_pow]
    have:=g.ad
    omega
  intro z hz
  rw[<-sub_add_cancel W (g.r z*Q^2),ident]
  exact dvd_add (dvd_mul_of_dvd_right (dvd_pow (div z hz) (by decide:2≠0)) _) (dvd_mul_right _ _)
 have V:Q^2=0:=by
  apply g.zvR
  ·rw[natDegree_pow]
   omega
  intro z hz
  have H:=ident z
  rw[hy,zero_sub,CharTwo.neg_eq] at H
  have dv:g.r z^2∣g.r z*Q^2:=by
   rw[H]
   exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (div z hz) 2) _
  rw[sq] at dv
  exact (mul_dvd_mul_iff_left (g.nz z hz)).mp dv
 exact red (eq_zero_of_pow_eq_zero V)
end Graph
end
namespace Graph
variable {q d:ℕ} (g:Graph K q d)
section
theorem swap_coeff (P:K[X][X]) (i j:ℕ):
 ((Bivariate.swap P).coeff i).coeff j=(P.coeff j).coeff i:=by
 induction P using Polynomial.induction_on' with
 | add p r hp hr=>simp only[map_add,coeff_add,hp,hr]
 | monomial n p=>
  induction p using Polynomial.induction_on' with
  | add p r hp hr=>simp only[map_add,coeff_add,hp,hr]
  | monomial m a=>
   rw[Bivariate.swap_monomial_monomial]
   by_cases h:n=j<;>by_cases k:m=i<;>simp[coeff_monomial,h,k,eq_comm]
theorem xbd (P:K[X][X]) (D:ℕ) (H:∀i,(P.coeff i).natDegree<=D):
 (Bivariate.swap P).natDegree<=D:=by
 rw[natDegree_le_iff_coeff_eq_zero]
 intro i hi
 ext j
 rw[swap_coeff,coeff_zero,coeff_eq_zero_of_natDegree_lt ((H j).trans_lt hi)]
theorem xnD (P:K[X][X]) (z:K):
 P.map (evalRingHom z)=(Bivariate.swap P).eval (C z):=by
 induction P using Polynomial.induction_on' with
 | add p r hp hr=>simp only[map_add,Polynomial.map_add,eval_add,hp,hr]
 | monomial n p=>
  induction p using Polynomial.induction_on' with
  | add p r hp hr=>simp only[map_add,Polynomial.map_add,eval_add,hp,hr]
  | monomial m a=>
   rw[Bivariate.swap_monomial_monomial]
   rw[Polynomial.map_monomial,Polynomial.coe_evalRingHom,eval_monomial,eval_monomial,
    <- C_mul_X_pow_eq_monomial,<- C_mul_X_pow_eq_monomial,map_mul,map_pow]
   ring
def tile (D j k:ℕ):K[X]:=
 (k.choose j:K[X])*g.A^(k-j)*g.B^(D-k)
def jet (D j u:ℕ):K[X][X] →ₗ[K] K[X] where
 toFun P:=∑k∈Finset.range (D+1),(Bivariate.swap P).coeff (q*k+u)*g.tile D j k
 map_add' P Q:=by simp only[map_add,coeff_add,add_mul,Finset.sum_add_distrib]
 map_smul' c P:=by
  simp only[map_smul,Polynomial.coeff_smul,RingHom.id_apply,Finset.smul_sum,smul_mul_assoc]
theorem zhJ (D j u m:ℕ) (P:K[X][X]) (hd:P.natDegree<=m):
 (g.jet D j u P).natDegree<=m+(D-j)*d:=by
 change (∑k∈Finset.range (D+1),(Bivariate.swap P).coeff (q*k+u)*g.tile D j k).natDegree<=_
 apply natDegree_sum_le_of_forall_le
 intro k hk
 replace hk:=Finset.mem_range.mp hk
 by_cases hj:k< j
 ·simp[tile,Nat.choose_eq_zero_of_lt hj]
 refine natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
 ·rw[natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw[swap_coeff,coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi),coeff_zero]
 unfold tile
 rw[show D-j=(k-j)+(D-k) by omega,add_mul]
 refine natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
 ·refine natDegree_mul_le.trans ?_
  rw[natDegree_natCast,natDegree_pow,zero_add]
  exact Nat.mul_le_mul_left _ g.ad
 ·rw[natDegree_pow]
  exact Nat.mul_le_mul_left _ g.bd
theorem jIG (D j u:ℕ) (P:K[X][X]) (r:K[X])
 (hh:r.map C∣P):r∣g.jet D j u P:=by
 obtain ⟨Q,rfl⟩:=hh
 change r∣∑k∈Finset.range (D+1),(Bivariate.swap (r.map C*Q)).coeff (q*k+u)*g.tile D j k
 apply Finset.dvd_sum
 intro k hk
 rw[map_mul,Bivariate.swap_map_C,coeff_C_mul]
 exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
end
section
theorem uDCO (n q:ℕ) (f:ℕ->K[X]):
 ∑i∈Finset.range (q*n),f i=
  ∑k∈Finset.range n,∑u∈Finset.range q,f (q*k+u):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Nat.mul_succ,Finset.sum_range_add,Finset.sum_range_succ,ih]
theorem uDi2 (D k:ℕ) (hk:k<=D) (z:K):
 ∑j∈Finset.range (D+1),g.tile D j k*g.r z^j=g.B^D*C z^(q*k):=by
 have sub:Finset.range (k+1) ⊆ Finset.range (D+1):=Finset.range_mono (by omega)
 rw[<-Finset.sum_subset sub (fun j _ hj=>by
  simp only[Finset.mem_range,not_lt] at hj
  simp[tile,Nat.choose_eq_zero_of_lt (by omega:k< j)])]
 have H:g.r z+g.A=C z^q*g.B:=by
  unfold r
  rw[add_comm,<-add_assoc,CharTwo.add_self_eq_zero,zero_add,map_pow]
 calc
  _=(g.r z+g.A)^k*g.B^(D-k):=by
   rw[add_pow,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro j _
   unfold tile
   ring
  _=_:=by
   rw[H,mul_pow,<-pow_mul,mul_assoc,<-pow_add,Nat.add_sub_of_le hk,mul_comm]
def layer (D j:ℕ) (P:K[X][X]) (z:K):=
 ∑u∈Finset.range q,g.jet D j u P*C z^u
theorem uCR9 (D:ℕ) (P:K[X][X]) (hP:∀i,(P.coeff i).natDegree<=q*D) (z:K):
 g.B^D*P.map (evalRingHom z)=
  ∑j∈Finset.range (D+1),g.layer D j P z*g.r z^j:=by
 have qp:0< q:=by rcases g.hq with h|h<;>omega
 have hd:(Bivariate.swap P).natDegree< q*(D+1):=by
  rw[Nat.mul_succ]
  exact (xbd P _ hP).trans_lt (by omega)
 rw[xnD,eval_eq_sum_range' hd,uDCO]
 simp only[Finset.mul_sum,pow_add,layer,jet,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_mul]
 conv_rhs=>
  arg 2
  ext j
  rw[Finset.sum_comm]
 conv_rhs=>rw[Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro k hk
 replace hk:=Finset.mem_range.mp hk
 rw[Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro u _
 calc
  _=(Bivariate.swap P).coeff (q*k+u)*C z^u*
   (∑j∈Finset.range (D+1),g.tile D j k*g.r z^j):=by
   rw[g.uDi2 D k (by omega)]
   ring
  _=_:=by
   rw[Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro j _
   ring
end
section
theorem range_zero (E:ℕ->K[X]) {m:ℕ} (size:d+2*m< g.S.card*d)
 (ed:∀u< q,(E u).natDegree<=m)
 (div:∀z∈g.S,g.r z∣∑u∈Finset.range q,E u*C z^u):
 ∀u< q,E u=0:=by
 rcases g.hq with h|h
 ·have eq:E 0=0:=by
   apply g.zvR
   ·have:=ed 0 (by omega)
    omega
   intro z hz
   simpa only [h,Finset.sum_range_one,pow_zero,mul_one] using div z hz
  intro u hu
  rwa [show u=0 by omega]
 have e:=g.uCTC (E 0) (E 1) size (ed 0 (by omega)) (ed 1 (by omega)) (by omega)
  (fun z hz=>by simpa only [h,Finset.sum_range_succ,Finset.sum_range_zero,
   zero_add,pow_zero,pow_one,mul_one,mul_comm (E 1)] using div z hz)
 intro u hu
 rcases (show u=0\/u=1 by omega) with rfl|rfl
 ·exact e.1
 ·exact e.2
theorem zTa (D j:ℕ) (P:K[X][X]) (hP:∀i,(P.coeff i).natDegree<=q*D)
 (hd:j<=D) (zero:∀k< j,∀u< q,g.jet D k u P=0) (z:K):
 ∃R:K[X],g.B^D*P.map (evalRingHom z)=
  g.r z^j*(g.layer D j P z)+g.r z^(j+1)*R:=by
 rw[g.uCR9 D P hP z]
 let a:=fun k:ℕ=>g.layer D k P z*g.r z^k
 have ss:Finset.range (j+1) ⊆ Finset.range (D+1):=Finset.range_mono (by omega)
 have dvd:g.r z^(j+1)∣∑k∈Finset.range (D+1)\Finset.range (j+1),a k:=by
  refine Finset.dvd_sum fun k hk=> ?_
  have h:=(Finset.mem_sdiff.mp hk).2
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (Nat.le_of_not_gt (fun e=>h (Finset.mem_range.mpr e)))) _
 obtain ⟨R,eq⟩:=dvd
 refine ⟨R,?_⟩
 change (∑k∈Finset.range (D+1),a k)=_
 rw[<- Finset.sum_sdiff ss,eq,Finset.sum_range_succ]
 have h: ∑k∈Finset.range j,a k=0:=by
  refine Finset.sum_eq_zero fun k hk=> ?_
  have hh:g.layer D k P z=0:=by
   refine Finset.sum_eq_zero fun u hu=> ?_
   rw[zero k (Finset.mem_range.mp hk) u (Finset.mem_range.mp hu),zero_mul]
  exact mul_eq_zero_of_left hh _
 rw[h,zero_add,add_comm]
 unfold a
 rw[mul_comm (g.layer D j P z)]
theorem jet_zero (D j m:ℕ) (P:K[X][X]) (hP:∀i,(P.coeff i).natDegree<=q*D)
 (pm:P.natDegree<=m) (size:d+2*(m+D*d)< g.S.card*d) (hd:j<=D)
 (div:∀z∈g.S,g.r z^(j+1)∣P.map (evalRingHom z)):
 ∀u< q,g.jet D j u P=0:=by
 induction j using Nat.strong_induction_on with
 | ind j ih=>
  refine g.range_zero (fun u=>g.jet D j u P) size ?_ ?_
  ·intro u _
   exact (g.zhJ D j u m P pm).trans (Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.sub_le _ _)) _)
  intro z hz
  have H:=g.zTa D j P hP hd (fun k hk=>
   ih k hk (by omega) (fun y hy=>(pow_dvd_pow _ (by omega:k+1<=j+1)).trans (div y hy))) z
  obtain ⟨R,eq⟩:=H
  have dh:=dvd_mul_of_dvd_right (div z hz) (g.B^D)
  rw[eq] at dh
  have e:=(dvd_add_left (dvd_mul_right _ _)).mp dh
  rw[pow_succ] at e
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (g.nz z hz))).mp e
end
section
theorem qyq (D j m:ℕ) (P:K[X][X]) (hP:∀i,(P.coeff i).natDegree<=q*D)
 (pm:P.natDegree<=m) (size:d+2*(m+D*d)< g.S.card*d) (hd:j<=D)
 (div:∀z∈g.S,g.r z^j∣P.map (evalRingHom z)) (z:K):
 ∃R:K[X],g.B^D*P.map (evalRingHom z)=
  g.r z^j*(g.layer D j P z)+g.r z^(j+1)*R:=
 g.zTa D j P hP hd (fun k hk=>
  g.jet_zero D k m P hP pm size (by omega)
   (fun y hy=>(pow_dvd_pow _ (by omega:k+1<=j)).trans (div y hy))) z
theorem xwy (D j m:ℕ) (P:K[X][X]) (hP:∀i,(P.coeff i).natDegree<=q*D)
 (pm:P.natDegree<=m) (a:K[X]) (size:d+2*(a.natDegree+(m+D*d))< g.S.card*d) (hd:j<=D)
 (div:∀z∈g.S,g.r z^j∣P.map (evalRingHom z))
 (ddiv:∀z∈g.S,g.r z^(j+1)∣(a*P.map (evalRingHom z)).derivative):
 ∀u< q,(a*g.jet D j u P).derivative=0:=by
 refine g.range_zero (fun u=>(a*g.jet D j u P).derivative) size ?_ ?_
 ·intro u _
  refine (natDegree_derivative_le _).trans (Nat.sub_le _ _ |>.trans
   (natDegree_mul_le.trans (Nat.add_le_add (le_refl _) ?_)))
  exact (g.zhJ D j u m P pm).trans (Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.sub_le _ _)) _)
 intro z hz
 obtain ⟨R,eq⟩:=g.qyq D j m P hP pm (by omega) hd div z
 have H:g.B^D*(a*P.map (evalRingHom z))=
  g.r z^j*(a*g.layer D j P z)+g.r z^(j+1)*(a*R):=by
  linear_combination a*eq
 apply_fun derivative at H
 rw[derivative_mul,derivative_pow,g.db,mul_zero,zero_mul,zero_add,derivative_add,
  derivative_mul (f:=g.r z^j),derivative_pow,g.dr,mul_zero,zero_mul,zero_add,
  derivative_mul (f:=g.r z^(j+1)),derivative_pow,g.dr,mul_zero,zero_mul,zero_add] at H
 have dh:=dvd_mul_of_dvd_right (ddiv z hz) (g.B^D)
 rw[H] at dh
 have e:=(dvd_add_left (dvd_mul_right _ _)).mp dh
 rw[pow_succ] at e
 have e':=(mul_dvd_mul_iff_left (pow_ne_zero _ (g.nz z hz))).mp e
 have h:(a*g.layer D j P z).derivative=
  ∑u∈Finset.range q,(a*g.jet D j u P).derivative*C z^u:=by
  rw[layer,Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw[<-mul_assoc,derivative_mul,<-map_pow,derivative_C,mul_zero,add_zero]
 rwa [h] at e'
theorem qbr (D j m:ℕ) (P:K[X][X]) (hP:∀i,(P.coeff i).natDegree<=q*D)
 (pm:P.natDegree<=m) (size:d+2*(m+D*d)< g.S.card*d) (hd:j<=D)
 (div:∀z∈g.S,g.r z^j∣P.map (evalRingHom z)) (zero:∀u< q,g.jet D j u P=0):
 ∀z∈g.S,g.r z^(j+1)∣P.map (evalRingHom z):=by
 intro z hz
 obtain ⟨R,eq⟩:=g.qyq D j m P hP pm size hd div z
 have e:g.layer D j P z=0:=by
  refine Finset.sum_eq_zero fun u hu=> ?_
  rw[zero u (Finset.mem_range.mp hu),zero_mul]
 rw[e,mul_zero,zero_add] at eq
 have cp:IsCoprime (g.r z^(j+1)) (g.B^D):=(g.pr z hz).pow_left.pow_right
 exact cp.dvd_of_dvd_mul_left ⟨R,eq⟩
end
end Graph
section
theorem qZb (a L P:K[X]) (flat:(a*P).derivative=0)
 (div:L∣P) (E:Finset K) (pr:∀x∈E,(a*L).eval x≠0)
 (size:P.natDegree< L.natDegree+2*E.card) (zero:∀x∈E,P.eval x=0):
 P=0:=by
 obtain ⟨Q,rfl⟩:=div
 by_contra pn
 have ln:=left_ne_zero_of_mul pn
 have qn:=right_ne_zero_of_mul pn
 rw[natDegree_mul ln qn] at size
 have dvd (x:K) (hx:x∈E):(X-C x)^2∣Q:=by
  have ap:=pr x hx
  have lp:=right_ne_zero_of_mul (show a.eval x*L.eval x≠0 by rwa [<-eval_mul])
  have qz:X-C x∣Q:=by
   apply dvd_iff_isRoot.mpr
   exact (mul_eq_zero.mp (show L.eval x*Q.eval x=0 by rw[<-eval_mul,zero x hx])).resolve_left lp
  obtain ⟨R,rfl⟩:=qz
  rw[sq]
  apply mul_dvd_mul (dvd_refl _)
  apply dvd_iff_isRoot.mpr
  rw[<-mul_assoc,derivative_mul,derivative_mul (f:=X-C x),derivative_sub,derivative_X,derivative_C] at flat
  have h:=congrArg (eval x) flat
  simp only[eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,mul_zero,zero_mul,zero_add,eval_zero,
   eval_one,sub_zero,one_mul,add_zero] at h
  rw[eval_mul] at ap
  exact (mul_eq_zero.mp h).resolve_left ap
 have dvs:(∏x∈E,(X-C x)^2)∣Q:=by
  refine Finset.prod_dvd_of_coprime ?_ dvd
  intro x _ y _ h
  exact (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h))).pow
 have cap:=natDegree_le_of_dvd dvs qn
 rw[Finset.prod_pow,natDegree_pow,natDegree_prod _ _ (fun x _=>X_sub_C_ne_zero x)] at cap
 simp only[natDegree_X_sub_C,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at cap
 omega
theorem qGU [Fintype K] (a L:K[X]) (nz:a*L≠0) (n:ℕ)
 (room:(a*L).natDegree+n<=Fintype.card K):
 ∃T:K[X] →ₗ[K] (Fin n->K),∀P:K[X],(a*P).derivative=0->L∣P->
  P.natDegree< L.natDegree+2*n->T P=0->P=0:=by
 let S:=(a*L).roots.toFinset
 have size:S.card<=(a*L).natDegree:=
  (Multiset.toFinset_card_le _).trans (card_roots' _)
 have size':n<=(Finset.univ\S).card:=by
  have e:=Finset.card_le_card_sdiff_add_card (s:=Finset.univ) (t:=S)
  rw[Finset.card_univ] at e
  omega
 obtain ⟨E,ss,ec⟩:=Finset.exists_subset_card_eq size'
 have pr: ∀x∈E,(a*L).eval x≠0:=
  fun x hx e=>(Finset.mem_sdiff.mp (ss hx)).2
   (Multiset.mem_toFinset.mpr ((mem_roots nz).mpr e))
 let J:=Finset.equivFinOfCardEq ec
 refine ⟨LinearMap.pi (fun i:Fin n=>(aeval (J.symm i).val).toLinearMap),?_⟩
 intro P flat div pd eq
 apply qZb a L P flat div E pr (by rwa [ec])
 intro x hx
 have h:=congrFun eq (J ⟨x,hx⟩)
 change aeval (J.symm (J ⟨x,hx⟩)).val P=0 at h
 rw[J.symm_apply_apply,coe_aeval_eq_eval] at h
 exact h
end
namespace Graph
variable {q d:ℕ} (g:Graph K q d)
theorem uCRB (D j m:ℕ) (P Q:K[X][X]) (L:K[X])
 (hP:∀i,(P.coeff i).natDegree<=q*D) (hQ:∀i,(Q.coeff i).natDegree<=q*D)
 (pm:P.natDegree<=m) (qm:Q.natDegree<=m)
 (size:d+2*(m+D*d)< g.S.card*d) (hd:j<=D)
 (div:∀z∈g.S,g.r z^(j+1)∣P.map (evalRingHom z)-Q.map (evalRingHom z))
 (clip:L.map C∣Q):
 ∀u< q,L∣g.jet D j u P:=by
 intro u hu
 have E:=g.jet_zero D j m (P-Q) (fun i=>by
  rw[coeff_sub]
  exact (natDegree_sub_le _ _).trans (max_le (hP i) (hQ i)))
  ((natDegree_sub_le _ _).trans (max_le pm qm)) size hd
  (fun z hz=>by rw[Polynomial.map_sub];exact div z hz) u hu
 rw[map_sub,sub_eq_zero] at E
 rw[E]
 exact g.jIG D j u Q L clip
theorem qJA [Fintype K] (D j m n:ℕ) (a L:K[X])
 (nz:a*L≠0) (room:(a*L).natDegree+n<=Fintype.card K)
 (size:d+2*(a.natDegree+(m+D*d))< g.S.card*d) (hd:j<=D)
 (capacity:m+(D-j)*d< L.natDegree+2*n):
 ∃T:K[X][X] →ₗ[K] (Fin q×Fin n->K),∀P:K[X][X],
  (∀i,(P.coeff i).natDegree<=q*D)->P.natDegree<=m->
  (∀z∈g.S,g.r z^j∣P.map (evalRingHom z))->
  (∀z∈g.S,g.r z^(j+1)∣(a*P.map (evalRingHom z)).derivative)->
  (∀u< q,L∣g.jet D j u P)->
  T P=0->∀z∈g.S,g.r z^(j+1)∣P.map (evalRingHom z):=by
 obtain ⟨W,test⟩:=qGU a L nz n room
 refine ⟨LinearMap.pi (fun i:Fin q×Fin n=>
  (LinearMap.proj i.2).comp (W.comp (g.jet D j i.1))),?_⟩
 intro P hP pm div ddiv clip zero
 have flat:=g.xwy D j m P hP pm a size hd div ddiv
 refine g.qbr D j m P hP pm (by omega) hd div ?_
 intro u hu
 refine test _ (flat u hu) (clip u hu)
  ((g.zhJ D j u m P pm).trans_lt capacity) ?_
 ext i
 exact congrFun zero (⟨u,hu⟩,i)
end Graph
end
end ProximityPrize.SubmissionBinaryLower.ub7
end UnitFourthPoleTests48
section UnitFourthPoleMixed48
namespace ProximityPrize.SubmissionBinaryLower.ub7
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 5200
local notation (priority:=high) "X" =>Polynomial.X
section
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
theorem xBs (A P R:K[X][X]) (r:K[X]) (k:ℕ)
 (cop:IsCoprime A.leadingCoeff r) (cap:k< A.natDegree)
 (md:C r∣P-A*R) (high:∀i,k < i->r∣P.coeff i):
 C r∣P:=by
 let I:=Ideal.span {r}
 let φ:=Ideal.Quotient.mk I
 have rhs (x:K[X]):φ x=0↔r∣x:=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
 have low:(P.map φ).natDegree<=k:=by
  refine natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => ?_)
  rw[coeff_map]
  exact (rhs _).mpr (high i hi)
 have ep:P.map φ=A.map φ*R.map φ:=by
  obtain ⟨U,e⟩:=md
  have H:=congrArg (fun Q =>Polynomial.map φ Q) e
  simp only[Polynomial.map_sub,Polynomial.map_mul,map_C,(rhs r).mpr (dvd_refl _),map_zero,zero_mul] at H
  exact sub_eq_zero.mp H
 have target:P.map φ=0:=by
  by_contra pn
  haveI:Nontrivial (K[X] ⧸ I):=by
   by_contra! h
   exact pn (Subsingleton.elim _ _)
  have rn:R.map φ≠0:=by
   intro e
   exact pn (by rw[ep,e,mul_zero])
  have unit:IsUnit (φ A.leadingCoeff):=(cop.map φ).isUnit_of_dvd
   (by rw[(rhs r).mpr (dvd_refl _)];exact dvd_zero _)
  have lc:(A.map φ).leadingCoeff*(R.map φ).leadingCoeff ≠0:=by
   rw[leadingCoeff_map_of_leadingCoeff_ne_zero _ unit.ne_zero]
   exact fun e =>leadingCoeff_ne_zero.mpr rn (unit.mul_left_cancel (e.trans (mul_zero _).symm))
  rw[ep,natDegree_mul' lc,natDegree_map_of_leadingCoeff_ne_zero φ unit.ne_zero] at low
  omega
 apply (C_dvd_iff_dvd_coeff _ _).mpr
 intro i
 rw[<-rhs,<-coeff_map,target,coeff_zero]
theorem XdT {R:Type} [CommRing R] (P:R[X]) (z r:R) (k:ℕ)
 (high:∀i,k < i->r∣P.coeff i):
 r∣(taylor z P).coeff k-P.coeff k:=by
 have rep (n:ℕ) (a:R):
  r∣(taylor z (monomial n a)).coeff k-(monomial n a).coeff k\/k< n:=by
  by_cases h:k< n
  ·exact Or.inr h
  left
  rw[taylor_coeff,hasseDeriv_monomial,eval_monomial,coeff_monomial]
  by_cases en:n=k
  ·simp[en]
  ·simp[en,Nat.choose_eq_zero_of_lt (by omega:n< k)]
 conv_rhs =>rw[P.as_sum_range_C_mul_X_pow]
 simp only[map_sum,udi,<-Finset.sum_sub_distrib]
 apply Finset.dvd_sum
 intro i hi
 rw[C_mul_X_pow_eq_monomial]
 rcases rep i (P.coeff i) with h|h
 ·exact h
 rw[taylor_coeff,hasseDeriv_monomial,eval_monomial,coeff_monomial,Finsupp.single_eq_of_ne (by omega:k≠i),sub_zero]
 exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (high i h) _) _
end
end
section
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
def zOJ {A:Type} [CommRing A] (a b p:A):=∃u:A,a∣p-b*u
namespace zOJ
variable {A:Type} [CommRing A] {a b p:A}
theorem sum {ι:Type} (s:Finset ι) (f:ι->A)
 (h:∀i∈s,zOJ a b (f i)):zOJ a b (∑i∈s,f i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>exact ⟨0,by simp⟩
 | @insert i s hi ih=>
  obtain ⟨u,hu⟩:=h i (by simp)
  obtain ⟨v,hv⟩:=ih (fun j hj=>h j (by simp[hj]))
  refine ⟨u+v,?_⟩
  rw[Finset.sum_insert hi,mul_add,add_sub_add_comm]
  exact dvd_add hu hv
theorem either (h:a∣p\/b∣p):zOJ a b p:=by
 rcases h with d|⟨u,h⟩
 ·exact ⟨0,by simpa using d⟩
 exact ⟨u,by rw[h,sub_self];exact dvd_zero _⟩
theorem power (r H J L W:A) (i s j:ℕ) (hi:i<=s):
 zOJ (r^(4*s+j)) (H^(s+1-j)) (W*(r^4*(r*J+H*L))^i*(r^4*H)^(s-i)):=by
 rw[mul_pow,mul_pow,add_pow,Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
 apply sum
 intro k hk
 replace hk:=Finset.mem_range.mp hk
 rw[mul_pow r J,mul_pow H L,<-pow_mul,<-pow_mul]
 apply either
 by_cases e:j<=k
 ·left
  have d:r^(4*s+j)∣r^(4*i)*r^k*r^(4*(s-i)):=by
   rw[<-pow_add,<-pow_add]
   exact pow_dvd_pow _ (by omega)
  apply d.trans
  exact ⟨W*J^k*H^(i-k)*L^(i-k)*(i.choose k:A)*H^(s-i),by ring⟩
 right
 have d:H^(s+1-j)∣H^(i-k)*H^(s-i):=by
  rw[<-pow_add]
  exact pow_dvd_pow _ (by omega)
 apply d.trans
 exact ⟨W*r^(4*i)*r^k*J^k*L^(i-k)*(i.choose k:A)*r^(4*(s-i)),by ring⟩
end zOJ
def pull (μ r:K[X]) (P:K[X][X]):=(taylor μ P).comp (C r*X)
structure Cone (s:ℕ) (μ r:K[X]) (H Q:K[X][X]):Prop where
 rn:r≠0
 cop:IsCoprime H.leadingCoeff r
 deg:H.natDegree=4
 base:C (r^(4*s))∣pull μ r Q
 all: ∀j:ℕ,zOJ (C (r^(4*s+j))) (H^(s+1-j)) (pull μ r Q)
theorem qNw (s:ℕ) (μ r:K[X]) (H J L:K[X][X]) (F G:K[X][X][X])
 (rn:r≠0) (cop:IsCoprime H.leadingCoeff r) (deg:H.natDegree=4)
 (h:pull μ r (F.coeff 1)=C r^4*H)
 (f:pull μ r (F.coeff 0)=C r^4*(C r*J+H*L)):
 Cone s μ r H (F.resultant G 1 s):=by
 have hom:pull μ r=fun P:K[X][X]=>compRingHom (C r*X) (compRingHom (X+C μ) P):=by
  funext P
  simp[pull,taylor_apply]
 refine ⟨rn,cop,deg,?_,fun j=> ?_⟩
 ·rw[unr,hom,map_pow]
  simp only[map_sum,map_mul,map_pow]
  apply Finset.dvd_sum
  intro i hi
  replace hi:=Finset.mem_range.mp hi
  change C r^(4*s)∣pull μ r (G.coeff i)*(pull μ r (F.coeff 0))^i*(pull μ r (F.coeff 1))^(s-i)
  rw[h,f,mul_pow,mul_pow,<-pow_mul,<-pow_mul]
  have eq:C r^(4*s)=C r^(4*i)*C r^(4*(s-i)):=by rw[<-pow_add];congr 1;omega
  rw[eq]
  exact mul_dvd_mul (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_right _ _)
 rw[unr,hom,map_pow]
 simp only[map_sum,map_mul,map_pow]
 apply zOJ.sum
 intro i hi
 change zOJ _ _ (pull μ r (G.coeff i)*(pull μ r (F.coeff 0))^i*(pull μ r (F.coeff 1))^(s-i))
 rw[h,f]
 exact zOJ.power _ _ _ _ _ _ _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
end
end
section
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
section
def free (s a k:ℕ):=min (5*a) ((5*(4*s-k)+3)/4)
namespace Cone
variable {s:ℕ} {μ r:K[X]} {H Q:K[X][X]} (c:Cone s μ r H Q)
include c
theorem improve (j k p:ℕ) (cap:k<4*(s+1-j)) (room:4*s+j<=p+k+1)
 (hi:∀i,k < i->r^p∣Q.coeff i):
 C (r^(4*s+j))∣pull μ r Q:=by
 obtain ⟨U,hu⟩:=c.all j
 apply xBs (H^(s+1-j)) _ U _ k _ _ hu
 ·intro i e
  unfold pull
  rw[comp_C_mul_X_coeff]
  have h:=XdT Q μ (r^p) i (fun n hn=>hi n (by omega))
  have v:=(dvd_sub_left (hi i e)).mp h
  exact (pow_dvd_pow _ (by omega:4*s+j<=p+i)).trans (by
   rw[pow_add]
   exact mul_dvd_mul v (dvd_refl _))
 ·rw[leadingCoeff_pow]
  exact c.cop.pow
 ·rw[natDegree_pow,c.deg,mul_comm]
  exact cap
theorem initial (a k:ℕ) (hi:∀i,k < i->r^(5*a)∣Q.coeff i):
 r^(free s a k)∣Q.coeff k:=by
 by_cases hk:4*s<=k
 ·simp[free,Nat.sub_eq_zero_of_le hk]
 let p:=free s a k
 let j:=p+k-4*s
 have cap:k<4*(s+1-j):=by unfold j p free;omega
 have big:C (r^(4*s+j))∣pull μ r Q:=by
  by_cases v:5*a+k<4*s
  ·have h:j=0:=by unfold j p free;omega
   rw[h,add_zero]
   exact c.base
  exact c.improve j k (5*a) cap (by unfold j p free;omega) hi
 have dvd:=(C_dvd_iff_dvd_coeff _ _).mp big k
 unfold pull at dvd
 rw[comp_C_mul_X_coeff] at dvd
 have e:r^p*r^k∣(taylor μ Q).coeff k*r^k:=by
  rw[<-pow_add]
  exact (pow_dvd_pow _ (by unfold j;omega:p+k<=4*s+j)).trans dvd
 have t:=(mul_dvd_mul_iff_right (pow_ne_zero _ c.rn)).mp e
 have u:=XdT Q μ (r^p) k (fun i h=>(pow_dvd_pow _
  (show p<=5*a from min_le_left _ _)).trans (hi i h))
 exact (dvd_sub_right t).mp u
theorem deep (a:ℕ) (ha:a<=s) (all:∀i,r^(5*a)∣Q.coeff i):
 C (r^(4*s+a))∣pull μ r Q:=
 c.improve a (4*(s-a)) (5*a) (by omega) (by omega) (fun i _=>all i)
end Cone
end
namespace Cone
variable {s:ℕ} {μ r:K[X]} {H Q:K[X][X]} (c:Cone s μ r H Q)
include c
theorem xeG (a:ℕ) (ha:a<=s) (all:∀i,r^(5*a)∣Q.coeff i)
 (P b:K[X]) (br:b∣r) (bp:b∣P-μ):
 r^(5*a)*b^(4*(s-a))∣Q.eval P:=by
 have E:(taylor μ Q).eval (P-μ)=Q.eval P:=by
  rw[taylor_apply,eval_comp,eval_add,eval_X,eval_C,sub_add_cancel]
 rw[<-E,eval_eq_sum_range]
 refine Finset.dvd_sum fun i _=>?_
 by_cases hi:4*(s-a)<=i
 ·have t:=XdT Q μ (r^(5*a)) i (fun j _=>all j)
  exact mul_dvd_mul ((dvd_sub_left (all i)).mp t)
   ((pow_dvd_pow _ hi).trans (pow_dvd_pow_of_dvd bp i))
 have h:=(C_dvd_iff_dvd_coeff _ _).mp (c.deep a ha all) i
 unfold pull at h
 rw[comp_C_mul_X_coeff,
  show 4*s+a=(5*a+(4*(s-a)-i))+i by omega,pow_add _ _ i] at h
 have t:=(mul_dvd_mul_iff_right (pow_ne_zero _ c.rn)).mp h
 rw[pow_add] at t
 rw[show b^(4*(s-a))=b^(4*(s-a)-i)*b^i by rw[<-pow_add,Nat.sub_add_cancel (by omega)],
  <-mul_assoc]
 exact mul_dvd_mul ((mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd br _)).trans t)
  (pow_dvd_pow_of_dvd bp _)
theorem boost (a:ℕ) (ha:a<=s) (all:∀i,r^(5*a)∣Q.coeff i)
 (P b e h G:K[X]) (br:r=b*e) (bp:b∣P-μ)
 (ch:IsCoprime r h) (eq:Q.eval P=(b^4*h)^s*G):
 r^a*e^(4*a)∣G:=by
 have rb:b∣r:=⟨e,br⟩
 have re:e∣r:=⟨b,by rw[br,mul_comm]⟩
 have t:=c.xeG a ha all P b rb bp
 have ee:r^(5*a)*b^(4*(s-a))=b^(4*s)*(r^a*e^(4*a)):=by
  rw[show 5*a=a+4*a by omega,pow_add r a,
   show 4*s=4*a+4*(s-a) by omega,pow_add b (4*a),
   show r^(4*a)=b^(4*a)*e^(4*a) by rw[<-mul_pow,<-br]]
  ring
 rw[ee,eq,mul_pow,<-pow_mul,mul_assoc] at t
 have bn:b≠0:=ne_zero_of_dvd_ne_zero c.rn rb
 have cop:IsCoprime (r^a*e^(4*a)) (h^s):=
  ch.pow.mul_left (ch.of_isCoprime_of_dvd_left re).pow
 exact cop.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left (pow_ne_zero _ bn)).mp t)
end Cone
section
open ul7
theorem qAA (P Q:K[X][X]) (d k:ℕ) (r:K[X]) (pd:P.natDegree<=d)
 (hi:∀i,k < i->r∣Q.coeff i):
 r∣(P*Q).coeff (d+k)-P.coeff d*Q.coeff k:=by
 have mem:(d,k)∈_root_.Finset.HasAntidiagonal.antidiagonal (d+k):=_root_.Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
 rw[coeff_mul,<-Finset.sum_erase_eq_sub (f:=fun i:ℕ×ℕ =>P.coeff i.1*Q.coeff i.2) mem]
 apply Finset.dvd_sum
 intro i e
 obtain ⟨ne,en⟩:=Finset.mem_erase.mp e
 have eq:=_root_.Finset.HasAntidiagonal.mem_antidiagonal.mp en
 by_cases h:d < i.1
 ·rw[coeff_eq_zero_of_natDegree_lt (pd.trans_lt h),zero_mul]
  exact dvd_zero _
 apply dvd_mul_of_dvd_right
 apply hi
 by_contra! h2
 exact ne (Prod.ext (by omega) (by omega))
theorem zYy (Q:K[X][X]) (k:ℕ):
 (X*Q.derivative).coeff k=Q.coeff k*k:=by
 cases k with
 | zero =>simp
 | succ k =>rw[coeff_X_mul,coeff_derivative,Nat.cast_succ]
theorem xKz (f h Q:K[X][X]) (r:K[X]) (k:ℕ) (flow0:flow f h Q=0)
 (hd:h.natDegree<=4) (fd:f.natDegree<=5) (dr:r.derivative=0)
 (hi:∀i,k < i->r∣Q.coeff i):
 r∣h.coeff 4*(Q.coeff k).derivative+f.coeff 5*(Q.coeff k*k):=by
 have hh:=qAA h (dXBi Q) 4 k r hd (fun i ei =>by
  obtain ⟨U,eq⟩:=hi i ei
  rw[coeff_dXBi,eq,derivative_mul,dr,zero_mul,zero_add]
  exact dvd_mul_right _ _)
 have ff:=qAA f (X*Q.derivative) 5 k r fd (fun i ei =>by
  rw[zYy]
  exact dvd_mul_of_dvd_left (hi i ei) _)
 rw[coeff_dXBi] at hh
 rw[show f*(X*Q.derivative)=X*(f*Q.derivative) by ring,
  show 5+k=4+k+1 by omega,coeff_X_mul,zYy] at ff
 have e:=dvd_add hh ff
 rw[sub_add_sub_comm,<-coeff_add,show h*dXBi Q+f*Q.derivative=0 from flow0,
  coeff_zero,zero_sub,CharTwo.neg_eq] at e
 exact e
theorem uDjf (A a V r:K[X]) (k:ℕ) (cp:IsCoprime r a)
 (da:(a*A).derivative=0)
 (div:r∣a*V.derivative+a.derivative*(V*k)):
 r∣(A^(k%2)*V).derivative:=by
 rw[CharTwo.natCast_eq_mod k] at div
 rcases (show k%2=0\/k%2=1 by omega) with e|e
 ·rw[e,pow_zero,one_mul]
  rw[e,Nat.cast_zero,mul_zero,mul_zero,add_zero] at div
  exact cp.dvd_of_dvd_mul_left div
 rw[e,pow_one]
 rw[e,Nat.cast_one,mul_one] at div
 have h:=dvd_mul_of_dvd_left div A
 rw[derivative_mul] at da
 apply cp.dvd_of_dvd_mul_left
 rw[derivative_mul,show a*(A.derivative*V+A*V.derivative)=
  (a*V.derivative+a.derivative*V)*A by
   linear_combination V*da-(A*a.derivative*V)*(CharTwo.two_eq_zero (R:=K[X]))]
 exact h
theorem qi2 (F G:K[X][X][X]) (s:ℕ) (hF:F.natDegree<=1)
 (hG:G.natDegree<=s) (dF:contactDeriv F=0) (dG:contactDeriv G=0) (even:s%2=0):
 flow (F.coeff 0) (F.coeff 1) (F.resultant G 1 s)=0:=by
 rw[uAWq _ _ s hF hG dF dG,CharTwo.natCast_eq_mod,even,Nat.cast_zero,zero_mul,zero_mul]
end
end
end
section
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
namespace Graph
variable {q d:ℕ} (g:Graph K q d)
theorem column [Fintype K] (D s a k m n:ℕ) (A L:K[X])
 (nz:A*L≠0) (room:(A*L).natDegree+n<=Fintype.card K)
 (size:d+2*(A.natDegree+(m+D*d))< g.S.card*d) (hd:5*a<=D)
 (capacity:m+D*d< L.natDegree+2*n):
 ∃T:K[X][X] →ₗ[K] (Fin (5*a-free s a k)×Fin q×Fin n->K),∀P:K[X][X],
  (∀i,(P.coeff i).natDegree<=q*D)->P.natDegree<=m->
  (∀z∈g.S,g.r z^(free s a k)∣P.map (evalRingHom z))->
  (∀z∈g.S,g.r z^(5*a)∣(A*P.map (evalRingHom z)).derivative)->
  (∀j<5*a,∀u< q,L∣g.jet D j u P)->
  T P=0->∀z∈g.S,g.r z^(5*a)∣P.map (evalRingHom z):=by
 let f:=free s a k
 let len:=5*a-f
 have pos:f<=5*a:=min_le_left _ _
 have ltj (i:Fin len):f+i.val<5*a:=by unfold len at i;omega
 have plan:=fun i:Fin len=>g.qJA D (f+i.val) m n A L nz room size
  ((ltj i).le.trans hd) (lt_of_le_of_lt (Nat.add_le_add (le_refl _)
   (Nat.mul_le_mul_right d (Nat.sub_le D (f+i.val)))) capacity)
 refine ⟨LinearMap.pi (fun i:Fin len×Fin q×Fin n=>
  (LinearMap.proj i.2).comp (plan i.1).choose),?_⟩
 intro P hP pm first ddiv clip zero
 have loop (j:ℕ) (hj:j<=len): ∀z∈g.S,g.r z^(f+j)∣P.map (evalRingHom z):=by
  induction j with
  | zero=>simpa [f] using first
  | succ j ih=>
   let i:Fin len:=⟨j,hj⟩
   change ∀z∈g.S,g.r z^(f+i.val+1)∣P.map (evalRingHom z)
   refine (plan i).choose_spec P hP pm (ih (by omega))
    (fun z hz=>(pow_dvd_pow _ (ltj i)).trans (ddiv z hz)) (clip _ (ltj i)) ?_
   ext v
   exact congrFun zero (i,v)
 simpa only [len,Nat.add_sub_of_le pos] using loop len (le_refl _)
end Graph
end
end
section
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
open ul7
structure Frame (r A μ:K[X]) (F:ContactPoly K) where
 H:K[X][X]
 J:K[X][X]
 L:K[X][X]
 rn:r≠0
 dr:r.derivative=0
 hd:(F.coeff 1).natDegree<=4
 fd:(F.coeff 0).natDegree<=5
 cp:IsCoprime r ((F.coeff 1).coeff 4)
 flat:((F.coeff 1).coeff 4*A).derivative=0
 slope:(F.coeff 0).coeff 5=((F.coeff 1).coeff 4).derivative
 cop:IsCoprime H.leadingCoeff r
 deg:H.natDegree=4
 h:pull μ r (F.coeff 1)=C r^4*H
 f:pull μ r (F.coeff 0)=C r^4*(C r*J+H*L)
namespace Frame
variable {r A μ:K[X]} {F:ContactPoly K} (x:Frame r A μ F)
theorem cone (G:ContactPoly K) (s:ℕ):
 Cone s μ r x.H (F.resultant G 1 s):=
 qNw _ _ _ _ _ _ _ _ x.rn x.cop x.deg x.h x.f
include x
theorem pay (Q:K[X][X]) (p k:ℕ)
 (fl:flow (F.coeff 0) (F.coeff 1) Q=0)
 (hi:∀i,k < i->r^p∣Q.coeff i):
 r^p∣(A^(k%2)*Q.coeff k).derivative:=by
 apply uDjf _ _ _ _ _ x.cp.pow_left x.flat
 rw[<-x.slope]
 exact xKz _ _ _ _ _ fl x.hd x.fd (by rw[derivative_pow,x.dr,mul_zero]) hi
end Frame
def specialize (Q:BiPoly (Polynomial K)) (z:K):BiPoly K:=
 Q.map (Polynomial.mapRingHom (evalRingHom z))
theorem wjN (Q:BiPoly (Polynomial K)) (z:K) (k:ℕ):
 (specialize Q z).coeff k=(Q.coeff k).map (evalRingHom z):=by
 rw[specialize,coeff_map];rfl
theorem wmJ (F G:ContactPoly (Polynomial K)) (s:ℕ) (z:K):
 specialize (F.resultant G 1 s) z=
  (ubu F z).resultant (ubu G z) 1 s:=by
 rw[unr,unr]
 unfold specialize ubu
 rw[Polynomial.map_sum]
 apply Finset.sum_congr rfl
 intro i _
 simp only[Polynomial.map_mul,Polynomial.map_pow,coeff_map]
 rfl
theorem xfX (Q:BiPoly (Polynomial K)) (J:ℕ) (Qd:Q.natDegree<=J)
 (r:K->K[X]) (S:Finset K) (p:ℕ)
 (step:∀k≤ J,(∀i,k < i->∀z∈S,r z^p∣(specialize Q z).coeff i)->
  ∀z∈S,r z^p∣(specialize Q z).coeff k):
 ∀z∈S,∀k,r z^p∣(specialize Q z).coeff k:=by
 have H (n k:ℕ) (hn:J+1<=k+n):∀z∈S,r z^p∣(specialize Q z).coeff k:=by
  induction n generalizing k with
  | zero =>
   intro z _
   rw[wjN,coeff_eq_zero_of_natDegree_lt (by omega:Q.natDegree< k),Polynomial.map_zero]
   exact dvd_zero _
  | succ n ih =>
   by_cases h:k<=J
   ·exact step k h (fun i hi=>ih i (by omega))
   exact ih k (by omega)
 exact fun z hz k =>H (J+1) k (by omega) z hz
end
end
section
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
open ul7
theorem zn1 (F G:ContactPoly (Polynomial K)) (s:ℕ) (hF:F.natDegree<=1)
 (hG:G.natDegree<=s) (dF:contactDeriv F=0) (dG:contactDeriv G=0) (even:s%2=0) (z:K):
 flow ((ubu F z).coeff 0) ((ubu F z).coeff 1)
  (specialize (F.resultant G 1 s) z)=0:=by
 let Q:=F.resultant G 1 s
 have E:flow (F.coeff 0) (F.coeff 1) Q=0:=by
  rw[uAWq _ _ s hF hG dF dG,CharTwo.natCast_eq_mod,even,Nat.cast_zero,zero_mul,zero_mul]
 let φ:=Polynomial.mapRingHom (evalRingHom z)
 have D:Polynomial.map φ (dXBi Q)=dXBi (specialize Q z):=by
  apply Polynomial.ext;intro k
  rw[coeff_map,coeff_dXBi,coeff_dXBi,wjN]
  exact (derivative_map _ (evalRingHom z)).symm
 have e:=congrArg (fun U:BiPoly (Polynomial K)=>Polynomial.map φ U) E
 simp only[flow,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_zero,D,<-derivative_map] at e
 unfold flow ubu
 rw[coeff_map,coeff_map]
 exact e
def rows (s a J q:ℕ) (n:ℕ->ℕ):=
 Σ k:Fin (J+1),Fin (5*a-free s a k) × Fin q × Fin (n k)
instance (s a J q:ℕ) (n:ℕ->ℕ):Fintype (rows s a J q n):=by unfold rows;infer_instance
def jpD (k:ℕ):BiPoly (Polynomial K)→ₗ[K] K[X][X] where
 toFun P:=P.coeff k
 map_add' _ _:=coeff_add _ _ _
 map_smul' _ _:=AddMonoidAlgebra.coeff_smul_apply _ _ _
namespace Graph
variable {q d:ℕ} (g:Graph K q d)
theorem mixed [Fintype K] (D s a J:ℕ) (A:K[X]) (L:ℕ->K[X]) (m n:ℕ->ℕ)
 (nz:∀k≤ J,A^(k%2)*L k≠0)
 (room:∀k≤ J,(A^(k%2)*L k).natDegree+n k<=Fintype.card K)
 (size:∀k≤ J,d+2*((A^(k%2)).natDegree+(m k+D*d))< g.S.card*d) (hd:5*a<=D)
 (capacity:∀k≤ J,m k+D*d<(L k).natDegree+2*n k):
 ∃T:BiPoly (Polynomial K)→ₗ[K] (rows s a J q n->K),∀F G:ContactPoly (Polynomial K),
  F.natDegree<=1->G.natDegree<=s->contactDeriv F=0->contactDeriv G=0->s%2=0->
  (∀z∈g.S,∃μ:K[X],Nonempty (Frame (g.r z) A μ (ubu F z)))->
  ∀Q:BiPoly (Polynomial K),Q=F.resultant G 1 s->
  Q.natDegree<=J->(∀k≤ J,∀i,((Q.coeff k).coeff i).natDegree<=q*D)->
  (∀k≤ J,(Q.coeff k).natDegree<=m k)->
  (∀k≤ J,(∀i,k < i->∀z∈g.S,g.r z^(5*a)∣(specialize Q z).coeff i)->
   ∀j<5*a,∀u< q,L k∣g.jet D j u (Q.coeff k))->
  T Q=0->∀z∈g.S,∀k,g.r z^(5*a)∣(specialize Q z).coeff k:=by
 have plan:=fun k:Fin (J+1)=>g.column D s a k (m k) (n k) (A^(k.val%2)) (L k)
  (nz k (Nat.le_of_lt_succ k.isLt)) (room k (Nat.le_of_lt_succ k.isLt))
  (size k (Nat.le_of_lt_succ k.isLt)) hd (capacity k (Nat.le_of_lt_succ k.isLt))
 refine ⟨LinearMap.pi (fun i:rows s a J q n=>
  (LinearMap.proj i.2).comp ((plan i.1).choose.comp (jpD i.1))),?_⟩
 intro F G fdeg gdeg df dg even frame Q eq qd zm xm clip zero
 apply xfX Q J qd
 intro k hk hi
 let i:Fin (J+1):=⟨k,Nat.lt_succ_of_le hk⟩
 have e:=(plan i).choose_spec (Q.coeff k) (zm k hk) (xm k hk)
 simp only[wjN]
 refine e ?_ ?_ (clip k hk hi) ?_
 ·intro z hz
  obtain ⟨μ,⟨x⟩⟩:=frame z hz
  rw[<-wjN,eq,wmJ]
  apply (x.cone (ubu G z) s).initial
  intro m hm
  rw[<-wmJ,<-eq]
  exact hi m hm z hz
 ·intro z hz
  obtain ⟨μ,⟨x⟩⟩:=frame z hz
  rw[<-wjN]
  exact x.pay _ _ _ (by rw[eq];exact zn1 F G s fdeg gdeg df dg even z)
   (fun l hl=>hi l hl z hz)
 ·ext v
  exact congrFun zero ⟨i,v⟩
end Graph
end
end
end ProximityPrize.SubmissionBinaryLower.ub7
end UnitFourthPoleMixed48
section UnitFourthPoleTaper48
namespace ProximityPrize.SubmissionBinaryLower.ub7
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority:=high) "X" =>Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
section
def wrQ (Q:BiPoly (Polynomial K)) (y:K[X]) (k:ℕ):=(taylor (C y) Q).coeff k
theorem qhE (Q:BiPoly (Polynomial K)) (x:K) (y:K[X]) (k h:ℕ)
 (ord:OrdGE Q x y h):
 ((X-C x)^(h-k)).map C∣wrQ Q y k:=by
 have H:X^(h-k)∣(wrQ Q y k).comp (X+C (C x)):=by
  refine X_pow_dvd_iff.mpr fun i hi=>?_
  have e:=ord i k (by omega)
  rw[<-u0S] at e
  unfold uiq at e
  rw[RingHom.comp_apply,Polynomial.coe_mapRingHom,coeff_map] at e
  exact e
 obtain ⟨R,hr⟩:=H
 refine ⟨R.comp (X-C (C x)),?_⟩
 have e:=congrArg (fun P:K[X][X]=>P.comp (X-C (C x))) hr
 simp only[comp_assoc,add_comp,X_comp,C_comp,sub_add_cancel,comp_X,mul_comp,pow_comp] at e
 rw[Polynomial.map_pow,Polynomial.map_sub,map_X,map_C,e]
theorem qhX (Q:BiPoly (Polynomial K)) (y:K[X]) (k:ℕ) (z:K):
 (wrQ Q y k).map (evalRingHom z)=
  (taylor (C (y.eval z)) (specialize Q z)).coeff k:=by
 have e:specialize ((taylor (C y)) Q) z=
  (taylor (C (y.eval z))) (specialize Q z):=by
  rw[taylor_apply,taylor_apply]
  unfold specialize
  rw[Polynomial.map_comp,Polynomial.map_add,map_X,map_C]
  rw[Polynomial.coe_mapRingHom,map_C,Polynomial.coe_evalRingHom]
 rw[wrQ,<-wjN,e]
theorem qxO (Q:BiPoly (Polynomial K)) (y:K[X]) (k:ℕ):
 wrQ Q y k=∑n∈Finset.range (Q.natDegree+1),
  Q.coeff n*C ((n.choose k:K[X])*y^(n-k)):=by
 unfold wrQ
 conv_lhs=>rw[Q.as_sum_range_C_mul_X_pow]
 simp only[map_sum,udi]
 apply Finset.sum_congr rfl
 intro n _
 rw[C_mul_X_pow_eq_monomial,taylor_coeff,hasseDeriv_monomial,eval_monomial,
  map_mul,map_pow,map_natCast]
 ring
theorem zK3 (Q:BiPoly (Polynomial K)) (y:K[X]) (k m top J q:ℕ)
 (qd:Q.natDegree<=J) (yd:y.natDegree<=q)
 (bd:∀i,(Q.coeff i).natDegree<=m)
 (zz:∀i j,((Q.coeff i).coeff j).natDegree<=top):
 (wrQ Q y k).natDegree<=m/\∀j,((wrQ Q y k).coeff j).natDegree<=top+q*J:=by
 rw[qxO]
 constructor
 ·apply natDegree_sum_le_of_forall_le
  intro n _
  exact (natDegree_mul_C_le _ _).trans (bd n)
 intro j
 rw[udi]
 apply natDegree_sum_le_of_forall_le
 intro n hn
 replace hn:=Finset.mem_range.mp hn
 rw[coeff_mul_C]
 refine natDegree_mul_le.trans (Nat.add_le_add (zz n j) ?_)
 refine natDegree_mul_le.trans ?_
 rw[natDegree_natCast,zero_add,natDegree_pow,mul_comm q]
 exact Nat.mul_le_mul (by omega) yd
end
section
variable {I:Type*}
section
def zBv (x:I↪K) (U:Finset I) (h k:ℕ):K[X]:=
 (∏i∈U,(X-C (x i)))^(h-k)
theorem qPq (x:I↪K) (U:Finset I) (h k:ℕ):
 zBv x U h k≠0:=
 pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr (fun i _=>X_sub_C_ne_zero _))
theorem uBGL (x:I↪K) (U:Finset I) (h k:ℕ):
 (zBv x U h k).natDegree=(h-k)*U.card:=by
 rw[zBv,natDegree_pow,natDegree_prod _ _ (fun i _=>X_sub_C_ne_zero _)]
 simp
namespace Graph
variable {q d:ℕ} (g:Graph K q d)
theorem xg9 (Q:BiPoly (Polynomial K)) (D J W top h k j u:ℕ)
 (x:I↪K) (y:I->K[X]) (U:Finset I)
 (ord:∀i∈U,OrdGE Q (x i) (y i) h) (yd:∀i,(y i).natDegree<=q)
 (qd:Q.natDegree<=J) (bd:∀i,(Q.coeff i).natDegree<=W)
 (zz:∀i l,((Q.coeff i).coeff l).natDegree<=top)
 (dt:top+q*J<=q*D) (size:d+2*(W+D*d)< g.S.card*d) (hd:j<=D) (hu:u< q)
 (hi:∀i,k < i->∀z∈g.S,g.r z^(j+1)∣(specialize Q z).coeff i):
 zBv x U h k∣g.jet D j u (Q.coeff k):=by
 unfold zBv
 rw[<-Finset.prod_pow]
 apply Finset.prod_dvd_of_coprime
 ·intro l _ i _ e
  exact (isCoprime_X_sub_C_of_isUnit_sub
   (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (x.injective.ne e)))).pow
 intro i hi'
 obtain ⟨qm,hQ⟩:=zK3 Q (y i) k W top J q qd (yd i) bd zz
 refine g.uCRB D j W (Q.coeff k) (wrQ Q (y i) k) _
  (fun l=>(zz k l).trans (by omega)) (fun l=>(hQ l).trans dt)
  (bd k) qm size hd ?_ (qhE Q _ _ _ _ (ord i hi')) u hu
 intro z hz
 rw[qhX,<-wjN]
 exact dvd_sub_comm.mp (XdT (specialize Q z) _ _ _ (fun l hl=>hi l hl z hz))
end Graph
end
namespace Graph
variable {q d:ℕ} (g:Graph K q d)
theorem gate [Fintype K] (D s a J w W top h:ℕ) (A:K[X]) (n:ℕ->ℕ)
 (x:I↪K) (y:I->K[X]) (U:Finset I) (yd:∀i,(y i).natDegree<=q)
 (dt:top+q*J<=q*D) (nz:A≠0)
 (room:∀k≤ J,A.natDegree+(h-k)*U.card+n k<=Fintype.card K)
 (size:d+2*(A.natDegree+(W+D*d))< g.S.card*d) (hd:5*a<=D)
 (capacity:∀k≤ J,(W-w*k)+D*d<(h-k)*U.card+2*n k):
 ∃T:BiPoly (Polynomial K)→ₗ[K] (rows s a J q n->K),∀F G:ContactPoly (Polynomial K),
  F.natDegree<=1->G.natDegree<=s->contactDeriv F=0->contactDeriv G=0->s%2=0->
  (∀z∈g.S,∃μ:K[X],Nonempty (Frame (g.r z) A μ (ubu F z)))->
  ∀Q:BiPoly (Polynomial K),Q=F.resultant G 1 s->
  Q.natDegree<=J->(∀k i,((Q.coeff k).coeff i).natDegree<=top)->
  (∀k,(Q.coeff k).natDegree<=W-w*k)->
  (∀i∈U,OrdGE Q (x i) (y i) h)->
  T Q=0->∀z∈g.S,∀k,g.r z^(5*a)∣(specialize Q z).coeff k:=by
 let L:=zBv x U h
 have adeg (k:ℕ):(A^(k%2)).natDegree<=A.natDegree:=by
  rcases (show k%2=0\/k%2=1 by omega) with e|e<;>simp[e]
 have pos (k:ℕ) (_:k<=J):A^(k%2)*L k≠0:=mul_ne_zero (pow_ne_zero _ nz) (qPq _ _ _ _)
 have size' (k:ℕ) (_:k<=J):d+2*((A^(k%2)).natDegree+(W-w*k+D*d))< g.S.card*d:=by
  have:=adeg k
  omega
 have room' (k:ℕ) (hk:k<=J):(A^(k%2)*L k).natDegree+n k<=Fintype.card K:=by
  refine le_trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (adeg k) (le_refl _))) (le_refl _)) ?_
  unfold L
  rw[uBGL]
  exact room k hk
 obtain ⟨T,tests⟩:=g.mixed D s a J A L (fun k=>W-w*k) n pos room' size' hd
  (fun k hk=>by unfold L;rw[uBGL];exact capacity k hk)
 refine ⟨T,?_⟩
 intro F G fdeg gdeg df dg even frame Q eq qd zm xm ord zero
 refine tests F G fdeg gdeg df dg even frame Q eq qd
  (fun k _ i=>(zm k i).trans (by omega)) (fun k _=>xm k) ?_ zero
 intro k hk hi j hj u hu
 refine g.xg9 Q D J W top h k j u x y U ord yd qd
  (fun i=>(xm i).trans (Nat.sub_le _ _)) zm dt (by omega) (by omega) hu ?_
 exact fun i hh z hz=>(pow_dvd_pow _ (by omega:j+1<=5*a)).trans (hi i hh z hz)
end Graph
end
namespace Fixed
section
open ul7
theorem dd (P:K[X]):P.derivative.derivative=0:=by
 ext n
 rw[coeff_derivative,coeff_derivative,coeff_zero,<-Nat.cast_succ,<-Nat.cast_succ]
 rcases (show (n+1)%2=0\/(n+1+1)%2=0 by omega) with e|e
 ·rw[CharTwo.natCast_eq_mod (n+1),e,Nat.cast_zero,mul_zero]
 ·rw[CharTwo.natCast_eq_mod (n+1+1),e,Nat.cast_zero,mul_zero,zero_mul]
theorem dxx (Q:BiPoly K):dXBi (dXBi Q)=0:=by
 apply Polynomial.ext
 intro k
 rw[coeff_dXBi,coeff_dXBi,dd,coeff_zero]
theorem dxy (Q:BiPoly K):dXBi Q.derivative=(dXBi Q).derivative:=by
 apply Polynomial.ext
 intro k
 rw[coeff_dXBi,coeff_derivative,coeff_derivative,coeff_dXBi,
  derivative_mul,<-Nat.cast_succ,derivative_natCast,mul_zero,add_zero]
def projection (e:K[X]) (Q:BiPoly K):=Q+C e*dXBi Q
theorem recover (t e:K[X]) (h f Q:BiPoly K) (fl:flow f h Q=0)
 (fx:dXBi f=0) (cop:IsCoprime (C t) (projection e h))
 (p:ℕ) (pr:C (t^p)∣projection e Q):
 C (t^p)∣Q:=by
 have E:h*dXBi Q=f*Q.derivative:=by
  unfold flow at fl
  exact (eq_neg_of_add_eq_zero_left fl).trans (CharTwo.neg_eq _)
 have D:=congrArg dXBi E
 rw[dXBi_mul,dXBi_mul,fx,dxx,dxy,zero_mul,mul_zero,zero_add,add_zero] at D
 have H:projection e h*dXBi Q=f*(projection e Q).derivative:=by
  rw[projection,projection,derivative_add,derivative_C_mul]
  linear_combination E+C e*D
 have dp:C (t^p)∣(projection e Q).derivative:=by
  obtain ⟨U,hu⟩:=pr
  rw[hu,derivative_C_mul]
  exact dvd_mul_right _ _
 have cp:IsCoprime (C (t^p)) (projection e h):=by
  rw[map_pow]
  exact cop.pow_left
 have dq:=cp.dvd_of_dvd_mul_left (H.symm ▸ (dvd_mul_of_dvd_right dp f))
 exact (dvd_add_left (dvd_mul_of_dvd_right dq (C e))).mp pr
theorem wod (e:K[X]) (Q:BiPoly K) (k:ℕ):
 (projection e Q).coeff k=Q.coeff k+e*(Q.coeff k).derivative:=by
 rw[projection,coeff_add,coeff_C_mul,coeff_dXBi]
theorem uBCN (e t:K[X]) (h:BiPoly K)
 (high:∀k:ℕ,k≠0->t^2∣h.coeff k)
 (cop:IsCoprime t (h.coeff 0+e*(h.coeff 0).derivative)):
 IsCoprime (C t) (projection e h):=by
 let c:=h.coeff 0+e*(h.coeff 0).derivative
 have dv:C t∣projection e h-C c:=by
  refine (C_dvd_iff_dvd_coeff _ _).mpr ?_
  intro k
  rw[coeff_sub,wod]
  by_cases hk:k=0
  ·simp[c,hk]
  rw[coeff_C_of_ne_zero hk,sub_zero]
  obtain ⟨A,eq⟩:=high k hk
  rw[eq,derivative_mul,derivative_pow,Nat.cast_ofNat,CharTwo.two_eq_zero (R:=K),map_zero,zero_mul,
   zero_mul,zero_mul,zero_add]
  have vt:t∣t^2:=dvd_pow (dvd_refl _) (by decide)
  exact dvd_add (dvd_mul_of_dvd_left vt _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left vt _) _)
 obtain ⟨U,eq⟩:=dv
 rw[sub_eq_iff_eq_add.mp eq,add_comm,mul_comm (C t)]
 exact (cop.map C).add_mul_right_right U
end
section
theorem zw6 (t:K[X]) (n:ℕ):(t^(2*n)).derivative=0:=by
 rw[derivative_pow,Nat.cast_mul,Nat.cast_ofNat,CharTwo.two_eq_zero (R:=K),zero_mul,
  map_zero,zero_mul,zero_mul]
theorem qEb (P T:K[X]) (monic:Monic T) (pd:P.derivative=0) (td:T.derivative=0):
 (P%ₘT).derivative=0:=by
 by_contra rn
 have E:T∣(P%ₘT).derivative:=by
  rw[modByMonic_eq_sub_mul_div,derivative_sub,pd,derivative_mul,td,zero_mul,zero_add,zero_sub]
  exact dvd_neg.mpr (dvd_mul_right _ _)
 have dn:P%ₘT≠0:=fun e=>rn (by rw[e,derivative_zero])
 have ord:=degree_modByMonic_lt P monic
 rw[degree_eq_natDegree dn,degree_eq_natDegree monic.ne_zero,Nat.cast_lt] at ord
 exact ord.not_ge ((natDegree_le_of_dvd E rn).trans
  ((natDegree_derivative_le _).trans (Nat.sub_le _ _)))
def span (e:K[X]) (P:K[X]):=P+e*P.derivative
theorem zxx (e P:K[X]) (de:e.derivative=1):(span e P).derivative=0:=by
 rw[span,derivative_add,derivative_mul,dd,de,one_mul,mul_zero,add_zero,CharTwo.add_self_eq_zero]
theorem zvN (e P t:K[X]) (l:ℕ) (d:t^(2*l)∣P):t^(2*l)∣span e P:=by
 obtain ⟨Q,rfl⟩:=d
 rw[span,derivative_mul,zw6,zero_mul,zero_add]
 exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
theorem uDay (e P t:K[X]) (l n:ℕ) (de:e.derivative=1)
 (dl:t^(2*l)∣P) (monic:Monic t)
 (test:∀i:Fin ((n-l)*t.natDegree),
  ((span e P)%ₘ(t^(2*n))).coeff (2*(l*t.natDegree+i))=0):
 t^(2*n)∣span e P:=by
 by_cases le:n<=l
 ·exact (pow_dvd_pow _ (by omega:2*n<=2*l)).trans (zvN e P t l dl)
 have hd:=zvN e P t l dl
 let R:=(span e P)%ₘ(t^(2*n))
 have mon:=monic.pow (2*n)
 have flat:R.derivative=0:=qEb _ _ mon (zxx _ _ de) (zw6 _ _)
 apply (modByMonic_eq_zero_iff_dvd mon).mp
 change R=0
 by_contra rn
 have div:t^(2*l)∣R:=by
  unfold R
  rw[modByMonic_eq_sub_mul_div]
  exact dvd_sub hd (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
 have low:=natDegree_le_of_dvd div rn
 have high:degree R< degree (t^(2*n)):=degree_modByMonic_lt _ mon
 rw[degree_eq_natDegree rn,degree_eq_natDegree mon.ne_zero,Nat.cast_lt,natDegree_pow] at high
 rw[natDegree_pow] at low
 have eq:R.coeff R.natDegree=0:=by
  rcases (show ∃m:ℕ,R.natDegree=2*m\/R.natDegree=2*m+1 from ⟨R.natDegree/2,by omega⟩)
   with ⟨m,hm|hm⟩
  ·rw[mul_assoc] at low high
   have h:m-l*t.natDegree<(n-l)*t.natDegree:=by rw[Nat.sub_mul];omega
   have e:=test ⟨_,h⟩
   change R.coeff (2*(l*t.natDegree+(m-l*t.natDegree)))=0 at e
   rwa [show 2*(l*t.natDegree+(m-l*t.natDegree))=R.natDegree by omega] at e
  ·have h:=congrArg (fun Q:K[X]=>Q.coeff (2*m)) flat
   simp only[coeff_derivative,coeff_zero,Nat.cast_mul,Nat.cast_ofNat,
    CharTwo.two_eq_zero (R:=K),zero_mul,zero_add,mul_one] at h
   rwa [hm]
 exact leadingCoeff_ne_zero.mpr rn eq
end
section
def jzo (z:K):BiPoly (Polynomial K)→ₗ[K] BiPoly K where
 toFun Q:=specialize Q z
 map_add' _ _:=Polynomial.map_add _
 map_smul' c Q:=by
  apply Polynomial.ext
  intro k
  simp only[wjN,RingHom.id_apply,Polynomial.coeff_smul]
  apply Polynomial.ext
  intro j
  simp only[coeff_map,Polynomial.coeff_smul,coe_evalRingHom,eval_smul,smul_eq_mul]
theorem zfB {ι:Type*} [Fintype ι] (z:ι↪K) (P:K[X][X])
 (size:∀i,(P.coeff i).natDegree< Fintype.card ι):
 P=∑j:ι,((P.map (evalRingHom (z j))).map C)*C (Lagrange.basis Finset.univ z j):=by
 apply Polynomial.ext
 intro i
 have H:=Lagrange.eq_interpolate (s:=Finset.univ) (v:=z) z.injective.injOn
  (f:=P.coeff i) (degree_le_natDegree.trans_lt (by rw[Finset.card_univ,Nat.cast_lt];exact size i))
 rw[Lagrange.interpolate_apply] at H
 simp only[udi,coeff_mul_C,coeff_map,coe_evalRingHom]
 exact H
theorem interpolate {ι:Type*} [Fintype ι] (z:ι↪K) (Q:BiPoly (Polynomial K)) (t:K[X])
 (size:∀k i,((Q.coeff k).coeff i).natDegree< Fintype.card ι)
 (div:∀i:ι,C t∣specialize Q (z i)):
 C (t.map C)∣Q:=by
 refine (C_dvd_iff_dvd_coeff _ _).mpr ?_
 intro k
 rw[zfB z _ (size k)]
 refine Finset.dvd_sum fun i _=>dvd_mul_of_dvd_left ?_ _
 have h:=(C_dvd_iff_dvd_coeff _ _).mp (div i) k
 rw[wjN] at h
 obtain ⟨U,hu⟩:=h
 rw[hu,Polynomial.map_mul]
 exact dvd_mul_right _ _
end
section
def Taper (t:K[X]) (P:BiPoly K) (m:ℕ):=∀k,t^(k-m)∣P.coeff k
namespace Taper
variable {t:K[X]} {P Q:BiPoly K} {d e:ℕ}
theorem small (pd:P.natDegree<=d):Taper t P d:=by
 intro k
 by_cases h:k<=d
 ·rw[Nat.sub_eq_zero_of_le h,pow_zero]
  exact one_dvd _
 rw[coeff_eq_zero_of_natDegree_lt (by omega:P.natDegree< k)]
 exact dvd_zero _
theorem mul (p:Taper t P d) (q:Taper t Q e):Taper t (P*Q) (d+e):=by
 intro k
 rw[coeff_mul]
 refine Finset.dvd_sum fun u hu=>?_
 have h:=_root_.Finset.HasAntidiagonal.mem_antidiagonal.mp hu
 have H:=mul_dvd_mul (p u.1) (q u.2)
 rw[<-pow_add] at H
 exact (pow_dvd_pow _ (by omega:k-(d+e)<=u.1-d+(u.2-e))).trans H
theorem pow (n:ℕ) (p:Taper t P d):Taper t (P^n) (n*d):=by
 induction n with
 | zero=>rw[pow_zero];exact small (by simp)
 | succ n ih=>rw[pow_succ,Nat.succ_mul];exact ih.mul p
theorem res (F G:ContactPoly K) (s J:ℕ) (sj:s<=J)
 (h:Taper t (F.coeff 1) 0) (f:Taper t (F.coeff 0) 1)
 (td:∀j,(G.coeff j).natDegree<=J-j):
 Taper t (F.resultant G 1 s) J:=by
 rw[unr]
 intro k
 rw[udi]
 refine Finset.dvd_sum fun j hj=>?_
 have bound:=Finset.mem_range.mp hj
 have H:=((small (td j)).mul (f.pow j)).mul (h.pow (s-j))
 rw[show J-j+j*1+(s-j)*0=J by omega] at H
 exact H k
end Taper
open ul7
end
end Fixed
end
end ProximityPrize.SubmissionBinaryLower.ub7
end UnitFourthPoleTaper48
namespace ProximityPrize.SubmissionBinaryLower.ub7
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
namespace Graph
variable {q d:ℕ} (g:Graph K q d)
def u3R (A B:K[X]) (J i k:ℕ):K[X]:=(i.choose k:K[X])*B^(i-k)*A^(J-i)
def uqF (A B:K[X]) (J k:ℕ):BiPoly (Polynomial K)→ₗ[K] K[X][X] where
 toFun Q:=∑i∈Finset.range (J+1),Q.coeff i*(u3R A B J i k).map C
 map_add' _ _:=by simp only[coeff_add,add_mul,Finset.sum_add_distrib]
 map_smul' _ _:=by simp only[Polynomial.coeff_smul,smul_mul_assoc,Finset.smul_sum,RingHom.id_apply]
theorem uAvL (A B:K[X]) (J k:ℕ) (Q:BiPoly (Polynomial K)) (z:K):
 (uqF A B J k Q).map (evalRingHom z)=
  ∑i∈Finset.range (J+1),(specialize Q z).coeff i*u3R A B J i k:=by
 change (∑i∈Finset.range (J+1),Q.coeff i*(u3R A B J i k).map C).map (evalRingHom z)=_
 rw [Polynomial.map_sum]
 apply Finset.sum_congr rfl
 intro i _
 rw[Polynomial.map_mul,Polynomial.map_map,wjN]
 have id:(evalRingHom z).comp C=RingHom.id K:=by ext;simp
 rw[id,Polynomial.map_id]
theorem uAvJ (A B:K[X]) (J k W top:ℕ) (Q:BiPoly (Polynomial K))
 (ha:A.natDegree<=2500000) (hb:B.natDegree<=3500000) (wj:W<=24500000000) (jj:J<=22337)
 (wc:∀i,(Q.coeff i).natDegree<=W-1048575*i) (zc:∀i l,((Q.coeff i).coeff l).natDegree<=top):
 (uqF A B J k Q).natDegree<=89999999999/\
  ∀i,((uqF A B J k Q).coeff i).natDegree<=top:=by
 change (∑i∈Finset.range (J+1),Q.coeff i*(u3R A B J i k).map C).natDegree<=_/\
  ∀l,((∑i∈Finset.range (J+1),Q.coeff i*(u3R A B J i k).map C).coeff l).natDegree<=_
 constructor
 ·apply natDegree_sum_le_of_forall_le
  intro i hi
  replace hi:=Finset.mem_range.mp hi
  refine natDegree_mul_le.trans ((Nat.add_le_add (wc i) natDegree_map_le).trans ?_)
  unfold u3R
  refine (Nat.add_le_add_left (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le (le_refl _))) _).trans ?_
  rw[natDegree_natCast,natDegree_pow,natDegree_pow]
  have h1:=Nat.mul_le_mul_left (i-k) hb
  have h2:=Nat.mul_le_mul_left (J-i) ha
  have ih:1048575*i<=24500000000:=by omega
  omega
 intro l
 rw[udi]
 apply natDegree_sum_le_of_forall_le
 intro i _
 rw[coeff_mul]
 apply natDegree_sum_le_of_forall_le
 intro ab _
 rw[coeff_map]
 exact (natDegree_mul_C_le _ _).trans (zc _ _)
theorem uCEX (A B P:K[X]) (J:ℕ) (Q:BiPoly (Polynomial K)) (z:K) (qd:Q.natDegree<=J):
 ∑k∈Finset.range (J+1),(uqF A B J k Q).map (evalRingHom z)*(A*P-B)^k=
  (specialize Q z).eval P*A^J:=by
 have dg:(specialize Q z).natDegree<J+1:=(natDegree_map_le.trans qd).trans_lt (by omega)
 rw[eval_eq_sum_range' dg,Finset.sum_mul]
 simp only[uAvL,Finset.sum_mul]
 rw[Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro i hi
 replace hi:=Finset.mem_range.mp hi
 rw[<-Finset.sum_range_add_sum_Ico _ (show i+1<=J+1 by omega)]
 have red:(∑k∈Finset.Ico (i+1) (J+1),(specialize Q z).coeff i*u3R A B J i k*(A*P-B)^k)=0:=by
  refine Finset.sum_eq_zero fun k hk=>?_
  have h:i<k:=(Finset.mem_Ico.mp hk).1
  simp[u3R,Nat.choose_eq_zero_of_lt h]
 rw[red,add_zero]
 calc
  _=(specialize Q z).coeff i*A^(J-i)*((A*P-B)+B)^i:=by
   rw[add_pow,Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro k _
   unfold u3R
   ring
  _=_:=by
   rw[sub_add_cancel,mul_pow,show A^J=A^(J-i)*A^i by rw[<-pow_add,Nat.sub_add_cancel (by omega)]]
   ring
theorem uAel (A B r:K[X]) (J k p:ℕ) (Q:BiPoly (Polynomial K)) (z:K)
 (all:∀i,r^p∣(specialize Q z).coeff i):
 r^p∣(uqF A B J k Q).map (evalRingHom z):=by
 rw[uAvL]
 exact Finset.dvd_sum fun i _=>dvd_mul_of_dvd_left (all i) _
theorem uAvK (A B P r e:K[X]) (J p l:ℕ) (Q:BiPoly (Polynomial K)) (z:K)
 (qd:Q.natDegree<=J) (er:e∣r) (cp:IsCoprime e A) (en:e∣A*P-B)
 (all:∀i,r^p∣(specialize Q z).coeff i)
 (gift:∀k<l,r^(p+(l-k))∣(uqF A B J k Q).map (evalRingHom z)):
 e^(p+l)∣(specialize Q z).eval P:=by
 apply cp.pow.dvd_of_dvd_mul_right (z:=A^J)
 rw[<-uCEX A B P J Q z qd]
 refine Finset.dvd_sum fun k _=>?_
 by_cases h:k<l
 ·rw[show p+l=p+(l-k)+k by omega,pow_add]
  exact mul_dvd_mul ((pow_dvd_pow_of_dvd er _).trans (gift k h)) (pow_dvd_pow_of_dvd en _)
 rw[pow_add]
 exact mul_dvd_mul ((pow_dvd_pow_of_dvd er _).trans (uAel A B r J k p Q z all))
  ((pow_dvd_pow _ (by omega:l<=k)).trans (pow_dvd_pow_of_dvd en _))
def qy4 (k l:ℕ):ℕ × ℕ:=
 if l < 1390-k then (k,l) else (1389-k,1390-l)
abbrev qzR (q d:ℕ):=Fin 695 × Fin 1391 × Fin q × Fin (90000000000+470114800*d)
def qx6 (D p n:ℕ) (F:ℕ->BiPoly (Polynomial K)→ₗ[K] K[X][X]):
 BiPoly (Polynomial K)→ₗ[K] (Fin 695 × Fin 1391 × Fin q × Fin n->K):=
 LinearMap.pi fun t:Fin 695 × Fin 1391 × Fin q × Fin n=>
  (lcoeff K t.2.2.2.val).comp ((g.jet D (p+(qy4 t.1.val t.2.1.val).2) t.2.2.1.val).comp (F (qy4 t.1.val t.2.1.val).1))
theorem uCQ0 (D p n:ℕ) (F:ℕ->BiPoly (Polynomial K)→ₗ[K] K[X][X]) (Q:BiPoly (Polynomial K))
 (test:g.qx6 D p n F Q=0)
 (k l u i:ℕ) (hk:k<1390) (hl:l<1390-k) (hu:u<q) (hi:i<n):
 (g.jet D (p+l) u (F k Q)).coeff i=0:=by
 have key: ∃x:Fin 695,∃y:Fin 1391,qy4 x.val y.val=(k,l):=by
  by_cases w:k<695
  ·refine ⟨⟨k,w⟩,⟨l,by omega⟩,?_⟩
   exact if_pos hl
  ·refine ⟨⟨1389-k,by omega⟩,⟨1390-l,by omega⟩,?_⟩
   unfold qy4
   dsimp only
   rw[if_neg (by omega),show 1389-(1389-k)=k by omega,show 1390-(1390-l)=l by omega]
 obtain ⟨x,y,key⟩:=key
 have h:=congrFun test (x,y,⟨u,hu⟩,⟨i,hi⟩)
 simp only [qx6,LinearMap.pi_apply,LinearMap.comp_apply,lcoeff_apply,Pi.zero_apply,key] at h
 exact h
theorem uCCQ (A B:K[X]) (J p W top:ℕ) (Q:BiPoly (Polynomial K))
 (ha:A.natDegree<=2500000) (hb:B.natDegree<=3500000) (wj:W<=24500000000) (jj:J<=22337)
 (wc:∀i,(Q.coeff i).natDegree<=W-1048575*i) (zc:∀i l,((Q.coeff i).coeff l).natDegree<=top)
 (tt:top<=q*470114800) (pp:p+1390<=470114800)
 (ld:36<=d) (sz:7000000000<=g.S.card)
 (all:∀z∈g.S,∀i,g.r z^p∣(specialize Q z).coeff i)
 (test:g.qx6 470114800 p (90000000000+470114800*d) (uqF A B J) Q=0):
 ∀k<1390,∀z∈g.S,g.r z^(p+(1390-k))∣(uqF A B J k Q).map (evalRingHom z):=by
 intro k hk
 obtain ⟨pm,zm⟩:=uAvJ A B J k W top Q ha hb wj jj wc zc
 have size:d+2*(89999999999+470114800*d)<g.S.card*d:=by
  have:=Nat.mul_le_mul_right d sz
  omega
 have loop (l:ℕ) (hl:l<=1390-k):∀z∈g.S,g.r z^(p+l)∣(uqF A B J k Q).map (evalRingHom z):=by
  induction l with
  | zero=>exact fun z hz=>uAel A B _ J k p Q z (all z hz)
  | succ l ih=>
   refine g.qbr 470114800 (p+l) 89999999999 (uqF A B J k Q) (fun i=>(zm i).trans tt) pm size (by omega) (ih (by omega)) ?_
   intro u hu
   ext i
   by_cases hi:i<90000000000+470114800*d
   ·rw[coeff_zero]
    exact g.uCQ0 470114800 p (90000000000+470114800*d) (uqF A B J) Q test k l u i hk hl hu hi
   rw[coeff_zero]
   apply coeff_eq_zero_of_natDegree_lt
   apply (g.zhJ 470114800 (p+l) u 89999999999 (uqF A B J k Q) pm).trans_lt
   have:=Nat.mul_le_mul_right d (Nat.sub_le 470114800 (p+l))
   omega
 exact loop (1390-k) le_rfl
theorem FmU (A B:K[X]) (J k W top:ℕ) (Q:BiPoly (Polynomial K))
 (ha:A.natDegree<=780000) (hb:B.natDegree<=1831075) (wj:W<=21815000000) (jj:J<=19589)
 (wc:∀i,(Q.coeff i).natDegree<=W-1048575*i) (zc:∀i l,((Q.coeff i).coeff l).natDegree<=top):
 (uqF A B J k Q).natDegree<=37999999999/\
  ∀i,((uqF A B J k Q).coeff i).natDegree<=top:=by
 change (∑i∈Finset.range (J+1),Q.coeff i*(u3R A B J i k).map C).natDegree<=_/\
  ∀l,((∑i∈Finset.range (J+1),Q.coeff i*(u3R A B J i k).map C).coeff l).natDegree<=_
 constructor
 ·apply natDegree_sum_le_of_forall_le
  intro i hi
  replace hi:=Finset.mem_range.mp hi
  refine natDegree_mul_le.trans ((Nat.add_le_add (wc i) natDegree_map_le).trans ?_)
  unfold u3R
  refine (Nat.add_le_add_left (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le (le_refl _))) _).trans ?_
  rw[natDegree_natCast,natDegree_pow,natDegree_pow]
  have h1:=Nat.mul_le_mul_left (i-k) hb
  have h2:=Nat.mul_le_mul_left (J-i) ha
  have ih:1048575*i<=21815000000:=by omega
  omega
 intro l
 rw[udi]
 apply natDegree_sum_le_of_forall_le
 intro i _
 rw[coeff_mul]
 apply natDegree_sum_le_of_forall_le
 intro ab _
 rw[coeff_map]
 exact (natDegree_mul_C_le _ _).trans (zc _ _)
def k76 (d:ℕ):ℕ:=if d<=1250 then 2600 else if d<=3770 then 1500 else 1000
theorem FNX (d:ℕ):k76 d<=2600:=by unfold k76;split_ifs<;>omega
def qzV (w k l:ℕ):ℕ × ℕ:=
 if l < (2*w)-k then (k,l) else ((2*w-1)-k,(2*w)-l)
abbrev qEi (q d:ℕ):=Fin (k76 d) × Fin (2*k76 d+1) × Fin q × Fin (38000000000+460114800*d)
def pack73 (w D p n:ℕ) (F:ℕ->BiPoly (Polynomial K)→ₗ[K] K[X][X]):
 BiPoly (Polynomial K)→ₗ[K] (Fin w × Fin (2*w+1) × Fin q × Fin n->K):=
 LinearMap.pi fun t:Fin w × Fin (2*w+1) × Fin q × Fin n=>
  (lcoeff K t.2.2.2.val).comp ((g.jet D (p+(qzV w t.1.val t.2.1.val).2) t.2.2.1.val).comp (F (qzV w t.1.val t.2.1.val).1))
theorem uCQ1 (w D p n:ℕ) (F:ℕ->BiPoly (Polynomial K)→ₗ[K] K[X][X]) (Q:BiPoly (Polynomial K))
 (test:g.pack73 w D p n F Q=0)
 (k l u i:ℕ) (hk:k<(2*w)) (hl:l<(2*w)-k) (hu:u<q) (hi:i<n):
 (g.jet D (p+l) u (F k Q)).coeff i=0:=by
 have key: ∃x:Fin w,∃y:Fin (2*w+1),qzV w x.val y.val=(k,l):=by
  by_cases hw:k<w
  ·refine ⟨⟨k,hw⟩,⟨l,by omega⟩,?_⟩
   exact if_pos hl
  ·refine ⟨⟨(2*w-1)-k,by omega⟩,⟨(2*w)-l,by omega⟩,?_⟩
   unfold qzV
   dsimp only
   rw[if_neg (by omega),show (2*w-1)-((2*w-1)-k)=k by omega,show (2*w)-((2*w)-l)=l by omega]
 obtain ⟨x,y,key⟩:=key
 have h:=congrFun test (x,y,⟨u,hu⟩,⟨i,hi⟩)
 simp only [pack73,LinearMap.pi_apply,LinearMap.comp_apply,lcoeff_apply,Pi.zero_apply,key] at h
 exact h
theorem uCCR (A B:K[X]) (J p W top:ℕ) (Q:BiPoly (Polynomial K))
 (ha:A.natDegree<=780000) (hb:B.natDegree<=1831075) (wj:W<=21815000000) (jj:J<=19589)
 (wc:∀i,(Q.coeff i).natDegree<=W-1048575*i) (zc:∀i l,((Q.coeff i).coeff l).natDegree<=top)
 (tt:top<=q*460114800) (pp:p+(2*k76 d)<=460114800)
 (ld:36<=d) (sz:7000000000<=g.S.card)
 (all:∀z∈g.S,∀i,g.r z^p∣(specialize Q z).coeff i)
 (test:g.pack73 (k76 d) 460114800 p (38000000000+460114800*d) (uqF A B J) Q=0):
 ∀k<(2*k76 d),∀z∈g.S,g.r z^(p+((2*k76 d)-k))∣(uqF A B J k Q).map (evalRingHom z):=by
 intro k hk
 obtain ⟨pm,zm⟩:=FmU A B J k W top Q ha hb wj jj wc zc
 have size:d+2*(37999999999+460114800*d)<g.S.card*d:=by
  have:=Nat.mul_le_mul_right d sz
  omega
 have loop (l:ℕ) (hl:l<=(2*k76 d)-k):∀z∈g.S,g.r z^(p+l)∣(uqF A B J k Q).map (evalRingHom z):=by
  induction l with
  | zero=>exact fun z hz=>uAel A B _ J k p Q z (all z hz)
  | succ l ih=>
   refine g.qbr 460114800 (p+l) 37999999999 (uqF A B J k Q) (fun i=>(zm i).trans tt) pm size (by omega) (ih (by omega)) ?_
   intro u hu
   ext i
   by_cases hi:i<38000000000+460114800*d
   ·rw[coeff_zero]
    exact g.uCQ1 (k76 d) 460114800 p (38000000000+460114800*d) (uqF A B J) Q test k l u i hk hl hu hi
   rw[coeff_zero]
   apply coeff_eq_zero_of_natDegree_lt
   apply (g.zhJ 460114800 (p+l) u 37999999999 (uqF A B J k Q) pm).trans_lt
   have:=Nat.mul_le_mul_right d (Nat.sub_le 460114800 (p+l))
   omega
 exact loop ((2*k76 d)-k) le_rfl
end Graph
end
end ProximityPrize.SubmissionBinaryLower.ub7
end
