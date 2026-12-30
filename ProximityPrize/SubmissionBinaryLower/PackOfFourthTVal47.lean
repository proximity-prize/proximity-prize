import ProximityPrize.SubmissionBinaryLower.NativeJetProtocol6407
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthLinearEquiv47
set_option Elab.async false
set_option linter.all false
section UnitPackOfFourthGram47
section
namespace ProximityPrize.SubmissionBinaryLower.ucD
open Polynomial ubi ucn
open scoped Classical BigOperators
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
variable {L:Type*} [Field L] [CharP L 2]
namespace Deck
section
noncomputable def tip (y:L) (a:ℕ) (U:Finset L) (b:ℕ) (ha:10000<= a/\5∣a) (hb:10000<= b/\5∣b):Deck L where
 keys:=insert [y] (U.image (fun z=>[y,z]))
 wt:=fun k => if k=[y] then a else b
 pos:=by
  intro k hk
  rcases Finset.mem_insert.mp hk with rfl | hk
  .simp
  .obtain ⟨z,_,rfl⟩:=Finset.mem_image.mp hk
   simp
 unit:=by
  intro k _
  split_ifs
  .exact ha
  .exact hb
variable (y:L) (a:ℕ) (U:Finset L) (b:ℕ) (ha:10000<= a/\5∣a) (hb:10000<= b/\5∣b)
theorem tip_cost:(tip y a U b ha hb).cost<=a^2+U.card*b^2:=by
 let V:=U.image fun z=>[y,z]
 have no:[y]∉V:=by simp[V]
 change (∑k∈insert [y] V,(if k=[y] then a else b)^2)<=_
 rw[Finset.sum_insert no,if_pos rfl]
 apply Nat.add_le_add_left
 have f:(∑k∈V,(if k=[y] then a else b)^2)=∑_k∈V,b^2:=by
  exact Finset.sum_congr rfl fun k hk=>by rw[if_neg (by rintro rfl;exact no hk)]
 rw[f,Finset.sum_const,smul_eq_mul]
 exact Nat.mul_le_mul_right _ Finset.card_image_le
theorem tip_earn (P:L[X]) :
  (tip y a U b ha hb).reward P =
   (if P.eval 0=y then a else 0)+(if P.eval 0=y/\P.coeff 1∈U then b else 0) /\
  (tip y a U b ha hb).count P<=2:=by
 have first:keyMatches [y] P↔P.eval 0=y:=by
  simp[keyMatches,coeff_zero_eq_eval_zero]
 let V:=U.image fun z=>[y,z]
 have no:[y]∉V:=by simp[V]
 have second:V.filter (fun k=>keyMatches k P)=if P.eval 0=y/\P.coeff 1∈U then {[y,P.coeff 1]} else ∅:=by
  have H (z:L):keyMatches [y,z] P↔P.eval 0=y/\P.coeff 1=z:=by
   rw[us6]
   simp only[keyMatches,List.length_singleton,Fin.forall_fin_one,Fin.val_zero,
    u2w,zero_add]
   simp[eq_comm]
  ext k
  rw[Finset.mem_filter]
  constructor
  .rintro ⟨hk,matchk⟩
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hk
   obtain ⟨eq,rfl⟩:=(H _).mp matchk
   rw[if_pos ⟨eq,hz⟩]
   exact Finset.mem_singleton_self _
  .split_ifs with h
   .intro hk
    obtain rfl:=Finset.mem_singleton.mp hk
    exact ⟨Finset.mem_image_of_mem _ h.2,(H _).mpr ⟨h.1,rfl⟩⟩
   .simp
 constructor
 .change (∑k∈insert [y] V,if keyMatches k P then (if k=[y] then a else b) else 0)=_
  rw[Finset.sum_insert no,first,if_pos rfl,<-Finset.sum_filter,second]
  split_ifs<;>simp
 .change (∑k∈insert [y] V,if keyMatches k P then 1 else 0)<=_
  rw[Finset.sum_insert no,<-Finset.sum_filter,second]
  split_ifs<;>simp
end
section
theorem raw_sum {E:List (Event L)} (d:Deck L)
  (distinct:E.Pairwise (fun x y=>x.1≠y.1)) (key:∀k,k∈d.keys↔∃ n,(k,n)∈E)
  (wt:∀e∈E,d.wt e.1=10000*e.2) (F:List L -> ℕ -> ℕ) :
  (∑k∈d.keys,F k (d.wt k))=(E.map (fun e => F e.1 (10000*e.2))).sum:=by
 have eq:d.keys=(E.map Prod.fst).toFinset:=by
  ext k
  rw[key,List.mem_toFinset,List.mem_map]
  constructor
  .rintro ⟨n,h⟩
   exact ⟨(k,n),h,rfl⟩
  .rintro ⟨⟨j,n⟩,h,rfl⟩
   exact ⟨n,h⟩
 have nd:(E.map Prod.fst).Nodup:=by
  rw[List.nodup_iff_pairwise_ne,List.pairwise_map]
  exact distinct
 rw[eq,List.sum_toFinset _ nd,List.map_map]
 apply congrArg List.sum
 apply List.map_congr_left
 intro e he
 exact congrArg (F e.1) (wt _ he)
end
section
theorem tip_spend [Infinite L] {r:L[X]} (E:ChartEvents r 0) (y:L) (m:ℕ)
  (first:∀e∈E.entries,e.1=[y]-> e.2<= m)
  (second:(E.entries.map (fun e => if e.1.length=2/\e.1.head?=some y then e.2 else 0)).sum<= m)
  (d:Deck L) (cost:d.cost=10000^2*eventCost E.entries)
  (key:∀k,k∈d.keys↔∃ n,(k,n)∈E.entries)
  (wt:∀e∈E.entries,d.wt e.1=10000*e.2)
  (a:ℕ) (U:Finset L) (b:ℕ) (ha:10000<= a/\5∣a) (hb:10000<= b/\5∣b)
  (rich:m=2 -> 3<= U.card -> 2*b<= a/\∀z∈U,∃P:L[X],
    P.eval 0=y/\P.coeff 1=z/\d.reward P<=2*10000) :
  (d.overlay (tip y a U b ha hb)).cost<=10000^2*eventCost E.entries+
   (a^2+U.card*b^2+2*((if [y]∈d.keys \/ m=2/\3<=U.card then 10000*m*a else 0)+(if U=∅\/m=2/\3<= U.card then 0 else 10000*m*b))):=by
 let V:=U.image fun z=>[y,z]
 have no:[y]∉V:=by simp[V]
 let F (k:List L):=if k∈d.keys then d.wt k*(if k=[y] then a else b) else 0
 have F1:F [y]<=10000*m*a:=by
  simp only[F,if_pos rfl]
  split_ifs with h
  .obtain ⟨n,hn⟩:=(key _).mp h
   rw[wt ([y],n) hn]
   exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (first _ hn rfl))
  .exact Nat.zero_le _
 have F2:(∑k∈V,F k)<=(if U=∅ then 0 else 10000*m*b):=by
  split_ifs with hu
  .simp[V,hu]
  let G (k:List L) (j:ℕ):=if k.length=2/\k.head?=some y then j*b else 0
  have lk:(∑k∈V,F k) = ∑k∈V.filter (·∈d.keys),G k (d.wt k):=by
   rw[Finset.sum_filter]
   apply Finset.sum_congr rfl
   intro k hk
   obtain ⟨z,_,rfl⟩:=Finset.mem_image.mp hk
   simp[F,G]
  rw[lk]
  have sub:V.filter (·∈d.keys) ⊆ d.keys:=fun _ h => (Finset.mem_filter.mp h).2
  refine le_trans (Finset.sum_le_sum_of_subset sub) ?_
  rw[raw_sum d E.distinct key wt G]
  have eq (es:List (Event L)):(es.map (fun e => G e.1 (10000*e.2))).sum=
    10000*(es.map (fun e => if e.1.length=2/\e.1.head?=some y then e.2 else 0)).sum*b:=by
   induction es with
   | nil => simp
   | cons e l ih =>
    rw[List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih]
    unfold G
    split_ifs<;>ring
  rw[eq]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ second)
 rw[u7x,cost]
 have h:=tip_cost y a U b ha hb
 rw[add_assoc]
 apply Nat.add_le_add_left
 apply Nat.add_le_add h
 apply Nat.mul_le_mul_left
 change (∑k∈insert [y] V,F k)<=_
 rw[Finset.sum_insert no]
 by_cases c:m=2/\3<= U.card
 .rw[if_pos (Or.inr c),if_pos (Or.inr c),c.1,add_zero]
  obtain ⟨hb2,contact⟩:=rich c.1 c.2
  have ne:U≠∅:=Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega))
  rw[if_neg ne,c.1] at F2
  have alt:F [y]<=10000*a\/[y]∈d.keys/\2*10000<= d.wt [y]:=by
   by_cases k:[y]∈d.keys
   .obtain ⟨n,hn⟩:=(key _).mp k
    have ew:d.wt [y]=10000*n:=wt _ hn
    by_cases small:n<=1
    .left
     simp only[F,if_pos rfl,if_pos k,ew]
     exact Nat.mul_le_mul_right _ (by omega)
    .exact Or.inr ⟨k,by omega⟩
   .exact Or.inl (by simp[F,k])
  rcases alt with few|⟨k,kd⟩
  .omega
  .have hzero:(∑k∈V,F k)=0:=by
    apply Finset.sum_eq_zero
    intro u hu
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hu
    obtain ⟨P,py,pz,pr⟩:=contact z hz
    by_cases l:[y,z]∈d.keys
    .have sub:({[y],[y,z]}:Finset (List L))⊆d.keys:=by
      intro a ha
      simp only[Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl<;>assumption
     have h:keyMatches [y] P:=by simp[keyMatches,coeff_zero_eq_eval_zero,py]
     have g:keyMatches [y,z] P:=by
      rw[us6]
      simp only[keyMatches,List.length_singleton,Fin.forall_fin_one,Fin.val_zero,u2w,zero_add]
      simp[py,pz]
     unfold reward at pr
     have cap:=(Finset.sum_le_sum_of_subset sub).trans pr
     rw[Finset.sum_insert (by simp),Finset.sum_singleton,if_pos h,if_pos g] at cap
     have b:=d.unit _ l
     omega
    .simp[F,l]
   rw[hzero,add_zero]
   exact c.1 ▸ F1
 .have fst70:F [y]<=(if [y]∈d.keys \/ m=2/\3<=U.card then 10000*m*a else 0):=by
   split
   .exact F1
   .simp [F,show [y]∉d.keys from fun u=>by tauto]
  simpa only [c,or_false] using Nat.add_le_add fst70 F2
end
end Deck
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
variable {L:Type*} [Field L] [CharP L 2]
theorem uCWH [Infinite L] {r:L[X]} (E:ChartEvents r 0) (y:L) (k m:ℕ)
  (low:k<=1) (shape:m=2*k-1\/m=2*k)
  (first:∀e∈E.entries,e.1=[y]-> e.2<= m)
  (second:(E.entries.map (fun e => if e.1.length=2/\e.1.head?=some y then e.2 else 0)).sum<= m)
  (U:Finset L) (size:U.card<= m+1)
  (other:¬(m=2/\U.card=2))
  (rich:m=2 -> 3<= U.card -> ∀z∈U,∃P:L[X],
    P.eval 0=y/\P.coeff 1=z/\eventReward E.entries P<=2) :
  ∃ d:Deck L,d.cost<=10000^2*eventCost E.entries+(if k=0 then 40500^2/2 else 2450250000) /\
  [y]∈d.keys/\(k=1->40500<=d.wt [y]) /\
  ∀ P:L[X],(m≠1 -> P.eval 0=y-> P.coeff 1∈U) ->
   10000*eventReward E.entries P+(if P.eval 0=y then 40500 else 0)<= d.reward P/\d.count P<=eventReward E.entries P+2:=by
 obtain ⟨d,c,rwds,keys,wts⟩:=u8R E.entries E.distinct E.positive E.nonemptyKey
 by_cases sm:k=1/\Tip52.weight d [y]<=10000
 .obtain ⟨e,price,ekey,ewt,pay⟩:=Tip52.ufk d y sm.2
  refine ⟨e,by rw[sm.1,if_neg (by decide),<-c];exact price,ekey,fun _=>ewt,?_⟩
  intro P _
  obtain ⟨h,r⟩:=pay P
  rw[(rwds P).1] at h
  exact ⟨h,r.trans (Nat.add_le_add_right (rwds P).2 _)⟩
 let a:=if m=1 then 40500 else if U.card<=1 then (if k=0 then 20250 else 20500) else 27000
 let b:=if U.card<=1 then (if k=0 then 20250 else 20000) else 13500
 let V:=if m=1 then ∅ else U
 have ha:10000<= a/\5∣a:=by unfold a;split_ifs<;>exact ⟨by decide,by decide⟩
 have hb:10000<= b/\5∣b:=by unfold b;split_ifs<;>exact ⟨by decide,by decide⟩
 refine ⟨d.overlay (Deck.tip y a V b ha hb),?_,Finset.mem_union.mpr (Or.inr (Finset.mem_insert_self _ _)),?_,?_⟩
 .have hx:m=2 -> 3<= V.card -> 2*b<= a/\∀z∈V,∃P:L[X],
    P.eval 0=y/\P.coeff 1=z/\d.reward P<=2*10000:=by
   intro mm q
   have vu:V=U:=by simp[V,mm]
   rw[vu] at q ⊢
   refine ⟨by simp[a,b,mm,show ¬ U.card<=1 by lia],?_⟩
   intro z hz
   obtain ⟨P,py,pz,pr⟩:=rich mm q z hz
   exact ⟨P,py,pz,by rw[(rwds P).1];lia⟩
  refine (Deck.tip_spend E y m first second d c keys wts a V b ha hb hx).trans ?_
  apply Nat.add_le_add_left
  have choices:(k=0/\m=0)\/(k=1/\m=1)\/(k=1/\m=2):=by lia
  by_cases unn:[y]∈d.keys <;>
   rcases choices with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
   norm_num[V,a,b,unn] <;> (try split_ifs) <;> lia
 .intro h1
  have big:10000<Tip52.weight d [y]:=by exact lt_of_not_ge (fun h=>sm ⟨h1,h⟩)
  have unn:[y]∈d.keys:=by
   by_contra bad
   simp[Tip52.weight,bad] at big
  obtain ⟨u,hu⟩:=(keys _).mp unn
  have hu0:d.wt [y]=10000*u:=wts _ hu
  simp only[Tip52.weight,if_pos unn] at big
  simp only[Deck.overlay,Deck.tip,Finset.mem_insert,true_or,↓reduceIte,if_pos unn]
  unfold a;split_ifs<;>lia
 .intro P sl
  have z:=Deck.tip_earn y a V b ha hb P
  obtain ⟨earn,count⟩:=rwds P
  refine ⟨?_,(Deck.u48 _ _ _).trans (Nat.add_le_add count z.2)⟩
  rw[Deck.u49,earn,z.1]
  apply Nat.add_le_add_left
  by_cases h:P.eval 0=y
  .by_cases j:m=1
   .simp[a,j,h]
   .have mem:P.coeff 1∈V:=by simpa [V,j] using sl j h
    simp only[h,mem,true_and,if_true]
    unfold a b
    split_ifs<;>lia
  .simp[h]
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2] [Infinite L]
private theorem uACK {A B:Type*} (L:List A) (f:A-> List B) (g:B->ℕ) :
  ((L.flatMap f).map g).sum=(L.map (fun a => ((f a).map g).sum)).sum:=by
 induction L with
 | nil => rfl
 | cons x xs ih => simp[List.flatMap_cons,List.map_append,List.sum_append,ih]
private noncomputable def pair47 (y:L) (e:Event L):ℕ :=
 if e.1.length=2/\e.1.head?=some y then e.2 else 0
private theorem sec47 {B:ℕ} (y:L) (m:ℕ) (T:List (JetTree L[X] B))
  (ok:∀ t∈T,t.admissible (evalRingHom 0:L[X]→+*L))
  (unique:T.Pairwise (fun t u => t.center.eval 0≠u.center.eval 0))
  (bounded:∀t∈T,t.center.eval 0=y -> t.mass<= m) :
  ((T.flatMap JetTree.entries).map (pair47 y)).sum<= m:=by
 classical
 have none (t:JetTree L[X] B) (h:t.center.eval 0≠y) :
   (t.entries.map (pair47 y)).sum=0:=by
  have z:t.entries.map (pair47 y)=t.entries.map (fun _=>0):=by
   apply List.map_congr_left
   intro e he
   obtain ⟨r,er⟩:=t.entries_head _ he
   simp[pair47,er,h]
  simp[z]
 rw[uACK]
 induction T with
 | nil => simp
 | cons t T ih =>
  rw[List.pairwise_cons] at unique
  rw[List.map_cons,List.sum_cons]
  by_cases h:t.center.eval 0=y
  .have z:T.map (fun a => (a.entries.map (pair47 y)).sum)=T.map (fun _ => 0):=by
    apply List.map_congr_left
    intro a ha
    exact none a (fun aa => unique.1 a ha (h.trans aa.symm))
   have u:t.entries.map (pair47 y) =
     t.entries.map (fun e => if e.1.length=2 then e.2 else 0):=by
    apply List.map_congr_left
    intro e he
    obtain ⟨r,er⟩:=t.entries_head _ he
    simp[pair47,er,h]
   rw[z,u]
   simpa using (t.second_key_mass (ok t (by simp))).trans (bounded t (by simp) h)
  .rw[none t h,zero_add]
   exact ih (fun a ha => ok a (List.mem_cons_of_mem _ ha)) unique.2
    (fun a ha => bounded a (List.mem_cons_of_mem _ ha))
private theorem uA2c (x y:L) (p:BiPoly L) :
  shiftBi 0 y (shiftBi x 0 p)=shiftBi x y p:=by
 have e:compRingHom (C (0:L)+X)=RingHom.id (L[X]):=by
  apply RingHom.ext
  intro q
  change q.comp (C (0:L)+X)=q
  simp
 unfold shiftBi
 rw[e,Polynomial.map_id]
 simp
private theorem uCWL (B:ℕ) (p q:BiPoly L) (d e:ℕ)
  (dp:0< d) (ep:0< e) (pd:p.natDegree<= d) (qd:q.natDegree<= e)
  (pn:p≠0) (qn:q≠0) (prim:residue p≠0\/residue q≠0) :
  ∀ (y:L) (m:ℕ),(¬OrdinaryOrder (shiftBi 0 y p) (m+1)\/¬OrdinaryOrder (shiftBi 0 y q) (m+1)) ->
  ∃ R:LocalReceipt B p q d e,(∀e∈R.events,e.1.head?=some y-> e.2<= m) /\
   (R.events.map (pair47 y)).sum<= m:=by
 obtain ⟨cap,hcap,Er,spend⟩:=uAup B p q d e dp ep pd qd pn qn prim
 let E:=Er.core
 let events:=E.trees.flatMap JetTree.entries
 intro y m higher
 have bound:∀ t∈E.trees,t.center.eval 0=y -> t.mass<= m:=by
  intro t ht ey
  obtain ⟨y',cy,op,oq,_⟩:=Er.exactRoots t ht
  rw[cy,eval_C] at ey
  subst y'
  by_contra! h
  exact higher.elim (fun a => a (uAGx _ h op)) (fun b => b (uAGx _ h oq))
 refine ⟨⟨events,uAvP E.trees E.admissible E.distinct,?_,?_,?_,?_,?_⟩,?_,?_⟩
 .intro x mem
  obtain ⟨t,ht,xt⟩:=List.mem_flatMap.mp mem
  exact t.entries_pos (E.admissible t ht) x xt
 .intro x mem
  obtain ⟨t,_,xt⟩:=List.mem_flatMap.mp mem
  exact t.entries_nonempty_key x xt
 .unfold eventCost
  rw[uACK]
  have eq:(E.trees.map (fun t => (t.entries.map (fun e => e.2^2)).sum))=
    E.trees.map JetTree.squareMass:=by
   apply List.map_congr_left
   intro c _
   exact c.entries_squareMass
  rw[eq]
  exact spend
 .intro s sn le
  unfold eventReward
  rw[uACK]
  have eq:(E.trees.map (fun t => (t.entries.map (fun e => if keyMatches e.1 s then e.2 else 0)).sum))=
    E.trees.map (fun t => t.reward s):=by
   apply List.map_congr_left
   intro c _
   exact c.entries_reward s
  rw[eq]
  exact E.earns s sn le
 .intro j hj
  obtain ⟨tree,ht,he⟩:=List.mem_flatMap.mp hj
  have tm:tree.mass<=(E.trees.map JetTree.mass).sum:=by
   apply List.le_sum_of_mem
   exact List.mem_map.mpr ⟨tree,ht,rfl⟩
  exact (tree.entries_weight_le (E.admissible tree ht) j he).trans
   (tm.trans (E.mass.trans hcap))
 .intro e he first
  obtain ⟨t,ht,et⟩:=List.mem_flatMap.mp he
  obtain ⟨r,er⟩:=t.entries_head e et
  exact (t.entries_weight_le (E.admissible t ht) e et).trans
   (bound t ht (by simpa [er] using first))
 .exact sec47 y m E.trees E.admissible E.distinct bound
private theorem uBEu (f h:BiPoly L):resultant h f 4 5=resultant f h 5 4:=by
 simpa only [show (-1:L[X])^(4*5:ℕ)=1 by norm_num,one_mul] using
  (resultant_comm h f 4 5)
private theorem uBAC (f h:BiPoly L) (hz:resultant f h 5 4≠0) :
  f≠0/\h≠0:=by
 constructor
 .intro e
  apply hz
  rw[e,resultant_zero_left]
  simp
 .intro e
  apply hz
  rw[e,resultant_zero_right]
  simp
theorem uAHn (p:L[X]) (x:L) (pn:p≠0) :
  rootMultiplicity 0 (taylor x p)=rootMultiplicity x p:=by
 have tn:taylor x p≠0:=fun z => pn ((taylorEquiv x).injective (by simpa using z))
 have e (m:ℕ):m<= rootMultiplicity 0 (taylor x p)↔m<= rootMultiplicity x p:=by
  rw[le_rootMultiplicity_iff tn,le_rootMultiplicity_iff pn,C_0,sub_zero]
  exact uqU _ _ _
 exact le_antisymm ((e _).mp le_rfl) ((e _).mpr le_rfl)
theorem uCWI (B:ℕ) (f h:BiPoly L) (x:L)
  (fc:f.natDegree<=5) (hc:h.natDegree=4)
  (prim:residue (shiftBi x 0 f)≠0\/residue (shiftBi x 0 h)≠0) (rn:resultant f h 5 4≠0)
  (y:L) (m:ℕ)
  (hm:¬OrdinaryOrder (shiftBi x y f) (m+1)\/¬OrdinaryOrder (shiftBi x y h) (m+1)) :
  ∃ E:ChartEvents (taylor x (resultant f h 5 4)) 0,
  (∀e∈E.entries,e.1.head?=some y-> e.2<= m) /\
  (E.entries.map (fun e => if e.1.length=2/\e.1.head?=some y then e.2 else 0)).sum<= m/\∀ P:L[X],
   h.eval P≠0 -> f.eval P=h.eval P*P.derivative -> rootMultiplicity x (h.eval P)<= B ->
   eventReward E.entries (taylor x P)=rootMultiplicity x (h.eval P):=by
 let fₓ:=shiftBi x 0 f
 let hₓ:=shiftBi x 0 h
 have hd:hₓ.natDegree=4:=(uo8 h x 0).trans hc
 have fd:fₓ.natDegree<=5:=(uo8 f x 0).le.trans fc
 have en:resultant hₓ fₓ 4 5=taylor x (resultant f h 5 4):=by
  rw[uAHx h f x 0 4 5 hc fc,uBEu]
  simp[taylor_apply,add_comm]
 have nz:resultant fₓ hₓ 5 4≠0:=by
  rw[<-uBEu,en]
  exact fun z => rn ((taylorEquiv x).injective (by simpa using z))
 obtain ⟨fne,hne⟩:=uBAC _ _ nz
 have hh:h≠0:=(uBAC _ _ rn).2
 obtain ⟨E,one,two⟩:=uCWL B hₓ fₓ 4 5 (by decide) (by decide) hd.le fd hne fne
  prim.symm y m (by unfold hₓ fₓ; rw[uA2c,uA2c]; exact hm.symm)
 refine ⟨⟨E.events,E.distinct,E.positive,E.nonemptyKey,?_,by simpa using E.weightUpper⟩,one,two,?_⟩
 .simpa only [zero_add,<-en] using E.spend
 .intro P hn graph bound
  have he:hₓ.eval (taylor x P)=taylor x (h.eval P):=by
   simpa only [C_0,sub_zero] using unu P h x 0
  have fe:fₓ.eval (taylor x P)=taylor x (f.eval P):=by
   simpa only [C_0,sub_zero] using unu P f x 0
  have hn':hₓ.eval (taylor x P)≠0:=by
   rw[he]
   exact fun z => hn ((taylorEquiv x).injective (by simpa using z))
  have eq:fₓ.eval (taylor x P)=hₓ.eval (taylor x P)*(taylor x P).derivative:=by
   rw[he,fe,graph,taylor_mul,taylor_derivative]
  have er:ulg hₓ fₓ (taylor x P)=rootMultiplicity x (h.eval P):=by
   rw[uAg3 hₓ fₓ _ _ hn' eq,he]
   exact uAHn _ _ hn
  exact (E.earn _ hn' (by rw[er]; exact bound)).trans er
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2] [Infinite L]
private theorem uDbD (m:ℕ) (f h v w:BiPoly L) (x y:L)
  (dv:blow (shiftBi x y f)=C (X:L[X])^m*v)
  (dw:blow (shiftBi x y h)=C (X:L[X])^m*w)
  (ve:∀ i,i%2=1 -> (residue v).coeff i=0)
  (we:∀ i,i%2=1 -> (residue w).coeff i=0)
  (primitive:residue v≠0\/residue w≠0) :
  ∃ G:L[X],G≠0/\G.natDegree<= m+1/\∀ P:L[X],
   P.eval x=y -> f.eval P=h.eval P*P.derivative ->
   G.eval ((taylor x P).coeff 1)=0 /\
   (m=2 -> 3<= G.roots.toFinset.card -> h.eval P≠0 -> rootMultiplicity x (h.eval P)<= m):=by
 have deriv (a:L[X]) (ha:∀ i,i%2=1-> a.coeff i=0):a.derivative=0:=by
  ext j
  rw[coeff_derivative,coeff_zero]
  by_cases h:(j+1)%2=1
  .rw[ha _ h,zero_mul]
  .have hh:((j+1:ℕ):L)=0:=(CharP.cast_eq_zero_iff L 2 (j+1)).mpr (Nat.dvd_of_mod_eq_zero (by omega))
   rw[Nat.cast_add,Nat.cast_one] at hh
   rw[hh,mul_zero]
 let G:=residue v+X*residue w
 have gn:G≠0:=by
  intro z
  have d:=congrArg (derivative (R:=L)) z
  simp[G,deriv _ ve,deriv _ we] at d
  simp[G,d] at z
  exact primitive.elim (fun p=>p z) (fun p=>p d)
 have gd:G.natDegree<= m+1:=by
  apply (natDegree_add_le _ _).trans
  have u:=uzK _ _ _ dv
  have v:=uzK _ _ _ dw
  have t:=natDegree_mul_le (p:=(X:L[X])) (q:=residue w)
  rw[natDegree_X] at t
  exact max_le (by omega) (t.trans (by omega))
 refine ⟨G,gn,gd,?_⟩
 .intro P fit eq
  have candidate:(taylor x P-C y).eval 0=0:=by simp[taylor_eval,fit]
  obtain ⟨U,u⟩:=X_dvd_iff.mpr (by simpa only [coeff_zero_eq_eval_zero] using candidate)
  have q (a b:BiPoly L) (d:blow (shiftBi x y a)=C (X:L[X])^m*b) :
    (X:L[X])^m*b.eval U=taylor x (a.eval P):=by
   have e:(C (X:L[X])*X:BiPoly L).eval U=taylor x P-C y:=by
    rw[eval_mul,eval_C,eval_X]
    exact u.symm
   have t:=congrArg (fun a:BiPoly L => a.eval U) d
   simp only[blow,coe_compRingHom,eval_comp,e,eval_mul,eval_pow,eval_C,unu] at t
   exact t.symm
  have order:v.eval U=w.eval U*(taylor x P).derivative:=by
   apply mul_left_cancel₀ (pow_ne_zero m X_ne_zero)
   rw[<-mul_assoc,q _ _ dv,q _ _ dw,eq,taylor_mul,taylor_derivative]
  have J:=congrArg (eval (0:L)) order
  have der:(taylor x P).derivative.eval 0=(taylor x P).coeff 1:=by
   rw[<-coeff_zero_eq_eval_zero,coeff_derivative]
   simp
  rw[ute v U,eval_mul,ute w U,der] at J
  have first:U.eval 0=(taylor x P).coeff 1:=by
   have E:=congrArg (fun p:L[X] => p.coeff 1) u
   rw[coeff_sub,coeff_C] at E
   have ed:(X*U).coeff 1=U.coeff 0:=by simpa only [Nat.zero_add] using coeff_X_mul U 0
   rw[if_neg (by decide:(1:ℕ)≠0),sub_zero,ed,coeff_zero_eq_eval_zero] at E
   exact E.symm
  rw[first] at J
  have gx:G.IsRoot ((taylor x P).coeff 1):=by
   simp only[IsRoot,G,eval_add,eval_mul,eval_X,J,mul_comm ((taylor x P).coeff 1),
    CharTwo.add_self_eq_zero]
  refine ⟨gx,?_⟩
  intro me card hn
  have gr:G.roots.Nodup:=by
   apply Multiset.toFinset_card_eq_card_iff_nodup.mp
   exact le_antisymm (Multiset.toFinset_card_le _) ((card_roots' _).trans (gd.trans (by omega)))
  have n:(w.eval U).eval 0≠0:=by
   rw[ute w U,first]
   intro t
   have q:G.derivative.IsRoot ((taylor x P).coeff 1):=by
    rw[show G.derivative=residue w by simp[G,deriv _ ve,deriv _ we]]
    exact t
   have h:=(one_lt_rootMultiplicity_iff_isRoot gn).mpr ⟨gx,q⟩
   rw[<-count_roots] at h
   exact h.not_ge ((Multiset.nodup_iff_count_le_one.mp gr) _)
  have wn:w.eval U≠0:=fun v=>n (by rw[v,eval_zero])
  rw[<-uAHn _ _ hn,<-q _ _ dw,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) wn)]
  have w0:rootMultiplicity 0 (w.eval U)=0:=rootMultiplicity_eq_zero n
  rw[w0,add_zero,me,pow_two,rootMultiplicity_mul (mul_ne_zero X_ne_zero X_ne_zero)]
  simp[show rootMultiplicity 0 (X:L[X])=1 by simpa using (rootMultiplicity_X_sub_C_self (x:=(0:L)))]
theorem uCWQ (f h:BiPoly L) (x y:L)
  (k m:ℕ) (low:k<=1) (shape:m=2*k-1\/m=2*k)
  (fo:OrdinaryOrder (shiftBi x y f) m) (ho:OrdinaryOrder (shiftBi x y h) m)
  (exactm:¬OrdinaryOrder (shiftBi x y f) (m+1)\/¬OrdinaryOrder (shiftBi x y h) (m+1))
  (hodd:∀j:ℕ,j%2=1-> (shiftBi x y h).coeff j=0)
  (fodd:∀a b:ℕ,a%2=1-> b%2=1->((shiftBi x y f).coeff b).coeff a=0) :
  ∃ U:Finset L,U.card<= m+1/\∀ P:L[X],f.eval P=h.eval P*P.derivative ->
   m≠1 -> (taylor x P).eval 0=y -> (taylor x P).coeff 1∈U /\
    (m=2 -> 3<= U.card -> h.eval P≠0 -> rootMultiplicity x (h.eval P)<= m):=by
 classical
 by_cases one:m=1
 .exact ⟨∅,by simp,fun _ _ h => (h one).elim⟩
 have even:m%2=0:=by omega
 obtain ⟨v,dv⟩:=upL _ _ fo
 obtain ⟨w,dw⟩:=upL _ _ ho
 have ve:=uBEp _ _ _ (fun j odd le => fodd _ j (by omega) odd) dv
 have we:=uBEp _ _ _ (fun j odd _ => by rw[hodd j odd,coeff_zero]) dw
 have prim:residue v≠0\/residue w≠0:=exactm.imp
  (fun p => uxE _ _ _ fo p dv)
  (fun p => uxE _ _ _ ho p dw)
 obtain ⟨G,gn,gd,hit⟩:=uDbD m f h v w x y dv dw ve we prim
 refine ⟨G.roots.toFinset,(Multiset.toFinset_card_le _).trans ((card_roots' _).trans gd),?_⟩
 intro P graph _ atzero
 obtain ⟨g,b⟩:=hit P (by simpa [taylor_apply] using atzero) graph
 exact ⟨Multiset.mem_toFinset.mpr ((mem_roots gn).mpr g),b⟩
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2] [Infinite L]
theorem uCDY (B:ℕ) (f h:BiPoly L) (x y:L)
  (fc:f.natDegree<=5) (hc:h.natDegree=4)
  (prim:residue (shiftBi x 0 f)≠0\/residue (shiftBi x 0 h)≠0) (rn:resultant f h 5 4≠0)
  (k m:ℕ) (low:k<=1) (shape:m=2*k-1\/m=2*k)
  (fo:OrdinaryOrder (shiftBi x y f) m) (ho:OrdinaryOrder (shiftBi x y h) m)
  (exactm:¬OrdinaryOrder (shiftBi x y f) (m+1)\/¬OrdinaryOrder (shiftBi x y h) (m+1))
  (hodd:∀j:ℕ,j%2=1-> (shiftBi x y h).coeff j=0)
  (fodd:∀a b:ℕ,a%2=1-> b%2=1->((shiftBi x y f).coeff b).coeff a=0)
  (fe:∀j,(shiftBi x y f).coeff (2*j+1)=((shiftBi x y h).coeff (2*j)).derivative) :
  ∃ d:Deck L,d.cost<=10000^2*(rootMultiplicity x (resultant f h 5 4)) +
   (if k=0 then 40500^2/2 else 2450250000) /\
  [y]∈d.keys/\(k=1->40500<=d.wt [y]) /\
  ∀ P:L[X],h.eval P≠0 -> f.eval P=h.eval P*P.derivative ->
   rootMultiplicity x (h.eval P)<= B ->
   10000*rootMultiplicity x (h.eval P)+(if P.eval x=y then 40500 else 0)<= d.reward (taylor x P) /\
    d.count (taylor x P)<= rootMultiplicity x (h.eval P)+2:=by
 obtain ⟨E,one,two,earn⟩:=uCWI B f h x fc hc prim rn y m exactm
 obtain ⟨U,sz,slope⟩:=uCWQ f h x y k m low shape fo ho exactm hodd fodd
 let V:=U.filter fun z=>∃P:L[X],(taylor x P).eval 0=y/\(taylor x P).coeff 1=z /\
    h.eval P≠0/\f.eval P=h.eval P*P.derivative/\rootMultiplicity x (h.eval P)<= B
 have vu:V.card<= U.card:=Finset.card_filter_le _ _
 have rich:m=2 -> 3<= V.card -> ∀z∈V,∃P:L[X],
    P.eval 0=y/\P.coeff 1=z/\eventReward E.entries P<=2:=by
  intro mm cnt z hz
  obtain ⟨_,P,py,pz,hn,gr,le⟩:=Finset.mem_filter.mp hz
  refine ⟨taylor x P,py,pz,?_⟩
  rw[earn P hn gr le]
  exact ((slope P gr (by omega) py).2 mm (cnt.trans vu) hn).trans mm.le
 have tn:taylor x (resultant f h 5 4)≠0 :=
  fun z => rn ((taylorEquiv x).injective (by simpa using z))
 have cap:eventCost E.entries <= rootMultiplicity x (resultant f h 5 4):=by
  rw[<-uAHn _ _ rn,le_rootMultiplicity_iff tn,C_0,sub_zero]
  simpa only [zero_add] using E.spend
 by_cases pair:m=2/\V.card=2
 .obtain ⟨rfl,szV⟩:=pair
  obtain ⟨d,c,raw,keys,wts⟩:=u8R E.entries E.distinct E.positive E.nonemptyKey
  have ws (s:List L) (hy:s.head?=some y):
    Tip52.weight d s=0\/Tip52.weight d s=10000\/Tip52.weight d s=20000:=by
   unfold Tip52.weight
   by_cases h:s∈d.keys
   .obtain ⟨n,hn⟩:=(keys _).mp h
    have wt:d.wt s=10000*n:=wts (s,n) hn
    have le:n<=2:=one (s,n) hn hy
    rw[ite_eq_left h,wt]
    omega
   .exact Or.inl (ite_eq_right h)
  let F (P:L[X]):Prop:=h.eval P≠0/\f.eval P=h.eval P*P.derivative/\rootMultiplicity x (h.eval P)<= B
  have full (z:L) (hz:z∈V):∃P,F P/\(taylor x P).eval 0=y/\(taylor x P).coeff 1=z:=by
   obtain ⟨_,P,py,pz,hp⟩:=Finset.mem_filter.mp hz
   exact ⟨P,hp,py,pz⟩
  have hit (P:L[X]) (hp:F P) (py:(taylor x P).eval 0=y):(taylor x P).coeff 1∈V:=
   Finset.mem_filter.mpr ⟨(slope P hp.2.1 (by decide) py).1,P,py,rfl,hp⟩
  have value (P:L[X]) (hp:F P):d.reward (taylor x P)=10000*rootMultiplicity x (h.eval P):=by
   rw[(raw _).1,earn P hp.1 hp.2.1 hp.2.2]
  obtain ⟨e,price,ekey,ewt,pay⟩:=Tip52.branch f h x y fc hc fo ho exactm hodd fodd fe V szV d ws F
   (fun _ hp=>⟨hp.1,hp.2.1⟩) value full hit
  refine ⟨e,?_,ekey,fun _=>ewt,?_⟩
  .rw[c] at price
   rw[ite_eq_right (show k≠0 by omega)]
   exact price.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ cap) _)
  intro P pn eq b
  have hp:F P:=⟨pn,eq,b⟩
  obtain ⟨reward,count⟩:=pay P hp
  rw[value P hp,show (taylor x P).eval 0=P.eval x by simp[taylor_apply]] at reward
  have cnt:=(raw (taylor x P)).2
  rw[earn P pn eq b] at cnt
  exact ⟨reward,count.trans (Nat.add_le_add_right cnt _)⟩
 obtain ⟨d,cost,dkey,dwt,reward⟩:=uCWH E y k m low shape
  (fun e he first=>one e he (by rw[first];rfl)) two V (vu.trans sz) pair rich
 refine ⟨d,?_,dkey,dwt,?_⟩
 .exact cost.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ cap) _)
 .intro P pn eq b
  have r:=reward (taylor x P) (fun mm py=>Finset.mem_filter.mpr
   ⟨(slope P eq mm py).1,P,py,rfl,pn,eq,b⟩)
  rw[earn P pn eq b,show (taylor x P).eval 0=P.eval x by simp[taylor_apply]] at r
  exact r
end
end ProximityPrize.SubmissionBinaryLower.ucD
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucD
open Polynomial ubi ucn ubY
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
open ukp ubw ucZ udR ucb
open ubl (wY)
namespace N47
variable {u₀ u₁:I-> K} {q:ℕ} (g:Model u₀ u₁ q)
local notation "Q" => K[X][X]
local notation "CP" => ContactPoly (Polynomial K)
private theorem sep47 (p:Q) (ip:Irreducible p):∃ k j,¬p∣(g.F.coeff k).coeff j:=by
 by_contra! h
 have div:C (C p)∣g.F:=(C_dvd_iff_dvd_coeff _ _).mpr
  (fun k => (C_dvd_iff_dvd_coeff _ _).mpr (h k))
 obtain ⟨r,rr⟩:=div
 have ur:=(g.irreducible.isUnit_or_isUnit rr).resolve_left
  (fun u => ip.not_isUnit (isUnit_C.mp (isUnit_C.mp u)))
 have ht:=g.slope
 rw[rr] at ht
 have l:=natDegree_mul_le (p:=(C (C p):CP)) (q:=r)
 rw[ht,natDegree_C,natDegree_eq_zero_of_isUnit ur] at l
 exact (by omega)
theorem uAp6 (cap:g.WF<=5671510) (k j:ℕ) :
  ((g.F.coeff k).coeff j).natDegree<=5671510/\seedDegree ((g.F.coeff k).coeff j)<=1811:=by
 let r:=(g.F.coeff k).coeff j
 constructor
 .by_cases eq:r=0
  .change r.natDegree<=_
   simp[eq]
  have t:=(ug4 _ _ _).mp g.fw.le k j r.natDegree
   (by change r.coeff r.natDegree≠0; rw[coeff_natDegree]; exact leadingCoeff_ne_zero.mpr eq)
  exact le_trans (Nat.le.intro (by simp[Nat.add_assoc]:r.natDegree+(j*wY+k*(wY-1))=r.natDegree+j*wY+k*(wY-1))) (t.trans cap)
 .apply (uur _ _).mpr
  intro i
  by_cases hz:r.coeff i=0
  .change (r.coeff i).natDegree<=_
   simp[hz]
  exact (Nat.le_add_right _ _).trans ((wYZ_le_iff _ _ _).mp g.qz k j i hz)
private theorem uBFk (p:Q):wdegBi 0 p<= seedDegree p:=by
 apply (uoe _ _ _).mpr
 intro j i nz
 rw[mul_zero,add_zero]
 exact (le_natDegree_of_ne_zero nz).trans ((uur p _).mp le_rfl _)
noncomputable def spec47 (z:K):K[X] →+* L:=ι.comp (evalRingHom z)
noncomputable def bad47 (z:K) (v:L):Prop :=
 ∀ k j:ℕ,(((g.F.coeff k).coeff j).map (spec47 z)).eval v=0
private def Guard (p:Q):Prop := ∃b:K[X],b≠0 /\
 b.natDegree<=5671510*seedDegree p+p.natDegree*1811 /\
 ∀ (z:K) (v:L),(p.map (spec47 z))≠0 -> (p.map (spec47 z)).eval v=0 -> bad47 g z v -> b.eval z=0
private theorem uAZs (p:Q) (dp:p.natDegree=0):Guard g p:=by
 refine ⟨1,one_ne_zero,by simp,?_⟩
 intro z v nz ev _
 have de:=natDegree_map_le (p:=p) (f:=spec47 z)
 have he:=eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (de.trans dp.le))
 rw[he,eval_C] at ev
 exact (nz (he.trans (by rw[ev,C_0]))).elim
private theorem uBUX (cap:g.WF<=5671510) (p:Q) (ip:Irreducible p):Guard g p:=by
 by_cases dz:p.natDegree=0
 .exact uAZs g p dz
 obtain ⟨k,j,nd⟩:=sep47 g p ip
 let r:=(g.F.coeff k).coeff j
 have rn:=u9j.uBEt p r ip (by omega) nd
 refine ⟨_,rn,?_,?_⟩
 .obtain ⟨rd,s⟩:=uAp6 g cap k j
  have d:=urX 0 _ 1811 p.natDegree r.natDegree p r
   (uBFk p) ((uBFk r).trans s) le_rfl le_rfl
  rw[mul_zero,Nat.sub_zero] at d
  exact d.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ rd) _)
 .intro z v _ ev all
  have h:=uoN.u7K
   (natDegree_map_le (p:=p) (f:=spec47 z)) (natDegree_map_le (p:=r) (f:=spec47 z))
   (by omega) ev (all k j)
  rw[resultant_map_map] at h
  exact ι.injective (h.trans (map_zero ι).symm)
private theorem uBUW (cap:g.WF<=5671510) (p:Q):Guard g p:=by
 induction p using WfDvdMonoid.induction_on_irreducible with
 | zero => exact uAZs g 0 natDegree_zero
 | unit u hu => exact uAZs g u (natDegree_eq_zero_of_isUnit hu)
 | mul u i un ip ih =>
  obtain ⟨b,bn,bd,bz⟩:=uBUX g cap i ip
  obtain ⟨a,an,ad,az⟩:=ih
  refine ⟨b*a,mul_ne_zero bn an,?_,?_⟩
  .rw[natDegree_mul bn an,natDegree_mul ip.ne_zero un,uAWx ip.ne_zero un]
   omega
  .intro z v nz ev all
   rw[Polynomial.map_mul,mul_ne_zero_iff] at nz
   rw[Polynomial.map_mul,eval_mul,mul_eq_zero] at ev
   rw[eval_mul]
   exact ev.elim (fun e => mul_eq_zero_of_left (bz z v nz.1 e all) _)
    (fun e => mul_eq_zero_of_right _ (az z v nz.2 e all))
def Clean (z:K):Prop :=
 (∀v:L,¬bad47 g z v)/\wdeg wY (ubu g.F z)=g.WF
theorem uAak (l:5242874<= g.WF) (cap:g.WF<=5671510) :
  ∃A:Finset K,A.card<=21000000000/\∀z:K,z∉A-> Clean g z:=by
 classical
 have hw:=(ug4 _ _ _).mp g.fw.le
 have top:∃k j i:ℕ,((g.F.coeff k).coeff j).coeff i≠0/\i+j*wY+k*(wY-1)=g.WF:=by
  by_contra! no
  have d:wdeg wY g.F<=g.WF-1:=by
   apply (ug4 _ _ _).mpr
   intro k j i n
   have:=hw k j i n
   have:=no k j i n
   omega
  rw[g.fw] at d
  omega
 obtain ⟨k,j,i,n,e⟩:=top
 let p:=(g.F.coeff k).coeff j
 obtain ⟨b,bn,bd,bz⟩:=uBUW g cap p
 have bn':b*p.coeff i≠0:=mul_ne_zero bn n
 refine ⟨(b*p.coeff i).roots.toFinset,?_,?_⟩
 .have c:=((wYZ_le_iff _ _ _).mp g.qz k j i n)
  have h:=uAp6 g cap k j
  apply (Multiset.toFinset_card_le _).trans
  apply (card_roots' _).trans
  rw[natDegree_mul bn n]
  unfold p at *
  omega
 intro z nz
 have none:(b*p.coeff i).eval z≠0 :=
  fun h => nz (Multiset.mem_toFinset.mpr ((mem_roots bn').mpr h))
 rw[eval_mul,mul_ne_zero_iff] at none
 constructor
 .intro v bad
  apply none.1 (bz z v _ (bad k j) bad)
  intro zp
  have le:(p.map (spec47 z)).coeff i=(0:L[X]).coeff i:=congrArg (fun t:L[X] => t.coeff i) zp
  rw[coeff_map,coeff_zero] at le
  exact none.2 (ι.injective (le.trans (map_zero ι).symm))
 .apply le_antisymm
  .apply (ug4 _ _ _).mpr
   intro c a d nd
   apply hw c a d
   intro eq
   apply nd
   simp[ubu,coeff_map,eq]
  .have h:((ubu g.F z).coeff k |>.coeff j).coeff i≠0:=by
    simpa only [ubu,coeff_map,coe_mapRingHom,coe_evalRingHom] using none.2
   exact e.ge.trans ((ug4 _ _ _).mp le_rfl _ _ _ h)
end N47
end ProximityPrize.SubmissionBinaryLower.ucD
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 900000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
end ubr
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
open ucb BCHKSSubstitutionVanish
open ubx (uhQ)
namespace Pay47
end Pay47
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
namespace ProximityPrize.SubmissionBinaryLower.ucD
open Polynomial ubi ucn
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
section
local notation (priority := high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2]
variable [Infinite L]
section
theorem uAre {r:L[X]} {x:L} (rn:r≠0) {n:ℕ} (E:ChartEvents (taylor x r) n) :
  n+eventCost E.entries<= rootMultiplicity x r:=by
 have tn:taylor x r≠0:=fun z => rn ((taylorEquiv x).injective (by simpa using z))
 rw[<-uAHn _ _ rn,le_rootMultiplicity_iff tn,C_0,sub_zero]
 exact E.spend
theorem uArf {r:L[X]} {x:L} (rn:r≠0) {n:ℕ} (E:ChartEvents (taylor x r) n)
  (long:∀e∈E.entries,1< e.1.length) (y:L) (v:ℕ) (large:10000<= v/\5∣v) :
  ∃d:Deck L,d.cost+10000^2*n<=10000^2*rootMultiplicity x r+v^2 /\
   [y]∈d.keys/\d.wt [y]=v/\∀P:L[X],
    d.reward (taylor x P)=10000*eventReward E.entries (taylor x P)+(if P.eval x=y then v else 0) /\
    d.count (taylor x P)<= eventReward E.entries (taylor x P)+(if P.eval x=y then 1 else 0):=by
 obtain ⟨d,c,rwds,keys,_⟩:=u8R E.entries E.distinct E.positive E.nonemptyKey
 have no:[y] ∉ d.keys:=by
  intro hy
  obtain ⟨m,hm⟩:=(keys _).mp hy
  have:=long _ hm
  simp at this
 let e:Deck L:=⟨{[y]},fun _=>v,by simp,fun _ _=>large⟩
 refine ⟨d.overlay e,?_,?_,?_,?_⟩
 .have cap:=uAre rn E
  rw[Deck.u7x,c]
  simp only[e,Deck.cost,Finset.sum_singleton,if_neg no,mul_zero,add_zero]
  omega
 .exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton_self _))
 .simp[Deck.overlay,e,no]
 .intro P
  have h:keyMatches [y] (taylor x P)↔P.eval x=y:=by
   simp[keyMatches,coeff_zero_eq_eval_zero,taylor_apply]
  obtain ⟨r,k⟩:=rwds (taylor x P)
  refine ⟨?_,(Deck.u48 _ _ _).trans (Nat.add_le_add k ?_)⟩
  .rw[Deck.u49,r]
   simp only[e,Deck.reward,Finset.sum_singleton,h]
  .simp only[e,Deck.count,Finset.sum_singleton,h,le_refl]
theorem uDG6 (B:ℕ) (f h:BiPoly L) (x y a:L)
  (fc:f.natDegree<=5) (hc:h.natDegree=4) (regular:a≠0) (rn:resultant f h 5 4≠0)
  (ho:OrdinaryOrder (shiftBi x y h) 3)
  (ko:OrdinaryOrder (corrected (shiftBi x y f) (shiftBi x y h)) 5)
  (fibre:residue (shiftBi x y h)=monomial 4 a) :
  ∃d:Deck L,d.cost<=10000^2*rootMultiplicity x (resultant f h 5 4)+3870250000 /\
   [y]∈d.keys/\d.wt [y]=70500/\∀P:L[X],h.eval P≠0 -> f.eval P=h.eval P*P.derivative ->
    rootMultiplicity x (h.eval P)<= B ->
    10000*rootMultiplicity x (h.eval P)+(if P.eval x=y then 40500 else 0)<= d.reward (taylor x P) /\
    d.count (taylor x P)+(if P.eval x=y then 2 else 0)<= rootMultiplicity x (h.eval P):=by
 obtain ⟨E,long,rwd⟩:=uCDZ B f h x y a fc hc regular rn ho ko fibre
 obtain ⟨d,c,key,wt,e⟩:=uArf rn E long y 70500 ⟨by decide,by decide⟩
 refine ⟨d,by omega,key,wt,?_⟩
 intro P hn eq cap
 obtain ⟨r,k⟩:=e P
 have:=rwd P hn eq cap
 split_ifs at *<;>omega
theorem uDid (B:ℕ) (f h:BiPoly L) (x y:L)
  (fc:f.natDegree<=5) (hc:h.natDegree=4) (rn:resultant f h 5 4≠0)
  (ho:OrdinaryOrder (shiftBi x y h) 5)
  (he:¬OrdinaryOrder (shiftBi x y h) 6)
  (ko:OrdinaryOrder (corrected (shiftBi x y f) (shiftBi x y h)) 7) :
  ∃d:Deck L,d.cost<=10000^2*rootMultiplicity x (resultant f h 5 4)+7100000000 /\
   [y]∈d.keys/\d.wt [y]=100000 /\
   ∀P:L[X],P.eval x=y -> h.eval P≠0 -> f.eval P=h.eval P*P.derivative ->
    rootMultiplicity x (h.eval P)<= B ->
    10000*rootMultiplicity x (h.eval P)+40500+9500<= d.reward (taylor x P) /\
    d.count (taylor x P)+2<= rootMultiplicity x (h.eval P):=by
 obtain ⟨E,long,rwd⟩:=uCDa B f h x y fc hc rn ho he ko
 obtain ⟨d,c,key,wt,e⟩:=uArf rn E long y 100000 ⟨by decide,by decide⟩
 refine ⟨d,by omega,key,wt,?_⟩
 intro P fit hn eq cap
 obtain ⟨r,k⟩:=e P
 have:=rwd P fit hn eq cap
 simp only[if_pos fit] at r k
 omega
end
section
private theorem uBEv (f h:BiPoly L):resultant h f 4 5=resultant f h 5 4:=by
 simpa only [show (-1:L[X])^(4*5:ℕ)=1 by norm_num,one_mul] using
  (resultant_comm h f 4 5)
private theorem uBAD (f h:BiPoly L) (hz:resultant f h 5 4≠0) :
  f≠0/\h≠0:=by
 constructor
 .intro e
  apply hz
  rw[e,resultant_zero_left]
  simp
 .intro e
  apply hz
  rw[e,resultant_zero_right]
  simp
theorem uCdV (B:ℕ) (f h:BiPoly L) (x:L)
  (fc:f.natDegree<=5) (hc:h.natDegree=4)
  (prim:residue (shiftBi x 0 f)≠0\/residue (shiftBi x 0 h)≠0) (rn:resultant f h 5 4≠0)
  :
  ∃ E:ChartEvents (taylor x (resultant f h 5 4)) 0,
  ∀ P:L[X],
   h.eval P≠0 -> f.eval P=h.eval P*P.derivative -> rootMultiplicity x (h.eval P)<= B ->
   eventReward E.entries (taylor x P)=rootMultiplicity x (h.eval P):=by
 let fₓ:=shiftBi x 0 f
 let hₓ:=shiftBi x 0 h
 have hd:hₓ.natDegree=4:=(uo8 h x 0).trans hc
 have fd:fₓ.natDegree<=5:=(uo8 f x 0).le.trans fc
 have en:resultant hₓ fₓ 4 5=taylor x (resultant f h 5 4):=by
  rw[uAHx h f x 0 4 5 hc fc,uBEv]
  simp[taylor_apply,add_comm]
 have nz:resultant fₓ hₓ 5 4≠0:=by
  rw[<-uBEv,en]
  exact fun z => rn ((taylorEquiv x).injective (by simpa using z))
 obtain ⟨fne,hne⟩:=uBAD _ _ nz
 have hh:h≠0:=(uBAD _ _ rn).2
 obtain ⟨E⟩:=uAUo B hₓ fₓ 4 5 (by decide) (by decide) hd.le fd hne fne
  prim.symm
 refine ⟨⟨E.events,E.distinct,E.positive,E.nonemptyKey,?_,by simpa using E.weightUpper⟩,?_⟩
 .simpa only [zero_add,<-en] using E.spend
 .intro P hn graph bound
  have he:hₓ.eval (taylor x P)=taylor x (h.eval P):=by
   simpa only [C_0,sub_zero] using unu P h x 0
  have fe:fₓ.eval (taylor x P)=taylor x (f.eval P):=by
   simpa only [C_0,sub_zero] using unu P f x 0
  have hn':hₓ.eval (taylor x P)≠0:=by
   rw[he]
   exact fun z => hn ((taylorEquiv x).injective (by simpa using z))
  have eq:fₓ.eval (taylor x P)=hₓ.eval (taylor x P)*(taylor x P).derivative:=by
   rw[he,fe,graph,taylor_mul,taylor_derivative]
  have er:ulg hₓ fₓ (taylor x P)=rootMultiplicity x (h.eval P):=by
   rw[uAg3 hₓ fₓ _ _ hn' eq,he]
   exact uAHn _ _ hn
  exact (E.earn _ hn' (by rw[er]; exact bound)).trans er
theorem uCdW (B:ℕ) (f h:BiPoly L) (x:L)
  (fc:f.natDegree<=5) (hc:h.natDegree=4)
  (prim:residue (shiftBi x 0 f)≠0\/residue (shiftBi x 0 h)≠0)
  (rn:resultant f h 5 4≠0) :
  ∃d:Deck L,d.cost<=10000^2*rootMultiplicity x (resultant f h 5 4) /\
   ∀P:L[X],h.eval P≠0 -> f.eval P=h.eval P*P.derivative ->
    rootMultiplicity x (h.eval P)<= B ->
    10000*rootMultiplicity x (h.eval P)<= d.reward (taylor x P) /\
    d.count (taylor x P)<= rootMultiplicity x (h.eval P):=by
 obtain ⟨E,earn⟩:=uCdV B f h x fc hc prim rn
 obtain ⟨d,c,rwds,_,_⟩:=u8R E.entries E.distinct E.positive E.nonemptyKey
 have cap:=uAre rn E
 refine ⟨d,by omega,?_⟩
 intro P hn eq bound
 obtain ⟨r,k⟩:=rwds (taylor x P)
 rw[earn P hn eq bound] at r k
 exact ⟨r.ge,k⟩
theorem uCOK (B w W H D:ℕ) (f h:BiPoly L)
  (wpos:0< w) (balanceW:W=H+(w-1)) (balance:W*4+H*5=D+w*(5*4))
  (fc:f.natDegree<=5) (hc:h.natDegree<=4)
  (fw:WeightedCap w W f) (hw:WeightedCap w H h)
  (rn:resultant f h 5 4≠0) (rd:(resultant f h 5 4).natDegree<= D)
  (prim:residue (infinityChart w W f)≠0\/residue (infinityChart w H h)≠0) :
  ∃d:Deck L,d.cost<=10000^2*(D-(resultant f h 5 4).natDegree) /\
   ∀P:L[X],P.natDegree<= w -> h.eval P≠0 -> f.eval P=h.eval P*P.derivative ->
    H-(h.eval P).natDegree<= B ->
    10000*(H-(h.eval P).natDegree)<= d.reward (reflect w P) /\
    d.count (reflect w P)<= H-(h.eval P).natDegree:=by
 obtain ⟨E,earn⟩:=uCOM B w W H D f h wpos balanceW balance fc hc fw hw rn rd prim
 obtain ⟨d,c,rwds,_,_⟩:=u8R E.entries E.distinct E.positive E.nonemptyKey
 have cap:eventCost E.entries<=D-(resultant f h 5 4).natDegree:=by
  have nonzero:reflect D (resultant f h 5 4)≠0:=fun h=>rn (reflect_eq_zero_iff.mp h)
  rw[<-uuo _ _ rn rd,le_rootMultiplicity_iff nonzero,C_0,sub_zero]
  simpa only [zero_add] using E.spend
 refine ⟨d,by omega,?_⟩
 intro P pd hn eq bound
 obtain ⟨r,k⟩:=rwds (reflect w P)
 rw[earn P pd hn eq bound] at r k
 exact ⟨r.ge,k⟩
end
end
section
variable {L:Type*} [Field L] [CharP L 2]
namespace uc3
variable {I J R:Type*} (S:Finset I) (Q:Finset J) (V:Finset R)
variable (f:I-> J->ℤ) (g:I-> R->ℤ)
def gram (Q:Finset J) (f:I-> J->ℤ) (s t:I):ℤ := ∑k∈Q,f s k*f t k
end uc3
end
end ProximityPrize.SubmissionBinaryLower.ucD
end
end UnitPackOfFourthGram47
section UnitSphere54Tickets
namespace ProximityPrize.SubmissionBinaryLower.ucD
open Polynomial ubi ucn
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2]
namespace u3i
noncomputable section
variable {I J:Type*} (S:Finset I) (Q:Finset J) (f:I-> J->ℝ)
def dot (Q:Finset J) (f:I-> J->ℝ) (s t:I):ℝ:= ∑k∈Q,f s k*f t k
def Pos (S:Finset I) (G:I-> I->ℝ):Prop:=
 ∀w:I->ℝ,0<=∑i∈S,∑j∈S,w i*w j*G i j
theorem form (w:I->ℝ):
  (∑i∈S,∑j∈S,w i*w j*dot Q f i j) =
  ∑a∈Q,(∑i∈S,w i*f i a)^2:=by
 calc
  _ = ∑p∈S×ˢS,∑a∈Q,(w p.1*f p.1 a)*(w p.2*f p.2 a):=by
   rw[Finset.sum_product]
   refine Finset.sum_congr rfl fun i _=> Finset.sum_congr rfl fun j _=>?_
   unfold dot
   rw[Finset.mul_sum]
   refine Finset.sum_congr rfl fun a _=>?_
   ring
  _=_:=by
   rw[Finset.sum_comm]
   refine Finset.sum_congr rfl fun a _=>?_
   rw[Finset.sum_product,pow_two,Finset.sum_mul]
   refine Finset.sum_congr rfl fun i _=>?_
   rw[Finset.mul_sum]
theorem dot_pos:Pos S (dot Q f):=by
 intro w
 rw[form]
 exact Finset.sum_nonneg fun _ _=>sq_nonneg _
theorem Pos.times {G:I-> I->ℝ} (h:Pos S G):
  Pos S (fun i j=>G i j*dot Q f i j):=by
 intro w
 suffices hh:(∑i∈S,∑j∈S,w i*w j*(G i j*dot Q f i j))=
   ∑a∈Q,∑i∈S,∑j∈S,(w i*f i a)*(w j*f j a)*G i j by
  rw[hh]
  exact Finset.sum_nonneg fun a _=>h (fun i=>w i*f i a)
 rw[Finset.sum_comm (s:=Q)]
 refine Finset.sum_congr rfl fun i _=>?_
 rw[Finset.sum_comm (s:=Q)]
 refine Finset.sum_congr rfl fun j _=>?_
 unfold dot
 rw[Finset.mul_sum,Finset.mul_sum]
 refine Finset.sum_congr rfl fun a _=>?_
 ring
theorem cube_form (w:I->ℝ):
  (∑i∈S,∑j∈S,w i*w j*dot Q f i j^3) =
  ∑a∈Q,∑b∈Q,∑c∈Q,(∑i∈S,w i*(f i a*f i b*f i c))^2:=by
 let h (i:I) (p:J×J×J):=f i p.1*f i p.2.1*f i p.2.2
 have eq (i j:I):dot Q f i j^3=dot (Q×ˢ(Q×ˢQ)) h i j:=by
  rw[pow_succ',pow_two]
  unfold dot
  rw[Finset.sum_product,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _=>?_
  rw[Finset.sum_product,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _=>?_
  rw[Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _=>?_
  simp only[h]
  ring
 simp_rw[eq]
 rw[form]
 simp only[Finset.sum_product,h]
end
end u3i
end ProximityPrize.SubmissionBinaryLower.ucD
section
namespace ProximityPrize.SubmissionBinaryLower.ucD
open Polynomial ubi ucn
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
section
local notation (priority := high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2]
namespace u3i
noncomputable section
section
variable {I J:Type*} (S:Finset I) (Q:Finset J) (f:I-> J->ℝ)
def fee (b c:J) (x:ℝ):ℝ:=x^2+2*(if b=c then 0 else x^2)
theorem fee_nonneg (b c:J) (x:ℝ):0<= fee b c x:=by
 unfold fee
 split_ifs<;>positivity
theorem row (b:J) (z:J->ℝ) (T:Finset J) (count:T.card<=2097152):
  3*(∑c∈T,z c)^2<=2097154*∑c∈T,fee b c (z c):=by
 let ys:=∑c∈T,z c
 have eq (c:J):
   6*2097154*ys*z c<=2097154^2*fee b c (z c)+3*ys^2+
   (if b=c then 6*ys^2 else 0):=by
  unfold fee
  split_ifs
  .linarith only[sq_nonneg (2097154*z c-3*ys)]
  .linarith only[sq_nonneg (2097154*z c-ys)]
 have sum:=Finset.sum_le_sum (s:=T) fun c _=> eq c
 simp only[<-Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
  Finset.sum_ite_eq] at sum
 have ct:(T.card:ℝ)<=2097152:=by exact_mod_cast count
 have extra:(if b∈T then 6*ys^2 else 0)<=6*ys^2:=by split_ifs<;>first | exact le_rfl | positivity
 unfold ys at *
 linarith only[sum,extra,mul_le_mul_of_nonneg_right ct (sq_nonneg (∑c∈T,z c))]
theorem triples (F:J-> J-> J->ℝ) (ab:∀b c d,F b c d=F c b d)
  (ac:∀b c d,F b c d=F d c b):
  (∑b∈Q,∑c∈Q,fee b c (F b c c)) <= ∑b∈Q,∑c∈Q,∑d∈Q,F b c d^2:=by
 let zs (b c:J):=if b=c then 0 else F b c c^2
 have eq (b c:J) (hb:b∈Q) (hc:c∈Q):
   zs b c+zs c b+(if b=c then ∑d∈Q,F d b b^2 else 0) <= ∑d∈Q,F b c d^2:=by
  by_cases h:b=c
  .subst c
   simp only[zs,if_true,zero_add]
   exact le_of_eq (Finset.sum_congr rfl fun d _=>by rw[ac])
  .have h':c≠b:=Ne.symm h
   have hh:=Finset.sum_le_sum (s:=Q) (f:=fun d=> (if c=d then F b c c^2 else 0)+
    (if b=d then F c b b^2 else 0)) (g:=fun d=> F b c d^2) (by
     intro d hd
     by_cases h1:c=d
     .subst d
      simp[h]
     by_cases h2:b=d
     .subst d
      simp only[if_neg h',if_true,zero_add]
      rw[ab c b b]
     simp only[if_neg h1,if_neg h2,zero_add]
     exact sq_nonneg _)
   simpa only [zs,if_neg h,if_neg h',add_zero,Finset.sum_add_distrib,Finset.sum_ite_eq,
    if_pos hb,if_pos hc] using hh
 have hh (b:J) (hb:b∈Q):
   (∑c∈Q,zs b c)+(∑c∈Q,zs c b)+(∑d∈Q,F d b b^2) <= ∑c∈Q,∑d∈Q,F b c d^2:=by
  simpa only [Finset.sum_add_distrib,Finset.sum_ite_eq,if_pos hb] using
   Finset.sum_le_sum (s:=Q) (eq b · hb ·)
 have both:=Finset.sum_le_sum hh
 simp only[Finset.sum_add_distrib] at both
 rw[Finset.sum_comm (f:=fun b c=>zs c b),Finset.sum_comm (f:=fun b d=>F d b b^2)] at both
 simp only[fee,Finset.sum_add_distrib,<-Finset.mul_sum]
 unfold zs at both
 linarith only[both]
end
section
variable {I J:Type*} (S:Finset I) (Q:Finset J) (f:I-> J->ℝ)
theorem spread (T:Finset J) (sub:T⊆Q) (count:T.card<=2097152)
  (D:ℝ) (diag:∀i∈S,dot T f i i=D):
  Pos S (fun i j=>2097154*dot Q f i j^3-3*D^2*dot Q f i j):=by
 intro w
 simp only[mul_sub,mul_left_comm (w _ *w _) (2097154:ℝ),mul_left_comm (w _ *w _) (3*D^2),
  Finset.sum_sub_distrib,<-Finset.mul_sum,cube_form,form]
 let F (b c d:J):= ∑i∈S,w i*(f i b*f i c*f i d)
 have ab (b c d:J):F b c d=F c b d:=Finset.sum_congr rfl fun i _=> by ring
 have ac (b c d:J):F b c d=F d c b:=Finset.sum_congr rfl fun i _=> by ring
 have tt (b:J): ∑c∈T,F b c c=D*(∑i∈S,w i*f i b):=by
  unfold F
  rw[Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi=>?_
  rw[<-diag i hi]
  unfold dot
  rw[Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _=>by ring
 have row_bound (b:J):3*D^2*(∑i∈S,w i*f i b)^2<=2097154*∑c∈Q,fee b c (F b c c):=by
  rw[mul_assoc,<-mul_pow,<-tt]
  apply (row b (fun c=>F b c c) T count).trans
  exact mul_le_mul_of_nonneg_left
   (Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _=>fee_nonneg _ _ _) (by norm_num)
 have both:=Finset.sum_le_sum (s:=Q) fun b _=>row_bound b
 simp only[<-Finset.mul_sum] at both
 exact sub_nonneg.mpr (both.trans (mul_le_mul_of_nonneg_left (triples Q F ab ac) (by norm_num)))
end
section
variable {I J:Type*} (S:Finset I) (Q:Finset J) (f:I-> J->ℝ)
end
section
variable {I J:Type*} (S:Finset I) (Q:Finset J) (f:I-> J->ℝ)
end
section
variable {I J:Type*} (S:Finset I) (Q:Finset J)
end
section
variable {I J:Type*} (S:Finset I) (Q:Finset J)
def Tier (s:ℤ) (B:ℕ):Prop:=
 (s=516/\1600000000000000000<= B) \/
 (s=510/\489000000000000000<= B) \/
 (s=501/\274000000000000000<= B) \/
 (s=486/\164000000000000000<= B) \/
 (s=452/\93000000000000000<= B) \/
 (s=397/\66000000000000000<= B)
theorem high {budget:ℕ} (f:I-> J->ℤ)
  (top:∀i∈S,uc3.gram Q f i i<=(budget:ℤ)*10000000000000000-10000000000000000)
  (pair:∀i∈S,∀j∈S,i≠j-> uc3.gram Q f i j<=-10000000000000000):
  S.card<=budget:=by
 let G:=uc3.gram Q f
 have pos:0<=∑i∈S,∑j∈S,G i j:=by
  calc
   _ <= ∑k∈Q,(∑i∈S,f i k)^2:=Finset.sum_nonneg fun _ _=>sq_nonneg _
   _=_:=by
    unfold G uc3.gram
    simp_rw[pow_two,Finset.sum_mul,Finset.mul_sum]
    rw[Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _=>Finset.sum_comm
 have ub (i:I) (hi:i∈S):
   (∑j∈S,G i j)<=(budget:ℤ)*10000000000000000-(S.card:ℤ)*10000000000000000:=by
  calc
   _ <= ∑j∈S,((if i=j then (budget:ℤ)*10000000000000000 else 0)-10000000000000000:ℤ):=by
    refine Finset.sum_le_sum fun j hj=>?_
    split_ifs with h
    .subst j
     exact top i hi
    .exact pair i hi j hj h
   _=_:=by simp[Finset.sum_sub_distrib,hi]
 have h:=pos.trans (Finset.sum_le_sum ub)
 rw[Finset.sum_const,nsmul_eq_mul] at h
 by_contra fail
 exact not_lt.mpr h (mul_neg_of_pos_of_neg (by omega) (by omega))
end
end
end u3i
end
section
variable {L:Type*} [Field L] [CharP L 2]
namespace uc3
variable {I J:Type*} (S:Finset I) (Q:Finset J) (f:I-> J->ℤ)
def phi (x:ℤ):=x^3+6750000000000*x^2-4*2250000000000^3
theorem phi_eq (x:ℤ):phi x=(x-2250000000000)*(x+4500000000000)^2:=by
 unfold phi
 ring
end uc3
end
section
local notation (priority := high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2]
namespace uc3
abbrev Coord (L:Type*):=Σ _:Option L,List L
variable (s:Finset (Option L)) (d:Option L-> Deck L)
noncomputable def active:Finset (Coord L):=s.sigma fun k=>(d k).keys
end uc3
namespace uBRC
noncomputable section
variable {I J:Type*} (S:Finset I) (Q:Finset J)
end
end uBRC
namespace uc3
variable (s:Finset (Option L)) (d:Option L-> Deck L)
end uc3
end
end ProximityPrize.SubmissionBinaryLower.ucD
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
section
noncomputable def flag (p:Prop):=if p then (1:ℕ) else 0
noncomputable def exceptional (D:ubN) (i:I):=flag (D.k i=2/\a D i=0)
noncomputable def one (D:ubN) (i:I):=flag (D.k i=1)
noncomputable def zero (D:ubN) (i:I):=flag (D.k i=0)
noncomputable def three (D:ubN) (i:I):=flag (3<= D.k i)
noncomputable def hit (D:ubN) (P:L[X]) (i:I):=flag (P.eval (x i)=y D i)
noncomputable def regular (D:ubN):=Finset.univ.filter fun i=>D.k i=2
noncomputable abbrev uho (D:ubN):=resultant (f D) (h D) 5 4
def Member (D:ubN) (P:L[X]):Prop :=
 P.natDegree<=1048575/\(h D).eval P≠0/\(f D).eval P=(h D).eval P*P.derivative
structure Cell (D:ubN) (i:I) (d:Deck L) (c:ℕ):Prop where
 spend:d.cost+3050000000*zero D i+1420000000*one D i <=
  10000^2*rootMultiplicity (x i) (uho D)+3870250000+3229750000*three D i+
   200000*c
 mark:i∈regular D -> [y D i]∈d.keys/\d.wt [y D i]=70500
 earn:∀ P:L[X],Member D P -> rootMultiplicity (x i) ((h D).eval P)<=H D ->
  10000*rootMultiplicity (x i) ((h D).eval P)+40500*hit D P i+9500*three D i+c <=
   d.reward (taylor (x i) P) /\
  d.count (taylor (x i) P)+2*hit D P i <=
   rootMultiplicity (x i) ((h D).eval P)+4*(zero D i+one D i)
end
section
noncomputable abbrev err (D:ubN) := ∑i,exceptional D i
def uBSW (D:ubN):Prop:=
 ((∃s:ubh D,ubQ.uqd s) \/
  2097163+11*(D.n3:ℤ)<=7*((D.W_F:ℤ)-5242874)+8*((D.n0:ℤ)+D.n1)) /\
 1000*(H D+4*(D.n0+D.n1))+1000*D.n0<=4514680000+2680*(D.n0+D.n1+D.n3)
structure Area (D:ubN):Prop where
 low:D.n0+D.n1<=112229
 high:D.n3<=48450
 exc:D.n0+D.n1+D.n3<=112229
 cap:H D<=4570031
 ok:uBSW D
theorem flag_sum (p:I-> Prop) [DecidablePred p]:(∑i,flag (p i))=(Finset.univ.filter p).card:=by
 rw[Finset.card_filter]
 exact Finset.sum_congr rfl fun _ _=> by unfold flag; split_ifs<;>rfl
theorem sums0 (D:ubN):(∑i,zero D i)=D.n0:=by
 unfold ubN.n0 zero
 rw[Finset.card_filter]
 exact Finset.sum_congr rfl fun _ _=> by unfold flag; split_ifs<;>rfl
theorem sums1 (D:ubN):(∑i,one D i)=D.n1:=by
 unfold ubN.n1 one
 rw[Finset.card_filter]
 exact Finset.sum_congr rfl fun _ _=> by unfold flag; split_ifs<;>rfl
theorem sums3 (D:ubN):(∑i,three D i)=D.n3:=by
 unfold ubN.n3 three
 rw[Finset.card_filter]
 exact Finset.sum_congr rfl fun _ _=> by unfold flag; split_ifs<;>rfl
theorem sumsR (D:ubN) :
  (regular D).card+D.n0+D.n1+D.n3=2097152:=by
 rw[<-sums0,<-sums1,<-sums3,regular,<-flag_sum]
 simp only[<-Finset.sum_add_distrib]
 calc
  _ = ∑_i:I,(1:ℕ):=by
   apply Finset.sum_congr rfl
   intro i _
   unfold zero one three flag
   split_ifs<;>omega
  _=_:=by simp[BinaryIRSProfile.card_index]
end
section
noncomputable def stamp (i:I):=some (x i)
theorem x_inj:Function.Injective x:=ι.injective.comp BinaryIRSProfile.domain.injective
theorem stamp_inj:Function.Injective stamp:=fun _ _ h=>x_inj (Option.some.inj h)
end
section
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucD
open Polynomial ubi ucn ubY
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
section
open ubw ucZ ucb
open ubl (wY)
namespace N47
variable {u₀ u₁:I-> K} {q:ℕ} {g:Model u₀ u₁ q}
variable {z:K} {P:K[X]} {A:Finset I} (d:NativeAt g z P A)
theorem uAPc:d.D.F.natDegree<=1:=by
 rw[d.contact]
 exact natDegree_map_le.trans g.slope.le
theorem u8o:d.D.F=C d.D.f0+C d.D.f1*X:=by
 apply Polynomial.ext
 intro j
 rcases j with _|⟨j⟩
 .simp[ubN.f0,ubN.f1]
 rcases j with _|⟨j⟩
 .simp[ubN.f0,ubN.f1,coeff_mul_X]
 rw[coeff_eq_zero_of_natDegree_lt ((uAPc d).trans_lt (by omega))]
 simp[coeff_mul_X]
theorem uCWi (k j:ℕ):
  (((g.F.coeff k).coeff j).map (spec47 z)) =
   ((d.D.F.coeff k).coeff j).map ι:=by
 rw[d.contact]
 simp only[ubu,coeff_map,coe_mapRingHom,Polynomial.map_map]
 rfl
theorem uBTR (clean:Clean g z) (v:L):
  residue (shiftBi v 0 (f d.D))≠0\/residue (shiftBi v 0 (h d.D))≠0:=by
 by_contra! e
 have zero (r:BiPoly K) (hr:residue (shiftBi v 0 (r.map (mapRingHom ι)))=0)
   (j:ℕ):((r.coeff j).map ι).eval v=0:=by
  rw[urd] at hr
  have hr':(r.map (mapRingHom ι)).map (evalRingHom v)=0:=by simpa using hr
  have ce:((r.map (mapRingHom ι)).map (evalRingHom v)).coeff j=(0:L[X]).coeff j:=
   congrArg (fun t:L[X]=> t.coeff j) hr'
  rw[coeff_map,coeff_map,coeff_zero] at ce
  exact ce
 apply clean.1 v
 intro k j
 rw[uCWi d]
 rcases k with _|⟨k⟩
 .simpa only [ubN.f0] using zero _ e.1 j
 rcases k with _|⟨k⟩
 .simpa only [ubN.f1] using zero _ e.2 j
 rw[coeff_eq_zero_of_natDegree_lt ((uAPc d).trans_lt (by omega))]
 simp
theorem uAWT {D:ubN}
  (prim:∀v:L,residue (shiftBi v 0 (f D))≠0\/residue (shiftBi v 0 (h D))≠0)
  (i:I) (hv:residue (sh D i)=0):residue (sf D i)≠0:=by
 intro fv
 have both:=prim (x i)
 unfold sf at fv
 unfold sh at hv
 rw[urd] at fv hv
 rw[urd,urd] at both
 have ze:=(taylorEquiv (y D i)).injective (by simpa using fv)
 have zh:=(taylorEquiv (y D i)).injective (by simpa using hv)
 exact both.elim (fun v=> v (by simp[ze])) (fun v=> v (by simp[zh]))
theorem uBXD (clean:Clean g z):
  WeightedCap 1048575 d.D.W_F (f d.D)/\WeightedCap 1048575 (H d.D) (h d.D) /\
  (residue (infinityChart 1048575 d.D.W_F (f d.D))≠0\/residue (infinityChart 1048575 (H d.D) (h d.D))≠0):=by
 have eq:wdeg wY d.D.F=d.D.W_F:=by rw[d.contact,d.weight];exact clean.2
 have lo:5242874<= d.D.W_F:=by
  have:=d.D.hWF_lo
  unfold wY at this
  omega
 have bound (k j:ℕ) (nz:(d.D.F.coeff k).coeff j≠0):
   ((d.D.F.coeff k).coeff j).natDegree+j*1048575+k*1048574<= d.D.W_F:=
  (ug4 _ _ _).mp eq.le k j _ (by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr nz)
 have fCap:WeightedCap 1048575 d.D.W_F (f d.D):=by
  intro j n
  unfold f ubN.f0 at n ⊢
  rw[coeff_map,coe_mapRingHom,Polynomial.map_ne_zero_iff ι.injective] at n
  rw[coeff_map,coe_mapRingHom,natDegree_map_eq_of_injective ι.injective]
  simpa only [zero_mul,add_zero] using bound 0 j n
 have hCap:WeightedCap 1048575 (H d.D) (h d.D):=by
  intro j n
  unfold h ubN.f1 at n ⊢
  rw[coeff_map,coe_mapRingHom,Polynomial.map_ne_zero_iff ι.injective] at n
  rw[coeff_map,coe_mapRingHom,natDegree_map_eq_of_injective ι.injective]
  exact Nat.le_sub_of_add_le (by simpa only [one_mul] using bound 1 j n)
 refine ⟨fCap,hCap,?_⟩
 have top: ∃k j i:ℕ,((d.D.F.coeff k).coeff j).coeff i≠0/\i+j*wY+k*(wY-1)=d.D.W_F:=by
  by_contra! no
  have d':wdeg wY d.D.F<= d.D.W_F-1:=by
   apply (ug4 _ _ _).mpr
   intro k j i n
   have:=(ug4 _ _ _).mp eq.le k j i n
   have:=no k j i n
   omega
  rw[eq] at d'
  omega
 obtain ⟨k,j,i,n,e⟩:=top
 have kk:k<=1:=(le_natDegree_of_ne_zero (p:=d.D.F) (n:=k)
  (fun z=> n (by rw[z,coeff_zero,coeff_zero]))).trans (uAPc d)
 have nz:(d.D.F.coeff k).coeff j≠0:=fun p=> n (by rw[p,coeff_zero])
 have lower:=le_natDegree_of_ne_zero n
 have upper:=bound k j nz
 unfold wY at e
 have exact':((d.D.F.coeff k).coeff j).natDegree+j*1048575+k*1048574=d.D.W_F:=by omega
 rcases Nat.eq_zero_or_pos k with kz|kp
 .subst k
  left
  apply uAUQ
  refine ⟨j,?_,?_⟩
  .simpa only [f,ubN.f0,coeff_map,coe_mapRingHom,Polynomial.map_ne_zero_iff ι.injective] using nz
  .simpa only [f,ubN.f0,coeff_map,coe_mapRingHom,natDegree_map_eq_of_injective ι.injective,zero_mul,add_zero] using exact'
 .have ko:k=1:=by omega
  subst k
  right
  apply uAUQ
  refine ⟨j,?_,?_⟩
  .simpa only [h,ubN.f1,coeff_map,coe_mapRingHom,Polynomial.map_ne_zero_iff ι.injective] using nz
  .simp only[h,ubN.f1,coeff_map,coe_mapRingHom,natDegree_map_eq_of_injective ι.injective,H]
   omega
theorem uDPq (D:ubN):
  (f D).natDegree<=5/\(h D).natDegree=4/\resultant (f D) (h D) 5 4≠0 /\
  (resultant (f D) (h D) 5 4).natDegree<= R D:=by
 have inj:Function.Injective (mapRingHom ι):=Polynomial.map_injective ι ι.injective
 unfold f h
 rw[resultant_map_map,coe_mapRingHom,Polynomial.map_ne_zero_iff ι.injective,
  natDegree_map_eq_of_injective ι.injective,natDegree_map_eq_of_injective inj,
  natDegree_map_eq_of_injective inj]
 refine ⟨D.uj0,D.uhq,D.ResY_ne_zero,?_⟩
 apply D.uABI.trans
 have l:=D.hWF_lo
 unfold R H
 unfold wY at *
 omega
end N47
end
namespace N47
variable (D:ubN) (i:I)
theorem uBF4 (v w:K) (j:ℕ):
  (shiftBi v w D.f0).coeff (2*j+1)=((shiftBi v w D.f1).coeff (2*j)).derivative /\
  ((shiftBi v w D.f0).coeff (2*j)).derivative=0:=by
 rw[D.uwD,D.u22,finsetSum_coeff,finsetSum_coeff,finsetSum_coeff,
  derivative_sum,derivative_sum]
 constructor
 .apply Finset.sum_congr rfl
  intro k _
  rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X_pow,
    if_neg (by omega:2*j+1≠2*k.val),zero_add]
  by_cases eq:j=k.val
  .simp[eq,derivative_add,derivative_mul,uwl]
  .rw[if_neg (by omega),if_neg (by omega)]
   simp
 .apply Finset.sum_eq_zero
  intro k _
  rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg (by omega:2*j≠2*k.val+1),add_zero]
  split<;>simp[uwl]
theorem sfMap:sf D i=(shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0).map (mapRingHom ι):=
 (uAiO _ _ _ _).symm
theorem shMap:sh D i=(shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1).map (mapRingHom ι):=
 (uAiO _ _ _ _).symm
theorem uCNL (j:ℕ) (odd:j%2=1):(sh D i).coeff j=0:=by
 rw[shMap,coeff_map,uCah D i j odd,map_zero]
theorem uCCk (a b:ℕ) (oa:a%2=1) (ob:b%2=1):
  ((sf D i).coeff b).coeff a=0:=by
 rw[sfMap,coeff_map,coe_mapRingHom,coeff_map,uCag D i a b oa ob,map_zero]
theorem uAuq (j:ℕ):(sf D i).coeff (2*j+1)=((sh D i).coeff (2*j)).derivative /\
  ((sf D i).coeff (2*j)).derivative=0:=by
 have t:=uBF4 D (BinaryIRSProfile.domain i) (D.y i) j
 rw[sfMap,shMap]
 simp only[coeff_map,coe_mapRingHom,derivative_map,t.1,t.2,Polynomial.map_zero,and_self]
theorem uul (p:BiPoly K) (m:ℕ):
  OrdinaryOrder (p.map (mapRingHom ι)) m↔OrdinaryOrder p m:=by
 simp only[OrdinaryOrder,coeff_map,coe_mapRingHom,map_eq_zero_iff ι ι.injective]
theorem uAsR (p q:BiPoly K):
  corrected (p.map (mapRingHom ι)) (q.map (mapRingHom ι))=
   (corrected p q).map (mapRingHom ι):=by
 simp[corrected]
theorem u2q (p:BiPoly K):
  residue (p.map (mapRingHom ι))=(residue p).map ι:=by
 unfold residue
 rw[Polynomial.map_map,Polynomial.map_map]
 congr 1
 apply RingHom.ext
 intro t
 change (t.map ι).eval 0=ι (t.eval 0)
 rw[<-Polynomial.eval_map_apply,map_zero]
theorem uBPF (D:ubN) (i:I) (three:D.k i=3)
  (both:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  let sf:=shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0
  let sh:=shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1
  residue sh=0/\(sf.coeff 5).coeff 0≠0 /\
   residue sf=C ((sf.coeff 5).coeff 0)*X^5:=by
 intro sf sh
 have raw:=D.unm i
 have h1 (a b:ℕ) (ab:a+b<5):(sh.coeff b).coeff a=0:=
  raw.2 a b (by rw[three];exact ab)
 have f0 (a b:ℕ) (ab:a+b<5):(sf.coeff b).coeff a=0:=
  raw.1 a b (by rw[three];exact ab)
 have hcap:sh.natDegree<=4:=(uo8 _ _ _).le.trans D.uhq.le
 have fcap:sf.natDegree<=5:=(uo8 _ _ _).le.trans D.uj0
 have zero:residue sh=0:=by
  apply Polynomial.ext
  intro j
  rw[residue,coeff_map,coeff_zero]
  change (sh.coeff j).eval 0=0
  by_cases jsmall:j<5
  .rw[<-coeff_zero_eq_eval_zero,h1 0 j (by omega)]
  .rw[coeff_eq_zero_of_natDegree_lt (by omega),eval_zero]
 have fs:residue sf≠0:=by
  intro e
  have h:=zero
  unfold sf at e
  unfold sh at h
  rw[urd] at e h
  have ze:=(taylorEquiv (D.y i)).injective (by simpa using e)
  have zh:=(taylorEquiv (D.y i)).injective (by simpa using h)
  exact both.elim (fun v=> v ze) (fun v=> v zh)
 have sz:(sf.coeff 5).coeff 0≠0:=by
  intro s0
  apply fs
  apply Polynomial.ext
  intro j
  rw[residue,coeff_map,coeff_zero]
  change (sf.coeff j).eval 0=0
  by_cases h5:j=5
  .rwa [h5,<-coeff_zero_eq_eval_zero]
  by_cases under:j<5
  .rw[<-coeff_zero_eq_eval_zero,f0 0 j (by omega)]
  .rw[coeff_eq_zero_of_natDegree_lt (by omega),eval_zero]
 refine ⟨zero,sz,?_⟩
 apply Polynomial.ext
 intro j
 rw[residue,coeff_map,coeff_C_mul_X_pow]
 change (sf.coeff j).eval 0=_
 rw[<-coeff_zero_eq_eval_zero]
 split_ifs with eq
 .rw[eq]
 .by_cases under:j<5
  .exact f0 0 j (by omega)
  rw[coeff_eq_zero_of_natDegree_lt (by omega:sf.natDegree< j),coeff_zero]
theorem uBPH (three:D.k i=3)
  (both:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  (OrdinaryOrder (sh D i) 5/\¬OrdinaryOrder (sh D i) 6 /\
   OrdinaryOrder (corrected (sf D i) (sh D i)) 7) /\
  ∀P:L[X],(f D).eval P=(h D).eval P*P.derivative ->
   P.eval (x i)=y D i:=by
 obtain ⟨zero,sz,mono⟩:=uBPF D i three both
 constructor
 .rw[sfMap,shMap,uAsR,uul,uul,uul]
  exact uCaw D i three sz
 intro P gp
 let r:=taylor (x i) P-C (y D i)
 have he:(residue (sh D i)).eval (r.eval 0)=((h D).eval P).eval (x i):=by
  rw[<-ute]
  unfold sh r
  rw[unu,taylor_eval,zero_add]
 have fe:(residue (sf D i)).eval (r.eval 0)=((f D).eval P).eval (x i):=by
  rw[<-ute]
  unfold sf r
  rw[unu,taylor_eval,zero_add]
 rw[shMap,u2q,zero,Polynomial.map_zero,eval_zero] at he
 rw[sfMap,u2q,mono,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
  Polynomial.map_X,eval_mul,eval_C,eval_pow,eval_X,gp,eval_mul,<-he,zero_mul] at fe
 have v:=(mul_eq_zero.mp fe).resolve_left ((map_ne_zero_iff ι ι.injective).mpr sz)
 apply sub_eq_zero.mp
 have vr:r.eval 0=0:=by by_contra hn;exact pow_ne_zero 5 hn v
 simpa [r,taylor_eval] using vr
end N47
section
open ubw ucZ ucb
namespace N47
variable {u₀ u₁:I-> K} {q:ℕ} {g:Model u₀ u₁ q}
variable {z:K} {P:K[X]} {A:Finset I} (d:NativeAt g z P A) (i:I)
theorem uAiJ:
  ¬OrdinaryOrder (sf d.D i) (2*d.D.k i+1)\/¬OrdinaryOrder (sh d.D i) (2*d.D.k i+1):=by
 rw[sfMap,shMap,uul,uul]
 by_contra! h
 apply d.exactOrder i
 exact uAix _ _ d.D.f_coord _ _ (by simpa only [ubN.F] using u8o d) h.1 h.2
theorem uCWE:
  ∃m:ℕ,(m=2*d.D.k i-1\/m=2*d.D.k i) /\
  OrdinaryOrder (sf d.D i) m/\OrdinaryOrder (sh d.D i) m /\
  (¬OrdinaryOrder (sf d.D i) (m+1)\/¬OrdinaryOrder (sh d.D i) (m+1)):=by
 by_cases z:d.D.k i=0
 .have u:=uAiJ d i
  rw[z] at u
  exact ⟨0,Or.inr (by omega),fun _ _ lt=> (Nat.not_lt_zero _ lt).elim,
   fun _ _ lt=> (Nat.not_lt_zero _ lt).elim,u⟩
 obtain ⟨m,shape,fo,ho,exactm⟩:=
  uDGD d.D i (u8o d) (d.exactOrder i) (by omega)
 refine ⟨m,shape,?_⟩
 rw[sfMap,shMap,uul,uul,uul,uul]
 exact ⟨fo,ho,exactm⟩
theorem uDzA (two:d.D.k i=2):residue (sh d.D i)=monomial 4 (a d.D i) /\
  OrdinaryOrder (sf d.D i) 3/\OrdinaryOrder (sh d.D i) 3 /\
  OrdinaryOrder (corrected (sf d.D i) (sh d.D i)) 5 /\
  (¬OrdinaryOrder (sf d.D i) 5\/¬OrdinaryOrder (sh d.D i) 5):=by
 have ex:=uAiJ d i
 rw[two] at ex
 refine ⟨?_,?_,?_,?_,ex⟩
 .rw[shMap,u2q,residue,uCak d.D i two,Polynomial.map_monomial]
 .rw[sfMap,uul]
  exact fun a b lt=> (d.D.unm i).1 a b (by rw[two];exact lt)
 .rw[shMap,uul]
  exact fun a b lt=> (d.D.unm i).2 a b (by rw[two];exact lt)
 .rw[sfMap,shMap,uAsR,uul]
  exact uBhz d.D i two
theorem uAab (clean:Clean g z):ChartNative47 d.D:=by
 obtain ⟨fc,hc,rn,rd⟩:=uDPq d.D
 obtain ⟨fw,hw,infi⟩:=uBXD d clean
 have prim:=uBTR d clean
 exact ⟨fc,hc,rn,rd,fw,hw,infi,prim,fun i _=>uCWE d i,uCNL d.D,
  uCCk d.D,uDzA d,uAWT prim,fun i j=> (uAuq d.D i j).1,
  fun i j=> (uAuq d.D i j).2,
  fun i hi=> (uBPH d.D i hi (d.primitiveFibre i)).1,
  fun i hi=> (uBPH d.D i hi (d.primitiveFibre i)).2⟩
end N47
end
end ProximityPrize.SubmissionBinaryLower.ucD
end
namespace ProximityPrize.SubmissionBinaryLower.ucD
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5100
open u3i (dot Pos spread dot_pos)
namespace umd
noncomputable section
variable {I J:Type*} (S:Finset I) (Q:Finset J)
variable {N:ℕ}
open u3i (fee fee_nonneg triples cube_form form)
private theorem row60 (b:J) (z:J->ℝ) (T:Finset J) (count:T.card<=N):
  3*(∑c∈T,z c)^2<=((N:ℝ)+2)*∑c∈T,fee b c (z c):=by
 let ys:=∑c∈T,z c
 have eq (c:J):
   6*((N:ℝ)+2)*ys*z c<=((N:ℝ)+2)^2*fee b c (z c)+3*ys^2+
   (if b=c then 6*ys^2 else 0):=by
  unfold fee
  split_ifs
  .linarith only[sq_nonneg (((N:ℝ)+2)*z c-3*ys)]
  .linarith only[sq_nonneg (((N:ℝ)+2)*z c-ys)]
 have sum:=Finset.sum_le_sum (s:=T) fun c _=> eq c
 simp only[<-Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
  Finset.sum_ite_eq] at sum
 have ct:(T.card:ℝ)<=(N:ℝ):=by exact_mod_cast count
 have extra:(if b∈T then 6*ys^2 else 0)<=6*ys^2:=by split_ifs<;>first | exact le_rfl | positivity
 unfold ys at *
 apply (mul_le_mul_iff_right₀ (show (0:ℝ)<(N:ℝ)+2 by positivity)).mp
 linarith only[sum,extra,mul_le_mul_of_nonneg_right ct (sq_nonneg (∑c∈T,z c))]
private theorem uDde (f:I->J->ℝ) (T:Finset J) (sub:T⊆Q) (count:T.card<=N)
  (D:ℝ) (diag:∀i∈S,dot T f i i=D):
  Pos S (fun i j=>((N:ℝ)+2)*dot Q f i j^3-3*D^2*dot Q f i j):=by
 intro w
 simp only[mul_sub,mul_left_comm (w _ *w _) (((N:ℝ)+2):ℝ),mul_left_comm (w _ *w _) (3*D^2),
  Finset.sum_sub_distrib,<-Finset.mul_sum,cube_form,form]
 let F (b c d:J):= ∑i∈S,w i*(f i b*f i c*f i d)
 have ab (b c d:J):F b c d=F c b d:=Finset.sum_congr rfl fun i _=> by ring
 have ac (b c d:J):F b c d=F d c b:=Finset.sum_congr rfl fun i _=> by ring
 have tt (b:J): ∑c∈T,F b c c=D*(∑i∈S,w i*f i b):=by
  unfold F
  rw[Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi=>?_
  rw[<-diag i hi]
  unfold dot
  rw[Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _=>by ring
 have row_bound (b:J):3*D^2*(∑i∈S,w i*f i b)^2<=((N:ℝ)+2)*∑c∈Q,fee b c (F b c c):=by
  rw[mul_assoc,<-mul_pow,<-tt]
  apply (row60 b (fun c=>F b c c) T count).trans
  exact mul_le_mul_of_nonneg_left
   (Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _=>fee_nonneg _ _ _) (by positivity)
 have both:=Finset.sum_le_sum (s:=Q) fun b _=>row_bound b
 simp only[<-Finset.mul_sum] at both
 exact sub_nonneg.mpr (both.trans (mul_le_mul_of_nonneg_left (triples Q F ab ac) (by positivity)))
private theorem uDdg (f:I->J->ℝ) (T:Finset J) (sub:T⊆Q) (count:T.card<=N)
  (D:ℝ) (diag:∀i∈S,dot T f i i=D):
  (S.card:ℝ)^2*D^2<=(N:ℝ)*(∑i∈S,∑j∈S,dot Q f i j^2):=by
 let h (i:I) (p:J×J):=f i p.1*f i p.2
 have eq (i j:I):(1:ℝ)*1*dot (Q×ˢQ) h i j=dot Q f i j^2:=by
  rw[one_mul,one_mul,pow_two]
  unfold dot
  rw[Finset.sum_product,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _=>?_
  rw[Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _=>?_
  simp only[h]
  ring
 have hh:=form S (Q×ˢQ) h (fun _=>1)
 simp only[eq] at hh
 simp only[one_mul,Finset.sum_product,h] at hh
 let d (a:J):=∑i∈S,f i a*f i a
 have dd:(S.card:ℝ)*D=∑a∈T,d a:=by
  unfold d
  rw[Finset.sum_comm]
  simpa only [Finset.sum_const,nsmul_eq_mul,dot] using
   Finset.sum_congr (s₁:=S) rfl (fun i hi=>(diag i hi).symm)
 have cs:=Finset.sum_mul_sq_le_sq_mul_sq T (fun _=> (1:ℝ)) d
 simp only[one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at cs
 rw[<-mul_pow,dd,hh]
 refine cs.trans (mul_le_mul (by exact_mod_cast count) ?_ (by positivity) (by positivity))
 calc
  _ <= ∑a∈Q,d a^2:=Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _=>sq_nonneg _
  _<=_:=Finset.sum_le_sum fun a ha=>Finset.single_le_sum (f:=fun b=>(∑i∈S,f i a*f i b)^2)
   (fun _ _=>sq_nonneg _) ha
def poly (s a b x:ℝ):ℝ:=(x-s)*(x^2+a*x+b)^2
def c4 (s a:ℝ):ℝ:=2*a-s
def c3 (s a b p:ℝ):ℝ:=a^2+2*b-2*a*s+p
def c2 (s a b p:ℝ):ℝ:=2*a*b-s*(a^2+2*b)+p*c4 s a
def c1 (s a b p:ℝ):ℝ:=b^2-2*a*b*s+p*c3 s a b p
def cap (M a b:ℝ):ℝ:=M*(M^2+a*M+b)^2
def level (B:ℕ) (D s M a b p:ℝ) (N:ℕ:=2097152):Prop:=
 0<D/\0<= s/\0<=M/\0<=a/\0<=b/\((N:ℝ)+2)*p<=3*D^2/\
 0<=c4 s a/\0<=c3 s a b p/\0<=c2 s a b p/\0<=c1 s a b p/\
 (N:ℝ)*cap M a b<(B:ℝ)*(c2 s a b p*D^2-(N:ℝ)*s*b^2)
theorem upper (f:I->J->ℝ) {s a b M:ℝ}
  (sn:0<= s) (mn:0<=M) (an:0<=a) (bn:0<=b)
  (diag:∀i∈S,dot Q f i i<=M) (pair:∀i∈S,∀j∈S,i≠j->dot Q f i j<= s):
  (∑i∈S,∑j∈S,poly s a b (dot Q f i j))<=(S.card:ℝ)*cap M a b:=by
 have each (i:I) (hi:i∈S):(∑j∈S,poly s a b (dot Q f i j))<=cap M a b:=by
  calc
   _<=∑j∈S,if i=j then cap M a b else 0:=by
    refine Finset.sum_le_sum fun j hj=>?_
    unfold poly
    split_ifs with e
    .subst j
     have n:0<=dot Q f i i:=Finset.sum_nonneg fun _ _=>mul_self_nonneg _
     have h:=diag i hi
     refine mul_le_mul ((sub_le_self _ sn).trans h) ?_ (sq_nonneg _) mn
     exact pow_le_pow_left₀ (by positivity) (add_le_add_left
      (add_le_add (pow_le_pow_left₀ n h _) (mul_le_mul_of_nonneg_left h an)) _) _
    .exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (pair i hi j hj e)) (sq_nonneg _)
   _=cap M a b:=by simp[hi]
 simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum each
theorem cubic (f:I->J->ℝ) (T:Finset J) (sub:T⊆Q) (count:T.card<=N)
  {D p:ℝ} (diag:∀i∈S,dot T f i i=D) (hp:((N:ℝ)+2)*p<=3*D^2):
  Pos S (fun i j=>dot Q f i j^3-p*dot Q f i j):=by
 intro w
 have ha:=uDde S Q f T sub count D diag w
 have hb:=dot_pos S Q f w
 have h:=mul_nonneg (sub_nonneg.mpr hp) hb
 have e:(∑i∈S,∑j∈S,w i*w j*(((N:ℝ)+2)*dot Q f i j^3-3*D^2*dot Q f i j))+
    (3*D^2-((N:ℝ)+2)*p)*(∑i∈S,∑j∈S,w i*w j*dot Q f i j)=
    ((N:ℝ)+2)*(∑i∈S,∑j∈S,w i*w j*(dot Q f i j^3-p*dot Q f i j)):=by
  simp only[Finset.mul_sum,<-Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by ring
 apply (mul_le_mul_iff_right₀ (show (0:ℝ)<(N:ℝ)+2 by positivity)).mp
 linarith only[ha,h,e]
theorem lower (f:I->J->ℝ) (T:Finset J) (sub:T⊆Q) (count:T.card<=N)
  {D s a b p:ℝ} (diag:∀i∈S,dot T f i i=D) (hp:((N:ℝ)+2)*p<=3*D^2)
  (h4:0<=c4 s a) (h3:0<=c3 s a b p) (h2:0<=c2 s a b p) (h1:0<=c1 s a b p):
  (S.card:ℝ)^2*(c2 s a b p*D^2-(N:ℝ)*s*b^2)<=
   (N:ℝ)*(∑i∈S,∑j∈S,poly s a b (dot Q f i j)):=by
 let K (i j:I):=dot Q f i j^3-p*dot Q f i j
 have hk:Pos S K:=cubic S Q f T sub count diag hp
 have m5:=((hk.times S Q f).times S Q f) (fun _=>1)
 have m4:=(hk.times S Q f) (fun _=>1)
 have m3:=hk (fun _=>1)
 have m1:=dot_pos S Q f (fun _=>1)
 simp only[one_mul] at m5 m4 m3 m1
 have eq (i j:I):poly s a b (dot Q f i j)=
   K i j*dot Q f i j*dot Q f i j+c4 s a*(K i j*dot Q f i j)+
    c3 s a b p*K i j+c2 s a b p*(dot Q f i j)^2+c1 s a b p*dot Q f i j-s*b^2:=by
  unfold K poly c1 c2 c3 c4
  ring
 have h:=mul_le_mul_of_nonneg_left (uDdg S Q f T sub count D diag) h2
 simp only[eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,
  Finset.sum_const,nsmul_eq_mul]
 have nn:=Nat.cast_nonneg (α:=ℝ) N
 linarith only[mul_nonneg nn m5,mul_nonneg nn (mul_nonneg h4 m4),
  mul_nonneg nn (mul_nonneg h3 m3),mul_nonneg nn (mul_nonneg h1 m1),h]
theorem size (f:I->J->ℝ) (T:Finset J) (sub:T⊆Q) (count:T.card<=N)
  {D s M a b p:ℝ} {B:ℕ} (hl:level B D s M a b p N)
  (diag:∀i∈S,dot T f i i=D) (top:∀i∈S,dot Q f i i<=M)
  (pair:∀i∈S,∀j∈S,i≠j->dot Q f i j<= s):S.card<=B:=by
 obtain ⟨_,sn,mn,an,bn,hp,h4,h3,h2,h1,hc⟩:=hl
 have hu:=upper S Q f sn mn an bn top pair
 have hd:=lower S Q f T sub count diag hp h4 h3 h2 h1
 have cn:0<=cap M a b:=mul_nonneg mn (sq_nonneg _)
 have gain:0<=c2 s a b p*D^2-(N:ℝ)*s*b^2:=by
  by_contra! h
  have hc':=mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) B) h.le
  linarith only[hc,hc',mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) cn]
 by_contra! fail
 have bl:(B:ℝ)<=S.card:=by exact_mod_cast fail.le
 have z:0<(S.card:ℝ):=by exact_mod_cast (show 0<S.card by omega)
 have c:=mul_lt_mul_of_pos_left (hc.trans_le (mul_le_mul_of_nonneg_right bl gain)) z
 linarith only[hd,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) N),c]
theorem scale (f:I-> J->ℤ) (T:Finset J) (sub:T⊆Q) (count:T.card<=N)
  (D s M:ℤ) (B:ℕ) {a b p:ℝ} (hl:level B ((D:ℝ)/100000000000000) ((s:ℝ)/100000000000000) ((M:ℝ)/100000000000000) a b p N)
  (diag:∀i∈S,D<= uc3.gram T f i i)
  (top:∀i∈S,uc3.gram Q f i i<=M)
  (pair:∀i∈S,∀j∈S,i≠j-> uc3.gram Q f i j<= s) :
  S.card<= B:=by
 let c (i:I):=Real.sqrt ((D:ℝ)/(uc3.gram T f i i:ℝ))
 let p (i:I) (j:J):=c i*(f i j:ℝ)/10000000
 have pos (i:I) (hi:i∈S):0<(uc3.gram T f i i:ℝ):=by
  have d:0<(D:ℝ):=by linarith only[hl.1]
  have b:(D:ℝ)<=(uc3.gram T f i i:ℝ):=by exact_mod_cast diag i hi
  linarith
 have le (i:I) (hi:i∈S): c i<=1:=by
  apply Real.sqrt_le_one.mpr
  rw[div_le_iff₀ (pos i hi),one_mul]
  exact_mod_cast diag i hi
 have nonneg (i:I):0<= c i:=Real.sqrt_nonneg _
 have eq (R:Finset J) (i j:I) :
   dot R p i j=c i*c j*(uc3.gram R f i j:ℝ)/100000000000000:=by
  unfold dot p uc3.gram
  push_cast
  rw[Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun k _=>by ring
 have scaled (x m:ℝ) (i j:I) (hi:i∈S) (hj:j∈S) (mn:0<= m)
   (xm:x<= m*100000000000000):c i*c j*x/100000000000000<= m:=by
  rw[div_le_iff₀ (by norm_num:(0:ℝ)<100000000000000)]
  exact (mul_le_mul_of_nonneg_left xm (mul_nonneg (nonneg i) (nonneg j))).trans
   (mul_le_of_le_one_left (by positivity)
    ((mul_le_of_le_one_left (nonneg j) (le i hi)).trans (le j hj)))
 apply size S Q p T sub count hl
 .intro i hi
  have d:0<(D:ℝ):=by linarith only[hl.1]
  have t:=pos i hi
  rw[eq,<-sq]
  unfold c
  rw[Real.sq_sqrt (by positivity),div_mul_cancel₀ _ t.ne']
 .intro i hi
  rw[eq]
  apply scaled _ _ _ _ hi hi hl.2.2.1
  rw[div_mul_cancel₀ _ (by norm_num:(100000000000000:ℝ)≠0)]
  exact_mod_cast top i hi
 .intro i hi j hj ne
  rw[eq]
  apply scaled _ _ _ _ hi hj hl.2.1
  rw[div_mul_cancel₀ _ (by norm_num:(100000000000000:ℝ)≠0)]
  exact_mod_cast pair i hi j hj ne
end
end umd
end ProximityPrize.SubmissionBinaryLower.ucD
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
def uAQm (a:ℤ) (B:ℕ) (lo:ℤ):Prop:=
 ∀z:ℤ,lo<=z -> z<=112229 ->
  ∃ (N:ℕ),2097152<=(N:ℤ)+z /\ ∃ (s d m e:ℤ) (x y p:ℝ),m<=815000/\s<=516/\2*d+z<=871000 /\
   512625000+1000*s+2680*z<=m*1000/\10000*s<=10000*e+7*z /\
   ((if z<=7707 /\ 4*a<=132000 then 440000 else 430000):ℤ)-a-z<=1000*s /\
   umd.level (B-8151) d e m x y p N
def u1b (a:ℤ) (B:ℕ):Prop:=
 59000000000<=B/\∀z:ℤ,0<=z -> 4*a<=1000*z -> z<=112229 ->
  ∃ (N:ℕ),2097152<=(N:ℤ)+z /\ ∃ (s d m e:ℤ) (x y p:ℝ),m<=815000/\s<=516/\2*d+z<=871000 /\
   512625000+1000*s+2680*z<=m*1000/\10000*s<=10000*e+7*z /\
   ((if z<=7707 /\ 4*a<=132000 then 440000 else 430000):ℤ)-a-z<=1000*s /\
   umd.level (B-8151) d e m x y p N
def uxU (a:ℤ) (l c:ℕ):Prop:=
 4*l<=c+300/\2*l<=c/\4*a<=1000*(c:ℤ) /\
 8100000*(l:ℤ)+10000*a<=2420250*(c:ℤ) /\
 (c<=1800 \/ 8100000*(l:ℤ)+10000*a+300000000<=2420250*(c:ℤ))
def uBRB (l c B:ℕ):Prop:=
 ∃a:ℤ,u1b a B/\uxU a l c
private theorem uACG {a:ℤ} {B:ℕ} (lo:ℤ) (b:59000000000<=B)
  (h:lo=0\/1000*(lo-1)<4*a) (t:uAQm a B lo):u1b a B:=
 ⟨b,fun z zn za zu=>t z (by omega) zu⟩
private theorem end54 {a:ℤ} {B:ℕ}:uAQm a B 112230:=by
 intro z l u
 omega
private def uArh (N:ℕ) (a:ℤ) (B:ℕ) (lo hi s d m e x y p:ℤ):Bool :=
 let c4:=2*x-e
 let c3:=x^2+2*y-2*x*e+p
 let c2:=2*x*y-e*(x^2+2*y)+p*c4
 let c1:=y^2-2*x*y*e+p*c3
 decide (2097152<=(N:ℤ)+lo/\m<=815000/\s<=516/\2*d+hi<=871000 /\
  512625000+1000*s+2680*hi<=m*1000/\10000*s<=10000*e+7*lo /\
  ((if lo<=7707 /\ 4*a<=132000 then 440000 else 430000):ℤ)-a-lo<=1000*s /\
  0<d/\0<=e/\0<=m/\0<=x/\0<=y/\((N:ℤ)+2)*p<=3*d^2 /\
  0<=c4/\0<=c3/\0<=c2/\0<=c1 /\
  (N:ℤ)*(m*(m^2+x*m+y)^2)<((B-8151:ℕ):ℤ)*(c2*d^2-(N:ℤ)*e*y^2))
private theorem step54 {a:ℤ} {B:ℕ} {lo:ℤ} (N:ℕ) (hi s d m e x y p:ℤ)
  (v:uArh N a B lo hi s d m e x y p=true) (t:uAQm a B (hi+1)):uAQm a B lo:=by
 intro z hz zu
 by_cases h:z<=hi
 case neg=>exact t z (by omega) zu
 simp only[uArh,decide_eq_true_eq] at v
 obtain ⟨u0,u1,u2,u3,u4,u5,u6,dt,en,mn,xn,yn,pp,c4,c3,c2,c1,top⟩:=v
 refine ⟨N,by omega,s,d,m,e,x,y,p,u1,u2,by omega,by omega,by omega,by clear * - hz u6;split_ifs at * <;> omega,?_⟩
 unfold umd.level umd.cap umd.c1 umd.c2 umd.c3 umd.c4
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .exact_mod_cast dt
 .exact_mod_cast en
 .exact_mod_cast mn
 .exact_mod_cast xn
 .exact_mod_cast yn
 .exact_mod_cast pp
 .exact_mod_cast c4
 .exact_mod_cast c3
 .exact_mod_cast c2
 .exact_mod_cast c1
 .exact_mod_cast top
theorem uAmr:u1b (-23779) 12000000000000000:=by
 refine uACG 0 (by decide) (by decide) ?_
 refine step54 2097152 3138 464 433931 521499 464 664 38626 269359 (by decide +kernel) ?_
 refine step54 2094013 5950 461 432525 529032 459 675 42160 268017 (by decide +kernel) ?_
 refine step54 2091201 8676 458 431162 536335 454 688 45878 266689 (by decide +kernel) ?_
 refine step54 2088475 15656 446 427672 555030 440 726 57030 262732 (by decide +kernel) ?_
 refine step54 2081495 21356 439 424822 570299 429 763 67669 260111 (by decide +kernel) ?_
 refine step54 2075795 26411 433 422294 583840 419 802 78632 257730 (by decide +kernel) ?_
 refine step54 2070740 30935 428 420032 595959 410 842 89799 255599 (by decide +kernel) ?_
 refine step54 2066216 34972 423 418014 606773 402 881 100956 253703 (by decide +kernel) ?_
 refine step54 2062179 38541 419 416229 616334 395 920 111837 252034 (by decide +kernel) ?_
 refine step54 2058610 41171 416 414914 623380 390 951 120452 250878 (by decide +kernel) ?_
 refine step54 2055980 43757 413 413621 630307 385 984 129595 249635 (by decide +kernel) ?_
 refine step54 2053394 45891 411 412554 636024 381 1013 137543 248662 (by decide +kernel) ?_
 refine step54 2051260 48510 408 411245 643040 376 1051 148021 247344 (by decide +kernel) ?_
 refine step54 2048641 50212 406 410394 647600 373 1076 155027 246636 (by decide +kernel) ?_
 refine step54 2046939 52370 404 409315 653381 369 1110 164560 245545 (by decide +kernel) ?_
 refine step54 2044781 54085 402 408457 657975 366 1139 172372 244774 (by decide +kernel) ?_
 refine step54 2043066 55790 400 407605 662543 363 1168 180522 243959 (by decide +kernel) ?_
 refine step54 2041361 58056 398 406472 668614 359 1210 191970 242807 (by decide +kernel) ?_
 refine step54 2039095 59873 396 405563 673481 356 1244 201417 241991 (by decide +kernel) ?_
 refine step54 2037278 61685 394 404657 678335 353 1281 211320 241126 (by decide +kernel) ?_
 refine step54 2035466 63532 393 403734 683284 350 1319 221844 240241 (by decide +kernel) ?_
 refine step54 2033619 65420 391 402790 688342 347 1360 233056 239336 (by decide +kernel) ?_
 refine step54 2031731 67352 389 401824 693518 344 1404 245026 238411 (by decide +kernel) ?_
 refine step54 2029799 69948 387 400526 700473 340 1467 262045 237098 (by decide +kernel) ?_
 refine step54 2027203 72688 384 399156 707813 336 1537 280944 235781 (by decide +kernel) ?_
 refine step54 2024463 75539 382 397730 715452 332 1614 301769 234416 (by decide +kernel) ?_
 refine step54 2021612 79202 379 395899 725266 327 1721 330605 232590 (by decide +kernel) ?_
 refine step54 2017949 84624 375 393188 739793 320 1897 377586 229832 (by decide +kernel) ?_
 refine step54 2012527 92322 370 389339 760418 311 2183 453566 225961 (by decide +kernel) ?_
 refine step54 2004829 105119 362 382940 794706 298 2775 608052 219434 (by decide +kernel) ?_
 refine step54 1992032 108829 349 381085 804636 276 12255 3164288 218709 (by decide +kernel) ?_
 refine step54 1988322 112229 345 379385 813744 269 2000 300000 217167 (by decide +kernel) ?_
 exact end54
theorem uBPJ:u1b (0) 8000000000000000:=by
 refine uACG 0 (by decide) (by decide) ?_
 refine step54 2097152 4832 440 433084 526015 440 755 64053 268308 (by decide +kernel) ?_
 refine step54 2092319 8294 436 431353 535289 433 780 71439 266783 (by decide +kernel) ?_
 refine step54 2088857 15553 422 427723 554730 417 845 90032 262746 (by decide +kernel) ?_
 refine step54 2081598 21360 415 424820 570285 405 907 107544 260096 (by decide +kernel) ?_
 refine step54 2075791 26255 409 422372 583398 395 967 124631 257826 (by decide +kernel) ?_
 refine step54 2070896 30735 404 420132 595399 386 1030 142391 255701 (by decide +kernel) ?_
 refine step54 2066416 34366 400 418317 605126 379 1087 158291 254047 (by decide +kernel) ?_
 refine step54 2062785 38034 396 416483 614953 372 1150 176046 252267 (by decide +kernel) ?_
 refine step54 2059117 41324 392 414838 623766 366 1212 193324 250724 (by decide +kernel) ?_
 refine step54 2055827 44170 389 413415 631390 361 1270 209389 249405 (by decide +kernel) ?_
 refine step54 2052981 47069 386 411965 639156 356 1333 227007 248002 (by decide +kernel) ?_
 refine step54 2050082 50074 383 410463 647207 351 1404 246585 246545 (by decide +kernel) ?_
 refine step54 2047077 53794 380 408603 657173 345 1499 272895 244675 (by decide +kernel) ?_
 refine step54 2043357 57144 377 406928 666148 340 1591 298274 243114 (by decide +kernel) ?_
 refine step54 2040007 61936 373 404532 678987 333 1738 338532 240655 (by decide +kernel) ?_
 refine step54 2035215 67216 369 401892 693133 326 1918 387572 238083 (by decide +kernel) ?_
 refine step54 2029935 75384 363 397808 715018 316 2243 475641 233876 (by decide +kernel) ?_
 refine step54 2021767 87887 355 391556 748518 303 2866 641587 227497 (by decide +kernel) ?_
 refine step54 2009264 108829 343 381085 804630 282 5597 1362387 216834 (by decide +kernel) ?_
 refine step54 1988322 112229 322 379385 813721 246 2000 400000 217167 (by decide +kernel) ?_
 exact end54
theorem uDim:u1b (16329) 6300000000000000:=by
 refine uACG 66 (by decide) (by decide) ?_
 refine step54 2097086 5754 424 432623 528470 424 835 86590 267746 (by decide +kernel) ?_
 refine step54 2091397 10412 418 430294 540948 414 883 100470 265591 (by decide +kernel) ?_
 refine step54 2086739 18082 404 426459 561489 397 981 128241 261461 (by decide +kernel) ?_
 refine step54 2079069 24474 396 423263 578612 384 1078 155846 258507 (by decide +kernel) ?_
 refine step54 2072677 30130 390 420435 593764 373 1179 184503 255850 (by decide +kernel) ?_
 refine step54 2067021 35547 384 417726 608275 363 1292 216130 253255 (by decide +kernel) ?_
 refine step54 2061604 40207 379 415396 620759 355 1401 246765 251096 (by decide +kernel) ?_
 refine step54 2056944 45677 374 412661 635414 346 1548 287699 248362 (by decide +kernel) ?_
 refine step54 2051474 51668 368 409666 651464 337 1732 338710 245422 (by decide +kernel) ?_
 refine step54 2045483 58998 363 406001 671103 327 1995 411221 241757 (by decide +kernel) ?_
 refine step54 2038153 69902 355 400549 700318 314 2479 542811 236154 (by decide +kernel) ?_
 refine step54 2027249 88896 344 391052 751211 296 3649 854514 226299 (by decide +kernel) ?_
 refine step54 2008255 108829 325 381085 804612 263 3803086 1000000000 216943 (by decide +kernel) ?_
 refine step54 1988322 112229 305 379385 813704 229 2000 400000 217167 (by decide +kernel) ?_
 exact end54
theorem uDio:u1b (25644) 5064000000000000:=by
 refine uACG 103 (by decide) (by decide) ?_
 refine step54 2097049 3948 415 433526 523621 415 899 104680 268870 (by decide +kernel) ?_
 refine step54 2093203 6722 411 432139 531051 409 933 114492 267643 (by decide +kernel) ?_
 refine step54 2090429 9022 408 430989 537212 404 964 123291 266574 (by decide +kernel) ?_
 refine step54 2088129 15220 396 427890 553811 390 1060 150717 263043 (by decide +kernel) ?_
 refine step54 2081931 20176 390 425412 567087 380 1147 175663 260779 (by decide +kernel) ?_
 refine step54 2076975 24793 385 423103 579456 371 1241 202153 258572 (by decide +kernel) ?_
 refine step54 2072358 29120 380 420940 591047 363 1339 229990 256505 (by decide +kernel) ?_
 refine step54 2068031 33128 376 418936 601785 356 1440 258554 254600 (by decide +kernel) ?_
 refine step54 2064023 37336 372 416832 613058 349 1558 291787 252538 (by decide +kernel) ?_
 refine step54 2059815 41830 368 414585 625098 342 1699 331113 250333 (by decide +kernel) ?_
 refine step54 2055321 47338 363 411831 639854 334 1893 385372 247559 (by decide +kernel) ?_
 refine step54 2049813 54205 358 408397 658253 325 2174 462961 244102 (by decide +kernel) ?_
 refine step54 2042946 63778 351 403611 683902 314 2646 592310 239215 (by decide +kernel) ?_
 refine step54 2033373 82004 341 394498 732737 297 3876 922330 229611 (by decide +kernel) ?_
 refine step54 2015147 108829 323 381085 804610 266 3760186 1000000000 216201 (by decide +kernel) ?_
 refine step54 1988322 112229 296 379385 813695 220 2000 600000 217167 (by decide +kernel) ?_
 exact end54
theorem uDin:u1b (25057) 5250000000000000:=by
 refine uACG 101 (by decide) (by decide) ?_
 refine step54 2097051 4872 415 433064 526097 415 895 103600 268297 (by decide +kernel) ?_
 refine step54 2092279 8144 411 431428 534862 408 936 115059 266881 (by decide +kernel) ?_
 refine step54 2089007 15238 397 427881 553860 392 1039 144759 262922 (by decide +kernel) ?_
 refine step54 2081913 21151 390 424924 569700 380 1141 173769 260184 (by decide +kernel) ?_
 refine step54 2076000 26334 384 422333 583585 370 1245 203230 257752 (by decide +kernel) ?_
 refine step54 2070817 31255 379 419872 596768 361 1357 235090 255395 (by decide +kernel) ?_
 refine step54 2065896 35923 374 417538 609273 353 1478 269075 253165 (by decide +kernel) ?_
 refine step54 2061228 40886 370 415057 622570 345 1623 309726 250732 (by decide +kernel) ?_
 refine step54 2056265 46260 365 412370 636967 337 1801 359347 248093 (by decide +kernel) ?_
 refine step54 2050891 53590 359 408705 656606 327 2084 437822 244342 (by decide +kernel) ?_
 refine step54 2043561 63775 352 403612 683894 315 2565 569551 239145 (by decide +kernel) ?_
 refine step54 2033376 81678 342 394661 731865 298 3723 880506 229800 (by decide +kernel) ?_
 refine step54 2015473 108829 324 381085 804611 267 3746104 1000000000 216166 (by decide +kernel) ?_
 refine step54 1988322 112229 297 379385 813696 221 2000 540000 217167 (by decide +kernel) ?_
 exact end54
theorem uDip:u1b (39514) 3743000000000000:=by
 refine uACG 159 (by decide) (by decide) ?_
 refine step54 2096993 6201 391 432399 529635 391 1093 160022 267481 (by decide +kernel) ?_
 refine step54 2090950 11018 385 429991 542539 381 1186 186791 265274 (by decide +kernel) ?_
 refine step54 2086133 15049 380 427975 553337 373 1273 212079 263399 (by decide +kernel) ?_
 refine step54 2082102 18727 376 426136 563190 366 1363 237687 261646 (by decide +kernel) ?_
 refine step54 2078424 22564 372 424218 573469 359 1466 267232 259755 (by decide +kernel) ?_
 refine step54 2074587 26083 368 422458 582896 353 1570 296804 258081 (by decide +kernel) ?_
 refine step54 2071068 29769 365 420615 592771 347 1690 330772 256268 (by decide +kernel) ?_
 refine step54 2067382 33696 361 418652 603292 341 1830 370398 254335 (by decide +kernel) ?_
 refine step54 2063455 38582 357 416209 616382 334 2025 425270 251853 (by decide +kernel) ?_
 refine step54 2058569 45500 352 412750 634917 325 2344 514344 248273 (by decide +kernel) ?_
 refine step54 2051651 55319 345 407840 661225 314 2894 666187 243218 (by decide +kernel) ?_
 refine step54 2041832 73098 336 398951 708864 298 4256 1035485 233851 (by decide +kernel) ?_
 refine step54 2024053 108829 318 381085 804605 267 3746091 1000000000 215249 (by decide +kernel) ?_
 refine step54 1988322 112229 282 379385 813681 206 5000 750000 217167 (by decide +kernel) ?_
 exact end54
theorem ticket54_33222:u1b (33222) 4400000000000000:=by
 refine uACG 133 (by decide) (by decide) ?_
 refine step54 2097019 7848 397 431576 534055 397 1024 140279 266460 (by decide +kernel) ?_
 refine step54 2089303 14061 389 428469 550698 384 1130 170930 263607 (by decide +kernel) ?_
 refine step54 2083090 19109 383 425945 564221 374 1232 199913 261288 (by decide +kernel) ?_
 refine step54 2078042 23861 378 423569 576951 365 1342 231066 259008 (by decide +kernel) ?_
 refine step54 2073290 28358 373 421321 588998 357 1458 264207 256854 (by decide +kernel) ?_
 refine step54 2068793 32562 369 419219 600261 350 1580 298632 254850 (by decide +kernel) ?_
 refine step54 2064589 37016 365 416992 612193 343 1724 339210 252663 (by decide +kernel) ?_
 refine step54 2060135 42480 360 414260 626832 335 1924 395292 249902 (by decide +kernel) ?_
 refine step54 2054671 49304 355 410848 645115 326 2213 475740 246456 (by decide +kernel) ?_
 refine step54 2047847 59729 348 405635 673047 314 2755 624624 241042 (by decide +kernel) ?_
 refine step54 2037422 78375 338 396312 723008 297 4096 986144 231267 (by decide +kernel) ?_
 refine step54 2018776 108829 319 381085 804606 265 3774370 1000000000 215812 (by decide +kernel) ?_
 refine step54 1988322 112229 288 379385 813687 212 5000 750000 217167 (by decide +kernel) ?_
 exact end54
theorem ticket72_52257:u1b (52257) 2627000000000000:=by
 refine uACG 210 (by decide) (by decide) ?_
 refine step54 2096942 2758 378 434121 520395 378 1279 214346 269622 (by decide +kernel) ?_
 refine step54 2094393 4756 375 433122 525747 374 1329 228807 268709 (by decide +kernel) ?_
 refine step54 2092395 6768 373 432116 531137 370 1382 244305 267718 (by decide +kernel) ?_
 refine step54 2090383 8354 371 431323 535385 367 1426 257016 266993 (by decide +kernel) ?_
 refine step54 2088797 9448 370 430776 538316 365 1458 266070 266518 (by decide +kernel) ?_
 refine step54 2087703 10524 369 430238 541199 363 1490 275330 265992 (by decide +kernel) ?_
 refine step54 2086627 11617 368 429691 544127 361 1523 285005 265453 (by decide +kernel) ?_
 refine step54 2085534 12729 367 429135 547106 359 1558 295151 264905 (by decide +kernel) ?_
 refine step54 2084422 13336 366 428832 548732 358 1578 300671 264672 (by decide +kernel) ?_
 refine step54 2083815 14441 365 428279 551692 356 1615 311335 264067 (by decide +kernel) ?_
 refine step54 2082710 15606 364 427697 554814 354 1654 322778 263490 (by decide +kernel) ?_
 refine step54 2081545 16244 363 427378 556522 353 1676 329031 263244 (by decide +kernel) ?_
 refine step54 2080907 17408 362 426796 559641 351 1718 341112 262608 (by decide +kernel) ?_
 refine step54 2079743 18636 361 426182 562931 349 1764 354121 262000 (by decide +kernel) ?_
 refine step54 2078515 19896 360 425552 566307 347 1812 367856 261380 (by decide +kernel) ?_
 refine step54 2077255 21185 358 424907 569759 345 1862 382365 260746 (by decide +kernel) ?_
 refine step54 2075966 22506 357 424247 573299 343 1916 397714 260098 (by decide +kernel) ?_
 refine step54 2074645 23861 356 423569 576929 341 1973 413952 259433 (by decide +kernel) ?_
 refine step54 2073290 25902 354 422549 582397 338 2063 439679 258353 (by decide +kernel) ?_
 refine step54 2071249 28764 352 421118 590065 334 2198 477888 256859 (by decide +kernel) ?_
 refine step54 2068387 32592 349 419204 600321 329 2393 533033 254882 (by decide +kernel) ?_
 refine step54 2064559 36791 346 417104 611571 324 2626 598966 252803 (by decide +kernel) ?_
 refine step54 2060360 44030 341 413485 630967 316 3093 729492 248941 (by decide +kernel) ?_
 refine step54 2053121 57028 334 406986 665795 304 4153 1021697 242027 (by decide +kernel) ?_
 refine step54 2040123 90062 321 390469 754313 282 8700 2231103 224201 (by decide +kernel) ?_
 refine step54 2007089 108829 288 381085 804575 225 4445345 1000000000 217069 (by decide +kernel) ?_
 refine step54 1988322 112229 269 379385 813668 193 5000 750000 217167 (by decide +kernel) ?_
 exact end54
theorem ticket54_46455:u1b (46455) 3400000000000000:=by
 refine uACG 186 (by decide) (by decide) ?_
 refine step54 2096966 6742 384 432129 531078 384 1169 182093 267150 (by decide +kernel) ?_
 refine step54 2090409 12202 377 429399 545704 373 1289 216832 264613 (by decide +kernel) ?_
 refine step54 2084949 16963 372 427018 558458 364 1411 251560 262372 (by decide +kernel) ?_
 refine step54 2080188 21464 367 424768 570516 356 1540 288642 260208 (by decide +kernel) ?_
 refine step54 2075687 26268 363 422366 583387 348 1697 333242 257832 (by decide +kernel) ?_
 refine step54 2070883 31498 358 419751 597398 340 1890 388041 255240 (by decide +kernel) ?_
 refine step54 2065653 37963 353 416518 614719 331 2167 465988 251959 (by decide +kernel) ?_
 refine step54 2059188 46984 346 412008 638889 320 2633 595873 247306 (by decide +kernel) ?_
 refine step54 2050167 62046 337 404477 679246 305 3662 878387 239397 (by decide +kernel) ?_
 refine step54 2035105 99988 322 385506 780915 279 8374 2118890 219076 (by decide +kernel) ?_
 refine step54 1997163 108829 284 381085 804571 215 4652123 1000000000 218147 (by decide +kernel) ?_
 refine step54 1988322 112229 275 379385 813674 199 5000 750000 217167 (by decide +kernel) ?_
 exact end54
theorem ticket72_72578:u1b (72578) 1819000000000000:=by
 refine uACG 291 (by decide) (by decide) ?_
 refine step54 2096861 3061 358 433969 521187 358 1672 329819 269444 (by decide +kernel) ?_
 refine step54 2094090 5943 355 432528 528908 353 1783 361989 268011 (by decide +kernel) ?_
 refine step54 2091208 8991 352 431004 537073 348 1910 398760 266493 (by decide +kernel) ?_
 refine step54 2088160 12234 349 429383 545762 343 2056 441145 264878 (by decide +kernel) ?_
 refine step54 2084917 15702 346 427649 555053 338 2227 490430 263152 (by decide +kernel) ?_
 refine step54 2081449 20152 342 425424 566975 332 2471 560342 260854 (by decide +kernel) ?_
 refine step54 2076999 26725 338 422137 584586 324 2886 678438 257389 (by decide +kernel) ?_
 refine step54 2070426 37374 331 416813 613119 313 3716 912310 251735 (by decide +kernel) ?_
 refine step54 2059777 60426 321 405287 674888 295 6404 1651560 239235 (by decide +kernel) ?_
 refine step54 2036725 108829 297 381085 804584 255 3922333 1000000000 213910 (by decide +kernel) ?_
 refine step54 1988322 112229 249 379385 813648 173 5000 750000 217167 (by decide +kernel) ?_
 exact end54
theorem ticket54_67008:u1b (67008) 2400000000000000:=by
 refine uACG 269 (by decide) (by decide) ?_
 refine step54 2096883 7523 363 431738 533150 363 1501 278910 266678 (by decide +kernel) ?_
 refine step54 2089628 14404 356 428298 551584 351 1735 346314 263356 (by decide +kernel) ?_
 refine step54 2082747 22162 349 424419 572369 339 2056 438076 259462 (by decide +kernel) ?_
 refine step54 2074989 32025 341 419487 598793 326 2565 582598 254414 (by decide +kernel) ?_
 refine step54 2065126 48266 331 411367 642309 309 3720 904764 245829 (by decide +kernel) ?_
 refine step54 2048885 87476 315 391762 747376 282 9044 2327652 224723 (by decide +kernel) ?_
 refine step54 2009675 108829 276 381085 804563 215 4652094 1000000000 216789 (by decide +kernel) ?_
 refine step54 1988322 112229 255 379385 813654 179 5000 750000 217167 (by decide +kernel) ?_
 exact end54
theorem ticket54_104493:u1b (104493) 900000000000000:=by
 refine uACG 418 (by decide) (by decide) ?_
 refine step54 2096734 7120 326 431940 532033 326 3335 821520 266946 (by decide +kernel) ?_
 refine step54 2090031 18170 319 426415 561640 315 4449 1141975 260995 (by decide +kernel) ?_
 refine step54 2078981 44576 308 413212 632397 296 8742 2343502 246386 (by decide +kernel) ?_
 refine step54 2052575 108829 281 381085 804568 250 4000691 1000000000 212258 (by decide +kernel) ?_
 refine step54 1988322 112229 217 379385 813616 141 5000 1000000 217167 (by decide +kernel) ?_
 exact end54
theorem ticket54_186596:u1b (186596) 90000010000:=by
 refine uACG 747 (by decide) (by decide) ?_
 refine step54 2096405 84277 243 393361 738731 243 32925732411913 10000000000000000 221425 (by decide +kernel) ?_
 refine step54 2012874 108829 160 381085 804447 102 5135930 1000000000 216445 (by decide +kernel) ?_
 refine step54 1988322 112229 135 379385 813534 59 1000000 200000000 217167 (by decide +kernel) ?_
 exact end54
theorem step77x118:u1b (25402) 7701200000000000:=by
 refine uACG 102 (by decide) (by decide) ?_
 refine step54 2097050 14816 415 428092 552747 415 854 92513 262171 (by decide +kernel) ?_
 refine step54 2082335 31611 390 419694 597733 380 1073 154397 253767 (by decide +kernel) ?_
 refine step54 2065540 47728 373 411636 640910 351 1396 244369 246101 (by decide +kernel) ?_
 refine step54 2049423 66318 357 402341 690715 324 1964 399999 236961 (by decide +kernel) ?_
 refine step54 2030833 96674 339 387163 772051 293 3577 827347 221428 (by decide +kernel) ?_
 refine step54 2000477 108829 308 381085 804595 241 4150262 1000000000 217786 (by decide +kernel) ?_
 refine step54 1988322 112229 296 379385 813695 220 2000 300000 217167 (by decide +kernel) ?_
 exact end54
theorem step77x177:u1b (38146) 4836610000000000:=by
 refine uACG 153 (by decide) (by decide) ?_
 refine step54 2096999 12484 392 429258 546475 392 1045 146551 263608 (by decide +kernel) ?_
 refine step54 2084667 22488 380 424256 573273 372 1232 199718 259024 (by decide +kernel) ?_
 refine step54 2074663 31891 370 419554 598463 355 1460 264132 254535 (by decide +kernel) ?_
 refine step54 2065260 42628 360 414186 627229 338 1796 358486 249193 (by decide +kernel) ?_
 refine step54 2054523 55641 350 407679 662093 321 2338 508316 242686 (by decide +kernel) ?_
 refine step54 2041510 77738 337 396631 721300 299 3715 880602 231175 (by decide +kernel) ?_
 refine step54 2019413 108829 315 381085 804602 261 3832217 1000000000 215744 (by decide +kernel) ?_
 refine step54 1988322 112229 284 379385 813683 208 2000 480000 217167 (by decide +kernel) ?_
 exact end54
theorem step77x221:u1b (47417) 3850530000000000:=by
 refine uACG 190 (by decide) (by decide) ?_
 refine step54 2096962 10434 383 430283 540972 383 1156 178299 264873 (by decide +kernel) ?_
 refine step54 2086717 19134 373 425933 564278 366 1351 234027 260819 (by decide +kernel) ?_
 refine step54 2078017 27679 364 421660 587169 351 1592 302597 256682 (by decide +kernel) ?_
 refine step54 2069472 37474 355 416763 613411 336 1942 401181 251790 (by decide +kernel) ?_
 refine step54 2059677 50082 346 410459 647191 320 2532 565498 245392 (by decide +kernel) ?_
 refine step54 2047069 73122 333 398939 708925 298 4167 1009562 233239 (by decide +kernel) ?_
 refine step54 2024029 108829 310 381085 804597 259 3861800 1000000000 215252 (by decide +kernel) ?_
 refine step54 1988322 112229 274 379385 813673 198 5000 750000 217167 (by decide +kernel) ?_
 exact end54
theorem step77x235:u1b (50079) 3581000000000000:=by
 refine uACG 201 (by decide) (by decide) ?_
 refine step54 2096951 9875 380 430562 539470 380 1198 190331 265218 (by decide +kernel) ?_
 refine step54 2087276 17660 371 426670 560325 365 1381 242863 261652 (by decide +kernel) ?_
 refine step54 2079491 25630 363 422685 581677 351 1614 309185 257749 (by decide +kernel) ?_
 refine step54 2071521 34084 355 418458 604326 338 1918 395166 253591 (by decide +kernel) ?_
 refine step54 2063067 45506 346 412747 634928 323 2444 542261 247728 (by decide +kernel) ?_
 refine step54 2051645 64160 335 403420 684909 304 3666 877336 237976 (by decide +kernel) ?_
 refine step54 2032991 108829 316 381085 804603 272 15064 3884883 214303 (by decide +kernel) ?_
 refine step54 1988322 112229 272 379385 813671 196 5000 750000 217167 (by decide +kernel) ?_
 exact end54
theorem step77x271:u1b (57740) 3133100000000000:=by
 refine uACG 231 (by decide) (by decide) ?_
 refine step54 2096921 9592 373 430704 538705 373 1300 219951 265397 (by decide +kernel) ?_
 refine step54 2087559 18212 363 426394 561797 357 1537 288028 261278 (by decide +kernel) ?_
 refine step54 2078939 26829 355 422085 584882 343 1835 372780 257086 (by decide +kernel) ?_
 refine step54 2070322 37620 346 416690 613793 328 2312 507326 251599 (by decide +kernel) ?_
 refine step54 2059531 55000 335 408000 660360 309 3392 806571 242478 (by decide +kernel) ?_
 refine step54 2042151 95990 318 387505 770197 280 8367 2123716 220590 (by decide +kernel) ?_
 refine step54 2001161 108829 277 381085 804564 210 4762880 1000000000 217712 (by decide +kernel) ?_
 refine step54 1988322 112229 264 379385 813663 188 5000 750000 217167 (by decide +kernel) ?_
 exact end54
theorem step77x303:u1b (64433) 2761190000000000:=by
 refine uACG 258 (by decide) (by decide) ?_
 refine step54 2096894 9650 366 430675 538853 366 1420 254789 265365 (by decide +kernel) ?_
 refine step54 2087501 18744 356 426128 563215 350 1710 338117 260960 (by decide +kernel) ?_
 refine step54 2078407 29418 347 420791 591813 334 2151 463709 255577 (by decide +kernel) ?_
 refine step54 2067733 43607 337 413696 629829 317 2949 687220 248307 (by decide +kernel) ?_
 refine step54 2053544 73300 322 398850 709391 292 5757 1449937 232399 (by decide +kernel) ?_
 refine step54 2023851 108829 293 381085 804580 242 4133067 1000000000 215271 (by decide +kernel) ?_
 refine step54 1988322 112229 257 379385 813656 181 5000 750000 217167 (by decide +kernel) ?_
 exact end54
theorem step77x329:u1b (70241) 2517000000000000:=by
 refine uACG 281 (by decide) (by decide) ?_
 refine step54 2096871 10261 360 430369 540485 360 1538 288954 264990 (by decide +kernel) ?_
 refine step54 2086890 20522 350 425239 567974 343 1912 396415 259948 (by decide +kernel) ?_
 refine step54 2076629 33054 340 418973 601550 326 2525 570246 253591 (by decide +kernel) ?_
 refine step54 2064097 54880 327 408060 660031 304 4151 1021059 242013 (by decide +kernel) ?_
 refine step54 2042271 108829 305 381085 804592 267 207676 55239228 213329 (by decide +kernel) ?_
 refine step54 1988322 112229 251 379385 813650 175 5000 750000 217167 (by decide +kernel) ?_
 exact end54
theorem step77x374:u1b (79271) 2250120000000000:=by
 refine uACG 318 (by decide) (by decide) ?_
 refine step54 2096834 12202 351 429399 545678 351 1745 349453 263802 (by decide +kernel) ?_
 refine step54 2084949 25805 339 422597 582122 331 2363 526035 256967 (by decide +kernel) ?_
 refine step54 2071346 48292 325 411354 642373 307 3971 975148 245075 (by decide +kernel) ?_
 refine step54 2048859 108829 303 381085 804590 270 18600 4812263 212643 (by decide +kernel) ?_
 refine step54 1988322 112229 242 379385 813641 166 5000 750000 217167 (by decide +kernel) ?_
 exact end54
theorem step77x443:u1b (94676) 1882350000000000:=by
 refine uACG 379 (by decide) (by decide) ?_
 refine step54 2096773 17576 335 426712 560064 335 2283 505221 260518 (by decide +kernel) ?_
 refine step54 2079575 44634 318 413183 632563 306 4325 1078261 246281 (by decide +kernel) ?_
 refine step54 2052517 108829 291 381085 804578 260 3846900 1000000000 212264 (by decide +kernel) ?_
 refine step54 1988322 112229 227 379385 813626 151 5000 750000 217167 (by decide +kernel) ?_
 exact end54
theorem step77x475:u1b (101127) 1745450000000000:=by
 refine uACG 405 (by decide) (by decide) ?_
 refine step54 2096747 20031 329 425484 566638 329 2583 591775 259024 (by decide +kernel) ?_
 refine step54 2077120 57505 309 406747 667048 295 6314 1625317 238950 (by decide +kernel) ?_
 refine step54 2039646 108829 272 381085 804559 232 4311173 1000000000 213604 (by decide +kernel) ?_
 refine step54 1988322 112229 221 379385 813620 145 5000 750000 217167 (by decide +kernel) ?_
 exact end54
theorem step77x690:u1b (146366) 1205370000000000:=by
 refine uACG 586 (by decide) (by decide) ?_
 refine step54 2096566 67484 284 401758 693767 284 11723 3101088 230962 (by decide +kernel) ?_
 refine step54 2029667 108829 217 381085 804504 170 5883378 1000000000 214654 (by decide +kernel) ?_
 refine step54 1988322 112229 175 379385 813574 99 5000 750000 217167 (by decide +kernel) ?_
 exact end54
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end UnitSphere54Tickets
section UnitGroupOfFourthExpMiss47
section
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
noncomputable def target (D:ubN) (i:I):Coord L:=⟨stamp i,[y D i]⟩
noncomputable def targets (D:ubN):=(regular D).image (target D)
theorem target_inj (D:ubN):Function.Injective (target D):=
  fun i j h=>stamp_inj (congrArg Sigma.fst h)
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
open ube BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
open uby (denominator)
set_option maxHeartbeats 1950000
theorem uCHk (unpaid:uqd s)
  (tail:1000000*((D.W_F:ℤ)-5242874)+2416768*(D.n0:ℤ)+1208279*(D.n1:ℤ)-
   1107703*(D.n3:ℤ)-74453*((denominator (D.gj 2)).natDegree:ℤ)+
   33295*(ucu.nativeExceptional D:ℤ)<295979000000):
  D.n0+D.n1+D.n3<=24100 /\
  ((D.W_F:ℤ)-5242874+6*((D.n0:ℤ)+D.n1)<=522700):=by
 obtain ⟨p,q,r,R,T,A,B,input,On,gate,short39,tight42,bad,zero,_,fit,_⟩:=unpaid
 have de:=fit.area
 have db:=fit.range
 have dl:=fit.low
 simp only[terminalCoordinates] at dl
 simp only[terminalCoordinates] at de db
 refine ⟨by exact_mod_cast de,?_⟩
 .apply (Int.cast_le (R:=ℚ)).mp
  push_cast at db ⊢
  linarith only[db,dl]
end ProximityPrize.SubmissionBinaryLower.ucl
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
section
open ubQ ubQ.ub2 ucu
theorem err_eq (D:ubN):err D=nativeExceptional D:=by
 unfold nativeExceptional
 rw[<-urY]
 unfold ujU err exceptional
 rw[Finset.card_filter]
 apply Finset.sum_congr rfl
 intro i _
 have ea:a D i=0↔(D.gj 2).eval (BinaryIRSProfile.domain i)=0:=
  (map_eq_zero_iff ι ι.injective)
 simp only[flag,ea]
theorem err_le (D:ubN):err D<=(tags47 D).card:=by
 rw[err_eq]
 unfold nativeExceptional
 rw[<-urY]
 apply Finset.card_le_card
 intro i hi
 obtain ⟨_,two,no⟩:=Finset.mem_filter.mp hi
 exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,two.ge,no⟩
theorem Area.g47 {s:ubh D} (unpaid:uqd s)
  (tail:1000000*((D.W_F:ℤ)-5242874)+2416768*(D.n0:ℤ)+1208279*(D.n1:ℤ)-
   1107703*(D.n3:ℤ)-74453*((uby.denominator (D.gj 2)).natDegree:ℤ)+
   33295*(ucu.nativeExceptional D:ℤ)<295979000000):Area D:=by
 obtain ⟨u,l,r,_⟩:=unpaid.bound
 obtain ⟨en,db⟩:=ucl.uCHk unpaid tail
 refine ⟨by lia,by lia,by lia,by unfold H;lia,⟨Or.inl ⟨s,unpaid⟩,?_⟩⟩
 obtain ⟨_,_,_,_,_,_,_,_,_,_,short,_,_⟩:=unpaid
 have lo:=D.hWF_lo
 norm_num[wY] at lo
 unfold H
 lia
theorem Area.ab47 {s:ubh D} (unpaid:ui1 s):Area D:=by
 obtain ⟨u,l,r,_⟩:=unpaid.narrow
 have en:=unpaid.all60.2.1
 have wt:=unpaid.uu3.1
 have high:=unpaid.high49
 obtain ⟨_,_,bad,_,short,_,small⟩:=unpaid
 have shB:=small.1
 unfold cost at shB
 norm_num[wY] at shB
 have deg:=Twin.unP _ D.ucc
 have adeg:=(degABC D).1
 have low63:1000000*((D.W_F:ℤ)-5242874)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((uby.denominator (D.gj 2)).natDegree:ℤ)<296088000000:=by
  by_contra paid
  apply bad
  unfold ujH
  iterate 9 right
  left
  iterate 7 right
  left
  have ex:=Int.natCast_nonneg (ucu.nativeExceptional D)
  lia
 unfold cost at adeg
 norm_num[wY] at adeg
 have lo:=D.hWF_lo
 unfold cost at high short wt
 norm_num[wY] at high lo short wt
 exact ⟨l,by lia,en,by unfold H;lia,⟨Or.inr (by lia),by unfold H;lia⟩⟩
end
section
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
namespace ProximityPrize.SubmissionBinaryLower.ucD
open Polynomial ubi ucn
open scoped Classical BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 6300
local notation (priority := high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2]
noncomputable section
namespace u3Y
section
structure Trunk (B:ℕ) (p q:BiPoly L) (m n:ℕ) where
 kids:List (JetTree L[X] B)
 mass:(kids.map JetTree.mass).sum<= n
 adm:JetTree.admissible (evalRingHom 0:L[X]→+*L) (h:=B+1) (0,m,kids)
 left:JetTree.satisfies (X:L[X]) (h:=B+1) (0,m,kids) p
 right:JetTree.satisfies (X:L[X]) (h:=B+1) (0,m,kids) q
 pay: ∀P:L[X],P.eval 0=0-> p.eval P≠0-> ulg p q P<= B ->
  JetTree.reward (h:=B+1) (0,m,kids) P=ulg p q P
theorem uBF1 (a:BiPoly L):shiftBi 0 0 a=a:=by
 have z:compRingHom (C (0:L)+X)=RingHom.id (L[X]):=by
  apply RingHom.ext
  intro b
  change b.comp (C (0:L)+X)=b
  simp
 unfold shiftBi
 rw[z,Polynomial.map_id]
 simp
theorem trunk (B:ℕ) {p q V W:BiPoly L} {m n:ℕ} (hm:0< m) (hn:n<= m)
  (v:blow p=C (X:L[X])^m*V) (w:blow q=C (X:L[X])^m*W)
  (vn:V≠0) (wn:W≠0)
  (reg:(residue V≠0/\(residue V).natDegree<= n)\/(residue W≠0/\(residue W).natDegree<= n)):
  Nonempty (Trunk B p q m n):=by
 let e:=(uAeK B V W n vn wn reg).core
 refine ⟨⟨e.trees,e.mass,⟨hm,e.mass.trans hn,e.distinct,e.admissible⟩,
  ⟨V,?_,e.left⟩,⟨W,?_,e.right⟩,?_⟩⟩
 .rw[map_zero,zero_add,C_pow];exact v
 .rw[map_zero,zero_add,C_pow];exact w
 intro P hit pn le
 have r:=uABv P
 rw[hit] at r
 have eq:=uAuT p q V W P (sectionTail P) m 0 r pn
  (by rw[uBF1];exact v) (by rw[uBF1];exact w)
 change (if (0:L[X]).eval 0=P.eval 0 then
  m+(e.trees.map (fun t=>t.reward (sectionTail P))).sum else 0)=_
 rw[if_pos (by simp[hit]),e.earns _ eq.1 (by have:=eq.2;omega)]
 exact eq.2.symm
namespace Trunk
variable {B m n:ℕ} {p q:BiPoly L} (t:Trunk B p q m n)
def tree:JetTree L[X] (B+1):=(0,m,t.kids)
theorem cc:t.tree.center.eval 0=0:=eval_zero
theorem raw:
  ∃ d:Deck L,d.cost=10000^2*t.tree.squareMass /\
  (∀P:L[X],d.reward P=10000*t.tree.reward P/\d.count P<= t.tree.reward P) /\
  (∀k,k∈d.keys -> ∃r,k=0::r)/\(∀k,k∈d.keys -> ∃v,(k,v)∈t.tree.entries/\d.wt k=10000*v) /\
  [0]∈d.keys/\d.wt [0]=10000*m:=by
 obtain ⟨d,c,r,key,wt⟩:=u8R t.tree.entries (t.tree.entries_distinct t.adm)
  (t.tree.entries_pos t.adm) t.tree.entries_nonempty_key
 have head:([0],m)∈t.tree.entries:=by simp[tree,JetTree.entries]
 refine ⟨d,?_,?_,?_,?_,(key _).mpr ⟨m,head⟩,wt _ head⟩
 .exact c.trans (congrArg (fun x=>10000^2*x) t.tree.entries_squareMass)
 .intro P
  exact (by simpa only [eventReward,t.tree.entries_reward] using r P)
 .intro k hk
  obtain ⟨v,hv⟩:=(key _).mp hk
  obtain ⟨r,e⟩:=t.tree.entries_head _ hv
  exact ⟨r,by simpa only [t.cc] using e⟩
 intro k hk
 obtain ⟨v,hv⟩:=(key _).mp hk
 exact ⟨v,hv,wt _ hv⟩
end Trunk
end
section
structure Pack (B:ℕ) (p q:BiPoly L) where
 ts:List (JetTree L[X] (B+1))
 adm: ∀t∈ts,t.admissible (evalRingHom 0:L[X]→+*L)
 dist:ts.Pairwise (fun t u=>t.center.eval 0≠u.center.eval 0)
 left: ∀t∈ts,t.satisfies (X:L[X]) p
 right: ∀t∈ts,t.satisfies (X:L[X]) q
 off: ∀t∈ts,t.center.eval 0≠0
namespace Pack
variable {B:ℕ} {p q:BiPoly L}
def nil (B:ℕ) (p q:BiPoly L):Pack B p q:=
 ⟨[],by simp,by simp,by simp,by simp,by simp⟩
def one {t:JetTree L[X] (B+1)}
  (ad:t.admissible (evalRingHom 0:L[X]→+*L))
  (l:t.satisfies (X:L[X]) p) (r:t.satisfies (X:L[X]) q) (ne:t.center.eval 0≠0):
  Pack B p q:=⟨[t],by simpa,by simp,by simpa,by simpa,by simpa⟩
def mass (a:Pack B p q):=(a.ts.map JetTree.mass).sum
def sq (a:Pack B p q):=(a.ts.map JetTree.squareMass).sum
end Pack
namespace Trunk
variable {B m n:ℕ} {p q:BiPoly L} (t:Trunk B p q m n)
theorem budget [Infinite L] (a:Pack B p q) (d e:ℕ)
  (dp:0< d) (ep:0< e) (pd:p.natDegree<= d) (qd:q.natDegree<= e)
  (rn:resultant p q d e≠0)
  (cap:(residue p≠0/\m+a.mass<= d)\/ (residue q≠0/\m+a.mass<= e)):
  t.tree.squareMass+a.sq<= rootMultiplicity 0 (resultant p q d e):=by
 let ts:=t.tree::a.ts
 have ad: ∀v∈ts,v.admissible (evalRingHom 0:L[X]→+*L):=
  List.forall_mem_cons.mpr ⟨t.adm,a.adm⟩
 have dist:ts.Pairwise (fun v u=>v.center.eval 0≠u.center.eval 0):=
  List.pairwise_cons.mpr ⟨fun v hv=>by rw[t.cc];exact (a.off v hv).symm,a.dist⟩
 have ls: ∀v∈ts,v.satisfies (X:L[X]) p:=List.forall_mem_cons.mpr ⟨t.left,a.left⟩
 have rs: ∀v∈ts,v.satisfies (X:L[X]) q:=List.forall_mem_cons.mpr ⟨t.right,a.right⟩
 have site (s:L[X]) (ne:s≠0): ∃ c,s.eval c≠0:=by
  by_contra! all
  exact ne (zero_of_eval_zero _ all)
 rw[le_rootMultiplicity_iff rn,map_zero,sub_zero]
 rcases cap with ⟨pn,c⟩|⟨qn,c⟩
 .have nz:q≠0:=by intro h;apply rn;rw[h,resultant_zero_right];simp[ne_of_gt dp]
  obtain ⟨x,xx⟩:=site _ pn
  have r:=uAUl (d:=e) (e:=d) ts ad dist c rs ls ep dp qd pd nz x xx
  rw[resultant_comm q p] at r
  exact (IsUnit.dvd_mul_left (isUnit_one.neg.pow _)).mp r
 .have nz:p≠0:=by intro h;apply rn;rw[h,resultant_zero_left];simp[ne_of_gt ep]
  obtain ⟨x,xx⟩:=site _ qn
  exact uAUl (d:=d) (e:=e) ts ad dist c ls rs dp ep pd qd nz x xx
theorem absent (P:L[X]) (h:P.eval 0≠0):t.tree.reward P=0:=by
 change (if (0:L[X]).eval 0=P.eval 0 then m+(t.kids.map (fun v=>v.reward (sectionTail P))).sum else 0)=0
 exact if_neg (by rw[eval_zero];exact h.symm)
end Trunk
end
section
set_option maxHeartbeats 260000
def Meets (P:L[X]) (m:ℕ) (p:BiPoly L):=
 ∃U V:BiPoly L,p=(X-C P)^2*U+C ((X:L[X])^m)*V
theorem meets {P:L[X]} {m:ℕ} (p:BiPoly L)
  (e:X^m∣p.eval P) (d:X^m∣p.derivative.eval P):Meets P m p:=by
 obtain ⟨U,eu⟩:=X_sub_C_dvd_sub_C_eval (p:=p) (a:=P)
 have he:=congrArg (fun q:BiPoly L=>q.derivative.eval P) eu
 simp only[derivative_sub,derivative_C,sub_zero,derivative_mul,derivative_X,one_mul,
  eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero] at he
 obtain ⟨V,ev⟩:=X_sub_C_dvd_sub_C_eval (p:=U) (a:=P)
 obtain ⟨a,ea⟩:=e
 rw[he] at d
 obtain ⟨b,eb⟩:=d
 rw[ea,map_mul] at eu
 rw[eb,map_mul] at ev
 exact ⟨V,C a+(X-C P)*C b,by linear_combination eu+(X-C P)*ev⟩
theorem Meets.step {P:L[X]} {m:ℕ} {p:BiPoly L} (h:Meets P (m+2) p):
  ∃q:BiPoly L,p.comp (C P+C X*X)=C ((X:L[X])^2)*q/\Meets 0 m q:=by
 obtain ⟨U,V,rfl⟩:=h
 let z:BiPoly L:=C P+C X*X
 refine ⟨X^2*U.comp z+C ((X:L[X])^m)*V.comp z,?_,U.comp z,V.comp z,by simp⟩
 rw[add_comp,mul_comp,mul_comp,pow_comp,sub_comp,X_comp,C_comp,C_comp,pow_add,map_mul]
 unfold z
 simp only[map_pow]
 ring
theorem Meets.small {P:L[X]} {m:ℕ} {p:BiPoly L} (h:Meets P m p) (le:m<=2):
  C ((X:L[X])^m)∣p.comp (C P+C X*X):=by
 obtain ⟨U,V,rfl⟩:=h
 rw[add_comp,mul_comp,mul_comp,pow_comp,sub_comp,X_comp,C_comp,C_comp,
  add_sub_cancel_left,mul_pow,<-C_pow]
 have dv:C ((X:L[X])^m)∣(C ((X:L[X])^2):BiPoly L):=by
  rw[map_pow,map_pow];exact pow_dvd_pow _ le
 exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dv _) _) (dvd_mul_right _ _)
theorem tower (B:ℕ) (P:L[X]) (m:ℕ) (pos:0< m) (le:m<=2*(B+1)):
  ∃t:JetTree L[X] B,t.center=P/\t.mass<=2 /\
   t.squareMass+m%2=2*m/\t.admissible (evalRingHom 0:L[X]→+*L) /\
   ∀ p:BiPoly L,Meets P m p-> t.satisfies X p:=by
 induction B generalizing P m with
 | zero=>
  refine ⟨(P,m),rfl,le,?_,pos,?_⟩
  .change m^2+_=_
   interval_cases m<;>decide
  .intro p h
   change C ((X:L[X])^m)∣p.comp (C P+C ((X:L[X])^1)*X)
   rw[pow_one]
   exact h.small le
 | succ B ih=>
  by_cases sm:m<=2
  .refine ⟨(P,m,[]),rfl,sm,?_,⟨pos,by simp,by simp,by simp⟩,?_⟩
   .change m^2+0+_=_
    interval_cases m<;>decide
   intro p h
   obtain ⟨q,x⟩:=h.small sm
   exact ⟨q,x,by simp⟩
  obtain ⟨n,rfl⟩:∃n,m=n+2:=⟨m-2,by omega⟩
  obtain ⟨t,c,d,s,a,r⟩:=ih 0 n (by omega) (by omega)
  refine ⟨(P,2,[t]),rfl,le_rfl,?_,⟨by exact (by decide:0<2),by simpa using d,by simp,by simpa using a⟩,?_⟩
  .change 2^2+(t.squareMass+0)+_=_
   omega
  intro p h
  obtain ⟨q,x,l⟩:=h.step
  exact ⟨q,x,by simpa using r q l⟩
end
section
def key (P:L[X]) (n:ℕ):=List.ofFn (fun j:Fin n=>P.coeff j.val)
theorem key_len (P:L[X]) (n:ℕ):(key P n).length=n:=by simp[key]
theorem key_iff (P Q:L[X]) (n:ℕ):
  keyMatches (key P n) Q↔X^n∣Q-P:=by
 rw[X_pow_dvd_iff]
 constructor
 .intro h j hj
  rw[coeff_sub,sub_eq_zero]
  simpa [key] using h ⟨j,by rw[key_len];exact hj⟩
 intro h i
 have e:=h i.val (by simpa only [key_len] using i.isLt)
 rw[coeff_sub,sub_eq_zero] at e
 exact e.trans (List.get_ofFn (fun j:Fin n=>P.coeff j.val) i).symm
theorem rope (P:L[X]) (n:ℕ):
  ∃E:List (Event L),E.Pairwise (fun a b=>a.1≠b.1) /\
  (∀e∈E,0< e.2/\∃j,0< j/\j<=(n+1)/2/\e.1=key P j) /\
  eventCost E+n%2=2*n /\
  (∀Q:L[X],X^((n+1)/2)∣Q-P-> eventReward E Q=n) /\
  (∀Q:L[X],Q.eval 0≠P.eval 0-> eventReward E Q=0):=by
 induction n using Nat.twoStepInduction with
 | zero=> exact ⟨[],by simp[eventCost,eventReward]⟩
 | one=>
  refine ⟨[(key P 1,1)],by simp,?_,rfl,?_,?_⟩
  .intro e he
   obtain rfl:=List.mem_singleton.mp he
   exact ⟨by simp,1,by decide,by decide,rfl⟩
  .intro Q h
   simp only[eventReward,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    if_pos ((key_iff P Q 1).mpr h)]
  intro Q h
  have ne:¬keyMatches (key P 1) Q:=by
   rw[key_iff,pow_one,X_dvd_iff,coeff_sub,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero]
   exact sub_ne_zero.mpr h
  simp[eventReward,ne]
 | more n ih _=>
  obtain ⟨E,m,keys,c,r,z⟩:=ih
  let j:ℕ:=(n+2+1)/2
  have jp:0< j:=by unfold j;omega
  refine ⟨(key P j,2)::E,List.pairwise_cons.mpr ⟨?_,m⟩,?_,?_,?_,?_⟩
  .intro e he eq
   obtain ⟨_,i,_,le,v⟩:=keys _ he
   change key P j=e.1 at eq
   have u:=congrArg List.length (eq.trans v)
   rw[key_len,key_len] at u
   unfold j at u;omega
  .intro e he
   rcases List.mem_cons.mp he with rfl|ee
   .exact ⟨by simp,j,jp,le_rfl,rfl⟩
   obtain ⟨p,i,h,l,v⟩:=keys _ ee
   exact ⟨p,i,h,by omega,v⟩
  .change 2^2+eventCost E+_=_
   omega
  .intro Q h
   have v:X^((n+1)/2)∣Q-P:=(pow_dvd_pow _ (show (n+1)/2<= j by unfold j;omega)).trans h
   change (if keyMatches (key P j) Q then 2 else 0)+eventReward E Q=_
   rw[if_pos ((key_iff P Q j).mpr h),r _ v]
   omega
  intro Q h
  have d:¬keyMatches (key P j) Q:=by
   rw[key_iff]
   intro e
   have a:X∣Q-P:=(dvd_pow_self _ jp.ne').trans e
   rw[X_dvd_iff,coeff_sub,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero] at a
   exact sub_ne_zero.mpr h a
  change (if keyMatches (key P j) Q then 2 else 0)+eventReward E Q=_
  rw[if_neg d,z Q h,zero_add]
theorem rope_deck (P:L[X]) (n:ℕ):
  ∃d:Deck L,d.cost+10000^2*(n%2)=10000^2*(2*n) /\
  (∀k∈d.keys,∃r,k=P.eval 0::r) /\
  (∀Q:L[X],X^((n+1)/2)∣Q-P-> d.reward Q=10000*n/\d.count Q<= n) /\
  (∀Q:L[X],Q.eval 0≠P.eval 0-> d.reward Q=0/\d.count Q=0):=by
 obtain ⟨E,pr,k,c,r,z⟩:=rope P n
 have ne (e:Event L) (he:e∈E):e.1≠[]:=by
  obtain ⟨_,i,h,_,v⟩:=k _ he
  intro x
  have:=congrArg List.length (x.symm.trans v)
  rw[key_len,List.length_nil] at this
  omega
 obtain ⟨d,cost,eq,keys,_⟩:=u8R E pr (fun e h=>(k e h).1) ne
 refine ⟨d,by rw[cost,<-mul_add,c],?_,?_,?_⟩
 .intro j hj
  obtain ⟨s,hs⟩:=(keys j).mp hj
  obtain ⟨_,i,h,_,v⟩:=k _ hs
  change j=key P i at v
  obtain ⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero h.ne'
  rw[v,key,List.ofFn_succ]
  rw[Fin.val_zero,coeff_zero_eq_eval_zero]
  exact ⟨_,rfl⟩
 .intro Q h
  simpa [r _ h] using eq Q
 intro Q h
 obtain ⟨x,y⟩:=eq Q
 rw[z Q h] at x y
 exact ⟨by simpa using x,by omega⟩
end
section
structure Site (f h:BiPoly L) where
 a:L[X]
 b:L[X]
 c:L[X]
 d:L[X]
 e:L[X]
 g:L[X]
 hd:h.natDegree=4
 fd:f.natDegree<=5
 hh:h=C (X*a)*X^4+C (X*b)*X^2+C (X^3*c)
 ff:f=C (X*a).derivative*X^5+C d*X^4+C (X*b).derivative*X^3+
  C (X^2*e)*X^2+C (X^3*c).derivative*X+C (X^4*g)
 dd:d.derivative=0
 fr:residue f≠0
 rn:resultant f h 5 4≠0
 ex: ¬OrdinaryOrder f 5\/¬OrdinaryOrder h 5
theorem site (f h:BiPoly L) (fc:f.natDegree<=5) (hc:h.natDegree=4) (rn:resultant f h 5 4≠0)
  (hr:residue h=0) (fr:residue f≠0)
  (fo:OrdinaryOrder f 3) (ho:OrdinaryOrder h 3)
  (ko:OrdinaryOrder (corrected f h) 5)
  (ex:¬OrdinaryOrder f 5\/¬OrdinaryOrder h 5)
  (he:∀j,j%2=1-> h.coeff j=0)
  (fe:∀j,f.coeff (2*j+1)=(h.coeff (2*j)).derivative)
  (ec:∀j,(f.coeff (2*j)).derivative=0):
  Nonempty (Site f h):=by
 obtain ⟨a,ha⟩:X∣h.coeff 4:=by
  have q:=congrArg (fun p:L[X]=>p.coeff 4) hr
  simp only[residue,coeff_map,coe_evalRingHom,coeff_zero] at q
  exact X_dvd_iff.mpr (by rw[coeff_zero_eq_eval_zero];exact q)
 obtain ⟨b,hb⟩:X∣h.coeff 2:=X_dvd_iff.mpr (ho 0 2 (by decide))
 obtain ⟨c,hc0⟩:X^3∣h.coeff 0:=X_pow_dvd_iff.mpr fun i hi=>ho i 0 (by omega)
 obtain ⟨e,he2⟩:X^2∣f.coeff 2:=by
  apply X_pow_dvd_iff.mpr
  intro i hi
  have k:=ko (i+1) 2 (by omega)
  rw[corrected,coeff_add,coeff_C_mul,coeff_X_mul,he 1 (by decide),add_zero,
    coeff_X_mul] at k
  exact k
 obtain ⟨g,hg⟩:X^4∣f.coeff 0:=by
  apply X_pow_dvd_iff.mpr
  intro i hi
  have k:=ko (i+1) 0 (by omega)
  rw[corrected,coeff_add,coeff_C_mul,coeff_X_mul_zero,add_zero,coeff_X_mul] at k
  exact k
 refine ⟨⟨a,b,c,f.coeff 4,e,g,hc,fc,?_,?_,ec 2,fr,rn,ex⟩⟩
 .apply Polynomial.ext
  intro j
  rw[coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,coeff_C]
  by_cases h4:j<=4
  .interval_cases j<;>norm_num[ha,hb,hc0,he 1 (by decide),he 3 (by decide)]
  rw[coeff_eq_zero_of_natDegree_lt (by omega:h.natDegree< j)]
  split_ifs<;>first | omega | simp
 apply Polynomial.ext
 intro j
 rw[coeff_add,coeff_add,coeff_add,coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,
   coeff_C_mul_X_pow,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C]
 have F1:f.coeff 1=(X^3*c).derivative:=(fe 0).trans (congrArg derivative hc0)
 have F3:f.coeff 3=(X*b).derivative:=(fe 1).trans (congrArg derivative hb)
 have F5:f.coeff 5=(X*a).derivative:=(fe 2).trans (congrArg derivative ha)
 by_cases h5:j<=5
 .interval_cases j<;>norm_num[ha,hb,hc0,hg,he2,F1,F3,F5,coeff_C]
 rw[coeff_eq_zero_of_natDegree_lt (by omega:f.natDegree< j)]
 simp[show 1≠j by omega,show j≠0 by omega,show j≠2 by omega,show j≠3 by omega,
  show j≠4 by omega,show j≠5 by omega]
end
section
theorem uc9 (u:L[X]):derivative (u^2)=0:=by
 rw[sq,derivative_mul,mul_comm u,CharTwo.add_self_eq_zero]
def ord (P:L[X]):=rootMultiplicity 0 P
theorem ord_iff {p:L[X]} (pn:p≠0) (n:ℕ):n<= ord p↔X^n∣p:=by
 rw[ord,le_rootMultiplicity_iff pn,map_zero,sub_zero]
theorem ord_mul {p q:L[X]} (pn:p≠0) (qn:q≠0):ord (p*q)=ord p+ord q:=
 rootMultiplicity_mul (mul_ne_zero pn qn)
theorem ord_X:ord (X:L[X])=1:=by simpa [ord] using (rootMultiplicity_X_sub_C_self (x:=(0:L)))
theorem ord_unit {p:L[X]} (h:p.eval 0≠0):ord p=0:=by
 by_contra x
 have n:p≠0:=by intro e;rw[e,eval_zero] at h;contradiction
 have d:=(ord_iff n 1).mp (by omega)
 rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero] at d
 exact h d
theorem ord_pow {p:L[X]} (pn:p≠0) (n:ℕ):ord (p^n)=n*ord p:=
 by
  induction n with
  | zero=> simp[ord]
  | succ n ih=> rw[pow_succ,ord_mul (pow_ne_zero _ pn) pn,ih,Nat.succ_mul]
structure Sol (B:ℕ) (f h:BiPoly L) (P:L[X]):Prop where
 hn:h.eval P≠0
 contact:f.eval P=h.eval P*P.derivative
 cap:ord (h.eval P)<= B
namespace Site
variable {f h:BiPoly L} (s:Site f h)
def A:BiPoly L:=C s.a*X^4+C s.b*X^2+C (X^2*s.c)
def Kb:BiPoly L:=f+X*s.A
theorem hA:h=C (X:L[X])*s.A:=by
 refine s.hh.trans ?_
 rw[A]
 simp only[map_mul,map_pow]
 ring
include s in
theorem hr:residue h=0:=by
 rw[s.hA,residue,Polynomial.map_mul,Polynomial.map_C]
 simp
theorem an:s.a≠0:=by
 intro e
 have h4:=s.hh
 have h0:=congrArg (fun p:BiPoly L=>p.coeff 4) h4
 have n:=s.hd
 have nz:h≠0:=by intro z;rw[z,natDegree_zero] at n;contradiction
 simp only[coeff_add,coeff_C_mul_X_pow,coeff_C,e] at h0
 apply leadingCoeff_ne_zero.mpr nz
 rw[leadingCoeff,n]
 simpa using h0
theorem Adeg:s.A.natDegree=4:=by
 have a:=s.hd
 have ne:s.A≠0:=by intro e;rw[s.hA,e,mul_zero,natDegree_zero] at a;contradiction
 rw[s.hA,natDegree_mul (C_ne_zero.mpr X_ne_zero) ne,natDegree_C,zero_add] at a
 exact a
theorem kd:s.Kb.natDegree<=5:=by
 apply (natDegree_add_le _ _).trans
 exact max_le s.fd (natDegree_mul_le.trans (by rw[natDegree_X,s.Adeg]))
theorem explicit:
  s.Kb=C (X*s.a.derivative)*X^5+C s.d*X^4+C (X*s.b.derivative)*X^3+
   C (X^2*s.e)*X^2+C (X^3*s.c.derivative)*X+C (X^4*s.g):=by
 refine (congrArg (fun u:BiPoly L=>u+X*s.A) s.ff).trans ?_
 dsimp only[A]
 have d:((X:L[X])^3*s.c).derivative=X^2*s.c+X^3*s.c.derivative:=by
  rw[show (X:L[X])^3=X^2*X by ring,derivative_mul,derivative_mul,uc9,
   zero_mul,zero_add,derivative_X,mul_one]
 rw[d,derivative_mul,derivative_mul,derivative_X,one_mul,one_mul]
 simp only[map_add,map_mul,map_pow]
 linear_combination X*(C s.a*X^4+C s.b*X^2+(C (X:L[X]))^2*C s.c)*
  CharTwo.two_eq_zero (R:=BiPoly L)
theorem res_k:resultant s.A s.Kb 4 5=resultant s.A f 4 5:=by
 rw[Kb,mul_comm X s.A,resultant_add_mul_right _ _ _ _ _ (by simp) s.Adeg.le]
theorem res_kh:resultant h s.Kb 4 5=resultant f h 5 4:=by
 refine (congrArg (fun z:BiPoly L=>resultant z s.Kb 4 5) s.hA).trans ?_
 rw[resultant_C_mul_left,s.res_k,<-resultant_C_mul_left]
 exact (congrArg (fun z:BiPoly L=>resultant z f 4 5) s.hA.symm).trans
  (by simpa [CharTwo.neg_eq] using resultant_comm h f 4 5)
theorem res_A:(X:L[X])^5*resultant s.A s.Kb 4 5=resultant f h 5 4:=by
 have e:=(congrArg (fun z:BiPoly L=>resultant z s.Kb 4 5) s.hA.symm).trans s.res_kh
 rwa [resultant_C_mul_left] at e
end Site
end
namespace Site
variable {f h:BiPoly L} (s:Site f h)
def V:BiPoly L:=C (X^2*s.a)*X^4+C s.b*X^2+C s.c
def W:BiPoly L:=C (X^2*s.a.derivative)*X^5+C s.d*X^4+C s.b.derivative*X^3+
  C s.e*X^2+C s.c.derivative*X+C s.g
theorem Vb:blow s.A=C (X:L[X])^2*s.V:=by
 simp only[A,V,blow,coe_compRingHom,mul_comp,add_comp,pow_comp,C_comp,X_comp,map_mul,map_pow]
 ring
theorem Wb:blow s.Kb=C (X:L[X])^4*s.W:=by
 rw[s.explicit]
 simp only[W,blow,coe_compRingHom,mul_comp,add_comp,pow_comp,C_comp,X_comp,map_mul,map_pow]
 ring
theorem V0:residue s.V=C (s.b.eval 0)*X^2+C (s.c.eval 0):=by
 simp[V,residue]
theorem W0:residue s.W=C (s.d.eval 0)*X^4+C (s.b.derivative.eval 0)*X^3+
  C (s.e.eval 0)*X^2+C (s.c.derivative.eval 0)*X+C (s.g.eval 0):=by
 simp[W,residue]
theorem hb:blow h=C (X:L[X])^3*s.V:=by
 have e:=congrArg blow s.hA
 rw[e,map_mul,s.Vb]
 have z:blow (C (X:L[X]))=C X:=by simp[blow]
 rw[z];ring
theorem wh (J:L[X]):
  h.eval (X*J)=X^3*s.V.eval J/\s.Kb.eval (X*J)=X^4*s.W.eval J:=by
 have v:=congrArg (fun q:BiPoly L=>q.eval J) s.hb
 have w:=congrArg (fun q:BiPoly L=>q.eval J) s.Wb
 simp only[blow,coe_compRingHom,eval_comp,eval_mul,eval_C,eval_X,eval_pow] at v w
 exact ⟨v,w⟩
theorem slope {B:ℕ} (J:L[X]) (sol:Sol B f h (X*J)):
  s.V.eval J≠0/\s.W.eval J=s.V.eval J*J.derivative /\
  ord (h.eval (X*J))=3+ord (s.V.eval J):=by
 obtain ⟨v,w⟩:=s.wh J
 have n:=sol.hn
 rw[v] at n
 have nv:=right_ne_zero_of_mul n
 refine ⟨nv,?_,?_⟩
 .have c:=sol.contact
  have d:=s.hA
  have u:=congrArg (fun p:BiPoly L=>p.eval (X*J)) d
  simp only[eval_mul,eval_C] at u
  rw[derivative_mul,derivative_X,one_mul,v] at c
  rw[Kb,eval_add,eval_mul,eval_X] at w
  apply mul_left_cancel₀ (pow_ne_zero 4 (X_ne_zero (R:=L)))
  linear_combination -w+c-J*u+J*v+X^3*J*s.V.eval J*CharTwo.two_eq_zero (R:=L[X])
 .rw[v,ord_mul (pow_ne_zero _ X_ne_zero) nv,ord_pow X_ne_zero,ord_X,mul_one]
theorem hsol {B:ℕ} {P:L[X]} (sol:Sol B f h P):
  s.A.eval P≠0/\h.eval P=X*s.A.eval P/\ord (h.eval P)=1+ord (s.A.eval P):=by
 have e:=congrArg (fun p:BiPoly L=>p.eval P) s.hA
 simp only[eval_mul,eval_C] at e
 have n:=sol.hn
 rw[e] at n
 have a:=right_ne_zero_of_mul n
 exact ⟨a,e,by rw[e,ord_mul X_ne_zero a,ord_X]⟩
theorem ksol {B:ℕ} {P:L[X]} (sol:Sol B f h P):
  s.Kb.eval P=s.A.eval P*(P+X*P.derivative):=by
 rw[Kb,eval_add,eval_mul,eval_X,sol.contact,(s.hsol sol).2.1]
 ring
end Site
section
theorem blown_eval {m:ℕ} {a b:BiPoly L} (e:blow a=C (X:L[X])^m*b) (J:L[X]):
  a.eval (X*J)=X^m*b.eval J:=by
 have v:=congrArg (fun q:BiPoly L=>q.eval J) e
 simp only[blow,coe_compRingHom,eval_comp,eval_mul,eval_C,eval_X,eval_pow] at v
 exact v
theorem clip_order {a b V W:BiPoly L} {m:ℕ} {α:L}
  (va:blow a=C (X:L[X])^m*(V*(X-C (C α))))
  (wb:blow b=C (X:L[X])^m*W) (unit:(residue W).eval α≠0)
  (J:L[X]) (vn:V.eval J≠0) (jn:J≠C α) (dv:V.eval J∣W.eval J):
  a.eval (X*J)≠0/\ulg a b (X*J)=m+ord (V.eval J):=by
 have av:=blown_eval va J
 have bw:=blown_eval wb J
 rw[eval_mul,eval_sub,eval_X,eval_C] at av
 have an:a.eval (X*J)≠0:=by
  rw[av]
  exact mul_ne_zero (pow_ne_zero _ X_ne_zero) (mul_ne_zero vn (sub_ne_zero.mpr jn))
 refine ⟨an,le_antisymm ?_ ?_⟩
 .have eq:=(uASl a b (X*J) an (ulg a b (X*J))).mp le_rfl
  by_cases e:J.eval 0=α
  .have h:(W.eval J).eval 0≠0:=by rw[ute,e];exact unit
   have n:W.eval J≠0:=by intro z;rw[z,eval_zero] at h;contradiction
   have d:=(ord_iff (show b.eval (X*J)≠0 by rw[bw];exact mul_ne_zero (pow_ne_zero _ X_ne_zero) n) _).mpr eq.2
   rw[bw,ord_mul (pow_ne_zero _ X_ne_zero) n,ord_pow X_ne_zero,ord_X,ord_unit h] at d
   omega
  have d:=(ord_iff an _).mpr eq.1
  rw[av,ord_mul (pow_ne_zero _ X_ne_zero) (mul_ne_zero vn (sub_ne_zero.mpr jn)),
   ord_mul vn (sub_ne_zero.mpr jn),ord_pow X_ne_zero,ord_X,ord_unit
    (show (J-C α).eval 0≠0 by rw[eval_sub,eval_C];exact sub_ne_zero.mpr e)] at d
  omega
 .have d:=(ord_iff vn (ord (V.eval J))).mp le_rfl
  rw[uASl _ _ _ an,pow_add,av,bw]
  exact ⟨mul_dvd_mul dvd_rfl (dvd_mul_of_dvd_left d _),mul_dvd_mul dvd_rfl (d.trans dv)⟩
namespace Site
variable {f h:BiPoly L} (s:Site f h)
theorem clip {m:ℕ} {α:L} {p q H:BiPoly L} (mp:0< m) (small:m<=4)
  (dv:blow p=C (X:L[X])^m*(s.V*(X-C (C α))))
  (dw:blow q=C (X:L[X])^m*H)
  (nc:s.W.eval (C α)≠0) (un:(residue H).eval α≠0)
  (eq:∀ J:L[X],s.W.eval J=s.V.eval J*J.derivative-> s.V.eval J∣H.eval J)
  (B:ℕ):
  ∃ t:Trunk (B+4) p q m m,∀P:L[X],Sol B f h P-> P.eval 0=0->
   t.tree.reward P+3=m+ord (h.eval P):=by
 have vn:s.V≠0:=by
  intro z
  have n:=congrArg (fun v:BiPoly L=>v.coeff 4) z
  simp only[V,coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_zero] at n
  norm_num at n
  exact s.an n
 have hn:residue H≠0:=fun h=>un (by rw[h,eval_zero])
 have nz:H≠0:=fun h=>hn (by simp[h,residue])
 obtain ⟨t⟩:=trunk (B+4) mp le_rfl dv dw (mul_ne_zero vn (X_sub_C_ne_zero _)) nz
  (Or.inr ⟨hn,uzK _ _ _ dw⟩)
 refine ⟨t,?_⟩
 intro P sol fit
 obtain ⟨J,rfl⟩:=(X_dvd_iff (f:=P)).mpr (by rw[coeff_zero_eq_eval_zero];exact fit)
 obtain ⟨n,k,r⟩:=s.slope J sol
 have jn:J≠C α:=by
  intro z;subst J;apply nc;rw[k,derivative_C,mul_zero]
 obtain ⟨an,ordc⟩:=clip_order dv dw un J n jn (eq _ k)
 have:=sol.cap
 have pay:=t.pay _ fit an (by omega)
 change t.tree.reward _=_ at pay
 omega
end Site
end
section
theorem boost_ok₀:10000<=10000/\5∣10000:=⟨by decide,by decide⟩
theorem boost_ok₁:10000<=40500/\5∣40500:=⟨by decide,by decide⟩
theorem boost_ok₂:10000<=30500/\5∣30500:=⟨by decide,by decide⟩
def Goal (B:ℕ) (f h:BiPoly L):Prop:=
 ∃d:Deck L,d.cost+2*10000^2<=10000^2*ord (resultant f h 5 4)+40500^2+6*40500*10000 /\
 [0]∈d.keys/\d.wt [0]=70500 /\
 ∀P:L[X],Sol B f h P->10000*ord (h.eval P)+(if P.eval 0=0 then 40500 else 0)<= d.reward P /\
  d.count P+(if P.eval 0=0 then 2 else 0)<= ord (h.eval P)
def Off (B:ℕ) (f h:BiPoly L) (d:Deck L):Prop:=
 (∀k∈d.keys,∀r,k≠0::r) /\
 ∀P:L[X],Sol B f h P-> P.eval 0≠0->10000*ord (h.eval P)<= d.reward P/\d.count P<= ord (h.eval P)
theorem Off.zero {B:ℕ} {f h:BiPoly L} {e:Deck L} (o:Off B f h e)
  (P:L[X]) (hit:P.eval 0=0):e.count P=0:=by
 apply Finset.sum_eq_zero
 intro k hk
 apply if_neg
 intro h
 cases k with
 | nil=> exact e.pos _ hk rfl
 | cons x r=>
  have u:=(us6 _ _ _).mp h
  exact o.1 _ hk r (congrArg (fun y=>y::r) (u.1.trans hit))
theorem bare (U:Finset L) (nz:0∉U):
  ∃d:Deck L,d.cost=10000^2*U.card /\
   (∀k∈d.keys,∀r,k≠0::r) /\
   (∀P:L[X],P.eval 0∈U-> d.reward P=10000/\d.count P=1):=by
 let j:L-> List L:=fun z=>[z]
 have inj:Function.Injective j:=by intro x y e;exact (List.cons.inj e).1
 let d:Deck L:=⟨U.image j,fun _=>10000,by
  intro k hk
  obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hk
  exact List.cons_ne_nil _ _,fun _ _=>boost_ok₀⟩
 have sm (P:L[X]) (h:P.eval 0∈U) (w:ℕ):
   (∑k∈d.keys,if keyMatches k P then w else 0)=w:=by
  change (∑k∈U.image j,if keyMatches k P then w else 0)=w
  rw[Finset.sum_image inj.injOn,Finset.sum_eq_single_of_mem (P.eval 0) h]
  .apply if_pos
   exact (us6 _ _ _).mpr ⟨rfl,fun i=>Fin.elim0 i⟩
  intro z _ ne
  exact if_neg (fun m=>ne ((us6 _ _ _).mp m).1)
 refine ⟨d,?_,?_,fun P h=>⟨sm P h 10000,sm P h 1⟩⟩
 .change (∑_∈U.image j,(10000:ℕ)^2)=_
  rw[Finset.sum_const,Finset.card_image_of_injective U inj,smul_eq_mul,mul_comm]
 intro k hk r e
 obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hk
 exact nz ((List.cons.inj e).1 ▸ hx)
namespace Trunk
variable {B m n:ℕ} {p q:BiPoly L} (t:Trunk B p q m n)
theorem boost {f h:BiPoly L} {N:ℕ} {e:Deck L} (o:Off N f h e) (w:ℕ) (hw:10000<= w/\5∣w)
  (head:10000*m+w=70500)
  (fit:∀P:L[X],Sol N f h P-> P.eval 0=0-> t.tree.reward P+3=m+ord (h.eval P))
  (cost:10000^2*t.tree.squareMass+w^2+2*(10000*m*w)+e.cost+2*10000^2<=
   10000^2*ord (resultant f h 5 4)+40500^2+6*40500*10000):Goal N f h:=by
 obtain ⟨d,c,r,key,wt,top,val⟩:=t.raw
 let b:Deck L:=⟨{[0]},fun _=>w,by simp,fun _ _=>hw⟩
 have sm (P:L[X]) (v:ℕ):
   (∑k∈b.keys,if keyMatches k P then v else 0)=(if P.eval 0=0 then v else 0):=by
  have empty:keyMatches [] (sectionTail P):=fun i=>Fin.elim0 i
  simp only[b,Finset.sum_singleton,us6,empty,and_true,eq_comm]
 have bc:b.cost=w^2:=by simp[Deck.cost,b]
 have mix:(∑k∈e.keys,if k∈(d.overlay b).keys then (d.overlay b).wt k*e.wt k else 0)=0:=by
  apply Finset.sum_eq_zero
  intro k hk
  apply if_neg
  intro h
  rcases Finset.mem_union.mp h with u|u
  .obtain ⟨a,ha⟩:=key _ u
   exact o.1 _ hk _ ha
  exact o.1 _ hk _ (Finset.mem_singleton.mp u)
 have no:[0]∉e.keys:=fun h=>o.1 _ h [] rfl
 have yes:[0]∈(d.overlay b).keys:=Finset.mem_union.mpr (Or.inl top)
 refine ⟨(d.overlay b).overlay e,?_,Finset.mem_union.mpr (Or.inl yes),?_,?_⟩
 .rw[Deck.u7x,mix,Deck.u7x,bc,c,mul_zero,add_zero]
  simpa only [b,Finset.sum_singleton,if_pos top,val] using cost
 .simp[Deck.overlay,top,no,b,val,head]
 intro P sol
 have same:(d.overlay b).count P=d.count P:=by
  have q:(d.overlay b).keys=d.keys:=Finset.union_eq_left.mpr
   (show b.keys⊆d.keys from Finset.singleton_subset_iff.mpr top)
  unfold Deck.count;rw[q]
 have le:=Deck.u48 (d.overlay b) e P
 rw[same] at le
 have br:b.reward P=if P.eval 0=0 then w else 0:=sm P w
 have bc:b.count P=if P.eval 0=0 then 1 else 0:=sm P 1
 rw[Deck.u49,Deck.u49,(r P).1,br]
 by_cases hit:P.eval 0=0
 .have l:=fit P sol hit
  rw[if_pos hit,if_pos hit,if_pos hit]
  rw[o.zero P hit] at le
  have exactHead:keyMatches [0] P:=(us6 _ _ _).mpr ⟨hit.symm,fun i=>Fin.elim0 i⟩
  have dc:10000*d.count P+10000*m<= d.reward P+10000:=by
   have z:=(Finset.sum_le_sum (s:=d.keys)
     (f:=fun k=>10000*(if keyMatches k P then 1 else 0)+(if [0]=k then 10000*m else 0))
     (g:=fun k=>(if keyMatches k P then d.wt k else 0)+(if [0]=k then 10000 else 0)) (by
    intro k hk
    by_cases no:[0]=k
    .subst k;rw[if_pos exactHead,if_pos exactHead,if_pos rfl,if_pos rfl,val];omega
    obtain ⟨v,hv,vw⟩:=wt k hk
    have vpos:0< v:=t.tree.entries_pos t.adm _ hv
    rw[if_neg no,if_neg no,vw]
    split_ifs<;>omega))
   simp only[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_ite_eq,if_pos top] at z
   exact z
  have rr:=(r P).1
  omega
 obtain ⟨l,u⟩:=o.2 P sol hit
 have obs:=(r P).2
 rw[t.absent P hit] at obs
 rw[if_neg hit,if_neg hit,if_neg hit]
 omega
theorem cover {f h:BiPoly L} {N:ℕ} {e:Deck L} (o:Off N f h e) (mm:m=3\/m=4)
  (fit:∀P:L[X],Sol N f h P-> P.eval 0=0-> t.tree.reward P+3=m+ord (h.eval P))
  (cost:10000^2*(t.tree.squareMass+2)+e.cost<=
   10000^2*(ord (resultant f h 5 4)+(if m=3 then 0 else 7))):Goal N f h:=by
 rcases mm with rfl|rfl
 .refine t.boost o 40500 boost_ok₁ (by decide) fit ?_
  rw[if_pos rfl] at cost
  omega
 refine t.boost o 30500 boost_ok₂ (by decide) fit ?_
 rw[if_neg (show (4:ℕ)≠3 by decide)] at cost
 omega
end Trunk
end
namespace Site
variable {f h:BiPoly L} (s:Site f h)
theorem ar:residue s.A=C (s.a.eval 0)*X^4+C (s.b.eval 0)*X^2:=by simp[A,residue]
theorem kr:residue s.Kb=C (s.d.eval 0)*X^4:=by rw[s.explicit];simp[residue]
theorem miss {B:ℕ} {P:L[X]} (sol:Sol B f h P) (nz:P.eval 0≠0):
  (s.A.eval P).eval 0=s.d.eval 0*P.eval 0^3 /\
  s.a.eval 0*P.eval 0^2+s.d.eval 0*P.eval 0+s.b.eval 0=0:=by
 have e:=congrArg (fun p:L[X]=>p.eval 0) (s.ksol sol)
 rw[ute,s.kr,eval_mul,eval_C,eval_pow,eval_X,eval_mul,eval_add,eval_mul,eval_X,
  zero_mul,add_zero] at e
 have u:(s.A.eval P).eval 0=s.d.eval 0*P.eval 0^3:=by
  apply mul_right_cancel₀ nz
  rw[<-e]
  ring
 refine ⟨u,?_⟩
 rw[ute,s.ar,eval_add,eval_mul,eval_mul,eval_C,eval_C,eval_pow,eval_pow,eval_X] at u
 apply mul_right_cancel₀ (pow_ne_zero 2 nz)
 linear_combination u+s.d.eval 0*P.eval 0^3*CharTwo.two_eq_zero (R:=L)
theorem prim (d:s.d.eval 0=0):residue s.A≠0:=by
 intro z
 have e:=s.kr
 rw[d,map_zero,zero_mul] at e
 rw[Kb,residue,Polynomial.map_add,Polynomial.map_mul] at e
 change residue f+_*residue s.A=0 at e
 rw[z,mul_zero,add_zero] at e
 exact s.fr e
theorem bad {B:ℕ} {P:L[X]} (d:s.d.eval 0=0) (sol:Sol B f h P) (nz:P.eval 0≠0):
  s.a.eval 0≠0/\s.b.eval 0≠0/\2<= ord (h.eval P):=by
 obtain ⟨u,e⟩:=s.miss sol nz
 rw[d,zero_mul,add_zero] at e
 rw[d,zero_mul] at u
 have an:s.a.eval 0≠0:=by
  intro z
  rw[z,zero_mul,zero_add] at e
  apply s.prim d
  rw[s.ar,z,e,map_zero,zero_mul,zero_mul,add_zero]
 have bn:s.b.eval 0≠0:=by
  intro z;rw[z,add_zero] at e;exact mul_ne_zero an (pow_ne_zero _ nz) e
 obtain ⟨n,_,v⟩:=s.hsol sol
 exact ⟨an,bn,by rw[v];exact Nat.add_le_add_left ((ord_iff n 1).mpr
  (by rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero];exact u)) 1⟩
theorem simple (B:ℕ) (d:s.d.eval 0≠0):
  ∃e:Deck L,Off B f h e/\e.cost<=10000^2*(if s.a.eval 0=0 then 1 else 2):=by
 let g:=C (s.a.eval 0)*X^2+C (s.d.eval 0)*X+C (s.b.eval 0)
 have gn:g≠0:=by
  intro z
  have e:=congrArg (fun p:L[X]=>p.coeff 1) z
  apply d
  simpa [g,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C] using e
 have dg:g.natDegree<=(if s.a.eval 0=0 then 1 else 2):=by
  split_ifs with h
  .simp only[g,h,map_zero,zero_mul,zero_add]
   exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by simp)) (by simp))
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
   (max_le (natDegree_mul_le.trans (by simp)) (natDegree_mul_le.trans (by simp)))) (by simp))
 let U:=g.roots.toFinset.erase 0
 obtain ⟨e,c,k,p⟩:=bare U (Finset.notMem_erase _ _)
 have card:U.card<=(if s.a.eval 0=0 then 1 else 2):=
  (Finset.card_erase_le).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans dg))
 refine ⟨e,⟨k,?_⟩,by rw[c];exact Nat.mul_le_mul_left _ card⟩
 intro P sol nz
 obtain ⟨u,v⟩:=s.miss sol nz
 have e0:(s.A.eval P).eval 0≠0:=by rw[u];exact mul_ne_zero d (pow_ne_zero _ nz)
 have hu:P.eval 0∈U:=by
  refine Finset.mem_erase.mpr ⟨nz,Multiset.mem_toFinset.mpr ((mem_roots gn).mpr ?_)⟩
  change g.eval (P.eval 0)=0
  simpa [g] using v
 obtain ⟨r,j⟩:=p P hu
 rw[(s.hsol sol).2.2,ord_unit e0,r,j]
 norm_num
end Site
end u3Y
end
end ProximityPrize.SubmissionBinaryLower.ucD
end
end UnitGroupOfFourthExpMiss47
section UnitFourthCloseCost47
section
namespace ProximityPrize.SubmissionBinaryLower.ucD
open Polynomial ubi ucn
open scoped Classical BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 6300
local notation (priority := high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2]
noncomputable section
namespace u3Y
section
def pencil (p:BiPoly L) (α:L):=p*(X-C (X*C α))
theorem pencil_deg {p:BiPoly L} (d:p.natDegree=4) (α:L) :
  (pencil p α).natDegree=5:=by
 have n:p≠0:=by intro e;rw[e,natDegree_zero] at d;contradiction
 rw[pencil,natDegree_mul n (X_sub_C_ne_zero _),natDegree_X_sub_C,d]
theorem uAV6 {p V:BiPoly L} {m:ℕ} (e:blow p=C (X:L[X])^m*V) (α:L) :
  blow (pencil p α)=C (X:L[X])^(m+1)*(V*(X-C (C α))):=by
 rw[pencil,map_mul,e]
 have z:blow (X-C (X*C α))=C (X:L[X])*(X-C (C α)):=by
  simp only[blow,coe_compRingHom,sub_comp,X_comp,C_comp,mul_comp,map_mul]
  ring
 rw[z]
 ring
theorem pencil_res {p q H:BiPoly L} {e m:ℕ} {α:L}
  (d:p.natDegree=4) (v:q.natDegree<= e)
  (b:blow q=C (X:L[X])^m*H) (u:(residue H).eval α≠0) (rn:resultant p q 4 e≠0) :
  resultant (pencil p α) q 5 e≠0 /\
  ord (resultant (pencil p α) q 5 e)=ord (resultant p q 4 e)+m:=by
 have n:p≠0:=by intro z;rw[z,natDegree_zero] at d;contradiction
 have k:=uBAk p q 4 e n d.le v (X*C α) 1
 rw[pow_one,pow_one,blown_eval b (C α)] at k
 have unit:(H.eval (C α)).eval 0≠0:=by rw[ute,eval_C];exact u
 have un:H.eval (C α)≠0:=by intro z;rw[z,eval_zero] at unit;contradiction
 have nn:=mul_ne_zero (pow_ne_zero m (X_ne_zero (R:=L))) un
 change resultant (pencil p α) q 5 e=_ at k
 rw[k]
 exact ⟨mul_ne_zero rn nn,by rw[ord_mul rn nn,ord_mul (pow_ne_zero _ X_ne_zero) un,
  ord_pow X_ne_zero,ord_X,ord_unit unit,mul_one,add_zero]⟩
namespace Site
variable {f h:BiPoly L} (s:Site f h)
theorem wn:s.W≠0:=by
 intro u
 have b:=s.Wb
 rw[u,mul_zero] at b
 have k:s.Kb=0:=by
  apply Polynomial.ext
  intro j
  have e:=congrArg (fun p:BiPoly L=>p.coeff j) b
  rw[blow_coeff,coeff_zero,mul_eq_zero] at e
  rw[coeff_zero]
  exact e.resolve_left (pow_ne_zero _ X_ne_zero)
 apply s.rn
 rw[<-s.res_kh,k,resultant_zero_right];simp
theorem good [Infinite L] {H:BiPoly L} (u:residue H≠0) :
  ∃α:L,s.W.eval (C α)≠0/\(residue H).eval α≠0:=by
 have t:= (finite_setOfPred_isRoot u).union ((finite_setOfPred_isRoot s.wn).preimage
  (C_injective (R:=L)).injOn)
 obtain ⟨α,h⟩:=t.exists_notMem
 exact ⟨α,fun z=>h (Or.inr z),fun z=>h (Or.inl z)⟩
theorem sep (dn:s.d.eval 0≠0):residue s.W≠0/\residue s.Kb≠0:=by
 refine ⟨?_,?_⟩
 .intro z
  rw[s.W0] at z
  have e:=congrArg (fun q:L[X]=>q.coeff 4) z
  apply dn
  simpa [coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C] using e
 rw[s.kr]
 exact mul_ne_zero (C_ne_zero.mpr dn) (pow_ne_zero _ X_ne_zero)
theorem lead (α:L):(pencil h α).coeff 5=X*s.a:=by
 rw[pencil,mul_sub,coeff_sub,coeff_mul_X,coeff_mul_C,coeff_eq_zero_of_natDegree_lt
  (show h.natDegree<5 by rw[s.hd];decide),zero_mul,sub_zero]
 have eq:=congrArg (fun p:BiPoly L=>p.coeff 4) s.hh
 simp only[coeff_add,coeff_C_mul_X_pow,coeff_C] at eq
 simpa using eq
end Site
end
namespace Site
variable {f h:BiPoly L} (s:Site f h)
section
def trim (α:L):BiPoly L:=C s.a*s.Kb+pencil h α*C s.a.derivative
def cap (α:L):BiPoly L:=C s.a*s.W+s.V*(X-C (C α))*C s.a.derivative
theorem trim_deg (α:L):(s.trim α).natDegree<=4:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro j past
 rw[trim,coeff_add,coeff_C_mul,coeff_mul_C]
 by_cases e:j=5
 .subst j
  rw[s.lead]
  have c:s.Kb.coeff 5=X*s.a.derivative:=by
   rw[s.explicit]
   simp only[coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C]
   norm_num
  rw[c]
  linear_combination X*s.a*s.a.derivative*CharTwo.two_eq_zero (R:=L[X])
 rw[coeff_eq_zero_of_natDegree_lt (show s.Kb.natDegree< j from lt_of_le_of_lt s.kd (by omega)),
  coeff_eq_zero_of_natDegree_lt (show (pencil h α).natDegree< j by rw[pencil_deg s.hd];omega)]
 simp
theorem trim_blow (α:L):blow (s.trim α)=C (X:L[X])^4*s.cap α:=by
 rw[trim,map_add,map_mul,map_mul,s.Wb,uAV6 s.hb]
 have z (a:L[X]):blow (C a)=C a:=by simp[blow]
 rw[z,z,cap]
 norm_num
 ring
theorem trim_prim (α:L) (an:s.a.eval 0≠0) (dn:s.d.eval 0≠0):residue (s.trim α)≠0:=by
 have p:residue (pencil h α)=0:=by
  have hr:=s.hr
  unfold residue at hr
  rw[pencil,residue,Polynomial.map_mul,hr,zero_mul]
 unfold residue at p
 rw[trim,residue,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,p,zero_mul,
  add_zero,Polynomial.map_C,coe_evalRingHom]
 exact mul_ne_zero (C_ne_zero.mpr an) (s.sep dn).2
theorem cap_unit {α:L} (an:s.a.eval 0≠0) (u:(residue s.W).eval α≠0) :
  (residue (s.cap α)).eval α≠0:=by
 simp only[cap,residue,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_sub,
  Polynomial.map_X,coe_evalRingHom,eval_C,eval_add,eval_mul,eval_sub,eval_X,
  sub_self,mul_zero,zero_mul,add_zero]
 exact mul_ne_zero an u
theorem trim_res {α:L} (an:s.a.eval 0≠0) (u:(residue s.W).eval α≠0) :
  resultant (pencil h α) (s.trim α) 5 4≠0 /\
  ord (resultant (pencil h α) (s.trim α) 5 4)=ord (resultant f h 5 4)+3:=by
 obtain ⟨pn,r⟩:=pencil_res s.hd s.kd s.Wb u (by rw[s.res_kh];exact s.rn)
 have e:=resultant_add_right_deg (pencil h α) (s.trim α) 5 4 1 (s.trim_deg α)
 rw[s.lead,pow_one] at e
 have l:resultant (pencil h α) (s.trim α) 5 5=s.a^5*resultant (pencil h α) s.Kb 5 5:=by
  rw[trim,resultant_add_mul_right _ _ _ _ _ (by simp) (pencil_deg s.hd α).le,
   resultant_C_mul_right]
 rw[<-show (5:ℕ)=4+1 from rfl] at e
 rw[l] at e
 have n:=mul_ne_zero (pow_ne_zero 5 s.an) pn
 rw[e] at n
 have nn:=right_ne_zero_of_mul n
 refine ⟨nn,?_⟩
 have v:=congrArg ord e
 rw[ord_mul (pow_ne_zero 5 s.an) pn,ord_mul (mul_ne_zero X_ne_zero s.an) nn,
  ord_mul X_ne_zero s.an,ord_X,ord_pow s.an,ord_unit an] at v
 rw[s.res_kh] at r
 omega
end
section
theorem separated [Infinite L] (B:ℕ) (d:s.d.eval 0≠0):Goal B f h:=by
 obtain ⟨e,o,c⟩:=s.simple B d
 obtain ⟨α,w,u⟩:=s.good (s.sep d).1
 by_cases a:s.a.eval 0=0
 .obtain ⟨t,fit⟩:=s.clip (by decide:0<4) (by decide) (uAV6 s.hb α) s.Wb w u
   (fun j k=>⟨j.derivative,k⟩) B
  obtain ⟨pn,r⟩:=pencil_res s.hd s.kd s.Wb u (by rw[s.res_kh];exact s.rn)
  have z:=t.budget (Pack.nil _ _ _) 5 5 (by decide) (by decide) (pencil_deg s.hd α).le s.kd pn
   (Or.inr ⟨(s.sep d).2,by simp[Pack.nil,Pack.mass]⟩)
  rw[s.res_kh] at r
  rw[if_pos a] at c
  change t.tree.squareMass+0<=ord _ at z
  apply t.cover o (Or.inr rfl) fit
  rw[if_neg (show (4:ℕ)≠3 by decide)]
  omega
 obtain ⟨t,fit⟩:=s.clip (by decide:0<4) (by decide) (uAV6 s.hb α) (s.trim_blow α)
  w (s.cap_unit a u) (by
   intro J eq
   rw[cap,eval_add,eval_mul,eval_mul,eval_mul,eq]
   exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)) B
 obtain ⟨pn,r⟩:=s.trim_res a u
 have z:=t.budget (Pack.nil _ _ _) 5 4 (by decide) (by decide) (pencil_deg s.hd α).le
  (s.trim_deg α) pn (Or.inr ⟨s.trim_prim α a d,by simp[Pack.nil,Pack.mass]⟩)
 rw[if_neg a] at c
 change t.tree.squareMass+0<=ord _ at z
 apply t.cover o (Or.inr rfl) fit
 rw[if_neg (show (4:ℕ)≠3 by decide)]
 omega
end
end Site
section
theorem order_blow {p:BiPoly L} {m:ℕ} (dv:C (X:L[X])^m∣blow p) :
  OrdinaryOrder p m:=by
 rw[<-map_pow,C_dvd_iff_dvd_coeff] at dv
 intro i j ij
 have v:=dv j
 rw[blow_coeff] at v
 have u:=X_pow_dvd_iff.mp v (i+j) (by omega)
 rwa [coeff_X_pow_mul] at u
theorem uAuA {p:BiPoly L} (z:residue p=0):C (X:L[X])∣p:=by
 rw[C_dvd_iff_dvd_coeff]
 intro j
 have k:=congrArg (fun q:L[X]=>q.coeff j) z
 simp only[residue,coeff_map,coe_evalRingHom,coeff_zero] at k
 rw[X_dvd_iff,coeff_zero_eq_eval_zero]
 exact k
theorem dvd_two {v:L[X]} (z:v.eval 0=0) (d:v.derivative.eval 0=0) :
  X^2∣v:=by
 obtain ⟨p,h⟩:X∣v:=by rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact z
 rw[h,derivative_mul,derivative_X,one_mul,eval_add,eval_mul,eval_X,zero_mul,add_zero] at d
 rw[h,sq]
 exact mul_dvd_mul dvd_rfl (by rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact d)
namespace Site
variable {f h:BiPoly L} (s:Site f h)
theorem joint:residue s.W≠0\/residue s.V≠0:=by
 by_contra! h0
 obtain ⟨w,v⟩:=h0
 have b:s.b.eval 0=0:=by
  rw[s.V0] at v
  simpa [coeff_add,coeff_C_mul_X_pow,coeff_C] using
   congrArg (fun q:L[X]=>q.coeff 2) v
 have c:s.c.eval 0=0:=by
  rw[s.V0,b,map_zero,zero_mul,zero_add] at v
  exact C_eq_zero.mp v
 have db:s.b.derivative.eval 0=0:=by
  rw[s.W0] at w
  simpa [coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C] using
   congrArg (fun q:L[X]=>q.coeff 3) w
 have dc:s.c.derivative.eval 0=0:=by
  rw[s.W0] at w
  simpa [coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C] using
   congrArg (fun q:L[X]=>q.coeff 1) w
 have d:C (X:L[X])^2∣s.V:=by
  obtain ⟨u,eu⟩:=dvd_two b db
  obtain ⟨r,er⟩:=dvd_two c dc
  refine ⟨C s.a*X^4+C u*X^2+C r,?_⟩
  rw[V,eu,er]
  simp only[map_mul,map_pow]
  ring
 have f5:OrdinaryOrder f 5:=by
  apply order_blow
  have d1:C (X:L[X])^5∣blow s.Kb:=by
   rw[s.Wb,show (5:ℕ)=4+1 from rfl,pow_add,pow_one]
   exact mul_dvd_mul dvd_rfl (uAuA w)
  have d2:C (X:L[X])^5∣blow (X*s.A):=by
   obtain ⟨u,eu⟩:=d
   rw[map_mul,s.Vb,eu]
   have bx:blow (X:BiPoly L)=C (X:L[X])*X:=by simp[blow]
   exact ⟨X*u,by rw[bx];ring⟩
  rw[Kb,map_add] at d1
  exact (dvd_add_left d2).mp d1
 have h5:OrdinaryOrder h 5:=by
  apply order_blow
  rw[s.hb,show (5:ℕ)=3+2 from rfl,pow_add]
  exact mul_dvd_mul dvd_rfl d
 exact s.ex.elim (fun n=>n f5) (fun n=>n h5)
def angular (τ:L):BiPoly L:=s.W+s.V*(C (C τ)*X)
theorem uBTn:∃τ:L,residue (s.angular τ)≠0:=by
 by_cases z:residue s.W=0
 .have u:=s.joint.resolve_left (not_not.mpr z)
  refine ⟨1,?_⟩
  unfold residue at z
  rw[angular,map_one,map_one,one_mul,residue,Polynomial.map_add,z,zero_add,
   Polynomial.map_mul,Polynomial.map_X]
  exact mul_ne_zero u X_ne_zero
 exact ⟨0,by simpa only [angular,map_zero,zero_mul,mul_zero,add_zero]⟩
end Site
end
namespace Site
variable {f h:BiPoly L} (s:Site f h)
structure Flat where
 d:s.d.eval 0=0
 l:BiPoly L
 eq:s.Kb=C (X:L[X])*l
 τ:L
 reg:residue (s.angular τ)≠0
 α:L
 edge:s.W.eval (C α)≠0
 unit:(residue (s.angular τ)).eval α≠0
theorem flat [Infinite L] (d:s.d.eval 0=0):Nonempty s.Flat:=by
 obtain ⟨τ,r⟩:=s.uBTn
 obtain ⟨α,e,u⟩:=s.good r
 have z:=s.kr
 rw[d,map_zero,zero_mul] at z
 obtain ⟨l,w⟩:=uAuA z
 exact ⟨⟨d,l,w,τ,r,α,e,u⟩⟩
namespace Flat
variable {s:Site f h} (g:s.Flat)
def p:BiPoly L:=pencil s.A g.α
def q:BiPoly L:=g.l+s.A*(C (C g.τ)*X)
theorem pd:g.p.natDegree=5:=pencil_deg s.Adeg _
theorem ld:g.l.natDegree<=5:=by
 by_cases z:g.l=0
 .rw[z,natDegree_zero];omega
 have v:=s.kd
 rw[g.eq,natDegree_mul (C_ne_zero.mpr X_ne_zero) z,natDegree_C,zero_add] at v
 exact v
theorem qd:g.q.natDegree<=5:=by
 exact (natDegree_add_le _ _).trans (max_le g.ld (natDegree_mul_le.trans
  (by
   have u: (C (C g.τ)*X:BiPoly L).natDegree<=1:=natDegree_mul_le.trans (by simp)
   rw[s.Adeg]
   omega)))
theorem prim:residue g.p≠0:=by
 rw[p,pencil,residue,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
 exact mul_ne_zero (s.prim g.d) (X_sub_C_ne_zero _)
theorem qb:blow g.q=C (X:L[X])^3*s.angular g.τ:=by
 have v:=s.Wb
 have z (P:L[X]):blow (C P)=C P:=by simp[blow]
 have x:blow (X:BiPoly L)=C (X:L[X])*X:=by simp[blow]
 rw[g.eq,map_mul,z] at v
 rw[q,map_add,map_mul,s.Vb,map_mul,z,x,angular]
 apply mul_left_cancel₀ (C_ne_zero.mpr (X_ne_zero (R:=L)))
 linear_combination v
theorem res:resultant g.p g.q 5 5≠0 /\
  ord (resultant g.p g.q 5 5)+6=ord (resultant f h 5 4):=by
 have e:X^9*resultant s.A g.q 4 5=resultant f h 5 4:=by
  refine Eq.trans ?_ s.res_A
  rw[q,resultant_add_mul_right _ _ _ _ _ (by
   have u: (C (C g.τ)*X:BiPoly L).natDegree<=1:=natDegree_mul_le.trans (by simp)
   omega) s.Adeg.le,g.eq,resultant_C_mul_right]
  ring
 have n:=s.rn
 rw[<-e] at n
 have an:=right_ne_zero_of_mul n
 obtain ⟨pn,r⟩:=pencil_res s.Adeg g.qd g.qb g.unit an
 refine ⟨pn,?_⟩
 rw[p,r,<-e,ord_mul (pow_ne_zero _ X_ne_zero) an,ord_pow X_ne_zero,ord_X]
 omega
theorem earn (B:ℕ) :
  ∃ t:Trunk (B+4) g.p g.q 3 3,∀P:L[X],Sol B f h P-> P.eval 0=0->
   t.tree.reward P+3=3+ord (h.eval P):=by
 refine s.clip (by decide:0<3) (by decide) (uAV6 s.Vb g.α) g.qb g.edge g.unit ?_ B
 intro J e
 rw[angular,eval_add,eval_mul,e]
 exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)
end Flat
end Site
section
theorem square {R:Type*} [CommRing R] [CharP R 2] (u:R[X]) :
  derivative (u^2)=0:=by
 rw[sq,derivative_mul,mul_comm u,CharTwo.add_self_eq_zero]
theorem fourth {R:Type*} [CommRing R] [CharP R 2] (u:R[X]) :
  derivative (u^4)=0:=by
 rw[show (4:ℕ)=2*2 from rfl,pow_mul,square]
theorem der_loss {P:L[X]} {n:ℕ} (dv:X^(n+1)∣P):X^n∣P.derivative:=by
 obtain ⟨U,h⟩:=dv
 rw[h,derivative_mul,derivative_pow]
 refine dvd_add (dvd_mul_of_dvd_left ?_ _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
 simp
namespace Site
variable {f h:BiPoly L} (s:Site f h)
theorem Aflat:s.A.derivative=0:=by
 simp only[A,derivative_add,derivative_mul,derivative_C,fourth,square,zero_mul,mul_zero,
  add_zero]
theorem tangent (P:L[X]):s.Kb.derivative.eval P=X*(s.A.eval P).derivative:=by
 rw[s.explicit,A,show (X:BiPoly L)^5=X^4*X by ring,show (X:BiPoly L)^3=X^2*X by ring]
 simp only[derivative_add,derivative_mul,derivative_C,derivative_X,fourth,square,
  zero_mul,mul_zero,add_zero,zero_add,mul_one,eval_add,eval_mul,eval_C,eval_pow,eval_X]
 ring
namespace Flat
variable {s:Site f h} (g:s.Flat)
def slopeUnit (P:L[X]):=P+X*P.derivative+X*(C g.τ*P)
theorem slopeZero (P:L[X]):(g.slopeUnit P).eval 0=P.eval 0:=by simp[slopeUnit]
theorem eqP {B:ℕ} {P:L[X]} (sol:Sol B f h P) :
  X*g.q.eval P=s.A.eval P*g.slopeUnit P:=by
 have v:=s.ksol sol
 rw[g.eq,eval_mul,eval_C] at v
 rw[q,eval_add,eval_mul,eval_mul,eval_C,eval_X,slopeUnit]
 linear_combination v
theorem qprime (P:L[X]) :
  g.q.derivative.eval P=(s.A.eval P).derivative+s.A.eval P*C g.τ:=by
 have e:=s.tangent P
 rw[g.eq,derivative_mul,derivative_C,zero_mul,zero_add,eval_mul,eval_C] at e
 have a:=mul_left_cancel₀ X_ne_zero e
 rw[q,derivative_add,derivative_mul,s.Aflat,zero_mul,zero_add,derivative_mul,
  derivative_C,zero_mul,zero_add,derivative_X,mul_one,eval_add,a,eval_mul,eval_C]
theorem pprime (P:L[X]):g.p.derivative.eval P=s.A.eval P:=by
 rw[p,pencil,derivative_mul,s.Aflat,zero_mul,zero_add,derivative_sub,derivative_X,
  derivative_C,sub_zero,mul_one]
theorem prep {B m:ℕ} {P:L[X]} (sol:Sol B f h P)
  (le:m+2<= ord (h.eval P)) :
  Meets P m g.p/\Meets P m g.q:=by
 obtain ⟨an,_,r⟩:=s.hsol sol
 have a: X^(m+1)∣s.A.eval P:=(ord_iff an _).mp (by omega)
 have b: X^m∣s.A.eval P:=(pow_dvd_pow _ (by omega:m<= m+1)).trans a
 refine ⟨meets _ ?_ ?_,meets _ ?_ ?_⟩
 .rw[p,pencil,eval_mul];exact dvd_mul_of_dvd_left b _
 .rw[g.pprime];exact b
 .have c:=dvd_mul_of_dvd_left a (g.slopeUnit P)
  rw[<-g.eqP sol,pow_succ',mul_dvd_mul_iff_left X_ne_zero] at c
  exact c
 rw[g.qprime]
 exact dvd_add (der_loss a) (dvd_mul_of_dvd_left b _)
end Flat
end Site
end
section
theorem ord_close {u v:L[X]} (un:u≠0) (vn:v≠0) (qn:v-u≠0)
  (lt:ord u< ord (v-u)):ord v=ord u:=by
 apply le_antisymm
 .by_contra! h
  have d:X^(ord u+1)∣v:=(ord_iff vn _).mp h
  have e:X^(ord u+1)∣v-u:=(ord_iff qn _).mp lt
  have f: X^(ord u+1)∣u:=by simpa using dvd_sub d e
  have :=(ord_iff un _).mpr f
  omega
 have d:X^ord u∣u:=(ord_iff un _).mp le_rfl
 have e:X^ord u∣v-u:=(ord_iff qn _).mp lt.le
 exact (ord_iff vn _).mpr (by simpa using dvd_add e d)
theorem Meets.close {P Q:L[X]} {d:ℕ} (dv:X^d∣Q-P) (dp:0< d) {q:BiPoly L}
  (m:Meets P (2*d-1) q):X^(2*d)∣q.eval Q-q.eval P:=by
 obtain ⟨U,V,rfl⟩:=m
 have vd: X∣V.eval Q-V.eval P:=by
  obtain ⟨T,e⟩:=X_sub_C_dvd_sub_C_eval (p:=V) (a:=P)
  have r:=congrArg (fun p:BiPoly L=>p.eval Q) e
  simp only[eval_sub,eval_C,eval_mul,eval_X] at r
  rw[r]
  exact dvd_mul_of_dvd_left ((dvd_pow_self _ dp.ne').trans dv) _
 simp only[eval_add,eval_mul,eval_pow,eval_sub,eval_X,eval_C,sub_self,zero_pow (by decide:2≠0),
  zero_mul,zero_add,add_sub_assoc,<-mul_sub]
 apply dvd_add
 .apply dvd_mul_of_dvd_left
  rw[mul_comm 2 d,pow_mul]
  exact pow_dvd_pow_of_dvd dv 2
 have z:=mul_dvd_mul (dvd_refl ((X:L[X])^(2*d-1))) vd
 rw[<-pow_succ,show 2*d-1+1=2*d by omega] at z
 exact z
theorem uAXx {p:L[X]} (n:p.eval 0≠0):p≠0:=by
 intro z;rw[z,eval_zero] at n;contradiction
namespace Site
variable {f h:BiPoly L} (s:Site f h)
namespace Flat
variable {s:Site f h} (g:s.Flat)
theorem same {B:ℕ} {P Q:L[X]} (sol:Sol B f h P) (nz:P.eval 0≠0)
  (toq:Sol B f h Q) (qz:Q.eval 0≠0) (d:s.d.eval 0=0) :
  Q.eval 0=P.eval 0:=by
 have an:=(s.bad d sol nz).1
 have r:=(s.miss sol nz).2
 have u:=(s.miss toq qz).2
 rw[d,zero_mul,add_zero] at r u
 have eq:=mul_left_cancel₀ an (add_right_cancel (u.trans r.symm))
 have vv:(Q.eval 0-P.eval 0)^2=0:=by
  rw[sub_eq_add_neg,CharTwo.neg_eq,add_pow_char _ _ 2,eq,CharTwo.add_self_eq_zero]
 exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero vv)
theorem Achange (P Q:L[X]) (z:(Q-P).eval 0=0) (n:Q-P≠0) (b:s.b.eval 0≠0) :
  s.A.eval Q-s.A.eval P≠0/\ord (s.A.eval Q-s.A.eval P)=2*ord (Q-P):=by
 have a:s.A.eval Q-s.A.eval P=(Q-P)^2*(s.a*(Q-P)^2+s.b):=by
  simp only[A,eval_add,eval_mul,eval_C,eval_pow,eval_X]
  have e:(Q-P)^2=Q^2+P^2:=by rw[sub_eq_add_neg,CharTwo.neg_eq,add_pow_char _ _ 2]
  rw[e]
  simp only[sub_eq_add_neg,CharTwo.neg_eq]
  linear_combination -(s.a*Q^2*P^2-X^2*s.c)*CharTwo.two_eq_zero (R:=L[X])
 have u:(s.a*(Q-P)^2+s.b).eval 0≠0:=by simpa [z] using b
 rw[a,ord_mul (pow_ne_zero _ n) (uAXx u),ord_pow n,ord_unit u,add_zero]
 exact ⟨mul_ne_zero (pow_ne_zero _ n) (uAXx u),rfl⟩
end Flat
end Site
end
namespace Site
variable {f h:BiPoly L} (s:Site f h)
namespace Flat
variable {s:Site f h} (g:s.Flat)
include g in
theorem jointPrefix {B:ℕ} {P Q:L[X]} (sol:Sol B f h P) (nz:P.eval 0≠0)
  (toq:Sol B f h Q) (qz:Q.eval 0≠0) :
  X^((ord (h.eval P)+1)/2)∣Q-P/\ord (h.eval Q)=ord (h.eval P):=by
 by_cases n:Q-P=0
 .have :=sub_eq_zero.mp n
  exact ⟨by rw[n];exact dvd_zero _,by rw[this]⟩
 have sm:=same sol nz toq qz g.d
 have z:(Q-P).eval 0=0:=by rw[eval_sub,sm,sub_self]
 have dp:0< ord (Q-P):=(ord_iff n 1).mpr
  (by rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero];exact z)
 have dv:X^ord (Q-P)∣Q-P:=(ord_iff n _).mp le_rfl
 obtain ⟨cn,r⟩:=Achange P Q z n (s.bad g.d sol nz).2.1
 obtain ⟨an,_,u⟩:=s.hsol sol
 obtain ⟨bn,_,v⟩:=s.hsol toq
 have lt:ord (s.A.eval P)< ord (s.A.eval Q-s.A.eval P):=by
  by_contra! h
  obtain ⟨_,me⟩:=g.prep (m:=2*ord (Q-P)-1) sol (by omega)
  have d1:=mul_dvd_mul (dvd_refl (X:L[X])) (me.close dv dp)
  rw[<-pow_succ',mul_sub,g.eqP toq,g.eqP sol] at d1
  have d2:X^(2*ord (Q-P)+1)∣s.A.eval P*(g.slopeUnit Q-g.slopeUnit P):=by
   rw[pow_succ]
   apply mul_dvd_mul ((ord_iff an _).mp (by omega))
   rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,g.slopeZero,g.slopeZero,sm,sub_self]
  have w:(g.slopeUnit Q).eval 0≠0:=by rw[g.slopeZero];exact qz
  have dn:=(mul_ne_zero cn (uAXx w))
  have d3:X^(2*ord (Q-P)+1)∣(s.A.eval Q-s.A.eval P)*g.slopeUnit Q:=by
   convert dvd_sub d1 d2 using 1
   ring
  have le:=(ord_iff dn _).mpr d3
  rw[ord_mul cn (uAXx w),ord_unit w] at le
  omega
 exact ⟨(pow_dvd_pow _ (show (ord (h.eval P)+1)/2<= ord (Q-P) by omega)).trans dv,
  by rw[v,u,ord_close an bn cn lt]⟩
theorem pack {B:ℕ} {P:L[X]} (sol:Sol B f h P) (nz:P.eval 0≠0) :
  ∃a:Pack (B+4) g.p g.q,a.mass<=2 /\
  a.sq+4+ord (h.eval P)%2=2*ord (h.eval P):=by
 have le:=(s.bad g.d sol nz).2.2
 by_cases eq:ord (h.eval P)=2
 .exact ⟨Pack.nil _ _ _,by simp[Pack.nil,Pack.mass],by simp[Pack.nil,Pack.sq,eq]⟩
 obtain ⟨t,c,m,v,ad,st⟩:=tower (B+4+1) P (ord (h.eval P)-2) (by omega)
  (by have :=sol.cap;omega)
 obtain ⟨p,q⟩:=g.prep (m:=ord (h.eval P)-2) sol (by omega)
 let a:Pack (B+4) g.p g.q:=Pack.one ad (st _ p) (st _ q) (by rw[c];exact nz)
 refine ⟨a,?_,?_⟩
 .simpa only [a,Pack.mass,Pack.one,List.map_singleton,List.sum_singleton] using m
 simp only[a,Pack.sq,Pack.one,List.map_singleton,List.sum_singleton]
 omega
theorem off (B:ℕ) :
  ∃a:Pack (B+4) g.p g.q,∃e:Deck L,a.mass<=2/\Off B f h e/\e.cost<=10000^2*(a.sq+4):=by
 by_cases bad:∃P:L[X],Sol B f h P/\P.eval 0≠0
 .obtain ⟨P,sol,nz⟩:=bad
  obtain ⟨a,m,v⟩:=g.pack sol nz
  obtain ⟨e,c,k,w,_⟩:=rope_deck P (ord (h.eval P))
  refine ⟨a,e,m,⟨?_,?_⟩,by omega⟩
  .intro j hj r eq
   obtain ⟨_,h⟩:=k _ hj
   exact nz (List.cons.inj (h.symm.trans eq)).1
  intro Q toq qz
  obtain ⟨d,r⟩:=g.jointPrefix sol nz toq qz
  obtain ⟨u,b⟩:=w Q d
  rw[r,u]
  omega
 obtain ⟨e,c,k,_⟩:=bare (∅:Finset L) (by simp)
 refine ⟨Pack.nil _ _ _,e,by simp[Pack.nil,Pack.mass],
  ⟨k,fun P sol nz=>False.elim (bad ⟨P,sol,nz⟩)⟩,?_⟩
 rw[c,Finset.card_empty,mul_zero]
 exact Nat.zero_le _
include g in
theorem solve [Infinite L] (B:ℕ):Goal B f h:=by
 obtain ⟨t,fit⟩:=g.earn B
 obtain ⟨a,e,m,o,c⟩:=g.off B
 have u:=t.budget a 5 5 (by decide) (by decide) g.pd.le g.qd g.res.1
  (Or.inl ⟨g.prim,by omega⟩)
 apply t.cover o (Or.inl rfl) fit
 rw[if_pos rfl]
 change t.tree.squareMass+a.sq<= ord _ at u
 have :=g.res.2
 omega
end Flat
include s in
theorem solve [Infinite L] (B:ℕ):Goal B f h:=by
 by_cases h:s.d.eval 0=0
 .obtain ⟨g⟩:=s.flat h
  exact g.solve B
 exact s.separated B h
end Site
section
def relabel (y:L):List L-> List L
 | []=>[]
 | a::r=>(a+y)::r
theorem uAWm (y:L) (r:List L):relabel (-y) (relabel y r)=r:=by
 cases r<;>simp[relabel]
theorem uDHD (y:L) (r:List L) (P:L[X]) :
  keyMatches (relabel y r) P↔keyMatches r (P-C y):=by
 cases r with
 | nil => exact iff_of_true (fun i=>Fin.elim0 i) (fun i=>Fin.elim0 i)
 | cons a r =>
  have e:sectionTail (P-C y)=sectionTail P:=by
   apply Polynomial.ext
   intro i
   rw[u2w,u2w,coeff_sub,coeff_C]
   simp
  rw[relabel,us6,us6,e,eval_sub,eval_C,eq_sub_iff_add_eq]
theorem translate (d:Deck L) (y:L) :
  ∃e:Deck L,e.cost=d.cost/\([0]∈d.keys -> [y]∈e.keys)/\e.wt [y]=d.wt [0] /\
  ∀P:L[X],e.reward P=d.reward (P-C y)/\e.count P=d.count (P-C y):=by
 let e:Deck L:=⟨d.keys.image (relabel y),fun k=>d.wt (relabel (-y) k),by
  intro k hk
  obtain ⟨r,h,rfl⟩:=Finset.mem_image.mp hk
  have :=d.pos r h
  cases r
  .contradiction
  exact List.cons_ne_nil _ _,by
  intro k hk
  obtain ⟨r,h,rfl⟩:=Finset.mem_image.mp hk
  rw[uAWm]
  exact d.unit _ h⟩
 have inj:Function.Injective (relabel y):=Function.LeftInverse.injective (uAWm y)
 refine ⟨e,?_,?_,?_,?_⟩
 .simp only[Deck.cost,e,Finset.sum_image inj.injOn,uAWm]
 .intro hm
  exact Finset.mem_image.mpr ⟨[0],hm,by simp[relabel]⟩
 .simp[e,relabel]
 intro P
 simp only[Deck.reward,Deck.count,e,Finset.sum_image inj.injOn,uAWm,uDHD,and_self]
theorem u2b {P:L[X]} (pn:P≠0) (x:L):ord (taylor x P)=rootMultiplicity x P:=by
 have tn:taylor x P≠0:=fun z => pn ((taylorEquiv x).injective (by simpa using z))
 have e (m:ℕ):m<= ord (taylor x P)↔m<= rootMultiplicity x P:=by
  rw[ord_iff tn,le_rootMultiplicity_iff pn]
  exact uqU _ _ _
 exact le_antisymm ((e _).mp le_rfl) ((e _).mpr le_rfl)
theorem swap (f h:BiPoly L):resultant h f 4 5=resultant f h 5 4:=by
 simpa only [show (-1:L[X])^(4*5:ℕ)=1 by norm_num,one_mul] using
  (resultant_comm h f 4 5)
theorem shift_res (f h:BiPoly L) (x y:L) (fc:f.natDegree<=5) (hc:h.natDegree=4) :
  resultant (shiftBi x y f) (shiftBi x y h) 5 4=taylor x (resultant f h 5 4):=by
 rw[<-swap,uAHx h f x y 4 5 hc fc,swap]
 simp[taylor_apply,add_comm]
end
end u3Y
end
end ProximityPrize.SubmissionBinaryLower.ucD
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucD
open Polynomial ubi ucn
open scoped Classical BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 6300
local notation (priority := high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2]
noncomputable section
open u3Y
theorem uCBV [Infinite L] (B:ℕ) (f h:BiPoly L) (x y:L)
  (fc:f.natDegree<=5) (hc:h.natDegree=4) (rn:resultant f h 5 4≠0)
  (hr:residue (shiftBi x y h)=0) (fr:residue (shiftBi x y f)≠0)
  (fo:OrdinaryOrder (shiftBi x y f) 3) (ho:OrdinaryOrder (shiftBi x y h) 3)
  (ko:OrdinaryOrder (corrected (shiftBi x y f) (shiftBi x y h)) 5)
  (ex:¬OrdinaryOrder (shiftBi x y f) 5\/¬OrdinaryOrder (shiftBi x y h) 5)
  (he:∀j,j%2=1 -> (shiftBi x y h).coeff j=0)
  (fe:∀j,(shiftBi x y f).coeff (2*j+1)=((shiftBi x y h).coeff (2*j)).derivative)
  (ec:∀j,((shiftBi x y f).coeff (2*j)).derivative=0) :
  ∃(d:Deck L)(c:ℕ),c=0 /\
   d.cost+2*10000^2<=10000^2*rootMultiplicity x (resultant f h 5 4)+40500^2+
    6*40500*10000+2*100000*c /\
   [y]∈d.keys/\d.wt [y]=70500 /\
   ∀P:L[X],h.eval P≠0 -> f.eval P=h.eval P*P.derivative -> rootMultiplicity x (h.eval P)<= B ->
   10000*rootMultiplicity x (h.eval P)+(if P.eval x=y then 40500 else 0)+c<= d.reward (taylor x P) /\
   d.count (taylor x P)+(if P.eval x=y then 2 else 0)<= rootMultiplicity x (h.eval P):=by
 have er:=shift_res f h x y fc hc
 have n:resultant (shiftBi x y f) (shiftBi x y h) 5 4≠0:=by
  rw[er]
  exact fun z=>rn ((taylorEquiv x).injective (by simpa using z))
 obtain ⟨s⟩:=site _ _ ((uo8 f x y).le.trans fc) ((uo8 h x y).trans hc)
  n hr fr fo ho ko ex he fe ec
 obtain ⟨d,c,key,wt,r⟩:=s.solve B
 obtain ⟨e,co,top,w,eq⟩:=translate d y
 refine ⟨e,0,rfl,?_,top key,w.trans wt,?_⟩
 .rw[co,mul_zero,add_zero]
  rw[er,u2b rn] at c
  exact c
 intro P hn graph le
 have a:=unu P h x y
 have un:(shiftBi x y h).eval (taylor x P-C y)≠0:=by
  rw[a]
  exact fun z=>hn ((taylorEquiv x).injective (by simpa using z))
 have b:=unu P f x y
 have sl:Sol B (shiftBi x y f) (shiftBi x y h) (taylor x P-C y):=by
  refine ⟨un,?_,by rw[a,u2b hn];exact le⟩
  rw[a,b,graph,taylor_mul,taylor_derivative,derivative_sub,derivative_C,sub_zero]
 have z:=r _ sl
 have y0:(taylor x P-C y).eval 0=0↔P.eval x=y:=by
  simp[taylor_apply,eval_comp,sub_eq_zero]
 rw[a,u2b hn,if_congr y0 rfl rfl,if_congr y0 rfl rfl] at z
 rw[add_zero,(eq _).1,(eq _).2]
 exact z
end
end ProximityPrize.SubmissionBinaryLower.ucD
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
section
open ucb ucZ ucK ubw
open ucD
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
def uADc (D:ubN) := ∃s:ubh D,unx s\/ui1 s
structure Pin (f:ubr S q) (w:f.Rich) (g:Model u₀ u₁ q) (P:K-> K[X]) (Az:K-> Finset I) where
 d:∀z∈S,NativeAt g z (P z) (Az z)
 route:∀z h,uADc (d z h).D
 side:(∀z h,∃s:ubh (d z h).D,unx s) \/
  (∀z h,∃s:ubh (d z h).D,ui1 s)
 chart:∀z h,ChartNative47 (d z h).D
 area:∀z h,uc3.Area (d z h).D
 kcap:∀z h i,(d z h).D.k i<=3
 a:∀z h,f.a z=(d z h).D.gj 2
 b:∀z h,f.H*f.b z=(d z h).D.gj 1
 c:∀z h,f.c z=(d z h).D.gj 0
 m0:∀z h,w.M0 z=Mi (d z h).D 0
 m1:∀z h,w.M1 z=Mi (d z h).D 1
 m2:∀z h,w.M2 z=Mi (d z h).D 2
 msg:∀z h,w.P z=(d z h).D.P
 high:∀z h,f.H=loc (ugY (d z h).D)
 denFix77:∃nn:ℕ,∀z h,(uby.denominator ((d z h).D.gj 2)).natDegree=nn
def Pin.restrict (x:Pin f w g P Az) {U:Finset K} (sub:U⊆S) :
  Pin (f.restrict sub) (w.restrict sub) g P Az :=
 ⟨fun z h => x.d z (sub h),fun z h => x.route z (sub h),
  x.side.imp (fun t z h => t z (sub h)) (fun t z h => t z (sub h)),
  fun z h => x.chart z (sub h),fun z h => x.area z (sub h),fun z h => x.kcap z (sub h),
  fun z h => x.a z (sub h),fun z h => x.b z (sub h),fun z h => x.c z (sub h),
  fun z h => x.m0 z (sub h),fun z h => x.m1 z (sub h),fun z h => x.m2 z (sub h),
  fun z h => x.msg z (sub h),fun z h => x.high z (sub h),by obtain ⟨nn,T⟩:=x.denFix77;exact ⟨nn,fun z h=>T z (sub h)⟩⟩
end ubr
end
section
set_option maxHeartbeats 1300000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace LinearJet
variable {f} (j:f.LinearJet)
namespace Pencil
variable {j} (p:j.Pencil)
open Twin
namespace Reduced
variable {p} (v:p.Reduced)
namespace Equiv
variable {v} {w:f.Rich} (u:v.Equiv w)
def numer (y:K):=p.r u.z*v.t*w.P y+v.u u.z y
def denom (_u:v.Equiv w) (y:K):=p.r y*v.t
theorem dn {y:K} (hy:y∈u.V):u.denom y≠0:=mul_ne_zero (u.good y hy).rn v.tn
theorem dn0:u.denom u.z≠0:=mul_ne_zero u.hz.rn v.tn
end Equiv
end Reduced
end Pencil
end LinearJet
end
end ubr
end
section
set_option maxHeartbeats 900000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace LinearJet
variable {f} (j:f.LinearJet)
namespace Pencil
variable {j} (p:j.Pencil)
open Twin
namespace Reduced
variable {p} (v:p.Reduced)
end Reduced
end Pencil
end LinearJet
end
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
def liftH (D:ubN) (B C:K[X]):=
 D.gj 2*B^4+D.gj 1*B^2*C^2+D.gj 0*C^4
def liftF (D:ubN) (B C:K[X]):=
 Mi D 0*C^5+Mi D 1*B^2*C^3+Mi D 2*B^4*C+
  (D.gj 0).derivative*B*C^4+(D.gj 1).derivative*B^3*C^2+(D.gj 2).derivative*B^5
def liftC (D:ubN) (B C:K[X]):=
 C*liftF D B C+(B.derivative*C+B*C.derivative)*liftH D B C
theorem hOne (D:ubN) (B:K[X]):liftH D B 1=D.f1.eval B:=by
 rw[D.umE,Fin.sum_univ_three]
 norm_num[liftH]
 ring
theorem fOne (D:ubN) (B:K[X]):liftF D B 1=D.f0.eval B:=by
 rw[D.uwq,Fin.sum_univ_three]
 norm_num[liftF,Mi,ulj]
 ring
theorem cOne (D:ubN) (B:K[X]):
  liftC D B 1=D.f0.eval B+B.derivative*D.f1.eval B:=by
 simp[liftC,fOne,hOne]
namespace Pin
variable (x:Pin f w g P Az)
include x
theorem hform (p:j.Pencil) (z:K) (h:z∈S) (B C:K[X]):
  j.h z*p.form z B C=liftH (x.d z h).D B C:=by
 rw[liftH,<-x.a z h,<-x.b z h,<-x.c z h,j.ea z h,p.br z h,
  show f.c z=j.h z*j.Pz z from j.ec z h,LinearJet.Pencil.form]
 ring
theorem cform (p:j.Pencil) (z:K) (h:z∈S) (B C:K[X]):
  p.con w z B C=liftC (x.d z h).D B C:=by
 rw[LinearJet.Pencil.con,x.m0 z h,x.m1 z h,x.m2 z h,
  show j.h z*C*B*p.form z B C=C*B*(j.h z*p.form z B C) by ring,x.hform p z h]
 simp only[liftC,liftF,liftH,derivative_mul,derivative_add,uc9,ufG]
 ring
theorem conmsg (p:j.Pencil) (z:K) (h:z∈S):p.con w z (w.P z) 1=0:=by
 rw[x.cform p z h,cOne,x.msg z h]
 let d:=x.d z h
 have hv:evalContact d.D.F d.D.P=0:=by
  unfold ubN.F
  exact d.D.hFvan
 rw[N47.u8o d] at hv
 simp only[evalContact,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
   eval_add,eval_mul,eval_C,eval_X,Polynomial.coe_evalRingHom] at hv
 simpa [d,mul_comm] using hv
end Pin
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
theorem down (y:K) (B:K[X]):
  p.r y*v.t*(p.r u.z*v.t*B+v.u u.z y)+v.u u.z y*u.denom y=u.denom u.z*u.denom y*B:=by
 unfold denom
 linear_combination p.r y*v.t*v.u u.z y*CharTwo.two_eq_zero (R:=K[X])
theorem imagecon (x:Pin f w g P Az) {y:K} (hy:y∈u.V):
  p.con w u.z (u.numer y) (u.denom y)=0:=by
 have E:=u.pull y hy (u.numer y) (u.denom y)
 rw[show p.r y*v.t*u.numer y+v.u u.z y*u.denom y=u.denom u.z*u.denom y*w.P y from
  u.down y (w.P y),show p.r u.z*v.t*u.denom y=u.denom u.z*u.denom y*1 by rw[mul_one];rfl,
  p.con_mul,x.conmsg p y (u.good y hy).mem,mul_zero,mul_zero] at E
 have xn (a:K) (h:p.Good a):p.xh a≠0:=mul_ne_zero (j.hn a h.mem) h.rn
 exact (mul_eq_zero.mp E.symm).resolve_left (mul_ne_zero
  (mul_ne_zero (mul_ne_zero (xn _ u.hz) (xn _ (u.good y hy)))
   (pow_ne_zero 4 (u.good y hy).rn)) (pow_ne_zero 6 v.tn))
end LinearJet.Pencil.Reduced.Equiv
end
end ubr
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
open ucb BCHKSSubstitutionVanish
open ubx (uhQ)
namespace Pay47
end Pay47
end
section
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
theorem uCoA (hq:q=1\/q=2) (win:ResidualWindow g) (hs:S.Nonempty)
  (clean: ∀z∈S,N47.Clean g z)
  (denFix77:∃nn:ℕ,∀z∈S,∀d:NativeAt g z (P z) (Az z),(uby.denominator (d.D.gj 2)).natDegree=nn)
  (rate:ℕ)
  (lab:((∀z∈S,upe g P Az (@unx) z)/\rate=1700000000000000000) \/
   ((∀z∈S,upe g P Az (@ui1) z)/\rate=280000000000000000)):
  ∃f:ubr S q,f.Hard/\f.Wider/\(f.urN\/f.utM)/\∃w:f.Rich,∃x:Pin f w g P Az,
  ((∀z h,∃s:ubh (x.d z h).D,unx s)/\rate=1700000000000000000) \/
  ((∀z h,∃s:ubh (x.d z h).D,ui1 s)/\rate=280000000000000000):=by
 have start: ∃ T:ubN->Prop,(((∀D,T D->∃s:ubh D,unx s)/\rate=1700000000000000000) \/
   ((∀D,T D->∃s:ubh D,ui1 s)/\rate=280000000000000000))/\∃ f:ubr S q,f.Hard/\f.Wider/\(f.urN\/f.utM) /\
   ∃ r:f.Rich,∀z∈S,∃d:NativeAt g z (P z) (Az z),
   T d.D/\f.a z=d.D.gj 2/\f.H*f.b z=d.D.gj 1/\f.c z=d.D.gj 0 /\
   r.M0 z=Mi d.D 0/\r.M1 z=Mi d.D 1/\r.M2 z=Mi d.D 2/\r.P z=d.D.P /\
   f.H=loc (ugY d.D):=by
  rcases lab with ⟨gl,bud⟩|⟨al,bud⟩
  .obtain ⟨f,h,b,l,r,m⟩:=uCZW (g:=g) (P:=P) (Az:=Az) hq win.height hs (fun D=>∃s:ubh D,unx s)
    (fun z hz=> by obtain ⟨d,s,t⟩:=gl z hz;exact ⟨d,s,t.1,s,t⟩)
   exact ⟨(fun D=>∃s:ubh D,unx s), .inl ⟨fun _ x=>x,bud⟩,f,h,b,.inl l,r,m⟩
  .obtain ⟨f,h,b,l,r,m⟩:=uCZV (g:=g) (P:=P) (Az:=Az) hq win.height hs (fun D=>∃s:ubh D,ui1 s)
    (fun z hz=> by obtain ⟨d,s,t⟩:=al z hz;exact ⟨d,s,t,s,t⟩)
   exact ⟨(fun D=>∃s:ubh D,ui1 s), .inr ⟨fun _ x=>x,bud⟩,f,h,b,.inr l,r,m⟩
 obtain ⟨T,side,f,hard,wide,l,w,pp⟩:=start
 have s0:=side.imp And.left And.left
 choose d tag a b c m0 m1 m2 msg high using pp
 have route (z:K) (h:z∈S):uADc (d z h).D:=by
  rcases s0 with a|b
  .obtain ⟨s,t⟩:=a _ (tag z h)
   exact ⟨s,.inl t⟩
  .obtain ⟨s,t⟩:=b _ (tag z h)
   exact ⟨s,.inr t⟩
 refine ⟨f,hard,wide,l,w,⟨d,route,s0.imp (fun t z h=>t _ (tag z h)) (fun t z h=>t _ (tag z h)),
  fun z h=>N47.uAab (d z h) (clean z h),?_,?_,
  a,b,c,m0,m1,m2,msg,high,by obtain ⟨nn,T⟩:=denFix77;exact ⟨nn,fun z hz=>T z hz (d z hz)⟩⟩,?_⟩
 .intro z hz
  obtain ⟨s,t|l⟩:=route z hz
  .exact uc3.Area.g47 t.1 (by have h:=t.2;unfold Tame47 at h;omega)
  .exact uc3.Area.ab47 l
 .intro z hz i
  rw[(d z hz).orders]
  exact BinaryOrderCap.uv1 (by decide) _ _ g.fc g.F g.eq g.irreducible g.slope g.degree (g.ord i)
 .exact side.imp (fun h=> ⟨fun z hz=>h.1 _ (tag z hz),h.2⟩) (fun h=> ⟨fun z hz=>h.1 _ (tag z hz),h.2⟩)
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFourthCloseCost47
section UnitPackOfFourthTVal47
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace S47
def sc (p:K[X][X]) (a:K[X]) (d:ℕ):K[X][X]:=C (a^(d-p.natDegree))*p.scaleRoots a
theorem hsc (D:ubN) (a:K[X]):sc D.f1 a 4=D.f1.scaleRoots a:=by
 simp[sc,D.uhq]
theorem unique (p q:K[X][X]) (a:K[X]) (n:a≠0) (d:ℕ) (k:p.natDegree<= d)
  (e:∀b:K[X],q.eval (a*b)=a^d*p.eval b):sc p a d=q:=by
 apply eq_of_infinite_eval_eq
 have inj:Function.Injective (fun b:K[X]=>a*b):=fun _ _ h=>mul_left_cancel₀ n h
 apply (Set.infinite_range_of_injective inj).mono
 rintro _ ⟨b,rfl⟩
 change (sc p a d).eval (a*b)=q.eval (a*b)
 rw[e,sc,eval_mul,eval_C,scaleRoots_eval_mul,<-mul_assoc,<-pow_add,Nat.sub_add_cancel k]
theorem scaled (D:ubN) (a b:K[X]):
  resultant (taylor b (sc D.f0 a 5)) (taylor b (sc D.f1 a 4)) 5 4 =
   a^20*resultant D.f0 D.f1 5 4:=by
 let k:=5-D.f0.natDegree
 have kx:D.f0.natDegree+k=5:=Nat.add_sub_of_le D.uj0
 rw[hsc,sc,show C (a^(5-D.f0.natDegree))*(D.f0.scaleRoots a)=
  C (a^k)*D.f0.scaleRoots a from rfl,show taylor b (C (a^k)*D.f0.scaleRoots a)=
  C (a^k)*taylor b (D.f0.scaleRoots a) by rw[taylor_mul,taylor_C],resultant_C_mul_left]
 have e:=resultant_taylor (D.f0.scaleRoots a) (D.f1.scaleRoots a) b
 rw[natDegree_taylor,natDegree_taylor,natDegree_scaleRoots,natDegree_scaleRoots,D.uhq] at e
 have t:=resultant_scaleRoots D.f0 D.f1 a
 rw[natDegree_scaleRoots,natDegree_scaleRoots,D.uhq] at t
 have c:(taylor b (D.f1.scaleRoots a)).coeff 4=D.f1.coeff 4:=by
  have d:=leadingCoeff_taylor (r:=b) (f:=D.f1.scaleRoots a)
  rw[leadingCoeff_scaleRoots,leadingCoeff,leadingCoeff,natDegree_taylor,natDegree_scaleRoots,
   D.uhq] at d
  exact d
 rw[<-kx,resultant_add_left_deg _ _ _ _ _ (by rw[natDegree_taylor,natDegree_scaleRoots]),
   resultant_add_left_deg D.f0 D.f1 _ _ _ le_rfl,c,e,t,<-pow_mul]
 have z:a^(k*4)*a^(D.f0.natDegree*4)=a^20:=by rw[<-pow_add];congr 1;omega
 rw[<-z]
 ring
end S47
namespace upD
def val (D:ubN) (i:I) (b:K):Prop:=
 (D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).eval b=0 /\
 (D.f1.map (evalRingHom (BinaryIRSProfile.domain i))).eval b=0
theorem few {z:K} {B:K[X]} {A:Finset I} (d:NativeAt g z B A) (i:I):
  ∃R:Finset K,R.card<=5/\∀b:K,val d.D i b→b∈R:=by
 let e:=evalRingHom (BinaryIRSProfile.domain i)
 rcases d.primitiveFibre i with hn|hn
 .exact ⟨(d.D.f0.map e).roots.toFinset,(Multiset.toFinset_card_le _).trans
   ((card_roots' _).trans ((natDegree_map_le).trans d.D.uj0)),
   fun b h=>Multiset.mem_toFinset.mpr ((mem_roots hn).mpr h.1)⟩
 .exact ⟨(d.D.f1.map e).roots.toFinset,(Multiset.toFinset_card_le _).trans
   ((card_roots' _).trans ((natDegree_map_le).trans (d.D.uhq.le.trans (by decide)))),
   fun b h=>Multiset.mem_toFinset.mpr ((mem_roots hn).mpr h.2)⟩
theorem evalbi (F:BiPoly K) (B:K[X]) (a:K):
  (F.eval B).eval a=(F.map (evalRingHom a)).eval (B.eval a):=
  (Polynomial.eval_map_apply (f:=evalRingHom a) (p:=F) B).symm
theorem receiver (D:ubN) (i:I) (hk:1<= D.k i):val D i (D.y i):=by
 let a:=BinaryIRSProfile.domain i
 let b:=D.y i
 have eq (F:BiPoly K) (m:biMultGE a b F (2*D.k i-1)):
   (F.map (evalRingHom a)).eval b=0:=by
  have e:(F.eval (C b)).comp (C a+X)=(shiftBi a b F).coeff 0:=by
   rw[coeff_zero_eq_eval_zero]
   unfold shiftBi
   rw[eval_comp,eval_add,eval_C,eval_X,add_zero]
   have h:=(Polynomial.eval_map_apply (f:=compRingHom (C a+X)) (p:=F) (C b)).symm
   simpa only [coe_compRingHom,C_comp] using h
  have t:=m 0 0 (by omega)
  rw[<-e,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero,evalbi,eval_C] at t
  exact t
 exact ⟨eq _ (D.unm i).1,eq _ (D.unm i).2⟩
theorem characterize (D:ubN) (i:I) (b:K):
  val D i b↔∀B:K[X],B.eval (BinaryIRSProfile.domain i)=b ->
   (liftC D B 1).eval (BinaryIRSProfile.domain i)=0:=by
 let a:=BinaryIRSProfile.domain i
 constructor
 .intro r B h
  rw[cOne,eval_add,eval_mul,evalbi,evalbi,h,r.1,r.2,mul_zero,add_zero]
 .intro h
  have e:=h (C b) (eval_C)
  have t:(C b+(X-C a)).eval (BinaryIRSProfile.domain i)=b:=by simp[a]
  have w:=h _ t
  rw[cOne,eval_add,evalbi,eval_C,derivative_C,zero_mul,eval_zero,add_zero] at e
  rw[cOne,eval_add,evalbi,t,e,zero_add,eval_mul,evalbi,t,derivative_add,derivative_C,
   derivative_sub,derivative_X,derivative_C,sub_zero,zero_add,eval_one,one_mul] at w
  exact ⟨e,w⟩
theorem witness {z:K} {B:K[X]} {A:Finset I} (d:NativeAt g z B A) (i:I) (T:Finset K) (sz:6<= T.card):
  ∃R:K[X],(liftC d.D R 1).eval (BinaryIRSProfile.domain i)≠0:=by
 by_contra! h
 obtain ⟨R,k,l⟩:=few d i
 have t:T⊆R:=fun b _=> l b ((characterize _ _ _).mpr (fun B _=>h B))
 have:=Finset.card_le_card t
 omega
end upD
namespace upD
theorem uCNz {D:ubN} {i:I} {b:K} (r:val D i b)
  (B Q:K[X]) (e:B.eval (BinaryIRSProfile.domain i)=b*Q.eval (BinaryIRSProfile.domain i)):
  (liftC D B Q).eval (BinaryIRSProfile.domain i)=0:=by
 let a:=BinaryIRSProfile.domain i
 have t:(liftH D (C b) 1).eval a=0:=by rw[hOne,evalbi,eval_C];exact r.2
 have s:(liftF D (C b) 1).eval a=0:=by rw[fOne,evalbi,eval_C];exact r.1
 have h:(liftH D B Q).eval a=(Q.eval a)^4*(liftH D (C b) 1).eval a:=by
  change B.eval a=b*Q.eval a at e
  simp only[liftH,eval_mul,eval_add,eval_pow,eval_C,eval_one,e]
  ring
 have f:(liftF D B Q).eval a=(Q.eval a)^5*(liftF D (C b) 1).eval a:=by
  change B.eval a=b*Q.eval a at e
  simp only[liftF,eval_mul,eval_add,eval_pow,eval_C,eval_one,e]
  ring
 change (liftC D B Q).eval a=0
 rw[liftC,eval_add,eval_mul,eval_mul,f,h,t,s]
 ring
end upD
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
theorem tilt {y:K} (hy:y∈u.V) (B T:K[X]):
  p.con w u.z B 1*((u.denom u.z*u.denom y)^6*p.con w y T 1) =
  p.con w u.z (p.r u.z*v.t*T+v.u u.z y) (u.denom y)*
   p.con w y (p.r y*v.t*B+v.u u.z y) (u.denom u.z):=by
 have E:=u.pull y hy (p.r u.z*v.t*T+v.u u.z y) (u.denom y)
 rw[u.down,show p.r u.z*v.t*u.denom y=u.denom u.z*u.denom y*1 by rw[mul_one];rfl,
  p.con_mul] at E
 have F:=u.pull y hy B 1
 rw[mul_one,mul_one] at F
 apply mul_left_cancel₀ (pow_ne_zero 2 (j.hn u.z u.hz.mem))
 rw[mul_left_comm _ (p.con w u.z B 1),E,mul_left_comm _ (p.con w u.z _ _),show
  u.denom u.z=p.r u.z*v.t from rfl,F]
 ring
open upD
theorem transfer (x:Pin f w g P Az) {y:K} (hy:y∈u.V) (i:I)
  (hk:1<= g.k i) (yn:(u.denom y).eval (BinaryIRSProfile.domain i)≠0)
  (zn:(u.denom u.z).eval (BinaryIRSProfile.domain i)≠0) (b:K)
  (hit:(u.denom y).eval (BinaryIRSProfile.domain i)*b+(v.u u.z y).eval (BinaryIRSProfile.domain i)=
   (u₀ i+y^q*u₁ i)*(u.denom u.z).eval (BinaryIRSProfile.domain i)):
  val (x.d u.z u.hz.mem).D i b:=by
 let a:=BinaryIRSProfile.domain i
 have yh:=(u.good y hy).mem
 let d:=x.d y yh
 obtain ⟨T,tn⟩:=witness d i u.V (by have:=u.size;omega)
 have kt:1<= d.D.k i:=by rw[d.orders];exact hk
 apply (characterize _ _ _).mpr
 intro B eb
 have e:=congrArg (fun r:K[X]=>r.eval a) (u.tilt hy B T)
 have eh:(p.con w y (p.r y*v.t*B+v.u u.z y) (u.denom u.z)).eval a=0:=by
  rw[x.cform p y yh]
  apply uCNz (receiver d.D i kt)
  rw[d.received,eval_add,eval_mul,eb]
  exact hit
 rw[eval_mul,eval_mul,eval_pow,eval_mul,eval_mul,eh,mul_zero,
   x.cform p y yh,x.cform p u.z u.hz.mem] at e
 exact (mul_eq_zero.mp e).resolve_right (mul_ne_zero (pow_ne_zero 6 (mul_ne_zero zn yn)) tn)
end LinearJet.Pencil.Reduced.Equiv
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
section
private theorem two_units (hq:q=1\/q=2) {y r:K} (ne:y≠r)
  (A B T:K) (s:A+y^q*B=0) (t:A+r^q*B=0):A+T^q*B=0:=by
 have n:y^q-r^q≠0:=by
  intro e
  have d:=(uoh hq ne).ne_zero
  apply d
  unfold zc47
  rw[sub_eq_zero.mp e,sub_self]
 have e:(y^q-r^q)*B=0:=by linear_combination s-t
 have b:=(mul_eq_zero.mp e).resolve_left n
 simpa [b] using s
open upD
theorem rigid (x:Pin f w g P Az) (hq:q=1\/q=2)
  {U:Finset K} (sub:U⊆u.V) (large:6<= U.card)
  (i:I) (hk:1<= g.k i) (yn:∀y∈U,(u.denom y).eval (BinaryIRSProfile.domain i)≠0)
  (zn:(u.denom u.z).eval (BinaryIRSProfile.domain i)≠0) (y₀:K):
  (u.denom y₀).eval (BinaryIRSProfile.domain i)*(u₀ i+u.z^q*u₁ i)+
   (v.u u.z y₀).eval (BinaryIRSProfile.domain i)=
   (u₀ i+y₀^q*u₁ i)*(u.denom u.z).eval (BinaryIRSProfile.domain i):=by
 let a:=BinaryIRSProfile.domain i
 let b:=fun y:K=>((u₀ i+y^q*u₁ i)*(u.denom u.z).eval a-(v.u u.z y).eval a)/(u.denom y).eval a
 have e (y:K) (h:y∈U):(u.denom y).eval a*b y+(v.u u.z y).eval a=
   (u₀ i+y^q*u₁ i)*(u.denom u.z).eval a:=by
  unfold b
  rw[mul_div_cancel₀ _ (yn y h),sub_add_cancel]
 obtain ⟨R,k,l⟩:=few (x.d u.z u.hz.mem) i
 have sm:U.image b⊆R:=by
  intro w h
  obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp h
  exact l _ (u.transfer x (sub hy) i hk (yn y hy) zn (b y) (e y hy))
 obtain ⟨y,hy,r,hr,ne,m⟩: ∃y∈U,∃r∈U,y≠r/\b y=b r:=by
  by_contra! h
  have inj:Set.InjOn b U:=fun y cy r cr m=> Classical.byContradiction fun ne=>h y cy r cr ne m
  have card:=Finset.card_le_card sm
  rw[Finset.card_image_of_injOn inj] at card
  omega
 let c:=b y
 let A:=p.r₀.eval a*v.t.eval a*c+u.z^q*v.V.eval a-u₀ i*(u.denom u.z).eval a
 let B:=p.r₁.eval a*v.t.eval a*c+v.V.eval a-u₁ i*(u.denom u.z).eval a
 have id (t:K):(u.denom t).eval a*c+(v.u u.z t).eval a=(u₀ i+t^q*u₁ i)*(u.denom u.z).eval a ↔
   A+t^q*B=0:=by
  rw[<-sub_eq_zero]
  apply iff_of_eq
  apply congrArg (·=(0:K))
  unfold A B
  change ((p.r₀+C (t^q)*p.r₁)*v.t).eval a*c+((C (u.z^q)+C (t^q))*v.V).eval a-_=_
  simp only[eval_add,eval_mul,eval_C]
  ring
 have t (w:K):=(id w).mpr (two_units hq ne A B w ((id y).mp (e y hy))
  ((id r).mp (by rw[show c=b r from m];exact e r hr)))
 have d:=t u.z
 have vz:v.u u.z u.z=0:=by
  unfold LinearJet.Pencil.Reduced.u
  rw[CharTwo.add_self_eq_zero,zero_mul]
 rw[vz,eval_zero,add_zero,mul_comm (u₀ i+u.z^q*u₁ i)] at d
 have zc:=mul_left_cancel₀ zn d
 rw[<-zc]
 exact t y₀
end
section
def det47 (a b:K):=
 w.P a*u.denom b+w.P b*u.denom a+v.u a b
def tag47 (a:K):RatK:=
 (algebraMap K[X] RatK) (u.numer a)/(algebraMap K[X] RatK) (u.denom a)
theorem detspec (a b:K):
  u.numer a*u.denom b+u.numer b*u.denom a=u.denom u.z*u.det47 a b:=by
 let c:=fun r:K=>C (r^q)
 change ((p.r₀+c u.z*p.r₁)*v.t*w.P a+(c u.z+c a)*v.V)*((p.r₀+c b*p.r₁)*v.t)+
   ((p.r₀+c u.z*p.r₁)*v.t*w.P b+(c u.z+c b)*v.V)*((p.r₀+c a*p.r₁)*v.t)=
   (p.r₀+c u.z*p.r₁)*v.t*(w.P a*((p.r₀+c b*p.r₁)*v.t)+w.P b*((p.r₀+c a*p.r₁)*v.t)+(c a+c b)*v.V)
 linear_combination (p.r₀*c u.z+p.r₁*c a*c b)*v.V*v.t*CharTwo.two_eq_zero (R:=K[X])
theorem tags {a b:K} (ha:a∈u.V) (hb:b∈u.V):
  u.tag47 a=u.tag47 b↔u.numer a*u.denom b=u.numer b*u.denom a:=by
 let i:=algebraMap K[X] RatK
 have inj:Function.Injective i:=IsFractionRing.injective K[X] RatK
 unfold tag47
 rw[div_eq_div_iff ((map_ne_zero_iff i inj).mpr (u.dn ha)) ((map_ne_zero_iff i inj).mpr (u.dn hb)),
  <-map_mul,<-map_mul]
 exact inj.eq_iff
theorem detne {a b:K} (ha:a∈u.V) (hb:b∈u.V) (e:u.tag47 a≠u.tag47 b):u.det47 a b≠0:=by
 intro eq
 have t:=u.detspec a b
 rw[eq,mul_zero] at t
 exact e ((u.tags ha hb).mpr ((eq_neg_of_add_eq_zero_left t).trans (CharTwo.neg_eq _)))
theorem u2I {a:K} (ha:a∈u.V):
  (u.denom a).natDegree=(p.r u.z).natDegree+v.t.natDegree:=by
 rw[denom,natDegree_mul (u.good a ha).rn v.tn,u.same a ha]
end
end LinearJet.Pencil.Reduced.Equiv
namespace S47
theorem hval (D:ubN) {a:K[X]} (n:a≠0) (b:K[X]):
  (sc D.f1 a 4).eval b=liftH D b a:=by
 let L:K[X][X]:=C (D.gj 2)*X^4+C (D.gj 1*a^2)*X^2+C (D.gj 0*a^4)
 have e (x:K[X]):L.eval x=liftH D x a:=by
  simp[L,liftH]
  <;> ring
 rw[unique _ L a n 4 D.uhq.le (fun x=>by rw[e,<-hOne];unfold liftH;ring),e]
theorem fval (D:ubN) {a:K[X]} (n:a≠0) (b:K[X]):
  (sc D.f0 a 5).eval b=liftF D b a:=by
 let L:K[X][X]:=C (Mi D 0*a^5)+C (Mi D 1*a^3)*X^2+C (Mi D 2*a)*X^4+
  C ((D.gj 0).derivative*a^4)*X+C ((D.gj 1).derivative*a^2)*X^3+C ((D.gj 2).derivative)*X^5
 have e (x:K[X]):L.eval x=liftF D x a:=by
  simp[L,liftF]
  <;> ring
 rw[unique _ L a n 5 D.uj0 (fun x=>by rw[e,<-fOne];unfold liftF;ring),e]
end S47
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
theorem homshift {y:K} (hy:y∈u.V) (B:K[X]):
  j.h u.z*u.denom y*p.con w y (B+v.u u.z y) (u.denom u.z)=
   j.h y*u.denom u.z*p.con w u.z B (u.denom y):=by
 let a:=u.denom y
 let c:=u.denom u.z
 have E:=u.pull y hy B a
 rw[show p.r y*v.t*B+v.u u.z y*a=a*(B+v.u u.z y) by change a*B+_= _;ring,
  show p.r u.z*v.t*a=a*c by change c*a=a*c;ring,p.con_mul,
  show p.xh u.z*p.xh y*p.r y^4*v.t^6=j.h u.z*j.h y*c*a^5 by
   unfold c a LinearJet.Pencil.xh denom;ring] at E
 have n:=mul_ne_zero (j.hn u.z u.hz.mem) (pow_ne_zero 5 (u.dn hy))
 apply mul_left_cancel₀ n
 change j.h u.z*a^5*(j.h u.z*a*_)=j.h u.z*a^5*(j.h y*c*_)
 linear_combination E
theorem hshift {y:K} (hy:y∈u.V) (B:K[X]):
  p.form y (B+v.u u.z y) (u.denom u.z)=p.form u.z B (u.denom y):=by
 let a:=u.denom y
 have E:=v.form_pull u.z y B a
 rw[show p.r y*v.t*B+v.u u.z y*a=a*(B+v.u u.z y) by change a*B+_= _;ring,
  show p.r u.z*v.t*a=a*u.denom u.z by rw[mul_comm];rfl,
  show p.form y (a*(B+v.u u.z y)) (a*u.denom u.z)=a^4*p.form y (B+v.u u.z y) (u.denom u.z)
   by unfold LinearJet.Pencil.form;ring,<-mul_pow] at E
 exact mul_left_cancel₀ (pow_ne_zero 4 (u.dn hy)) E
theorem hbridge (x:Pin f w g P Az) {y:K} (hy:y∈u.V) (B:K[X]):
  j.h u.z*liftH (x.d y (u.good y hy).mem).D (B+v.u u.z y) (u.denom u.z)=
   j.h y*liftH (x.d u.z u.hz.mem).D B (u.denom y):=by
 rw[<-x.hform p,<-x.hform p,u.hshift hy]
 ring
def u7F (a b c:K[X]):K[X][X]:=
 X*C (a.derivative*c)-C (a*b.derivative*c)-C (a*c.derivative)*(X+C b)
theorem fbridge (x:Pin f w g P Az) {y:K} (hy:y∈u.V) (B:K[X]):
  j.h u.z*(u.denom y*u.denom u.z)*liftF (x.d y (u.good y hy).mem).D (B+v.u u.z y) (u.denom u.z)=
   j.h y*(u.denom y*u.denom u.z)*liftF (x.d u.z u.hz.mem).D B (u.denom y)+
   j.h y*liftH (x.d u.z u.hz.mem).D B (u.denom y)*
    (u7F (u.denom y) (v.u u.z y) (u.denom u.z)).eval B:=by
 have E:=u.homshift hy B
 rw[x.cform p y (u.good y hy).mem,x.cform p u.z u.hz.mem,liftC,liftC,derivative_add] at E
 simp only[u7F,eval_add,eval_sub,eval_mul,eval_C,eval_X]
 linear_combination E-u.denom y*((B.derivative+(v.u u.z y).derivative)*u.denom u.z+
  (B+v.u u.z y)*(u.denom u.z).derivative)*u.hbridge x hy B
end LinearJet.Pencil.Reduced.Equiv
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
open S47
private theorem errd (a b c:K[X]):(u7F a b c).natDegree<=1:=by
 apply (natDegree_sub_le _ _).trans
 apply max_le
 .apply (natDegree_sub_le _ _).trans
  exact max_le (natDegree_mul_le.trans (by rw[natDegree_C,natDegree_X,add_zero])) ((natDegree_C _).le.trans (by decide))
 .apply natDegree_mul_le.trans
  rw[natDegree_C,zero_add]
  exact (natDegree_add_le _ _).trans (by simp)
theorem resmove (x:Pin f w g P Az) {y:K} (hy:y∈u.V):
  (j.h u.z)^9*(p.r u.z)^20*(x.d y (u.good y hy).mem).D.ResY =
   (j.h y)^9*(p.r y)^20*(x.d u.z u.hz.mem).D.ResY:=by
 let a:=u.denom y
 let b:=v.u u.z y
 let c:=u.denom u.z
 let J:=j.h u.z
 let I₁:=j.h y
 let T:=a*c
 let d:=(x.d y (u.good y hy).mem).D
 let e:=(x.d u.z u.hz.mem).D
 let f₁:=taylor b (sc d.f0 c 5)
 let h₁:=taylor b (sc d.f1 c 4)
 let f₂:=taylor (0:K[X]) (sc e.f0 a 5)
 let h₂:=taylor (0:K[X]) (sc e.f1 a 4)
 have H:C J*h₁=C I₁*h₂:=by
  apply Polynomial.funext
  intro W
  unfold h₁ h₂
  rw[eval_mul,eval_C,taylor_eval,eval_mul,eval_C,taylor_eval,add_zero,hval _ u.dn0,hval _ (u.dn hy)]
  exact u.hbridge x hy W
 have E:C (J*T)*f₁=C (I₁*T)*f₂+(C I₁*h₂)*u7F a b c:=by
  apply Polynomial.funext
  intro W
  unfold f₁ f₂ h₂
  simp only[eval_add,eval_mul,eval_C,taylor_eval,add_zero]
  rw[fval _ u.dn0,fval _ (u.dn hy),hval _ (u.dn hy)]
  exact u.fbridge x hy W
 have hdeg:(C I₁*h₂).natDegree<=4:=by
  unfold h₂
  apply natDegree_mul_le.trans
  rw[natDegree_C,zero_add,natDegree_taylor,hsc,natDegree_scaleRoots,e.uhq]
 have R:(J*T)^4*J^5*(c^20*d.ResY)=(I₁*T)^4*I₁^5*(a^20*e.ResY):=by
  calc
   _=resultant (C (J*T)*f₁) (C J*h₁) 5 4:=by
    rw[resultant_C_mul_left,resultant_C_mul_right]
    unfold f₁ h₁ ubN.ResY
    rw[scaled,mul_assoc]
   _=resultant (C (I₁*T)*f₂) (C I₁*h₂) 5 4:=by
    rw[H,E,resultant_add_mul_left _ _ _ _ _ (Nat.add_le_add_right (errd a b c) 4) hdeg]
   _=_:=by
    rw[resultant_C_mul_left,resultant_C_mul_right]
    unfold f₂ h₂ ubN.ResY
    rw[scaled,mul_assoc]
 have tn:T≠0:=mul_ne_zero (u.dn hy) u.dn0
 apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 4 tn) (pow_ne_zero 20 v.tn))
 change T^4*v.t^20*(J^9*p.r u.z^20*d.ResY)=T^4*v.t^20*(I₁^9*p.r y^20*e.ResY)
 unfold a c denom at R
 linear_combination R
end LinearJet.Pencil.Reduced.Equiv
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
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 2150000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace LinearJet
variable {f} (j:f.LinearJet)
namespace Pencil
variable {j} (p:j.Pencil)
open Twin
namespace Reduced
variable {p} (v:p.Reduced)
namespace Equiv
variable {v} {w:f.Rich} (u:v.Equiv w)
section
structure Agree (w:f.Rich) (z:K) {D:ubN} (σ:ubh D):Prop where
 a:f.a z=D.gj 2
 b:f.H*f.b z=D.gj 1
 c:f.c z=D.gj 0
 m1:w.M1 z=Mi D 1
 m2:w.M2 z=Mi D 2
def net (p:j.Pencil) (w:f.Rich) (z:K):=
 j.A*w.M1 z+f.H*p.g*(p.r z)^2*w.M2 z
theorem cramer (p:j.Pencil) {z:K} (hz:z∈S) {σ:ubh D} (ok:Agree w z σ):
  delta σ*net p w z=j.h z*(p.r z)^2*p.q0*σ.R:=by
 let m:=j.h z*σ.R
 have ea:=uk2 σ 2
 have eb:=uk2 σ 1
 rw[<-ok.a,j.ea z hz,show j.h z*j.A*σ.R=j.A*m by unfold m;ring] at ea
 rw[<-ok.b,p.br z hz,show f.H*(j.h z*p.g*(p.r z)^2)*σ.R=
  (p.r z)^2*(f.H*p.g*m) by unfold m;ring,
  derivative_mul,uc9,zero_mul,zero_add] at eb
 have id:j.h z*(p.r z)^2*p.q0*σ.R=
   f.H*p.g*(p.r z)^2*(j.A*m).derivative+j.A*((p.r z)^2*(f.H*p.g*m).derivative):=by
  rw[q0,mul_assoc j.A f.H p.g,derivative_mul,
    derivative_mul (f:=j.A) (g:=m),derivative_mul (f:=f.H*p.g) (g:=m)]
  linear_combination -(j.A*f.H*p.g*(p.r z)^2*m.derivative)*CharTwo.two_eq_zero (R:=K[X])
 rw[id,ea,eb,net,ok.m1,ok.m2]
 unfold delta Mi
 ring
theorem dcore (v:p.Reduced) (z y:K):
  j.A*v.t^2*(f.H*j.h y*p.r z*p.ofs z y).derivative+
  f.H*p.g*(v.pc z y*j.A).derivative=p.q0*v.pc z y:=by
 have e:f.H*p.g*v.pc z y=v.t^2*(f.H*j.h y*p.r z*p.ofs z y):=by
  unfold pc
  linear_combination f.H*j.h y*p.r z*v.t*v.gu z y
 have d:=congrArg derivative e
 rw[derivative_mul (f:=v.t^2),uc9,zero_mul,zero_add] at d
 rw[mul_assoc j.A (v.t^2),<-d,q0]
 simp only[derivative_mul]
 linear_combination j.A*f.H*p.g*(v.pc z y).derivative*CharTwo.two_eq_zero (R:=K[X])
theorem motion {y:K} (hy:y∈u.V):
  j.h u.z^2*p.r u.z^4*v.t^2*net p w y+
  p.xh u.z*p.xh y*p.r y^2*v.t^2*net p w u.z+
  j.h u.z^2*p.r u.z^2*p.r y^2*p.q0*v.pc u.z y=0:=by
 have a:=u.ce y hy
 obtain ⟨s⟩:=u.strip y hy
 have b:=p.cg_eq w _ _ s u.hz (u.good y hy) (u.same y hy) (u.flat y hy)
 unfold cE xh at a
 unfold cG xh at b
 unfold net xh
 linear_combination j.A*v.t^2*b+f.H*p.g*p.r u.z^2*p.r y^2*a-
  j.h u.z^2*p.r u.z^2*p.r y^2*dcore v u.z y
theorem move_plane {D₀:ubN} {σ₀:ubh D₀} (a:Agree w u.z σ₀)
  {y:K} (hy:y∈u.V) {σ:ubh D} (b:Agree w y σ):
  delta σ₀*(p.r u.z*v.t*σ.R+delta σ*v.u u.z y)=delta σ*p.r y*v.t*σ₀.R:=by
 have A:=cramer p u.hz.mem a
 have B:=cramer p (u.good y hy).mem b
 have eq:=u.motion hy
 unfold xh pc at eq
 have m:=j.hn u.z u.hz.mem
 have n:=j.hn y (u.good y hy).mem
 have unit:=mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
  (pow_ne_zero 2 m) (pow_ne_zero 3 u.hz.rn)) n) (pow_ne_zero 2 (u.good y hy).rn)) v.tn) p.qn
 apply mul_left_cancel₀ unit
 linear_combination delta σ*delta σ₀*eq-
  j.h u.z^2*p.r u.z^4*v.t^2*delta σ₀*B-
  (j.h u.z*p.r u.z)*(j.h y*p.r y)*p.r y^2*v.t^2*delta σ*A-
  j.h u.z^2*p.r u.z^3*j.h y*p.r y^3*v.t^2*p.q0*delta σ*σ₀.R*CharTwo.two_eq_zero (R:=K[X])
end
section
theorem form_scale (p:j.Pencil) (y:K) (b c d:K[X]):
  p.form y (d*b) (d*c)=d^4*p.form y b c:=by unfold form;ring
theorem form_ph (p:j.Pencil) {σ:ubh D} {y:K} (hy:y∈S) (b:Agree w y σ):
  ph σ=j.h y*p.form y σ.R (delta σ):=by
 rw[ph,polyF,<-b.a,<-b.b,<-b.c,j.ea _ hy,p.br _ hy,
  show f.c y=j.h y*j.Pz y from j.ec y hy,form]
 ring
theorem move_ph {D₀:ubN} {σ₀:ubh D₀} (a:Agree w u.z σ₀)
  {y:K} (hy:y∈u.V) {σ:ubh D} (b:Agree w y σ):
  (delta σ₀*p.r u.z*v.t)^4*ph σ=
   (p.r y*v.t*delta σ)^4*(j.h y*p.form u.z σ₀.R (delta σ₀)):=by
 have pm:=u.move_plane a hy b
 have v0:=v.form_pull u.z y (delta σ*σ₀.R) (delta σ*delta σ₀)
 have ex:p.r y*v.t*(delta σ*σ₀.R)+v.u u.z y*(delta σ*delta σ₀)=
   (delta σ₀*p.r u.z*v.t)*σ.R:=by
  linear_combination -pm+v.u u.z y*delta σ*delta σ₀*CharTwo.two_eq_zero (R:=K[X])
 rw[ex,show p.r u.z*v.t*(delta σ*delta σ₀)=delta σ₀*p.r u.z*v.t*delta σ by ring,
   form_scale,form_scale] at v0
 rw[form_ph p (u.good y hy).mem b]
 linear_combination j.h y*v0
theorem ph_op (σ:ubh D) (κ:K[X]) (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative):
  op (D.gj 2) κ (Ndom*ph σ)=delta σ^2*OpSite σ κ:=by
 have e:Ndom*ph σ=σ.R^4*(D.gj 2*Ndom)+
   delta σ^2*(Ndom*(D.gj 1*σ.R^2+D.gj 0*(delta σ)^2)):=by
  unfold ph polyF;ring
 have dh:hasseDeriv 2 (delta σ^2)=0:=by
  rw[ulk,show (delta σ).derivative=0 from uif _]
  simp
 rw[e,op_add,ukk _ _ _ _ (ufG _) (uku _),
   ukk _ _ _ _ (uc9 _) dh,op_aM _ _ _ mh,mul_zero,zero_add]
 rfl
end
section
theorem op_power (t A κ M:K[X]):op (t^4*A) κ M=t^8*op A κ M:=by
 unfold op
 simp only[unR,derivative_mul,ufG,uku]
 ring
end
section
theorem g_dvd (v:p.Reduced):v.t^2∣p.g:=by
 apply (show IsCoprime (v.t^2) (v.V^2) from v.cop.pow).dvd_of_dvd_mul_right
 exact ⟨j.P,v.tp.symm⟩
end
section
structure Head (p:j.Pencil) (z:K) (k:ℕ):Prop where
 mid:f.H.natDegree+p.g.natDegree+2*(p.r z).natDegree<= j.A.natDegree+2*wY+2*k+1
 low:(j.Pz z).natDegree<= j.A.natDegree+4*wY+2*k+1
end
section
end
end Equiv
end Reduced
end Pencil
end LinearJet
end
end ubr
end
section
open ucb ucZ ucK ubw
open ucD
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace T47
open Matrix
theorem solve {n:ℕ} (a b p:Fin n-> K[X]) (t:K[X])
  (cop:∀i j,i≠j->IsCoprime t (a j*b i-a i*b j))
  (h:∀i,t∣(projVandermonde a b i ⬝ᵥ p)) (j:Fin n):t∣p j:=by
 let M:=projVandermonde a b
 have d:IsCoprime t M.det:=by
  rw[show M=projVandermonde a b from rfl,det_projVandermonde]
  exact IsCoprime.prod_right (fun i _=>IsCoprime.prod_right
   (fun j hj=>cop i j (ne_of_lt (Finset.mem_Ioi.mp hj))))
 choose c e using h
 have v:M *ᵥ p=t • c:=funext e
 have w:=congrArg (fun r=>M.adjugate *ᵥ r) v
 rw[Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,
  Matrix.one_mulVec,Matrix.mulVec_smul] at w
 exact d.dvd_of_dvd_mul_left ⟨_,congrFun w j⟩
def row (t A B c M₁ M₂:K[X]):Fin 7-> K[X]:=
 ![0,t^4*(t.derivative*c),t^4*M₁,t^4*(t.derivative*B),t^2*M₂,t^4*(t.derivative*A),0]
theorem divis (D:ubN) (t A B:K[X]) (a b:Fin 7-> K[X]) (i:Fin 7)
  (pa:D.gj 2=t^4*A) (pb:D.gj 1=t^2*B) (graph:liftC D (a i) (b i*t)=0):
  t^5∣(projVandermonde a b i ⬝ᵥ row t A B (D.gj 0) (Mi D 1) (Mi D 2)):=by
 have e:(projVandermonde a b i ⬝ᵥ row t A B (D.gj 0) (Mi D 1) (Mi D 2)) =
   t^4*(t.derivative*D.gj 0)*(a i)*(b i)^5+t^4*Mi D 1*(a i)^2*(b i)^4+
   t^4*(t.derivative*B)*(a i)^3*(b i)^3+t^2*Mi D 2*(a i)^4*(b i)^2+
   t^4*(t.derivative*A)*(a i)^5*(b i):=by
  norm_num[row,dotProduct,Fin.sum_univ_succ,projVandermonde_apply,Fin.rev]
  <;> ring
 rw[e]
 refine ⟨-(Mi D 0*(b i)^6*t+(D.gj 0).derivative*a i*(b i)^5+
  B.derivative*(a i)^3*(b i)^3+A.derivative*(a i)^5*b i+
  ((a i).derivative*b i+a i*(b i).derivative)*(A*(a i)^4+B*(a i)^2*(b i)^2+D.gj 0*(b i)^4)),?_⟩
 simp only[liftC,liftF,liftH,pa,pb,derivative_mul,ufG,uc9] at graph
 linear_combination graph
end T47
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
theorem ncomp (hq:q=1\/q=2) (rt:IsCoprime (p.r u.z) v.t) {a b:K} (ne:a≠b):
  IsCoprime v.t (u.numer a*p.r b-u.numer b*p.r a):=by
 have ee:u.numer a*p.r b-u.numer b*p.r a=p.r u.z*u.det47 a b:=by
  apply mul_right_cancel₀ v.tn
  rw[sub_eq_add_neg,CharTwo.neg_eq,add_mul,mul_assoc,mul_assoc]
  exact (u.detspec a b).trans (by unfold denom;ring)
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
 have e:u.det47 a b=(C (a^q)+C (b^q))*v.V+v.t*(w.P a*p.r b+w.P b*p.r a):=by
  unfold det47 denom
  change _+((C (a^q)+C (b^q))*v.V)=_
  ring
 rw[e]
 exact (c.mul_right v.cop).add_mul_left_right _
theorem uAXl (x:Pin f w g P Az) (hq:q=1\/q=2) (rt:IsCoprime (p.r u.z) v.t):
  v.t^3∣w.M2 u.z/\v.t∣w.M1 u.z/\∃A B:K[X],f.a u.z=v.t^4*A/\f.H*f.b u.z=v.t^2*B /\
   v.t∣v.t.derivative*A/\v.t∣v.t.derivative*B/\v.t∣v.t.derivative*f.c u.z:=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨A,pa⟩:v.t^4∣f.a u.z:=by rw[j.ea _ u.hz.mem];exact dvd_mul_of_dvd_right v.at4 _
 obtain ⟨B,pb⟩:v.t^2∣f.H*f.b u.z:=by
  rw[p.br _ u.hz.mem]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (g_dvd v) _) _) _
 have l:7<= u.V.card:=le_trans (by decide) u.size
 let e:Fin 7 ↪ ↥u.V:=(Fin.castLEEmb l).trans (Fintype.equivFinOfCardEq (Fintype.card_coe u.V)).symm.toEmbedding
 let z:=fun l:Fin 7=>(e l).val
 let m:=fun l:Fin 7=>u.numer (z l)
 let n:=fun l:Fin 7=>p.r (z l)
 have cop (i l:Fin 7) (h:i≠l):IsCoprime (v.t^5) (m l*n i-m i*n l):=by
  exact (u.ncomp hq rt (fun w=>h (e.injective (Subtype.ext w.symm)))).pow_left
 have ok (i:Fin 7):=T47.divis d.D v.t A B m n i
  ((x.a u.z u.hz.mem).symm.trans pa) ((x.b u.z u.hz.mem).symm.trans pb)
  ((x.cform p u.z u.hz.mem _ _).symm.trans (u.imagecon x (e i).property))
 have sols:=T47.solve m n _ _ cop ok
 have one (R:K[X]) (h:v.t^5∣v.t^4*R):v.t∣R:=
  (mul_dvd_mul_iff_left (pow_ne_zero 4 v.tn)).mp (by rwa [<-pow_succ])
 refine ⟨?_,?_,A,B,pa,pb,one _ (sols 5),one _ (sols 3),?_⟩
 .rw[x.m2 u.z u.hz.mem]
  exact (mul_dvd_mul_iff_left (pow_ne_zero 2 v.tn)).mp (by rw[<-pow_add];exact sols 4)
 .rw[x.m1 u.z u.hz.mem]
  exact one _ (sols 2)
 .rw[x.c u.z u.hz.mem]
  exact one _ (sols 1)
end LinearJet.Pencil.Reduced.Equiv
namespace upD
theorem thole (D:ubN) (i:I) (hk:2<= D.k i) (t:K[X])
  (m1:t∣Mi D 1) (m2:t^3∣Mi D 2)
  (pa:t^4∣D.gj 2) (pb:t^2∣D.gj 1)
  (pr:∃W:K[X],(liftC D W 1).eval (BinaryIRSProfile.domain i)≠0)
  (zero:t.eval (BinaryIRSProfile.domain i)=0):False:=by
 let a:=BinaryIRSProfile.domain i
 let π:=X-C a
 have dt:π∣t:=dvd_iff_isRoot.mpr zero
 have da:π^2∣D.gj 2:=(pow_dvd_pow_of_dvd dt 2).trans ((pow_dvd_pow _ (by decide:2<=4)).trans pa)
 have db:π^2∣D.gj 1:=(pow_dvd_pow_of_dvd dt 2).trans pb
 have j:=uAhb D i hk (C (D.y i)) eval_C
 have dc:π^2∣D.gj 0:=by
  have r:=(pow_dvd_pow π (by decide:2<=3)).trans j.1
  exact (dvd_add_left (dvd_mul_of_dvd_left da _)).mp
   ((dvd_add_left (dvd_mul_of_dvd_left db _)).mp r)
 have van (B:K[X]) (h:π^2∣B):B.eval a=0/\B.derivative.eval a=0:=by
  obtain ⟨R,eq⟩:=h
  rw[eq,derivative_mul,uc9]
  simp[π]
 have i1:(Mi D 1).eval a=0:=dvd_iff_isRoot.mp (dt.trans m1)
 have i2:(Mi D 2).eval a=0:=dvd_iff_isRoot.mp (dt.trans ((dvd_pow_self _ (by decide:3≠0)).trans m2))
 have s (W:K[X]):(liftC D W 1).eval a=(Mi D 0).eval a:=by
  simp only[liftC,liftH,liftF,eval_add,eval_mul,eval_pow,eval_one,
   (van _ da).1,(van _ db).1,(van _ dc).1,(van _ da).2,(van _ db).2,(van _ dc).2,i1,i2]
  ring
 obtain ⟨B,h⟩:=pr
 apply h
 rw[s,<-s (C (D.y i))]
 exact (characterize D i _).mp (receiver D i (by omega)) _ eval_C
end upD
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
theorem uAmk (x:Pin f w g P Az) (hq:q=1\/q=2) (i:I) (hk:2<= g.k i)
  (rt:IsCoprime (p.r u.z) v.t):v.t.eval (BinaryIRSProfile.domain i)≠0:=by
 obtain ⟨m2,m1,A,B,pa,pb,_⟩:=u.uAXl x hq rt
 rw[x.m1 u.z u.hz.mem] at m1
 rw[x.m2 u.z u.hz.mem] at m2
 let d:=x.d u.z u.hz.mem
 exact upD.thole d.D i (by rw[d.orders];exact hk) _ m1 m2
  ⟨A,(x.a u.z u.hz.mem).symm.trans pa⟩ ⟨B,(x.b u.z u.hz.mem).symm.trans pb⟩
  (upD.witness d i u.V (le_trans (by decide) u.size))
end LinearJet.Pencil.Reduced.Equiv
end
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube
open Polynomial ubY ucB ubQ ubQ.ub2
open ubQ.ub2.ubr ucP udk
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "ext" => extend (algebraMap K L)
local notation "ii" => algebraMap K L
private theorem meven (x:L) {p:K[X]} (f:p.derivative=0):v4 ii x p%2=0:=by
 by_cases z:p=0
 .simp[v4,mult,z]
 obtain ⟨a,e⟩:=(uiP _).mp f
 have n:a≠0:=by intro u;simp[e,u] at z
 rw[e,vpow ii x n]
 norm_num
theorem uA8x (D:ubN) (x:L) (i:Fin 3):ord x (ext (planeMap (Mi D i)))%2=0:=by
 rw[ucj]
 exact meven x (p:=Mi D i) (uif _)
private theorem paid (x:L) {t a:K[X]} (tn:t≠0) (an:a≠0) (h:t∣t.derivative*a):
  v4 ii x t %2<= v4 ii x a:=by
 by_cases ev:v4 ii x t%2=0
 .rw[ev];exact vnn ii x a
 have nd:t.derivative≠0:=fun v=>ev (meven x v)
 have lo:0< v4 ii x t:=by have:=vnn ii x t;omega
 have nz:((t.map ii).rootMultiplicity x:L)≠0:=by
  rw[Ne,CharP.cast_eq_zero_iff L 2]
  unfold v4 mult at ev
  omega
 have hi:=derivative_rootMultiplicity_of_root_of_mem_nonZeroDivisors
  (p:=t.map ii) (t:=x) ((vroot ii x tn).mp lo) (mem_nonZeroDivisors_of_ne_zero nz)
 have pay:=vdvd ii x (mul_ne_zero nd an) h
 rw[vmul ii x nd an] at pay
 unfold v4 mult at pay ev lo ⊢
 rw[<-derivative_map] at pay
 omega
theorem tval47 (x:L) {t a b c m2 m1:K[X]} (tn:t≠0) (an:a≠0) (bn:b≠0)
  (m2ev:ord x (ext (planeMap m2))%2=0) (m1ev:ord x (ext (planeMap m1))%2=0)
  (charges:t^3∣m2/\t∣m1/\∃A B:K[X],a=t^4*A/\b=t^2*B/\t∣t.derivative*A /\
   t∣t.derivative*B/\t∣t.derivative*c):
  let d:=ord x (ext (planeMap t))
  4*d+d%2<= ord x (ext (planeMap a))/\2*d+d%2<= ord x (ext (planeMap b)) /\
   (c=0\/d%2<= ord x (ext (planeMap c)))/\(m2=0\/3*d+d%2<= ord x (ext (planeMap m2))) /\
   (m1=0\/d+d%2<= ord x (ext (planeMap m1))):=by
 have o (a:K[X]):ord x (ext (planeMap a))=v4 ii x a:=ucj x a
 simp only[o] at m2ev m1ev ⊢
 obtain ⟨d2,d1,A,B,rfl,rfl,ha,hb,hc⟩:=charges
 have nA:=right_ne_zero_of_mul an
 have nB:=right_ne_zero_of_mul bn
 rw[vmul ii x (pow_ne_zero 4 tn) nA,vmul ii x (pow_ne_zero 2 tn) nB,vpow ii x tn,vpow ii x tn]
 norm_num
 refine ⟨by have:=paid x tn nA ha;omega,by have:=paid x tn nB hb;omega,?_,?_,?_⟩
 .exact or_iff_not_imp_left.mpr fun n=>paid x tn n hc
 .apply or_iff_not_imp_left.mpr
  intro n
  have e:=vdvd ii x n d2
  rw[vpow ii x tn] at e
  norm_num at e
  omega
 .apply or_iff_not_imp_left.mpr
  intro n
  have e:=vdvd ii x n d1
  omega
end ProximityPrize.SubmissionBinaryLower.ube
end
end UnitPackOfFourthTVal47
