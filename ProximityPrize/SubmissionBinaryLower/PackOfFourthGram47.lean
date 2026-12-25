import ProximityPrize.SubmissionBinaryLower.NativeJetProtocol6407
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthLinearEquiv47
set_option linter.all false


set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
variable {L:Type*} [Field L] [CharP L 2]
namespace Deck
section
noncomputable def tip (y:L) (a:ℕ) (U:Finset L) (b:ℕ) (ha:10000≤ a∧5∣a) (hb:10000≤ b∧5∣b):Deck L where
 keys:=insert [y] (U.image (fun z=>[y,z]))
 wt:=fun k => if k=[y] then a else b
 pos:=by
  intro k hk
  rcases Finset.mem_insert.mp hk with rfl | hk
  ·simp
  ·obtain ⟨z,_,rfl⟩:=Finset.mem_image.mp hk
   simp
 unit:=by
  intro k _
  split_ifs
  ·exact ha
  ·exact hb
variable (y:L) (a:ℕ) (U:Finset L) (b:ℕ) (ha:10000≤ a∧5∣a) (hb:10000≤ b∧5∣b)
theorem tip_cost:(tip y a U b ha hb).cost≤a^2+U.card*b^2:=by
 let V:=U.image fun z=>[y,z]
 have no:[y]∉V:=by simp[V]
 change (∑k∈insert [y] V,(if k=[y] then a else b)^2)≤_
 rw[Finset.sum_insert no,if_pos rfl]
 apply Nat.add_le_add_left
 have f:(∑k∈V,(if k=[y] then a else b)^2)=∑_k∈V,b^2:=by
  exact Finset.sum_congr rfl fun k hk=>by rw[if_neg (by rintro rfl;exact no hk)]
 rw[f,Finset.sum_const,smul_eq_mul]
 exact Nat.mul_le_mul_right _ Finset.card_image_le
theorem tip_earn (P:L[X]) :
  (tip y a U b ha hb).reward P =
   (if P.eval 0=y then a else 0)+(if P.eval 0=y∧P.coeff 1∈U then b else 0) ∧
  (tip y a U b ha hb).count P≤2:=by
 have first:keyMatches [y] P↔P.eval 0=y:=by
  simp[keyMatches,coeff_zero_eq_eval_zero]
 let V:=U.image fun z=>[y,z]
 have no:[y]∉V:=by simp[V]
 have second:V.filter (fun k=>keyMatches k P)=if P.eval 0=y∧P.coeff 1∈U then {[y,P.coeff 1]} else ∅:=by
  have H (z:L):keyMatches [y,z] P↔P.eval 0=y∧P.coeff 1=z:=by
   rw[matches_cons]
   simp only[keyMatches,List.length_singleton,Fin.forall_fin_one,Fin.val_zero,
    sectionTail_coeff,zero_add]
   simp[eq_comm]
  ext k
  rw[Finset.mem_filter]
  constructor
  ·rintro ⟨hk,matchk⟩
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hk
   obtain ⟨eq,rfl⟩:=(H _).mp matchk
   rw[if_pos ⟨eq,hz⟩]
   exact Finset.mem_singleton_self _
  ·split_ifs with h
   ·intro hk
    obtain rfl:=Finset.mem_singleton.mp hk
    exact ⟨Finset.mem_image_of_mem _ h.2,(H _).mpr ⟨h.1,rfl⟩⟩
   ·simp
 constructor
 ·change (∑k∈insert [y] V,if keyMatches k P then (if k=[y] then a else b) else 0)=_
  rw[Finset.sum_insert no,first,if_pos rfl,←Finset.sum_filter,second]
  split_ifs<;>simp
 ·change (∑k∈insert [y] V,if keyMatches k P then 1 else 0)≤_
  rw[Finset.sum_insert no,←Finset.sum_filter,second]
  split_ifs<;>simp
end
section
theorem raw_sum {E:List (Event L)} (d:Deck L)
  (distinct:E.Pairwise (fun x y=>x.1≠y.1)) (key:∀k,k∈d.keys↔∃ n,(k,n)∈E)
  (wt:∀e∈E,d.wt e.1=10000*e.2) (F:List L → ℕ → ℕ) :
  (∑k∈d.keys,F k (d.wt k))=(E.map (fun e => F e.1 (10000*e.2))).sum:=by
 have eq:d.keys=(E.map Prod.fst).toFinset:=by
  ext k
  rw[key,List.mem_toFinset,List.mem_map]
  constructor
  ·rintro ⟨n,h⟩
   exact ⟨(k,n),h,rfl⟩
  ·rintro ⟨⟨j,n⟩,h,rfl⟩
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
  (first:∀e∈E.entries,e.1=[y]→ e.2≤ m)
  (second:(E.entries.map (fun e => if e.1.length=2∧e.1.head?=some y then e.2 else 0)).sum≤ m)
  (d:Deck L) (cost:d.cost=10000^2*eventCost E.entries)
  (key:∀k,k∈d.keys↔∃ n,(k,n)∈E.entries)
  (wt:∀e∈E.entries,d.wt e.1=10000*e.2)
  (a:ℕ) (U:Finset L) (b:ℕ) (ha:10000≤ a∧5∣a) (hb:10000≤ b∧5∣b)
  (rich:m=2 → 3≤ U.card → 2*b≤ a∧∀z∈U,∃P:L[X],
    P.eval 0=y∧P.coeff 1=z∧d.reward P≤2*10000) :
  (d.overlay (tip y a U b ha hb)).cost≤10000^2*eventCost E.entries+
   (a^2+U.card*b^2+2*(10000*m*a+(if U=∅∨m=2∧3≤ U.card then 0 else 10000*m*b))):=by
 let V:=U.image fun z=>[y,z]
 have no:[y]∉V:=by simp[V]
 let F (k:List L):=if k∈d.keys then d.wt k*(if k=[y] then a else b) else 0
 have F1:F [y]≤10000*m*a:=by
  simp only[F,if_pos rfl]
  split_ifs with h
  ·obtain ⟨n,hn⟩:=(key _).mp h
   rw[wt ([y],n) hn]
   exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (first _ hn rfl))
  ·exact Nat.zero_le _
 have F2:(∑k∈V,F k)≤(if U=∅ then 0 else 10000*m*b):=by
  split_ifs with hu
  ·simp[V,hu]
  let G (k:List L) (j:ℕ):=if k.length=2∧k.head?=some y then j*b else 0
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
    10000*(es.map (fun e => if e.1.length=2∧e.1.head?=some y then e.2 else 0)).sum*b:=by
   induction es with
   | nil => simp
   | cons e l ih =>
    rw[List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih]
    unfold G
    split_ifs<;>ring
  rw[eq]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ second)
 rw[overlay_cost,cost]
 have h:=tip_cost y a U b ha hb
 rw[add_assoc]
 apply Nat.add_le_add_left
 apply Nat.add_le_add h
 apply Nat.mul_le_mul_left
 change (∑k∈insert [y] V,F k)≤_
 rw[Finset.sum_insert no]
 by_cases c:m=2∧3≤ U.card
 ·rw[if_pos (Or.inr c),c.1,add_zero]
  obtain ⟨hb2,contact⟩:=rich c.1 c.2
  have ne:U≠∅:=Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega))
  rw[if_neg ne,c.1] at F2
  have alt:F [y]≤10000*a∨[y]∈d.keys∧2*10000≤ d.wt [y]:=by
   by_cases k:[y]∈d.keys
   ·obtain ⟨n,hn⟩:=(key _).mp k
    have ew:d.wt [y]=10000*n:=wt _ hn
    by_cases small:n≤1
    ·left
     simp only[F,if_pos rfl,if_pos k,ew]
     exact Nat.mul_le_mul_right _ (by omega)
    ·exact Or.inr ⟨k,by omega⟩
   ·exact Or.inl (by simp[F,k])
  rcases alt with few|⟨k,kd⟩
  ·omega
  ·have hzero:(∑k∈V,F k)=0:=by
    apply Finset.sum_eq_zero
    intro u hu
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hu
    obtain ⟨P,py,pz,pr⟩:=contact z hz
    by_cases l:[y,z]∈d.keys
    ·have sub:({[y],[y,z]}:Finset (List L))⊆d.keys:=by
      intro a ha
      simp only[Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl<;>assumption
     have h:keyMatches [y] P:=by simp[keyMatches,coeff_zero_eq_eval_zero,py]
     have g:keyMatches [y,z] P:=by
      rw[matches_cons]
      simp only[keyMatches,List.length_singleton,Fin.forall_fin_one,Fin.val_zero,sectionTail_coeff,zero_add]
      simp[py,pz]
     unfold reward at pr
     have cap:=(Finset.sum_le_sum_of_subset sub).trans pr
     rw[Finset.sum_insert (by simp),Finset.sum_singleton,if_pos h,if_pos g] at cap
     have b:=d.unit _ l
     omega
    ·simp[F,l]
   rw[hzero,add_zero]
   exact c.1 ▸ F1
 ·simpa only [c,or_false] using Nat.add_le_add F1 F2
end
end Deck
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
variable {L:Type*} [Field L] [CharP L 2]
theorem low_boost47 [Infinite L] {r:L[X]} (E:ChartEvents r 0) (y:L) (k m:ℕ)
  (low:k≤1) (shape:m=2*k-1∨m=2*k)
  (first:∀e∈E.entries,e.1=[y]→ e.2≤ m)
  (second:(E.entries.map (fun e => if e.1.length=2∧e.1.head?=some y then e.2 else 0)).sum≤ m)
  (U:Finset L) (size:U.card≤ m+1)
  (other:¬(m=2∧U.card=2))
  (rich:m=2 → 3≤ U.card → ∀z∈U,∃P:L[X],
    P.eval 0=y∧P.coeff 1=z∧eventReward E.entries P≤2) :
  ∃ d:Deck L,d.cost≤10000^2*eventCost E.entries+(if k=0 then 40500^2/2 else 2450250000) ∧
  [y]∈d.keys∧20250≤d.wt [y] ∧
  ∀ P:L[X],(m≠1 → P.eval 0=y→ P.coeff 1∈U) →
   10000*eventReward E.entries P+(if P.eval 0=y then 40500 else 0)≤ d.reward P∧d.count P≤eventReward E.entries P+2:=by
 obtain ⟨d,c,rwds,keys,wts⟩:=raw_deck47 E.entries E.distinct E.positive E.nonemptyKey
 let a:=if m=1 then 40500 else if U.card≤1 then 20250 else 27000
 let b:=if U.card≤1 then 20250 else 13500
 let V:=if m=1 then ∅ else U
 have ha:10000≤ a∧5∣a:=by unfold a;split_ifs<;>exact ⟨by decide,by decide⟩
 have hb:10000≤ b∧5∣b:=by unfold b;split_ifs<;>exact ⟨by decide,by decide⟩
 refine ⟨d.overlay (Deck.tip y a V b ha hb),?_,Finset.mem_union.mpr (Or.inr (Finset.mem_insert_self _ _)),?_,?_⟩
 ·have hx:m=2 → 3≤ V.card → 2*b≤ a∧∀z∈V,∃P:L[X],
    P.eval 0=y∧P.coeff 1=z∧d.reward P≤2*10000:=by
   intro mm q
   have vu:V=U:=by simp[V,mm]
   rw[vu] at q ⊢
   refine ⟨by simp[a,b,mm,show ¬ U.card≤1 by omega],?_⟩
   intro z hz
   obtain ⟨P,py,pz,pr⟩:=rich mm q z hz
   exact ⟨P,py,pz,by rw[(rwds P).1];omega⟩
  refine (Deck.tip_spend E y m first second d c keys wts a V b ha hb hx).trans ?_
  apply Nat.add_le_add_left
  have choices:(k=0∧m=0)∨(k=1∧m=1)∨(k=1∧m=2):=by omega
  rcases choices with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
   norm_num[V,a,b]<;>(try split_ifs)<;>omega
 ·simp only[Deck.overlay,Deck.tip,Finset.mem_insert,true_or,↓reduceIte]
  unfold a;split_ifs<;>omega
 ·intro P sl
  have z:=Deck.tip_earn y a V b ha hb P
  obtain ⟨earn,count⟩:=rwds P
  refine ⟨?_,(Deck.overlay_count _ _ _).trans (Nat.add_le_add count z.2)⟩
  rw[Deck.overlay_reward,earn,z.1]
  apply Nat.add_le_add_left
  by_cases h:P.eval 0=y
  ·by_cases j:m=1
   ·simp[a,j,h]
   ·have mem:P.coeff 1∈V:=by simpa [V,j] using sl j h
    simp only[h,mem,true_and,if_true]
    unfold a b
    split_ifs<;>omega
  ·simp[h]
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2] [Infinite L]
private theorem sum_map_flatMap {A B:Type*} (L:List A) (f:A→ List B) (g:B→ℕ) :
  ((L.flatMap f).map g).sum=(L.map (fun a => ((f a).map g).sum)).sum:=by
 induction L with
 | nil => rfl
 | cons x xs ih => simp[List.flatMap_cons,List.map_append,List.sum_append,ih]
private noncomputable def pair47 (y:L) (e:Event L):ℕ :=
 if e.1.length=2∧e.1.head?=some y then e.2 else 0
private theorem sec47 {B:ℕ} (y:L) (m:ℕ) (T:List (JetTree L[X] B))
  (ok:∀ t∈T,t.admissible (evalRingHom 0:L[X]→+*L))
  (unique:T.Pairwise (fun t u => t.center.eval 0≠u.center.eval 0))
  (bounded:∀t∈T,t.center.eval 0=y → t.mass≤ m) :
  ((T.flatMap JetTree.entries).map (pair47 y)).sum≤ m:=by
 classical
 have none (t:JetTree L[X] B) (h:t.center.eval 0≠y) :
   (t.entries.map (pair47 y)).sum=0:=by
  have z:t.entries.map (pair47 y)=t.entries.map (fun _=>0):=by
   apply List.map_congr_left
   intro e he
   obtain ⟨r,er⟩:=t.entries_head _ he
   simp[pair47,er,h]
  simp[z]
 rw[sum_map_flatMap]
 induction T with
 | nil => simp
 | cons t T ih =>
  rw[List.pairwise_cons] at unique
  rw[List.map_cons,List.sum_cons]
  by_cases h:t.center.eval 0=y
  ·have z:T.map (fun a => (a.entries.map (pair47 y)).sum)=T.map (fun _ => 0):=by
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
  ·rw[none t h,zero_add]
   exact ih (fun a ha => ok a (List.mem_cons_of_mem _ ha)) unique.2
    (fun a ha => bounded a (List.mem_cons_of_mem _ ha))
private theorem joinShift47 (x y:L) (p:BiPoly L) :
  shiftBi 0 y (shiftBi x 0 p)=shiftBi x y p:=by
 have e:compRingHom (C (0:L)+X)=RingHom.id (L[X]):=by
  apply RingHom.ext
  intro q
  change q.comp (C (0:L)+X)=q
  simp
 unfold shiftBi
 rw[e,Polynomial.map_id]
 simp
private theorem low_rec47 (B:ℕ) (p q:BiPoly L) (d e:ℕ)
  (dp:0< d) (ep:0< e) (pd:p.natDegree≤ d) (qd:q.natDegree≤ e)
  (pn:p≠0) (qn:q≠0) (prim:residue p≠0∨residue q≠0) :
  ∀ (y:L) (m:ℕ),(¬OrdinaryOrder (shiftBi 0 y p) (m+1)∨¬OrdinaryOrder (shiftBi 0 y q) (m+1)) →
  ∃ R:LocalReceipt B p q d e,(∀e∈R.events,e.1.head?=some y→ e.2≤ m) ∧
   (R.events.map (pair47 y)).sum≤ m:=by
 obtain ⟨cap,hcap,Er,spend⟩:=extract_local_budget_roots B p q d e dp ep pd qd pn qn prim
 let E:=Er.core
 let events:=E.trees.flatMap JetTree.entries
 intro y m higher
 have bound:∀ t∈E.trees,t.center.eval 0=y → t.mass≤ m:=by
  intro t ht ey
  obtain ⟨y',cy,op,oq,_⟩:=Er.exactRoots t ht
  rw[cy,eval_C] at ey
  subst y'
  by_contra! h
  exact higher.elim (fun a => a (ordinaryOrder_mono _ h op)) (fun b => b (ordinaryOrder_mono _ h oq))
 refine ⟨⟨events,forest_entries_distinct E.trees E.admissible E.distinct,?_,?_,?_,?_,?_⟩,?_,?_⟩
 ·intro x mem
  obtain ⟨t,ht,xt⟩:=List.mem_flatMap.mp mem
  exact t.entries_pos (E.admissible t ht) x xt
 ·intro x mem
  obtain ⟨t,_,xt⟩:=List.mem_flatMap.mp mem
  exact t.entries_nonempty_key x xt
 ·unfold eventCost
  rw[sum_map_flatMap]
  have eq:(E.trees.map (fun t => (t.entries.map (fun e => e.2^2)).sum))=
    E.trees.map JetTree.squareMass:=by
   apply List.map_congr_left
   intro c _
   exact c.entries_squareMass
  rw[eq]
  exact spend
 ·intro s sn le
  unfold eventReward
  rw[sum_map_flatMap]
  have eq:(E.trees.map (fun t => (t.entries.map (fun e => if keyMatches e.1 s then e.2 else 0)).sum))=
    E.trees.map (fun t => t.reward s):=by
   apply List.map_congr_left
   intro c _
   exact c.entries_reward s
  rw[eq]
  exact E.earns s sn le
 ·intro j hj
  obtain ⟨tree,ht,he⟩:=List.mem_flatMap.mp hj
  have tm:tree.mass≤(E.trees.map JetTree.mass).sum:=by
   apply List.le_sum_of_mem
   exact List.mem_map.mpr ⟨tree,ht,rfl⟩
  exact (tree.entries_weight_le (E.admissible tree ht) j he).trans
   (tm.trans (E.mass.trans hcap))
 ·intro e he first
  obtain ⟨t,ht,et⟩:=List.mem_flatMap.mp he
  obtain ⟨r,er⟩:=t.entries_head e et
  exact (t.entries_weight_le (E.admissible t ht) e et).trans
   (bound t ht (by simpa [er] using first))
 ·exact sec47 y m E.trees E.admissible E.distinct bound
private theorem resultant_swappedLow47 (f h:BiPoly L):resultant h f 4 5=resultant f h 5 4:=by
 simpa only [show (-1:L[X])^(4*5:ℕ)=1 by norm_num,one_mul] using
  (resultant_comm h f 4 5)
private theorem nonzero_of_resultantLow47 (f h:BiPoly L) (hz:resultant f h 5 4≠0) :
  f≠0∧h≠0:=by
 constructor
 ·intro e
  apply hz
  rw[e,resultant_zero_left]
  simp
 ·intro e
  apply hz
  rw[e,resultant_zero_right]
  simp
theorem rootMultiplicity_taylorLow47 (p:L[X]) (x:L) (pn:p≠0) :
  rootMultiplicity 0 (taylor x p)=rootMultiplicity x p:=by
 have tn:taylor x p≠0:=fun z => pn ((taylorEquiv x).injective (by simpa using z))
 have e (m:ℕ):m≤ rootMultiplicity 0 (taylor x p)↔m≤ rootMultiplicity x p:=by
  rw[le_rootMultiplicity_iff tn,le_rootMultiplicity_iff pn,C_0,sub_zero]
  exact taylor_power_dvd _ _ _
 exact le_antisymm ((e _).mp le_rfl) ((e _).mpr le_rfl)
theorem low_chart47 (B:ℕ) (f h:BiPoly L) (x:L)
  (fc:f.natDegree≤5) (hc:h.natDegree=4)
  (prim:residue (shiftBi x 0 f)≠0∨residue (shiftBi x 0 h)≠0) (rn:resultant f h 5 4≠0)
  (y:L) (m:ℕ)
  (hm:¬OrdinaryOrder (shiftBi x y f) (m+1)∨¬OrdinaryOrder (shiftBi x y h) (m+1)) :
  ∃ E:ChartEvents (taylor x (resultant f h 5 4)) 0,
  (∀e∈E.entries,e.1.head?=some y→ e.2≤ m) ∧
  (E.entries.map (fun e => if e.1.length=2∧e.1.head?=some y then e.2 else 0)).sum≤ m∧∀ P:L[X],
   h.eval P≠0 → f.eval P=h.eval P*P.derivative → rootMultiplicity x (h.eval P)≤ B →
   eventReward E.entries (taylor x P)=rootMultiplicity x (h.eval P):=by
 let fₓ:=shiftBi x 0 f
 let hₓ:=shiftBi x 0 h
 have hd:hₓ.natDegree=4:=(shift_degree h x 0).trans hc
 have fd:fₓ.natDegree≤5:=(shift_degree f x 0).le.trans fc
 have en:resultant hₓ fₓ 4 5=taylor x (resultant f h 5 4):=by
  rw[shift_resultant_exact_left h f x 0 4 5 hc fc,resultant_swappedLow47]
  simp[taylor_apply,add_comm]
 have nz:resultant fₓ hₓ 5 4≠0:=by
  rw[←resultant_swappedLow47,en]
  exact fun z => rn ((taylorEquiv x).injective (by simpa using z))
 obtain ⟨fne,hne⟩:=nonzero_of_resultantLow47 _ _ nz
 have hh:h≠0:=(nonzero_of_resultantLow47 _ _ rn).2
 obtain ⟨E,one,two⟩:=low_rec47 B hₓ fₓ 4 5 (by decide) (by decide) hd.le fd hne fne
  prim.symm y m (by unfold hₓ fₓ; rw[joinShift47,joinShift47]; exact hm.symm)
 refine ⟨⟨E.events,E.distinct,E.positive,E.nonemptyKey,?_,by simpa using E.weightUpper⟩,one,two,?_⟩
 ·simpa only [zero_add,←en] using E.spend
 ·intro P hn graph bound
  have he:hₓ.eval (taylor x P)=taylor x (h.eval P):=by
   simpa only [C_0,sub_zero] using shifted_eval P h x 0
  have fe:fₓ.eval (taylor x P)=taylor x (f.eval P):=by
   simpa only [C_0,sub_zero] using shifted_eval P f x 0
  have hn':hₓ.eval (taylor x P)≠0:=by
   rw[he]
   exact fun z => hn ((taylorEquiv x).injective (by simpa using z))
  have eq:fₓ.eval (taylor x P)=hₓ.eval (taylor x P)*(taylor x P).derivative:=by
   rw[he,fe,graph,taylor_mul,taylor_derivative]
  have er:commonEvalOrder hₓ fₓ (taylor x P)=rootMultiplicity x (h.eval P):=by
   rw[graph_reward hₓ fₓ _ _ hn' eq,he]
   exact rootMultiplicity_taylorLow47 _ _ hn
  exact (E.earn _ hn' (by rw[er]; exact bound)).trans er
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2] [Infinite L]
private theorem slope_simple49 (m:ℕ) (f h v w:BiPoly L) (x y:L)
  (dv:blow (shiftBi x y f)=C (X:L[X])^m*v)
  (dw:blow (shiftBi x y h)=C (X:L[X])^m*w)
  (ve:∀ i,i%2=1 → (residue v).coeff i=0)
  (we:∀ i,i%2=1 → (residue w).coeff i=0)
  (primitive:residue v≠0∨residue w≠0) :
  ∃ G:L[X],G≠0∧G.natDegree≤ m+1∧∀ P:L[X],
   P.eval x=y → f.eval P=h.eval P*P.derivative →
   G.eval ((taylor x P).coeff 1)=0 ∧
   (m=2 → 3≤ G.roots.toFinset.card → h.eval P≠0 → rootMultiplicity x (h.eval P)≤ m):=by
 have deriv (a:L[X]) (ha:∀ i,i%2=1→ a.coeff i=0):a.derivative=0:=by
  ext j
  rw[coeff_derivative,coeff_zero]
  by_cases h:(j+1)%2=1
  ·rw[ha _ h,zero_mul]
  ·have hh:((j+1:ℕ):L)=0:=(CharP.cast_eq_zero_iff L 2 (j+1)).mpr (Nat.dvd_of_mod_eq_zero (by omega))
   rw[Nat.cast_add,Nat.cast_one] at hh
   rw[hh,mul_zero]
 let G:=residue v+X*residue w
 have gn:G≠0:=by
  intro z
  have d:=congrArg (derivative (R:=L)) z
  simp[G,deriv _ ve,deriv _ we] at d
  simp[G,d] at z
  exact primitive.elim (fun p=>p z) (fun p=>p d)
 have gd:G.natDegree≤ m+1:=by
  apply (natDegree_add_le _ _).trans
  have u:=reduced_degree_le _ _ _ dv
  have v:=reduced_degree_le _ _ _ dw
  have t:=natDegree_mul_le (p:=(X:L[X])) (q:=residue w)
  rw[natDegree_X] at t
  exact max_le (by omega) (t.trans (by omega))
 refine ⟨G,gn,gd,?_⟩
 ·intro P fit eq
  have candidate:(taylor x P-C y).eval 0=0:=by simp[taylor_eval,fit]
  obtain ⟨U,u⟩:=X_dvd_iff.mpr (by simpa only [coeff_zero_eq_eval_zero] using candidate)
  have q (a b:BiPoly L) (d:blow (shiftBi x y a)=C (X:L[X])^m*b) :
    (X:L[X])^m*b.eval U=taylor x (a.eval P):=by
   have e:(C (X:L[X])*X:BiPoly L).eval U=taylor x P-C y:=by
    rw[eval_mul,eval_C,eval_X]
    exact u.symm
   have t:=congrArg (fun a:BiPoly L => a.eval U) d
   simp only[blow,coe_compRingHom,eval_comp,e,eval_mul,eval_pow,eval_C,shifted_eval] at t
   exact t.symm
  have order:v.eval U=w.eval U*(taylor x P).derivative:=by
   apply mul_left_cancel₀ (pow_ne_zero m X_ne_zero)
   rw[←mul_assoc,q _ _ dv,q _ _ dw,eq,taylor_mul,taylor_derivative]
  have J:=congrArg (eval (0:L)) order
  have der:(taylor x P).derivative.eval 0=(taylor x P).coeff 1:=by
   rw[←coeff_zero_eq_eval_zero,coeff_derivative]
   simp
  rw[eval_residue v U,eval_mul,eval_residue w U,der] at J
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
   rw[eval_residue w U,first]
   intro t
   have q:G.derivative.IsRoot ((taylor x P).coeff 1):=by
    rw[show G.derivative=residue w by simp[G,deriv _ ve,deriv _ we]]
    exact t
   have h:=(one_lt_rootMultiplicity_iff_isRoot gn).mpr ⟨gx,q⟩
   rw[←count_roots] at h
   exact h.not_ge ((Multiset.nodup_iff_count_le_one.mp gr) _)
  have wn:w.eval U≠0:=fun v=>n (by rw[v,eval_zero])
  rw[←rootMultiplicity_taylorLow47 _ _ hn,←q _ _ dw,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) wn)]
  have w0:rootMultiplicity 0 (w.eval U)=0:=rootMultiplicity_eq_zero n
  rw[w0,add_zero,me,pow_two,rootMultiplicity_mul (mul_ne_zero X_ne_zero X_ne_zero)]
  simp[show rootMultiplicity 0 (X:L[X])=1 by simpa using (rootMultiplicity_X_sub_C_self (x:=(0:L)))]
theorem low_slopes47 (f h:BiPoly L) (x y:L)
  (k m:ℕ) (low:k≤1) (shape:m=2*k-1∨m=2*k)
  (fo:OrdinaryOrder (shiftBi x y f) m) (ho:OrdinaryOrder (shiftBi x y h) m)
  (exactm:¬OrdinaryOrder (shiftBi x y f) (m+1)∨¬OrdinaryOrder (shiftBi x y h) (m+1))
  (hodd:∀j:ℕ,j%2=1→ (shiftBi x y h).coeff j=0)
  (fodd:∀a b:ℕ,a%2=1→ b%2=1→((shiftBi x y f).coeff b).coeff a=0) :
  ∃ U:Finset L,U.card≤ m+1∧∀ P:L[X],f.eval P=h.eval P*P.derivative →
   m≠1 → (taylor x P).eval 0=y → (taylor x P).coeff 1∈U ∧
    (m=2 → 3≤ U.card → h.eval P≠0 → rootMultiplicity x (h.eval P)≤ m):=by
 classical
 by_cases one:m=1
 ·exact ⟨∅,by simp,fun _ _ h => (h one).elim⟩
 have even:m%2=0:=by omega
 obtain ⟨v,dv⟩:=blow_divisible _ _ fo
 obtain ⟨w,dw⟩:=blow_divisible _ _ ho
 have ve:=residual_even _ _ _ (fun j odd le => fodd _ j (by omega) odd) dv
 have we:=residual_even _ _ _ (fun j odd _ => by rw[hodd j odd,coeff_zero]) dw
 have prim:residue v≠0∨residue w≠0:=exactm.imp
  (fun p => reduced_nonzero_of_exact _ _ _ fo p dv)
  (fun p => reduced_nonzero_of_exact _ _ _ ho p dw)
 obtain ⟨G,gn,gd,hit⟩:=slope_simple49 m f h v w x y dv dw ve we prim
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
theorem finite_low_deck47 (B:ℕ) (f h:BiPoly L) (x y:L)
  (fc:f.natDegree≤5) (hc:h.natDegree=4)
  (prim:residue (shiftBi x 0 f)≠0∨residue (shiftBi x 0 h)≠0) (rn:resultant f h 5 4≠0)
  (k m:ℕ) (low:k≤1) (shape:m=2*k-1∨m=2*k)
  (fo:OrdinaryOrder (shiftBi x y f) m) (ho:OrdinaryOrder (shiftBi x y h) m)
  (exactm:¬OrdinaryOrder (shiftBi x y f) (m+1)∨¬OrdinaryOrder (shiftBi x y h) (m+1))
  (hodd:∀j:ℕ,j%2=1→ (shiftBi x y h).coeff j=0)
  (fodd:∀a b:ℕ,a%2=1→ b%2=1→((shiftBi x y f).coeff b).coeff a=0)
  (fe:∀j,(shiftBi x y f).coeff (2*j+1)=((shiftBi x y h).coeff (2*j)).derivative) :
  ∃ d:Deck L,d.cost≤10000^2*(rootMultiplicity x (resultant f h 5 4)) +
   (if k=0 then 40500^2/2 else 2450250000) ∧
  [y]∈d.keys∧20250≤d.wt [y] ∧
  ∀ P:L[X],h.eval P≠0 → f.eval P=h.eval P*P.derivative →
   rootMultiplicity x (h.eval P)≤ B →
   10000*rootMultiplicity x (h.eval P)+(if P.eval x=y then 40500 else 0)≤ d.reward (taylor x P) ∧
    d.count (taylor x P)≤ rootMultiplicity x (h.eval P)+2:=by
 obtain ⟨E,one,two,earn⟩:=low_chart47 B f h x fc hc prim rn y m exactm
 obtain ⟨U,sz,slope⟩:=low_slopes47 f h x y k m low shape fo ho exactm hodd fodd
 let V:=U.filter fun z=>∃P:L[X],(taylor x P).eval 0=y∧(taylor x P).coeff 1=z ∧
    h.eval P≠0∧f.eval P=h.eval P*P.derivative∧rootMultiplicity x (h.eval P)≤ B
 have vu:V.card≤ U.card:=Finset.card_filter_le _ _
 have rich:m=2 → 3≤ V.card → ∀z∈V,∃P:L[X],
    P.eval 0=y∧P.coeff 1=z∧eventReward E.entries P≤2:=by
  intro mm cnt z hz
  obtain ⟨_,P,py,pz,hn,gr,le⟩:=Finset.mem_filter.mp hz
  refine ⟨taylor x P,py,pz,?_⟩
  rw[earn P hn gr le]
  exact ((slope P gr (by omega) py).2 mm (cnt.trans vu) hn).trans mm.le
 have tn:taylor x (resultant f h 5 4)≠0 :=
  fun z => rn ((taylorEquiv x).injective (by simpa using z))
 have cap:eventCost E.entries ≤ rootMultiplicity x (resultant f h 5 4):=by
  rw[←rootMultiplicity_taylorLow47 _ _ rn,le_rootMultiplicity_iff tn,C_0,sub_zero]
  simpa only [zero_add] using E.spend
 by_cases pair:m=2∧V.card=2
 ·obtain ⟨rfl,szV⟩:=pair
  obtain ⟨d,c,raw,keys,wts⟩:=raw_deck47 E.entries E.distinct E.positive E.nonemptyKey
  have ws (s:List L) (hy:s.head?=some y):
    Tip52.weight d s=0∨Tip52.weight d s=10000∨Tip52.weight d s=20000:=by
   unfold Tip52.weight
   by_cases h:s∈d.keys
   ·obtain ⟨n,hn⟩:=(keys _).mp h
    have wt:d.wt s=10000*n:=wts (s,n) hn
    have le:n≤2:=one (s,n) hn hy
    rw[ite_eq_left h,wt]
    omega
   ·exact Or.inl (ite_eq_right h)
  let F (P:L[X]):Prop:=h.eval P≠0∧f.eval P=h.eval P*P.derivative∧rootMultiplicity x (h.eval P)≤ B
  have full (z:L) (hz:z∈V):∃P,F P∧(taylor x P).eval 0=y∧(taylor x P).coeff 1=z:=by
   obtain ⟨_,P,py,pz,hp⟩:=Finset.mem_filter.mp hz
   exact ⟨P,hp,py,pz⟩
  have hit (P:L[X]) (hp:F P) (py:(taylor x P).eval 0=y):(taylor x P).coeff 1∈V:=
   Finset.mem_filter.mpr ⟨(slope P hp.2.1 (by decide) py).1,P,py,rfl,hp⟩
  have value (P:L[X]) (hp:F P):d.reward (taylor x P)=10000*rootMultiplicity x (h.eval P):=by
   rw[(raw _).1,earn P hp.1 hp.2.1 hp.2.2]
  obtain ⟨e,price,ekey,ewt,pay⟩:=Tip52.branch f h x y fc hc fo ho exactm hodd fodd fe V szV d ws F
   (fun _ hp=>⟨hp.1,hp.2.1⟩) value full hit
  refine ⟨e,?_,ekey,ewt,?_⟩
  ·rw[c] at price
   rw[ite_eq_right (show k≠0 by omega)]
   exact price.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ cap) _)
  intro P pn eq b
  have hp:F P:=⟨pn,eq,b⟩
  obtain ⟨reward,count⟩:=pay P hp
  rw[value P hp,show (taylor x P).eval 0=P.eval x by simp[taylor_apply]] at reward
  have cnt:=(raw (taylor x P)).2
  rw[earn P pn eq b] at cnt
  exact ⟨reward,count.trans (Nat.add_le_add_right cnt _)⟩
 obtain ⟨d,cost,dkey,dwt,reward⟩:=low_boost47 E y k m low shape
  (fun e he first=>one e he (by rw[first];rfl)) two V (vu.trans sz) pair rich
 refine ⟨d,?_,dkey,dwt,?_⟩
 ·exact cost.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ cap) _)
 ·intro P pn eq b
  have r:=reward (taylor x P) (fun mm py=>Finset.mem_filter.mpr
   ⟨(slope P eq mm py).1,P,py,rfl,pn,eq,b⟩)
  rw[earn P pn eq b,show (taylor x P).eval 0=P.eval x by simp[taylor_apply]] at r
  exact r
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
open B6401KerD2 B6401QuotInterp B6402HardFactor B6407GradedShear B6407NativeLabelAssembly
open B6401Params (wY)
namespace N47
variable {u₀ u₁:I→ K} {q:ℕ} (g:Model u₀ u₁ q)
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
theorem boundCoeffs47 (cap:g.WF≤5649000) (k j:ℕ) :
  ((g.F.coeff k).coeff j).natDegree≤5649000∧seedDegree ((g.F.coeff k).coeff j)≤1811:=by
 let r:=(g.F.coeff k).coeff j
 constructor
 ·by_cases eq:r=0
  ·change r.natDegree≤_
   simp[eq]
  have t:=(wdeg_le_iff _ _ _).mp g.fw.le k j r.natDegree
   (by change r.coeff r.natDegree≠0; rw[coeff_natDegree]; exact leadingCoeff_ne_zero.mpr eq)
  exact le_trans (Nat.le.intro (by simp[Nat.add_assoc]:r.natDegree+(j*wY+k*(wY-1))=r.natDegree+j*wY+k*(wY-1))) (t.trans cap)
 ·apply (seedDegree_le _ _).mpr
  intro i
  by_cases hz:r.coeff i=0
  ·change (r.coeff i).natDegree≤_
   simp[hz]
  exact (Nat.le_add_right _ _).trans ((wYZ_le_iff _ _ _).mp g.qz k j i hz)
private theorem seedW47 (p:Q):wdegBi 0 p≤ seedDegree p:=by
 apply (wdegBi_le_iff _ _ _).mpr
 intro j i nz
 rw[mul_zero,add_zero]
 exact (le_natDegree_of_ne_zero nz).trans ((seedDegree_le p _).mp le_rfl _)
noncomputable def spec47 (z:K):K[X] →+* L:=ι.comp (evalRingHom z)
noncomputable def bad47 (z:K) (v:L):Prop :=
 ∀ k j:ℕ,(((g.F.coeff k).coeff j).map (spec47 z)).eval v=0
private def Guard (p:Q):Prop := ∃b:K[X],b≠0 ∧
 b.natDegree≤5649000*seedDegree p+p.natDegree*1811 ∧
 ∀ (z:K) (v:L),(p.map (spec47 z))≠0 → (p.map (spec47 z)).eval v=0 → bad47 g z v → b.eval z=0
private theorem avoidConst47 (p:Q) (dp:p.natDegree=0):Guard g p:=by
 refine ⟨1,one_ne_zero,by simp,?_⟩
 intro z v nz ev _
 have de:=natDegree_map_le (p:=p) (f:=spec47 z)
 have he:=eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (de.trans dp.le))
 rw[he,eval_C] at ev
 exact (nz (he.trans (by rw[ev,C_0]))).elim
private theorem avoidPrime47 (cap:g.WF≤5649000) (p:Q) (ip:Irreducible p):Guard g p:=by
 by_cases dz:p.natDegree=0
 ·exact avoidConst47 g p dz
 obtain ⟨k,j,nd⟩:=sep47 g p ip
 let r:=(g.F.coeff k).coeff j
 have rn:=P64C6Res.resultant_ne_zero_of_irreducible p r ip (by omega) nd
 refine ⟨_,rn,?_,?_⟩
 ·obtain ⟨rd,s⟩:=boundCoeffs47 g cap k j
  have d:=natDegree_resultant_le_wdegBi 0 _ 1811 p.natDegree r.natDegree p r
   (seedW47 p) ((seedW47 r).trans s) le_rfl le_rfl
  rw[mul_zero,Nat.sub_zero] at d
  exact d.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ rd) _)
 ·intro z v _ ev all
  have h:=P64Resultant.fixed_resultant_eq_zero_of_common_root
   (natDegree_map_le (p:=p) (f:=spec47 z)) (natDegree_map_le (p:=r) (f:=spec47 z))
   (by omega) ev (all k j)
  rw[resultant_map_map] at h
  exact ι.injective (h.trans (map_zero ι).symm)
private theorem avoid47 (cap:g.WF≤5649000) (p:Q):Guard g p:=by
 induction p using WfDvdMonoid.induction_on_irreducible with
 | zero => exact avoidConst47 g 0 natDegree_zero
 | unit u hu => exact avoidConst47 g u (natDegree_eq_zero_of_isUnit hu)
 | mul u i un ip ih =>
  obtain ⟨b,bn,bd,bz⟩:=avoidPrime47 g cap i ip
  obtain ⟨a,an,ad,az⟩:=ih
  refine ⟨b*a,mul_ne_zero bn an,?_,?_⟩
  ·rw[natDegree_mul bn an,natDegree_mul ip.ne_zero un,seedDegree_mul ip.ne_zero un]
   omega
  ·intro z v nz ev all
   rw[Polynomial.map_mul,mul_ne_zero_iff] at nz
   rw[Polynomial.map_mul,eval_mul,mul_eq_zero] at ev
   rw[eval_mul]
   exact ev.elim (fun e => mul_eq_zero_of_left (bz z v nz.1 e all) _)
    (fun e => mul_eq_zero_of_right _ (az z v nz.2 e all))
def Clean (z:K):Prop :=
 (∀v:L,¬bad47 g z v)∧wdeg wY (evalZContact g.F z)=g.WF
theorem clean47 (l:5242874≤ g.WF) (cap:g.WF≤5649000) :
  ∃A:Finset K,A.card≤21000000000∧∀z:K,z∉A→ Clean g z:=by
 classical
 have hw:=(wdeg_le_iff _ _ _).mp g.fw.le
 have top:∃k j i:ℕ,((g.F.coeff k).coeff j).coeff i≠0∧i+j*wY+k*(wY-1)=g.WF:=by
  by_contra! no
  have d:wdeg wY g.F≤g.WF-1:=by
   apply (wdeg_le_iff _ _ _).mpr
   intro k j i n
   have:=hw k j i n
   have:=no k j i n
   omega
  rw[g.fw] at d
  omega
 obtain ⟨k,j,i,n,e⟩:=top
 let p:=(g.F.coeff k).coeff j
 obtain ⟨b,bn,bd,bz⟩:=avoid47 g cap p
 have bn':b*p.coeff i≠0:=mul_ne_zero bn n
 refine ⟨(b*p.coeff i).roots.toFinset,?_,?_⟩
 ·have c:=((wYZ_le_iff _ _ _).mp g.qz k j i n)
  have h:=boundCoeffs47 g cap k j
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
 ·intro v bad
  apply none.1 (bz z v _ (bad k j) bad)
  intro zp
  have le:(p.map (spec47 z)).coeff i=(0:L[X]).coeff i:=congrArg (fun t:L[X] => t.coeff i) zp
  rw[coeff_map,coeff_zero] at le
  exact none.2 (ι.injective (le.trans (map_zero ι).symm))
 ·apply le_antisymm
  ·apply (wdeg_le_iff _ _ _).mpr
   intro c a d nd
   apply hw c a d
   intro eq
   apply nd
   simp[evalZContact,coeff_map,eq]
  ·have h:((evalZContact g.F z).coeff k |>.coeff j).coeff i≠0:=by
    simpa only [evalZContact,coeff_map,coe_mapRingHom,coe_evalRingHom] using none.2
   exact e.ge.trans ((wdeg_le_iff _ _ _).mp le_rfl _ _ _ h)
end N47
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
section
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
end Family47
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
open B6407NativeLabelAssembly BCHKSSubstitutionVanish
open B6407HybridP64 (arklibBoundPowQ)
namespace Pay47
end Pay47
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
section
local notation (priority := high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2]
variable [Infinite L]
section
theorem chart_cap47 {r:L[X]} {x:L} (rn:r≠0) {n:ℕ} (E:ChartEvents (taylor x r) n) :
  n+eventCost E.entries≤ rootMultiplicity x r:=by
 have tn:taylor x r≠0:=fun z => rn ((taylorEquiv x).injective (by simpa using z))
 rw[←rootMultiplicity_taylorLow47 _ _ rn,le_rootMultiplicity_iff tn,C_0,sub_zero]
 exact E.spend
theorem chart_single47 {r:L[X]} {x:L} (rn:r≠0) {n:ℕ} (E:ChartEvents (taylor x r) n)
  (long:∀e∈E.entries,1< e.1.length) (y:L) (v:ℕ) (large:10000≤ v∧5∣v) :
  ∃d:Deck L,d.cost+10000^2*n≤10000^2*rootMultiplicity x r+v^2 ∧
   [y]∈d.keys∧d.wt [y]=v∧∀P:L[X],
    d.reward (taylor x P)=10000*eventReward E.entries (taylor x P)+(if P.eval x=y then v else 0) ∧
    d.count (taylor x P)≤ eventReward E.entries (taylor x P)+(if P.eval x=y then 1 else 0):=by
 obtain ⟨d,c,rwds,keys,_⟩:=raw_deck47 E.entries E.distinct E.positive E.nonemptyKey
 have no:[y] ∉ d.keys:=by
  intro hy
  obtain ⟨m,hm⟩:=(keys _).mp hy
  have:=long _ hm
  simp at this
 let e:Deck L:=⟨{[y]},fun _=>v,by simp,fun _ _=>large⟩
 refine ⟨d.overlay e,?_,?_,?_,?_⟩
 ·have cap:=chart_cap47 rn E
  rw[Deck.overlay_cost,c]
  simp only[e,Deck.cost,Finset.sum_singleton,if_neg no,mul_zero,add_zero]
  omega
 ·exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton_self _))
 ·simp[Deck.overlay,e,no]
 ·intro P
  have h:keyMatches [y] (taylor x P)↔P.eval x=y:=by
   simp[keyMatches,coeff_zero_eq_eval_zero,taylor_apply]
  obtain ⟨r,k⟩:=rwds (taylor x P)
  refine ⟨?_,(Deck.overlay_count _ _ _).trans (Nat.add_le_add k ?_)⟩
  ·rw[Deck.overlay_reward,r]
   simp only[e,Deck.reward,Finset.sum_singleton,h]
  ·simp only[e,Deck.count,Finset.sum_singleton,h,le_refl]
theorem regular_deck47 (B:ℕ) (f h:BiPoly L) (x y a:L)
  (fc:f.natDegree≤5) (hc:h.natDegree=4) (regular:a≠0) (rn:resultant f h 5 4≠0)
  (ho:OrdinaryOrder (shiftBi x y h) 3)
  (ko:OrdinaryOrder (corrected (shiftBi x y f) (shiftBi x y h)) 5)
  (fibre:residue (shiftBi x y h)=monomial 4 a) :
  ∃d:Deck L,d.cost≤10000^2*rootMultiplicity x (resultant f h 5 4)+3870250000 ∧
   [y]∈d.keys∧d.wt [y]=70500∧∀P:L[X],h.eval P≠0 → f.eval P=h.eval P*P.derivative →
    rootMultiplicity x (h.eval P)≤ B →
    10000*rootMultiplicity x (h.eval P)+(if P.eval x=y then 40500 else 0)≤ d.reward (taylor x P) ∧
    d.count (taylor x P)+(if P.eval x=y then 2 else 0)≤ rootMultiplicity x (h.eval P):=by
 obtain ⟨E,long,rwd⟩:=finite_regular_chart B f h x y a fc hc regular rn ho ko fibre
 obtain ⟨d,c,key,wt,e⟩:=chart_single47 rn E long y 70500 ⟨by decide,by decide⟩
 refine ⟨d,by omega,key,wt,?_⟩
 intro P hn eq cap
 obtain ⟨r,k⟩:=e P
 have:=rwd P hn eq cap
 split_ifs at *<;>omega
theorem third_deck47 (B:ℕ) (f h:BiPoly L) (x y:L)
  (fc:f.natDegree≤5) (hc:h.natDegree=4) (rn:resultant f h 5 4≠0)
  (ho:OrdinaryOrder (shiftBi x y h) 5)
  (he:¬OrdinaryOrder (shiftBi x y h) 6)
  (ko:OrdinaryOrder (corrected (shiftBi x y f) (shiftBi x y h)) 7) :
  ∃d:Deck L,d.cost≤10000^2*rootMultiplicity x (resultant f h 5 4)+7100000000 ∧
   [y]∈d.keys∧d.wt [y]=100000 ∧
   ∀P:L[X],P.eval x=y → h.eval P≠0 → f.eval P=h.eval P*P.derivative →
    rootMultiplicity x (h.eval P)≤ B →
    10000*rootMultiplicity x (h.eval P)+40500+9500≤ d.reward (taylor x P) ∧
    d.count (taylor x P)+2≤ rootMultiplicity x (h.eval P):=by
 obtain ⟨E,long,rwd⟩:=finite_third_chart B f h x y fc hc rn ho he ko
 obtain ⟨d,c,key,wt,e⟩:=chart_single47 rn E long y 100000 ⟨by decide,by decide⟩
 refine ⟨d,by omega,key,wt,?_⟩
 intro P fit hn eq cap
 obtain ⟨r,k⟩:=e P
 have:=rwd P fit hn eq cap
 simp only[if_pos fit] at r k
 omega
end
section
private theorem resultant_swappedOutside47 (f h:BiPoly L):resultant h f 4 5=resultant f h 5 4:=by
 simpa only [show (-1:L[X])^(4*5:ℕ)=1 by norm_num,one_mul] using
  (resultant_comm h f 4 5)
private theorem nonzero_of_resultantOutside47 (f h:BiPoly L) (hz:resultant f h 5 4≠0) :
  f≠0∧h≠0:=by
 constructor
 ·intro e
  apply hz
  rw[e,resultant_zero_left]
  simp
 ·intro e
  apply hz
  rw[e,resultant_zero_right]
  simp
theorem outside_chart47 (B:ℕ) (f h:BiPoly L) (x:L)
  (fc:f.natDegree≤5) (hc:h.natDegree=4)
  (prim:residue (shiftBi x 0 f)≠0∨residue (shiftBi x 0 h)≠0) (rn:resultant f h 5 4≠0)
  :
  ∃ E:ChartEvents (taylor x (resultant f h 5 4)) 0,
  ∀ P:L[X],
   h.eval P≠0 → f.eval P=h.eval P*P.derivative → rootMultiplicity x (h.eval P)≤ B →
   eventReward E.entries (taylor x P)=rootMultiplicity x (h.eval P):=by
 let fₓ:=shiftBi x 0 f
 let hₓ:=shiftBi x 0 h
 have hd:hₓ.natDegree=4:=(shift_degree h x 0).trans hc
 have fd:fₓ.natDegree≤5:=(shift_degree f x 0).le.trans fc
 have en:resultant hₓ fₓ 4 5=taylor x (resultant f h 5 4):=by
  rw[shift_resultant_exact_left h f x 0 4 5 hc fc,resultant_swappedOutside47]
  simp[taylor_apply,add_comm]
 have nz:resultant fₓ hₓ 5 4≠0:=by
  rw[←resultant_swappedOutside47,en]
  exact fun z => rn ((taylorEquiv x).injective (by simpa using z))
 obtain ⟨fne,hne⟩:=nonzero_of_resultantOutside47 _ _ nz
 have hh:h≠0:=(nonzero_of_resultantOutside47 _ _ rn).2
 obtain ⟨E⟩:=local_receipt B hₓ fₓ 4 5 (by decide) (by decide) hd.le fd hne fne
  prim.symm
 refine ⟨⟨E.events,E.distinct,E.positive,E.nonemptyKey,?_,by simpa using E.weightUpper⟩,?_⟩
 ·simpa only [zero_add,←en] using E.spend
 ·intro P hn graph bound
  have he:hₓ.eval (taylor x P)=taylor x (h.eval P):=by
   simpa only [C_0,sub_zero] using shifted_eval P h x 0
  have fe:fₓ.eval (taylor x P)=taylor x (f.eval P):=by
   simpa only [C_0,sub_zero] using shifted_eval P f x 0
  have hn':hₓ.eval (taylor x P)≠0:=by
   rw[he]
   exact fun z => hn ((taylorEquiv x).injective (by simpa using z))
  have eq:fₓ.eval (taylor x P)=hₓ.eval (taylor x P)*(taylor x P).derivative:=by
   rw[he,fe,graph,taylor_mul,taylor_derivative]
  have er:commonEvalOrder hₓ fₓ (taylor x P)=rootMultiplicity x (h.eval P):=by
   rw[graph_reward hₓ fₓ _ _ hn' eq,he]
   exact rootMultiplicity_taylorLow47 _ _ hn
  exact (E.earn _ hn' (by rw[er]; exact bound)).trans er
theorem outside_deck47 (B:ℕ) (f h:BiPoly L) (x:L)
  (fc:f.natDegree≤5) (hc:h.natDegree=4)
  (prim:residue (shiftBi x 0 f)≠0∨residue (shiftBi x 0 h)≠0)
  (rn:resultant f h 5 4≠0) :
  ∃d:Deck L,d.cost≤10000^2*rootMultiplicity x (resultant f h 5 4) ∧
   ∀P:L[X],h.eval P≠0 → f.eval P=h.eval P*P.derivative →
    rootMultiplicity x (h.eval P)≤ B →
    10000*rootMultiplicity x (h.eval P)≤ d.reward (taylor x P) ∧
    d.count (taylor x P)≤ rootMultiplicity x (h.eval P):=by
 obtain ⟨E,earn⟩:=outside_chart47 B f h x fc hc prim rn
 obtain ⟨d,c,rwds,_,_⟩:=raw_deck47 E.entries E.distinct E.positive E.nonemptyKey
 have cap:=chart_cap47 rn E
 refine ⟨d,by omega,?_⟩
 intro P hn eq bound
 obtain ⟨r,k⟩:=rwds (taylor x P)
 rw[earn P hn eq bound] at r k
 exact ⟨r.ge,k⟩
theorem infinity_deck47 (B w W H D:ℕ) (f h:BiPoly L)
  (wpos:0< w) (balanceW:W=H+(w-1)) (balance:W*4+H*5=D+w*(5*4))
  (fc:f.natDegree≤5) (hc:h.natDegree≤4)
  (fw:WeightedCap w W f) (hw:WeightedCap w H h)
  (rn:resultant f h 5 4≠0) (rd:(resultant f h 5 4).natDegree≤ D)
  (prim:residue (infinityChart w W f)≠0∨residue (infinityChart w H h)≠0) :
  ∃d:Deck L,d.cost≤10000^2*(D-(resultant f h 5 4).natDegree) ∧
   ∀P:L[X],P.natDegree≤ w → h.eval P≠0 → f.eval P=h.eval P*P.derivative →
    H-(h.eval P).natDegree≤ B →
    10000*(H-(h.eval P).natDegree)≤ d.reward (reflect w P) ∧
    d.count (reflect w P)≤ H-(h.eval P).natDegree:=by
 obtain ⟨E,earn⟩:=infinity_raw_chart B w W H D f h wpos balanceW balance fc hc fw hw rn rd prim
 obtain ⟨d,c,rwds,_,_⟩:=raw_deck47 E.entries E.distinct E.positive E.nonemptyKey
 have cap:eventCost E.entries≤D-(resultant f h 5 4).natDegree:=by
  have nonzero:reflect D (resultant f h 5 4)≠0:=fun h=>rn (reflect_eq_zero_iff.mp h)
  rw[←reflection_order _ _ rn rd,le_rootMultiplicity_iff nonzero,C_0,sub_zero]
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
namespace Sphere47
variable {I J R:Type*} (S:Finset I) (Q:Finset J) (V:Finset R)
variable (f:I→ J→ℤ) (g:I→ R→ℤ)
def gram (Q:Finset J) (f:I→ J→ℤ) (s t:I):ℤ := ∑k∈Q,f s k*f t k
