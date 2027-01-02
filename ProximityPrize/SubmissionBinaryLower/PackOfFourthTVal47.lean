import ProximityPrize.SubmissionBinaryLower.NativeJetProtocol6407
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthLinearEquiv47
set_option Elab.async false
set_option linter.all false
section UnitPackOfFourthGram47
section
namespace ProximityPrize.SubmissionBinaryLower.Ew
open Polynomial ubi NQ
open scoped Classical BigOperators
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
variable {L:Type*} [Field L] [CharP L 2]
namespace VU
section
noncomputable def tip (y:L) (a:ℕ) (U:Finset L) (b:ℕ) (ha:10000<=a/\5∣a) (hb:10000<=b/\5∣b):VU L where
 keys:=insert [y] (U.image (fun z=>[y,z]))
 wt:=fun k=>if k=[y] then a else b
 pos:=by
  intro k hk
  rcases Finset.mem_insert.mp hk with rfl | hk
  ·simp
  ·obtain⟨z,_,rfl⟩:=Finset.mem_image.mp hk
   simp
 unit:=by
  intro k _
  split_ifs
  ·exact ha
  ·exact hb
variable (y:L) (a:ℕ) (U:Finset L) (b:ℕ) (ha:10000<=a/\5∣a) (hb:10000<=b/\5∣b)
theorem iPp:(tip y a U b ha hb).cost<=a^2+U.card*b^2:=by
 let V:=U.image fun z=>[y,z]
 have no:[y]∉V:=by simp[V]
 change (∑k∈insert [y] V,(if k=[y] then a else b)^2)<=_
 rw[Finset.sum_insert no,if_pos rfl]
 apply Nat.add_le_add_left
 have f:(∑k∈V,(if k=[y] then a else b)^2)=∑_k∈V,b^2:=by
  exact Finset.sum_congr rfl fun k hk=>by rw[if_neg (by rintro rfl;exact no hk)]
 rw[f,Finset.sum_const,smul_eq_mul]
 exact Nat.mul_le_mul_right _ Finset.card_image_le
theorem iPq (P:L[X]) :
  (tip y a U b ha hb).acw P =
   (if P.eval 0=y then a else 0)+(if P.eval 0=y/\P.coeff 1∈U then b else 0) /\
  (tip y a U b ha hb).count P<=2:=by
 have first:aiG [y] P↔P.eval 0=y:=by
  simp[aiG,coeff_zero_eq_eval_zero]
 let V:=U.image fun z=>[y,z]
 have no:[y]∉V:=by simp[V]
 have second:V.filter (fun k=>aiG k P)=if P.eval 0=y/\P.coeff 1∈U then {[y,P.coeff 1]} else ∅:=by
  have H (z:L):aiG [y,z] P↔P.eval 0=y/\P.coeff 1=z:=by
   rw[us6]
   simp only[aiG,List.length_singleton,Fin.forall_fin_one,Fin.val_zero,
    u2w,zero_add]
   simp[eq_comm]
  ext k
  rw[Finset.mem_filter]
  constructor
  ·rintro⟨hk,matchk⟩
   obtain⟨z,hz,rfl⟩:=Finset.mem_image.mp hk
   obtain⟨eq,rfl⟩:=(H _).mp matchk
   rw[if_pos ⟨eq,hz⟩]
   exact Finset.mem_singleton_self _
  ·split_ifs with h
   ·intro hk
    obtain rfl:=Finset.mem_singleton.mp hk
    exact⟨Finset.mem_image_of_mem _ h.2,(H _).mpr ⟨h.1,rfl⟩⟩
   ·simp
 constructor
 ·change (∑k∈insert [y] V,if aiG k P then (if k=[y] then a else b) else 0)=_
  rw[Finset.sum_insert no,first,if_pos rfl,<-Finset.sum_filter,second]
  split_ifs<;>simp
 ·change (∑k∈insert [y] V,if aiG k P then 1 else 0)<=_
  rw[Finset.sum_insert no,<-Finset.sum_filter,second]
  split_ifs<;>simp
end
section
theorem iYl {E:List (Event L)} (d:VU L)
  (distinct:E.Pairwise (fun x y=>x.1≠y.1)) (key:∀k,k∈d.keys↔∃ n,(k,n)∈E)
  (wt:∀e∈E,d.wt e.1=10000*e.2) (F:List L->ℕ->ℕ) :
  (∑k∈d.keys,F k (d.wt k))=(E.map (fun e=>F e.1 (10000*e.2))).sum:=by
 have eq:d.keys=(E.map Prod.fst).toFinset:=by
  ext k
  rw[key,List.mem_toFinset,List.mem_map]
  constructor
  ·rintro⟨n,h⟩
   exact⟨(k,n),h,rfl⟩
  ·rintro⟨⟨j,n⟩,h,rfl⟩
   exact⟨n,h⟩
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
theorem iIw [Infinite L] {r:L[X]} (E:bOe r 0) (y:L) (m:ℕ)
  (first:∀e∈E.entries,e.1=[y]->e.2<=m)
  (second:(E.entries.map (fun e=>if e.1.length=2/\e.1.head?=some y then e.2 else 0)).sum<=m)
  (d:VU L) (cost:d.cost=10000^2*aOY E.entries)
  (key:∀k,k∈d.keys↔∃ n,(k,n)∈E.entries)
  (wt:∀e∈E.entries,d.wt e.1=10000*e.2)
  (a:ℕ) (U:Finset L) (b:ℕ) (ha:10000<=a/\5∣a) (hb:10000<=b/\5∣b)
  (rich:m=2->3<=U.card->2*b<=a/\∀z∈U,∃P:L[X],
    P.eval 0=y/\P.coeff 1=z/\d.acw P<=2*10000) :
  (d.aBR (tip y a U b ha hb)).cost<=10000^2*aOY E.entries+
   (a^2+U.card*b^2+2*((if [y]∈d.keys\/m=2/\3<=U.card then 10000*m*a else 0)+(if U=∅\/m=2/\3<=U.card then 0 else 10000*m*b))):=by
 let V:=U.image fun z=>[y,z]
 have no:[y]∉V:=by simp[V]
 let F (k:List L):=if k∈d.keys then d.wt k*(if k=[y] then a else b) else 0
 have F1:F [y]<=10000*m*a:=by
  simp only[F,if_pos rfl]
  split_ifs with h
  ·obtain⟨n,hn⟩:=(key _).mp h
   rw[wt ([y],n) hn]
   exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (first _ hn rfl))
  ·exact Nat.zero_le _
 have F2:(∑k∈V,F k)<=(if U=∅ then 0 else 10000*m*b):=by
  split_ifs with hu
  ·simp[V,hu]
  let G (k:List L) (j:ℕ):=if k.length=2/\k.head?=some y then j*b else 0
  have lk:(∑k∈V,F k) = ∑k∈V.filter (·∈d.keys),G k (d.wt k):=by
   rw[Finset.sum_filter]
   apply Finset.sum_congr rfl
   intro k hk
   obtain⟨z,_,rfl⟩:=Finset.mem_image.mp hk
   simp[F,G]
  rw[lk]
  have sub:V.filter (·∈d.keys)⊆d.keys:=fun _ h=>(Finset.mem_filter.mp h).2
  refine le_trans (Finset.sum_le_sum_of_subset sub) ?_
  rw[iYl d E.distinct key wt G]
  have eq (es:List (Event L)):(es.map (fun e=>G e.1 (10000*e.2))).sum=
    10000*(es.map (fun e=>if e.1.length=2/\e.1.head?=some y then e.2 else 0)).sum*b:=by
   induction es with
   | nil=>simp
   | cons e l ih =>
    rw[List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih]
    unfold G
    split_ifs<;>ring
  rw[eq]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ second)
 rw[u7x,cost]
 have h:=iPp y a U b ha hb
 rw[add_assoc]
 apply Nat.add_le_add_left
 apply Nat.add_le_add h
 apply Nat.mul_le_mul_left
 change (∑k∈insert [y] V,F k)<=_
 rw[Finset.sum_insert no]
 by_cases c:m=2/\3<=U.card
 ·rw[if_pos (Or.inr c),if_pos (Or.inr c),c.1,add_zero]
  obtain⟨hb2,aed⟩:=rich c.1 c.2
  have ne:U≠∅:=Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega))
  rw[if_neg ne,c.1] at F2
  have alt:F [y]<=10000*a\/[y]∈d.keys/\2*10000<=d.wt [y]:=by
   by_cases k:[y]∈d.keys
   ·obtain⟨n,hn⟩:=(key _).mp k
    have ew:d.wt [y]=10000*n:=wt _ hn
    by_cases small:n<=1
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
    obtain⟨z,hz,rfl⟩:=Finset.mem_image.mp hu
    obtain⟨P,py,pz,pr⟩:=aed z hz
    by_cases l:[y,z]∈d.keys
    ·have sub:({[y],[y,z]}:Finset (List L))⊆d.keys:=by
      intro a ha
      simp only[Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl<;>assumption
     have h:aiG [y] P:=by simp[aiG,coeff_zero_eq_eval_zero,py]
     have g:aiG [y,z] P:=by
      rw[us6]
      simp only[aiG,List.length_singleton,Fin.forall_fin_one,Fin.val_zero,u2w,zero_add]
      simp[py,pz]
     unfold acw at pr
     have cap:=(Finset.sum_le_sum_of_subset sub).trans pr
     rw[Finset.sum_insert (by simp),Finset.sum_singleton,if_pos h,if_pos g] at cap
     have b:=d.unit _ l
     omega
    ·simp[F,l]
   rw[hzero,add_zero]
   exact c.1 ▸ F1
 ·have fst70:F [y]<=(if [y]∈d.keys\/m=2/\3<=U.card then 10000*m*a else 0):=by
   split
   ·exact F1
   ·simp [F,show [y]∉d.keys from fun u=>by tauto]
  simpa only [c,or_false] using Nat.add_le_add fst70 F2
end
end VU
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
variable {L:Type*} [Field L] [CharP L 2]
theorem l16 [Infinite L] {r:L[X]} (E:bOe r 0) (y:L) (k m:ℕ)
  (low:k<=1) (shape:m=2*k-1\/m=2*k)
  (first:∀e∈E.entries,e.1=[y]->e.2<=m)
  (second:(E.entries.map (fun e=>if e.1.length=2/\e.1.head?=some y then e.2 else 0)).sum<=m)
  (U:Finset L) (size:U.card<=m+1)
  (other:¬(m=2/\U.card=2))
  (rich:m=2->3<=U.card -> ∀z∈U,∃P:L[X],
    P.eval 0=y/\P.coeff 1=z/\aAQ E.entries P<=2) :
  ∃ d:VU L,d.cost<=10000^2*aOY E.entries+(if k=0 then 40500^2/2 else 2450250000) /\
  [y]∈d.keys/\(k=1->42500<=d.wt [y]) /\
  ∀ P:L[X],(m≠1->P.eval 0=y->P.coeff 1∈U) ->
   10000*aAQ E.entries P+(if P.eval 0=y then 40500 else 0)<=d.acw P/\d.count P<=aAQ E.entries P+2:=by
 obtain⟨d,c,rwds,keys,wts⟩:=u8R E.entries E.distinct E.positive E.nonemptyKey
 by_cases sm:k=1/\bui.weight d [y]<=10000
 ·obtain⟨e,MS,ekey,ewt,pay⟩:=bui.ufk d y sm.2
  refine⟨e,by rw[sm.1,if_neg (by decide),<-c];exact MS,ekey,fun _=>ewt,?_⟩
  intro P _
  obtain⟨h,r⟩:=pay P
  rw[(rwds P).1] at h
  exact⟨h,r.trans (Nat.add_le_add_right (rwds P).2 _)⟩
 let a:=if m=1 then 40500 else if U.card<=1 then (if k=0 then 20250 else 22500) else 27000
 let b:=if U.card<=1 then (if k=0 then 20250 else 18000) else 13500
 let V:=if m=1 then ∅ else U
 have ha:10000<=a/\5∣a:=by unfold a;split_ifs<;>exact⟨by decide,by decide⟩
 have hb:10000<=b/\5∣b:=by unfold b;split_ifs<;>exact⟨by decide,by decide⟩
 refine⟨d.aBR (VU.tip y a V b ha hb),?_,Finset.mem_union.mpr (Or.inr (Finset.mem_insert_self _ _)),?_,?_⟩
 ·have hx:m=2->3<=V.card->2*b<=a/\∀z∈V,∃P:L[X],
    P.eval 0=y/\P.coeff 1=z/\d.acw P<=2*10000:=by
   intro mm q
   have vu:V=U:=by simp[V,mm]
   rw[vu] at q ⊢
   refine⟨by simp[a,b,mm,show ¬ U.card<=1 by clear*-q;omega],?_⟩
   intro z hz
   obtain⟨P,py,pz,pr⟩:=rich mm q z hz
   exact⟨P,py,pz,by rw[(rwds P).1,Nat.mul_comm];exact Nat.mul_le_mul_right _ pr⟩
  refine(VU.iIw E y m first second d c keys wts a V b ha hb hx).trans ?_
  apply Nat.add_le_add_left
  have fst (p:Prop) [Decidable p] (n:ℕ):(if p then n else 0)<=n:=by split;exact le_rfl;exact Nat.zero_le _
  refine(Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (Nat.add_le_add (fst _ _) le_rfl))).trans ?_
  have choices:(k=0/\m=0)\/(k=1/\m=1)\/(k=1/\m=2):=by clear*-low shape;omega
  rcases choices with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·simp only[V,a,b,if_neg (show (0:ℕ)≠1 by decide),if_pos size,if_pos rfl,mul_zero,zero_mul,ite_self]
   exact(Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ size)) le_rfl).trans (by decide)
  ·simp only[V,a,if_pos rfl,Finset.card_empty,zero_mul,true_or,↓reduceIte]
   decide
  ·by_cases u:U.card<=1
   ·simp only[V,a,b,if_neg (show (2:ℕ)≠1 by decide),if_pos u,if_neg (show (1:ℕ)≠0 by decide)]
    have snd (p:Prop) [Decidable p] (n:ℕ):(if p then 0 else n)<=n:=by split;exact Nat.zero_le _;exact le_rfl
    exact(Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ u)) (Nat.mul_le_mul_left _ (Nat.add_le_add le_rfl (snd _ _)))).trans (by decide)
   ·have v:3<=U.card:=by clear*-u other;omega
    simp only[V,a,b,if_neg (show (2:ℕ)≠1 by decide),if_neg u,v,true_and,or_true,↓reduceIte]
    exact(Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ size)) le_rfl).trans (by decide)
 ·intro h1
  have EV:10000<bui.weight d [y]:=by exact lt_of_not_ge (fun h=>sm ⟨h1,h⟩)
  have unn:[y]∈d.keys:=by
   by_contra jR
   simp[bui.weight,jR] at EV
  obtain⟨u,hu⟩:=(keys _).mp unn
  have hu0:d.wt [y]=10000*u:=wts _ hu
  simp only[bui.weight,if_pos unn] at EV
  simp only[VU.aBR,VU.tip,Finset.mem_insert,true_or,↓reduceIte,if_pos unn]
  have high:20000<=d.wt [y]:=by clear*-EV hu0;omega
  exact Nat.add_le_add high (show 22500<=a by unfold a;rw[h1,if_neg (show (1:ℕ)≠0 by decide)];split_ifs<;>decide)
 ·intro P sl
  have z:=VU.iPq y a V b ha hb P
  obtain⟨aQc,count⟩:=rwds P
  refine⟨?_,(VU.u48 _ _ _).trans (Nat.add_le_add count z.2)⟩
  rw[VU.u49,aQc,z.1]
  apply Nat.add_le_add_left
  by_cases h:P.eval 0=y
  ·by_cases j:m=1
   ·simp[a,j,h]
   ·have mem:P.coeff 1∈V:=by simpa [V,j] using sl j h
    simp only[h,mem,true_and,if_true]
    unfold a b
    split_ifs<;>decide
  ·simp[h]
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2] [Infinite L]
private theorem cMk {A B:Type*} (L:List A) (f:A->List B) (g:B→ℕ) :
  ((L.flatMap f).map g).sum=(L.map (fun a=>((f a).map g).sum)).sum:=by
 induction L with
 | nil=>rfl
 | cons x xs ih=>simp[List.flatMap_cons,List.map_append,List.sum_append,ih]
private noncomputable def b2h (y:L) (e:Event L):ℕ :=
 if e.1.length=2/\e.1.head?=some y then e.2 else 0
private theorem jUq {B:ℕ} (y:L) (m:ℕ) (T:List (TJ L[X] B))
  (ok:∀ t∈T,t.admissible (evalRingHom 0:L[X]→+*L))
  (unique:T.Pairwise (fun t u=>t.center.eval 0≠u.center.eval 0))
  (bounded:∀t∈T,t.center.eval 0=y->t.mass<=m) :
  ((T.flatMap TJ.entries).map (b2h y)).sum<=m:=by
 classical
 have none (t:TJ L[X] B) (h:t.center.eval 0≠y) :
   (t.entries.map (b2h y)).sum=0:=by
  have z:t.entries.map (b2h y)=t.entries.map (fun _=>0):=by
   apply List.map_congr_left
   intro e he
   obtain⟨r,er⟩:=t.csA _ he
   simp[b2h,er,h]
  simp[z]
 rw[cMk]
 induction T with
 | nil=>simp
 | cons t T ih =>
  rw[List.pairwise_cons] at unique
  rw[List.map_cons,List.sum_cons]
  by_cases h:t.center.eval 0=y
  ·have z:T.map (fun a=>(a.entries.map (b2h y)).sum)=T.map (fun _=>0):=by
    apply List.map_congr_left
    intro a ha
    exact none a (fun aa=>unique.1 a ha (h.trans aa.symm))
   have u:t.entries.map (b2h y) =
     t.entries.map (fun e=>if e.1.length=2 then e.2 else 0):=by
    apply List.map_congr_left
    intro e he
    obtain⟨r,er⟩:=t.csA _ he
    simp[b2h,er,h]
   rw[z,u]
   simpa using (t.ieb (ok t (by simp))).trans (bounded t (by simp) h)
  ·rw[none t h,zero_add]
   exact ih (fun a ha=>ok a (List.mem_cons_of_mem _ ha)) unique.2
    (fun a ha=>bounded a (List.mem_cons_of_mem _ ha))
private theorem hzc (x y:L) (p:BiPoly L) :
  tU 0 y (tU x 0 p)=tU x y p:=by
 have e:compRingHom (C (0:L)+X)=RingHom.id (L[X]):=by
  apply RingHom.ext
  intro q
  change q.comp (C (0:L)+X)=q
  simp
 unfold tU
 rw[e,Polynomial.map_id]
 simp
private theorem l19 (B:ℕ) (p q:BiPoly L) (d e:ℕ)
  (dp:0< d) (ep:0< e) (pd:p.natDegree<=d) (qd:q.natDegree<=e)
  (pn:p≠0) (qn:q≠0) (prim:residue p≠0\/residue q≠0) :
  ∀ (y:L) (m:ℕ),(¬Oi (tU 0 y p) (m+1)\/¬Oi (tU 0 y q) (m+1)) ->
  ∃ R:fHU B p q d e,(∀e∈R.events,e.1.head?=some y->e.2<=m) /\
   (R.events.map (b2h y)).sum<=m:=by
 obtain⟨cap,auZ,Er,spend⟩:=uAup B p q d e dp ep pd qd pn qn prim
 let E:=Er.core
 let events:=E.trees.flatMap TJ.entries
 intro y m higher
 have bound:∀ t∈E.trees,t.center.eval 0=y->t.mass<=m:=by
  intro t ht ey
  obtain⟨y',cy,op,oq,_⟩:=Er.exactRoots t ht
  rw[cy,eval_C] at ey
  subst y'
  by_contra! h
  exact higher.elim (fun a=>a (djn _ h op)) (fun b=>b (djn _ h oq))
 refine⟨⟨events,hKt E.trees E.admissible E.distinct,?_,?_,?_,?_,?_⟩,?_,?_⟩
 ·intro x mem
  obtain⟨t,ht,xt⟩:=List.mem_flatMap.mp mem
  exact t.dw5 (E.admissible t ht) x xt
 ·intro x mem
  obtain⟨t,_,xt⟩:=List.mem_flatMap.mp mem
  exact t.cN9 x xt
 ·unfold aOY
  rw[cMk]
  have eq:(E.trees.map (fun t=>(t.entries.map (fun e=>e.2^2)).sum))=
    E.trees.map TJ.aCD:=by
   apply List.map_congr_left
   intro c _
   exact c.elp
  rw[eq]
  exact spend
 ·intro s sn le
  unfold aAQ
  rw[cMk]
  have eq:(E.trees.map (fun t=>(t.entries.map (fun e=>if aiG e.1 s then e.2 else 0)).sum))=
    E.trees.map (fun t=>t.acw s):=by
   apply List.map_congr_left
   intro c _
   exact c.emN s
  rw[eq]
  exact E.earns s sn le
 ·intro j hj
  obtain⟨tree,ht,he⟩:=List.mem_flatMap.mp hj
  have tm:tree.mass<=(E.trees.map TJ.mass).sum:=by
   apply List.le_sum_of_mem
   exact List.mem_map.mpr ⟨tree,ht,rfl⟩
  exact(tree.elv (E.admissible tree ht) j he).trans
   (tm.trans (E.mass.trans auZ))
 ·intro e he first
  obtain⟨t,ht,et⟩:=List.mem_flatMap.mp he
  obtain⟨r,er⟩:=t.csA e et
  exact(t.elv (E.admissible t ht) e et).trans
   (bound t ht (by simpa [er] using first))
 ·exact jUq y m E.trees E.admissible E.distinct bound
private theorem hRk (f h:BiPoly L):resultant h f 4 5=resultant f h 5 4:=by
 simpa only [show (-1:L[X])^(4*5:ℕ)=1 by norm_num,one_mul] using
  (resultant_comm h f 4 5)
private theorem hN0 (f h:BiPoly L) (hz:resultant f h 5 4≠0) :
  f≠0/\h≠0:=by
 constructor
 ·intro e
  apply hz
  rw[e,resultant_zero_left]
  simp
 ·intro e
  apply hz
  rw[e,resultant_zero_right]
  simp
theorem djL (p:L[X]) (x:L) (pn:p≠0) :
  rootMultiplicity 0 (taylor x p)=rootMultiplicity x p:=by
 have tn:taylor x p≠0:=fun z=>pn ((taylorEquiv x).injective (by simpa using z))
 have e (m:ℕ):m<=rootMultiplicity 0 (taylor x p)↔m<=rootMultiplicity x p:=by
  rw[le_rootMultiplicity_iff tn,le_rootMultiplicity_iff pn,C_0,sub_zero]
  exact uqU _ _ _
 exact le_antisymm ((e _).mp le_rfl) ((e _).mpr le_rfl)
theorem l17 (B:ℕ) (f h:BiPoly L) (x:L)
  (fc:f.natDegree<=5) (hc:h.natDegree=4)
  (prim:residue (tU x 0 f)≠0\/residue (tU x 0 h)≠0) (rn:resultant f h 5 4≠0)
  (y:L) (m:ℕ)
  (hm:¬Oi (tU x y f) (m+1)\/¬Oi (tU x y h) (m+1)) :
  ∃ E:bOe (taylor x (resultant f h 5 4)) 0,
  (∀e∈E.entries,e.1.head?=some y->e.2<=m) /\
  (E.entries.map (fun e=>if e.1.length=2/\e.1.head?=some y then e.2 else 0)).sum<=m/\∀ P:L[X],
   h.eval P≠0->f.eval P=h.eval P*P.derivative->rootMultiplicity x (h.eval P)<=B ->
   aAQ E.entries (taylor x P)=rootMultiplicity x (h.eval P):=by
 let fₓ:=tU x 0 f
 let hₓ:=tU x 0 h
 have hd:hₓ.natDegree=4:=(uo8 h x 0).trans hc
 have fd:fₓ.natDegree<=5:=(uo8 f x 0).le.trans fc
 have en:resultant hₓ fₓ 4 5=taylor x (resultant f h 5 4):=by
  rw[djO h f x 0 4 5 hc fc,hRk]
  simp[taylor_apply,add_comm]
 have nz:resultant fₓ hₓ 5 4≠0:=by
  rw[<-hRk,en]
  exact fun z=>rn ((taylorEquiv x).injective (by simpa using z))
 obtain⟨fne,hne⟩:=hN0 _ _ nz
 have hh:h≠0:=(hN0 _ _ rn).2
 obtain⟨E,one,two⟩:=l19 B hₓ fₓ 4 5 (by decide) (by decide) hd.le fd hne fne
  prim.symm y m (by unfold hₓ fₓ;rw[hzc,hzc];exact hm.symm)
 refine⟨⟨E.events,E.distinct,E.positive,E.nonemptyKey,?_,by simpa using E.weightUpper⟩,one,two,?_⟩
 ·simpa only [zero_add,<-en] using E.spend
 ·intro P hn graph bound
  have he:hₓ.eval (taylor x P)=taylor x (h.eval P):=by
   simpa only [C_0,sub_zero] using unu P h x 0
  have fe:fₓ.eval (taylor x P)=taylor x (f.eval P):=by
   simpa only [C_0,sub_zero] using unu P f x 0
  have hn':hₓ.eval (taylor x P)≠0:=by
   rw[he]
   exact fun z=>hn ((taylorEquiv x).injective (by simpa using z))
  have eq:fₓ.eval (taylor x P)=hₓ.eval (taylor x P)*(taylor x P).derivative:=by
   rw[he,fe,graph,taylor_mul,taylor_derivative]
  have er:ulg hₓ fₓ (taylor x P)=rootMultiplicity x (h.eval P):=by
   rw[fsj hₓ fₓ _ _ hn' eq,he]
   exact djL _ _ hn
  exact(E.aQc _ hn' (by rw[er];exact bound)).trans er
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2] [Infinite L]
private theorem mF8 (m:ℕ) (f h v w:BiPoly L) (x y:L)
  (dv:afW (tU x y f)=C (X:L[X])^m*v)
  (dw:afW (tU x y h)=C (X:L[X])^m*w)
  (ve:∀ i,i%2=1->(residue v).coeff i=0)
  (we:∀ i,i%2=1->(residue w).coeff i=0)
  (aij:residue v≠0\/residue w≠0) :
  ∃ G:L[X],G≠0/\G.natDegree<=m+1/\∀ P:L[X],
   P.eval x=y->f.eval P=h.eval P*P.derivative ->
   G.eval ((taylor x P).coeff 1)=0 /\
   (m=2->3<=G.roots.toFinset.card->h.eval P≠0->rootMultiplicity x (h.eval P)<=m):=by
 have deriv (a:L[X]) (ha:∀ i,i%2=1->a.coeff i=0):a.derivative=0:=by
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
  exact aij.elim (fun p=>p z) (fun p=>p d)
 have gd:G.natDegree<=m+1:=by
  apply(natDegree_add_le _ _).trans
  have u:=uzK _ _ _ dv
  have v:=uzK _ _ _ dw
  have t:=natDegree_mul_le (p:=(X:L[X])) (q:=residue w)
  rw[natDegree_X] at t
  exact max_le (by omega) (t.trans (by omega))
 refine⟨G,gn,gd,?_⟩
 ·intro P fit eq
  have candidate:(taylor x P-C y).eval 0=0:=by simp[taylor_eval,fit]
  obtain⟨U,u⟩:=X_dvd_iff.mpr (by simpa only [coeff_zero_eq_eval_zero] using candidate)
  have q (a b:BiPoly L) (d:afW (tU x y a)=C (X:L[X])^m*b) :
    (X:L[X])^m*b.eval U=taylor x (a.eval P):=by
   have e:(C (X:L[X])*X:BiPoly L).eval U=taylor x P-C y:=by
    rw[eval_mul,eval_C,eval_X]
    exact u.symm
   have t:=congrArg (fun a:BiPoly L=>a.eval U) d
   simp only[afW,coe_compRingHom,eval_comp,e,eval_mul,eval_pow,eval_C,unu] at t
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
   have E:=congrArg (fun p:L[X]=>p.coeff 1) u
   rw[coeff_sub,coeff_C] at E
   have ed:(X*U).coeff 1=U.coeff 0:=by simpa only [Nat.zero_add] using coeff_X_mul U 0
   rw[if_neg (by decide:(1:ℕ)≠0),sub_zero,ed,coeff_zero_eq_eval_zero] at E
   exact E.symm
  rw[first] at J
  have gx:G.IsRoot ((taylor x P).coeff 1):=by
   simp only[IsRoot,G,eval_add,eval_mul,eval_X,J,mul_comm ((taylor x P).coeff 1),
    CharTwo.add_self_eq_zero]
  refine⟨gx,?_⟩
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
  rw[<-djL _ _ hn,<-q _ _ dw,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) wn)]
  have w0:rootMultiplicity 0 (w.eval U)=0:=rootMultiplicity_eq_zero n
  rw[w0,add_zero,me,pow_two,rootMultiplicity_mul (mul_ne_zero X_ne_zero X_ne_zero)]
  simp[show rootMultiplicity 0 (X:L[X])=1 by simpa using (rootMultiplicity_X_sub_C_self (x:=(0:L)))]
theorem l2d (f h:BiPoly L) (x y:L)
  (k m:ℕ) (low:k<=1) (shape:m=2*k-1\/m=2*k)
  (fo:Oi (tU x y f) m) (ho:Oi (tU x y h) m)
  (exactm:¬Oi (tU x y f) (m+1)\/¬Oi (tU x y h) (m+1))
  (hodd:∀j:ℕ,j%2=1->(tU x y h).coeff j=0)
  (fodd:∀a b:ℕ,a%2=1->b%2=1->((tU x y f).coeff b).coeff a=0) :
  ∃ U:Finset L,U.card<=m+1/\∀ P:L[X],f.eval P=h.eval P*P.derivative ->
   m≠1->(taylor x P).eval 0=y->(taylor x P).coeff 1∈U /\
    (m=2->3<=U.card->h.eval P≠0->rootMultiplicity x (h.eval P)<=m):=by
 classical
 by_cases one:m=1
 ·exact⟨∅,by simp,fun _ _ h=>(h one).elim⟩
 have even:m%2=0:=by omega
 obtain⟨v,dv⟩:=upL _ _ fo
 obtain⟨w,dw⟩:=upL _ _ ho
 have ve:=hRh _ _ _ (fun j odd le=>fodd _ j (by omega) odd) dv
 have we:=hRh _ _ _ (fun j odd _=>by rw[hodd j odd,coeff_zero]) dw
 have prim:residue v≠0\/residue w≠0:=exactm.imp
  (fun p=>uxE _ _ _ fo p dv)
  (fun p=>uxE _ _ _ ho p dw)
 obtain⟨G,gn,gd,hit⟩:=mF8 m f h v w x y dv dw ve we prim
 refine⟨G.roots.toFinset,(Multiset.toFinset_card_le _).trans ((card_roots' _).trans gd),?_⟩
 intro P graph _ atzero
 obtain⟨g,b⟩:=hit P (by simpa [taylor_apply] using atzero) graph
 exact⟨Multiset.mem_toFinset.mpr ((mem_roots gn).mpr g),b⟩
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2] [Infinite L]
theorem lO6 (B:ℕ) (f h:BiPoly L) (x y:L)
  (fc:f.natDegree<=5) (hc:h.natDegree=4)
  (prim:residue (tU x 0 f)≠0\/residue (tU x 0 h)≠0) (rn:resultant f h 5 4≠0)
  (k m:ℕ) (low:k<=1) (shape:m=2*k-1\/m=2*k)
  (fo:Oi (tU x y f) m) (ho:Oi (tU x y h) m)
  (exactm:¬Oi (tU x y f) (m+1)\/¬Oi (tU x y h) (m+1))
  (hodd:∀j:ℕ,j%2=1->(tU x y h).coeff j=0)
  (fodd:∀a b:ℕ,a%2=1->b%2=1->((tU x y f).coeff b).coeff a=0)
  (fe:∀j,(tU x y f).coeff (2*j+1)=((tU x y h).coeff (2*j)).derivative) :
  ∃ d:VU L,d.cost<=10000^2*(rootMultiplicity x (resultant f h 5 4)) +
   (if k=0 then 40500^2/2 else 2450250000) /\
  [y]∈d.keys/\(k=1->42500<=d.wt [y]) /\
  ∀ P:L[X],h.eval P≠0->f.eval P=h.eval P*P.derivative ->
   rootMultiplicity x (h.eval P)<=B ->
   10000*rootMultiplicity x (h.eval P)+(if P.eval x=y then 40500 else 0)<=d.acw (taylor x P) /\
    d.count (taylor x P)<=rootMultiplicity x (h.eval P)+2:=by
 obtain⟨E,one,two,aQc⟩:=l17 B f h x fc hc prim rn y m exactm
 obtain⟨U,sz,slope⟩:=l2d f h x y k m low shape fo ho exactm hodd fodd
 let V:=U.filter fun z=>∃P:L[X],(taylor x P).eval 0=y/\(taylor x P).coeff 1=z /\
    h.eval P≠0/\f.eval P=h.eval P*P.derivative/\rootMultiplicity x (h.eval P)<=B
 have vu:V.card<=U.card:=Finset.card_filter_le _ _
 have rich:m=2->3<=V.card -> ∀z∈V,∃P:L[X],
    P.eval 0=y/\P.coeff 1=z/\aAQ E.entries P<=2:=by
  intro mm cnt z hz
  obtain⟨_,P,py,pz,hn,gr,le⟩:=Finset.mem_filter.mp hz
  refine⟨taylor x P,py,pz,?_⟩
  rw[aQc P hn gr le]
  exact((slope P gr (by omega) py).2 mm (cnt.trans vu) hn).trans mm.le
 have tn:taylor x (resultant f h 5 4)≠0 :=
  fun z=>rn ((taylorEquiv x).injective (by simpa using z))
 have cap:aOY E.entries<=rootMultiplicity x (resultant f h 5 4):=by
  rw[<-djL _ _ rn,le_rootMultiplicity_iff tn,C_0,sub_zero]
  simpa only [zero_add] using E.spend
 by_cases pair:m=2/\V.card=2
 ·obtain⟨rfl,szV⟩:=pair
  obtain⟨d,c,raw,keys,wts⟩:=u8R E.entries E.distinct E.positive E.nonemptyKey
  have ws (s:List L) (hy:s.head?=some y):
    bui.weight d s=0\/bui.weight d s=10000\/bui.weight d s=20000:=by
   unfold bui.weight
   by_cases h:s∈d.keys
   ·obtain⟨n,hn⟩:=(keys _).mp h
    have wt:d.wt s=10000*n:=wts (s,n) hn
    have le:n<=2:=one (s,n) hn hy
    rw[ite_eq_left h,wt]
    omega
   ·exact Or.inl (ite_eq_right h)
  let F (P:L[X]):Prop:=h.eval P≠0/\f.eval P=h.eval P*P.derivative/\rootMultiplicity x (h.eval P)<=B
  have full (z:L) (hz:z∈V):∃P,F P/\(taylor x P).eval 0=y/\(taylor x P).coeff 1=z:=by
   obtain⟨_,P,py,pz,hp⟩:=Finset.mem_filter.mp hz
   exact⟨P,hp,py,pz⟩
  have hit (P:L[X]) (hp:F P) (py:(taylor x P).eval 0=y):(taylor x P).coeff 1∈V:=
   Finset.mem_filter.mpr ⟨(slope P hp.2.1 (by decide) py).1,P,py,rfl,hp⟩
  have value (P:L[X]) (hp:F P):d.acw (taylor x P)=10000*rootMultiplicity x (h.eval P):=by
   rw[(raw _).1,aQc P hp.1 hp.2.1 hp.2.2]
  obtain⟨e,MS,ekey,ewt,pay⟩:=bui.branch f h x y fc hc fo ho exactm hodd fodd fe V szV d ws F
   (fun _ hp=>⟨hp.1,hp.2.1⟩) value full hit
  refine⟨e,?_,ekey,fun _=>ewt,?_⟩
  ·rw[c] at MS
   rw[ite_eq_right (show k≠0 by omega)]
   exact MS.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ cap) _)
  intro P pn eq b
  have hp:F P:=⟨pn,eq,b⟩
  obtain⟨acw,count⟩:=pay P hp
  rw[value P hp,show (taylor x P).eval 0=P.eval x by simp[taylor_apply]] at acw
  have cnt:=(raw (taylor x P)).2
  rw[aQc P pn eq b] at cnt
  exact⟨acw,count.trans (Nat.add_le_add_right cnt _)⟩
 obtain⟨d,cost,dkey,dwt,acw⟩:=l16 E y k m low shape
  (fun e he first=>one e he (by rw[first];rfl)) two V (vu.trans sz) pair rich
 refine⟨d,?_,dkey,dwt,?_⟩
 ·exact cost.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ cap) _)
 ·intro P pn eq b
  have r:=acw (taylor x P) (fun mm py=>Finset.mem_filter.mpr
   ⟨(slope P eq mm py).1,P,py,rfl,pn,eq,b⟩)
  rw[aQc P pn eq b,show (taylor x P).eval 0=P.eval x by simp[taylor_apply]] at r
  exact r
end
end ProximityPrize.SubmissionBinaryLower.Ew
end
section
namespace ProximityPrize.SubmissionBinaryLower.Ew
open Polynomial ubi NQ lY
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority:=high) "X" => Polynomial.X
open ukp ubw ucZ LG ucb
open ubl (wY)
namespace TK
variable {u₀ u₁:I->K} {q:ℕ} (g:Model u₀ u₁ q)
local notation "Q" => K[X][X]
local notation "CP" => ContactPoly (Polynomial K)
private theorem jUr (p:Q) (ip:Irreducible p):∃ k j,¬p∣(g.F.coeff k).coeff j:=by
 by_contra! h
 have div:C (C p)∣g.F:=(C_dvd_iff_dvd_coeff _ _).mpr
  (fun k=>(C_dvd_iff_dvd_coeff _ _).mpr (h k))
 obtain⟨r,rr⟩:=div
 have ur:=(g.irreducible.isUnit_or_isUnit rr).resolve_left
  (fun u=>ip.not_isUnit (isUnit_C.mp (isUnit_C.mp u)))
 have ht:=g.slope
 rw[rr] at ht
 have l:=natDegree_mul_le (p:=(C (C p):CP)) (q:=r)
 rw[ht,natDegree_C,natDegree_eq_zero_of_isUnit ur] at l
 exact(by omega)
theorem hEB (cap:g.WF<=5677590) (k j:ℕ) :
  ((g.F.coeff k).coeff j).natDegree<=5677590/\TS ((g.F.coeff k).coeff j)<=1811:=by
 let r:=(g.F.coeff k).coeff j
 constructor
 ·by_cases eq:r=0
  ·change r.natDegree<=_
   simp[eq]
  have t:=(ug4 _ _ _).mp g.fw.le k j r.natDegree
   (by change r.coeff r.natDegree≠0;rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr eq)
  exact le_trans (Nat.le.intro (by simp[Nat.add_assoc]:r.natDegree+(j*wY+k*(wY-1))=r.natDegree+j*wY+k*(wY-1))) (t.trans cap)
 ·apply(uur _ _).mpr
  intro i
  by_cases hz:r.coeff i=0
  ·change (r.coeff i).natDegree<=_
   simp[hz]
  exact(Nat.le_add_right _ _).trans ((aQ1 _ _ _).mp g.qz k j i hz)
private theorem hR9 (p:Q):wdegBi 0 p<=TS p:=by
 apply(uoe _ _ _).mpr
 intro j i nz
 rw[mul_zero,add_zero]
 exact(le_natDegree_of_ne_zero nz).trans ((uur p _).mp le_rfl _)
noncomputable def bAO (z:K):K[X] →+* L:=ι.comp (evalRingHom z)
noncomputable def aVt (z:K) (v:L):Prop :=
 ∀ k j:ℕ,(((g.F.coeff k).coeff j).map (bAO z)).eval v=0
private def eHB (p:Q):Prop := ∃b:K[X],b≠0 /\
 b.natDegree<=5677590*TS p+p.natDegree*1811 /\
 ∀ (z:K) (v:L),(p.map (bAO z))≠0->(p.map (bAO z)).eval v=0->aVt g z v->b.eval z=0
private theorem fnh (p:Q) (dp:p.natDegree=0):eHB g p:=by
 refine⟨1,one_ne_zero,by simp,?_⟩
 intro z v nz ev _
 have de:=natDegree_map_le (p:=p) (f:=bAO z)
 have he:=eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (de.trans dp.le))
 rw[he,eval_C] at ev
 exact(nz (he.trans (by rw[ev,C_0]))).elim
private theorem liv (cap:g.WF<=5677590) (p:Q) (ip:Irreducible p):eHB g p:=by
 by_cases dz:p.natDegree=0
 ·exact fnh g p dz
 obtain⟨k,j,nd⟩:=jUr g p ip
 let r:=(g.F.coeff k).coeff j
 have rn:=u9j.hRj p r ip (by omega) nd
 refine⟨_,rn,?_,?_⟩
 ·obtain⟨rd,s⟩:=hEB g cap k j
  have d:=urX 0 _ 1811 p.natDegree r.natDegree p r
   (hR9 p) ((hR9 r).trans s) le_rfl le_rfl
  rw[mul_zero,Nat.sub_zero] at d
  exact d.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ rd) _)
 ·intro z v _ ev all
  have h:=uoN.u7K
   (natDegree_map_le (p:=p) (f:=bAO z)) (natDegree_map_le (p:=r) (f:=bAO z))
   (by omega) ev (all k j)
  rw[resultant_map_map] at h
  exact ι.injective (h.trans (map_zero ι).symm)
private theorem liu (cap:g.WF<=5677590) (p:Q):eHB g p:=by
 induction p using WfDvdMonoid.induction_on_irreducible with
 | zero=>exact fnh g 0 natDegree_zero
 | unit u hu=>exact fnh g u (natDegree_eq_zero_of_isUnit hu)
 | mul u i un ip ih =>
  obtain⟨b,bn,bd,bz⟩:=liv g cap i ip
  obtain⟨a,an,ad,az⟩:=ih
  refine⟨b*a,mul_ne_zero bn an,?_,?_⟩
  ·rw[natDegree_mul bn an,natDegree_mul ip.ne_zero un,ehG ip.ne_zero un]
   omega
  ·intro z v nz ev all
   rw[Polynomial.map_mul,mul_ne_zero_iff] at nz
   rw[Polynomial.map_mul,eval_mul,mul_eq_zero] at ev
   rw[eval_mul]
   exact ev.elim (fun e=>mul_eq_zero_of_left (bz z v nz.1 e all) _)
    (fun e=>mul_eq_zero_of_right _ (az z v nz.2 e all))
def aXg (z:K):Prop :=
 (∀v:L,¬aVt g z v)/\wdeg wY (ubu g.F z)=g.WF
theorem fnN (l:5242874<=g.WF) (cap:g.WF<=5677590) :
  ∃A:Finset K,A.card<=21000000000/\∀z:K,z∉A->aXg g z:=by
 classical
 have hw:=(ug4 _ _ _).mp g.fw.le
 have top:∃k j i:ℕ,((g.F.coeff k).coeff j).coeff i≠0/\i+j*wY+k*(wY-1)=g.WF:=by
  by_contra! no
  have d:wdeg wY g.F<=g.WF-1:=by
   apply(ug4 _ _ _).mpr
   intro k j i n
   have:=hw k j i n
   have:=no k j i n
   omega
  rw[g.fw] at d
  omega
 obtain⟨k,j,i,n,e⟩:=top
 let p:=(g.F.coeff k).coeff j
 obtain⟨b,bn,bd,bz⟩:=liu g cap p
 have bn':b*p.coeff i≠0:=mul_ne_zero bn n
 refine⟨(b*p.coeff i).roots.toFinset,?_,?_⟩
 ·have c:=((aQ1 _ _ _).mp g.qz k j i n)
  have h:=hEB g cap k j
  apply(Multiset.toFinset_card_le _).trans
  apply(card_roots' _).trans
  rw[natDegree_mul bn n]
  unfold p at *
  omega
 intro z nz
 have none:(b*p.coeff i).eval z≠0 :=
  fun h=>nz (Multiset.mem_toFinset.mpr ((mem_roots bn').mpr h))
 rw[eval_mul,mul_ne_zero_iff] at none
 constructor
 ·intro v jR
  apply none.1 (bz z v _ (jR k j) jR)
  intro zp
  have le:(p.map (bAO z)).coeff i=(0:L[X]).coeff i:=congrArg (fun t:L[X]=>t.coeff i) zp
  rw[coeff_map,coeff_zero] at le
  exact none.2 (ι.injective (le.trans (map_zero ι).symm))
 ·apply le_antisymm
  ·apply(ug4 _ _ _).mpr
   intro c a d nd
   apply hw c a d
   intro eq
   apply nd
   simp[ubu,coeff_map,eq]
  ·have h:((ubu g.F z).coeff k |>.coeff j).coeff i≠0:=by
    simpa only [ubu,coeff_map,coe_mapRingHom,coe_evalRingHom] using none.2
   exact e.ge.trans ((ug4 _ _ _).mp le_rfl _ _ _ h)
end TK
end ProximityPrize.SubmissionBinaryLower.Ew
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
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
local notation (priority:=high) "X" => Polynomial.X
open ucb BCHKSSubstitutionVanish
open ubx (uhQ)
namespace eHD
end eHD
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
namespace ProximityPrize.SubmissionBinaryLower.Ew
open Polynomial ubi NQ
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
section
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2]
variable [Infinite L]
section
theorem hG4 {r:L[X]} {x:L} (rn:r≠0) {n:ℕ} (E:bOe (taylor x r) n) :
  n+aOY E.entries<=rootMultiplicity x r:=by
 have tn:taylor x r≠0:=fun z=>rn ((taylorEquiv x).injective (by simpa using z))
 rw[<-djL _ _ rn,le_rootMultiplicity_iff tn,C_0,sub_zero]
 exact E.spend
theorem hG5 {r:L[X]} {x:L} (rn:r≠0) {n:ℕ} (E:bOe (taylor x r) n)
  (long:∀e∈E.entries,1< e.1.length) (y:L) (v:ℕ) (large:10000<=v/\5∣v) :
  ∃d:VU L,d.cost+10000^2*n<=10000^2*rootMultiplicity x r+v^2 /\
   [y]∈d.keys/\d.wt [y]=v/\∀P:L[X],
    d.acw (taylor x P)=10000*aAQ E.entries (taylor x P)+(if P.eval x=y then v else 0) /\
    d.count (taylor x P)<=aAQ E.entries (taylor x P)+(if P.eval x=y then 1 else 0):=by
 obtain⟨d,c,rwds,keys,_⟩:=u8R E.entries E.distinct E.positive E.nonemptyKey
 have no:[y] ∉ d.keys:=by
  intro hy
  obtain⟨m,hm⟩:=(keys _).mp hy
  have:=long _ hm
  simp at this
 let e:VU L:=⟨{[y]},fun _=>v,by simp,fun _ _=>large⟩
 refine⟨d.aBR e,?_,?_,?_,?_⟩
 ·have cap:=hG4 rn E
  rw[VU.u7x,c]
  simp only[e,VU.cost,Finset.sum_singleton,if_neg no,mul_zero,add_zero]
  omega
 ·exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton_self _))
 ·simp[VU.aBR,e,no]
 ·intro P
  have h:aiG [y] (taylor x P)↔P.eval x=y:=by
   simp[aiG,coeff_zero_eq_eval_zero,taylor_apply]
  obtain⟨r,k⟩:=rwds (taylor x P)
  refine⟨?_,(VU.u48 _ _ _).trans (Nat.add_le_add k ?_)⟩
  ·rw[VU.u49,r]
   simp only[e,VU.acw,Finset.sum_singleton,h]
  ·simp only[e,VU.count,Finset.sum_singleton,h,le_refl]
theorem mjq (B:ℕ) (f h:BiPoly L) (x y a:L)
  (fc:f.natDegree<=5) (hc:h.natDegree=4) (regular:a≠0) (rn:resultant f h 5 4≠0)
  (ho:Oi (tU x y h) 3)
  (ko:Oi (aim (tU x y f) (tU x y h)) 5)
  (alk:residue (tU x y h)=monomial 4 a) :
  ∃d:VU L,d.cost<=10000^2*rootMultiplicity x (resultant f h 5 4)+3870250000 /\
   [y]∈d.keys/\d.wt [y]=70500/\∀P:L[X],h.eval P≠0->f.eval P=h.eval P*P.derivative ->
    rootMultiplicity x (h.eval P)<=B ->
    10000*rootMultiplicity x (h.eval P)+(if P.eval x=y then 40500 else 0)<=d.acw (taylor x P) /\
    d.count (taylor x P)+(if P.eval x=y then 2 else 0)<=rootMultiplicity x (h.eval P):=by
 obtain⟨E,long,rwd⟩:=lO7 B f h x y a fc hc regular rn ho ko alk
 obtain⟨d,c,key,wt,e⟩:=hG5 rn E long y 70500 ⟨by decide,by decide⟩
 refine⟨d,by omega,key,wt,?_⟩
 intro P hn eq cap
 obtain⟨r,k⟩:=e P
 have:=rwd P hn eq cap
 split_ifs at *<;>omega
theorem mLM (B:ℕ) (f h:BiPoly L) (x y:L)
  (fc:f.natDegree<=5) (hc:h.natDegree=4) (rn:resultant f h 5 4≠0)
  (ho:Oi (tU x y h) 5)
  (he:¬Oi (tU x y h) 6)
  (ko:Oi (aim (tU x y f) (tU x y h)) 7) :
  ∃d:VU L,d.cost<=10000^2*rootMultiplicity x (resultant f h 5 4)+7100000000 /\
   [y]∈d.keys/\d.wt [y]=100000 /\
   ∀P:L[X],P.eval x=y->h.eval P≠0->f.eval P=h.eval P*P.derivative ->
    rootMultiplicity x (h.eval P)<=B ->
    10000*rootMultiplicity x (h.eval P)+40500+9500<=d.acw (taylor x P) /\
    d.count (taylor x P)+2<=rootMultiplicity x (h.eval P):=by
 obtain⟨E,long,rwd⟩:=lO8 B f h x y fc hc rn ho he ko
 obtain⟨d,c,key,wt,e⟩:=hG5 rn E long y 100000 ⟨by decide,by decide⟩
 refine⟨d,by omega,key,wt,?_⟩
 intro P fit hn eq cap
 obtain⟨r,k⟩:=e P
 have:=rwd P fit hn eq cap
 simp only[if_pos fit] at r k
 omega
end
section
private theorem hRl (f h:BiPoly L):resultant h f 4 5=resultant f h 5 4:=by
 simpa only [show (-1:L[X])^(4*5:ℕ)=1 by norm_num,one_mul] using
  (resultant_comm h f 4 5)
private theorem hN1 (f h:BiPoly L) (hz:resultant f h 5 4≠0) :
  f≠0/\h≠0:=by
 constructor
 ·intro e
  apply hz
  rw[e,resultant_zero_left]
  simp
 ·intro e
  apply hz
  rw[e,resultant_zero_right]
  simp
theorem l8v (B:ℕ) (f h:BiPoly L) (x:L)
  (fc:f.natDegree<=5) (hc:h.natDegree=4)
  (prim:residue (tU x 0 f)≠0\/residue (tU x 0 h)≠0) (rn:resultant f h 5 4≠0)
  :
  ∃ E:bOe (taylor x (resultant f h 5 4)) 0,
  ∀ P:L[X],
   h.eval P≠0->f.eval P=h.eval P*P.derivative->rootMultiplicity x (h.eval P)<=B ->
   aAQ E.entries (taylor x P)=rootMultiplicity x (h.eval P):=by
 let fₓ:=tU x 0 f
 let hₓ:=tU x 0 h
 have hd:hₓ.natDegree=4:=(uo8 h x 0).trans hc
 have fd:fₓ.natDegree<=5:=(uo8 f x 0).le.trans fc
 have en:resultant hₓ fₓ 4 5=taylor x (resultant f h 5 4):=by
  rw[djO h f x 0 4 5 hc fc,hRl]
  simp[taylor_apply,add_comm]
 have nz:resultant fₓ hₓ 5 4≠0:=by
  rw[<-hRl,en]
  exact fun z=>rn ((taylorEquiv x).injective (by simpa using z))
 obtain⟨fne,hne⟩:=hN1 _ _ nz
 have hh:h≠0:=(hN1 _ _ rn).2
 obtain⟨E⟩:=egp B hₓ fₓ 4 5 (by decide) (by decide) hd.le fd hne fne
  prim.symm
 refine⟨⟨E.events,E.distinct,E.positive,E.nonemptyKey,?_,by simpa using E.weightUpper⟩,?_⟩
 ·simpa only [zero_add,<-en] using E.spend
 ·intro P hn graph bound
  have he:hₓ.eval (taylor x P)=taylor x (h.eval P):=by
   simpa only [C_0,sub_zero] using unu P h x 0
  have fe:fₓ.eval (taylor x P)=taylor x (f.eval P):=by
   simpa only [C_0,sub_zero] using unu P f x 0
  have hn':hₓ.eval (taylor x P)≠0:=by
   rw[he]
   exact fun z=>hn ((taylorEquiv x).injective (by simpa using z))
  have eq:fₓ.eval (taylor x P)=hₓ.eval (taylor x P)*(taylor x P).derivative:=by
   rw[he,fe,graph,taylor_mul,taylor_derivative]
  have er:ulg hₓ fₓ (taylor x P)=rootMultiplicity x (h.eval P):=by
   rw[fsj hₓ fₓ _ _ hn' eq,he]
   exact djL _ _ hn
  exact(E.aQc _ hn' (by rw[er];exact bound)).trans er
theorem l8w (B:ℕ) (f h:BiPoly L) (x:L)
  (fc:f.natDegree<=5) (hc:h.natDegree=4)
  (prim:residue (tU x 0 f)≠0\/residue (tU x 0 h)≠0)
  (rn:resultant f h 5 4≠0) :
  ∃d:VU L,d.cost<=10000^2*rootMultiplicity x (resultant f h 5 4) /\
   ∀P:L[X],h.eval P≠0->f.eval P=h.eval P*P.derivative ->
    rootMultiplicity x (h.eval P)<=B ->
    10000*rootMultiplicity x (h.eval P)<=d.acw (taylor x P) /\
    d.count (taylor x P)<=rootMultiplicity x (h.eval P):=by
 obtain⟨E,aQc⟩:=l8v B f h x fc hc prim rn
 obtain⟨d,c,rwds,_,_⟩:=u8R E.entries E.distinct E.positive E.nonemptyKey
 have cap:=hG4 rn E
 refine⟨d,by omega,?_⟩
 intro P hn eq bound
 obtain⟨r,k⟩:=rwds (taylor x P)
 rw[aQc P hn eq bound] at r k
 exact⟨r.ge,k⟩
theorem lXJ (B w W H D:ℕ) (f h:BiPoly L)
  (wpos:0< w) (balanceW:W=H+(w-1)) (balance:W*4+H*5=D+w*(5*4))
  (fc:f.natDegree<=5) (hc:h.natDegree<=4)
  (fw:amw w W f) (hw:amw w H h)
  (rn:resultant f h 5 4≠0) (rd:(resultant f h 5 4).natDegree<=D)
  (prim:residue (aya w W f)≠0\/residue (aya w H h)≠0) :
  ∃d:VU L,d.cost<=10000^2*(D-(resultant f h 5 4).natDegree) /\
   ∀P:L[X],P.natDegree<=w->h.eval P≠0->f.eval P=h.eval P*P.derivative ->
    H-(h.eval P).natDegree<=B ->
    10000*(H-(h.eval P).natDegree)<=d.acw (reflect w P) /\
    d.count (reflect w P)<=H-(h.eval P).natDegree:=by
 obtain⟨E,aQc⟩:=lXL B w W H D f h wpos balanceW balance fc hc fw hw rn rd prim
 obtain⟨d,c,rwds,_,_⟩:=u8R E.entries E.distinct E.positive E.nonemptyKey
 have cap:aOY E.entries<=D-(resultant f h 5 4).natDegree:=by
  have nonzero:reflect D (resultant f h 5 4)≠0:=fun h=>rn (reflect_eq_zero_iff.mp h)
  rw[<-uuo _ _ rn rd,le_rootMultiplicity_iff nonzero,C_0,sub_zero]
  simpa only [zero_add] using E.spend
 refine⟨d,by omega,?_⟩
 intro P pd hn eq bound
 obtain⟨r,k⟩:=rwds (reflect w P)
 rw[aQc P pd hn eq bound] at r k
 exact⟨r.ge,k⟩
end
end
section
variable {L:Type*} [Field L] [CharP L 2]
namespace Ns
variable {I J R:Type*} (S:Finset I) (Q:Finset J) (V:Finset R)
variable (f:I->J→ℤ) (g:I->R→ℤ)
def gram (Q:Finset J) (f:I->J→ℤ) (s t:I):ℤ := ∑k∈Q,f s k*f t k
end Ns
end
end ProximityPrize.SubmissionBinaryLower.Ew
end
end UnitPackOfFourthGram47
section UnitSphere54Tickets
namespace ProximityPrize.SubmissionBinaryLower.Ew
open Polynomial ubi NQ
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2]
namespace u3i
noncomputable section
variable {I J:Type*} (S:Finset I) (Q:Finset J) (f:I->J→ℝ)
def dot (Q:Finset J) (f:I->J→ℝ) (s t:I):ℝ:= ∑k∈Q,f s k*f t k
def Pos (S:Finset I) (G:I->I→ℝ):Prop:=
 ∀w:I→ℝ,0<=∑i∈S,∑j∈S,w i*w j*G i j
theorem form (w:I→ℝ):
  (∑i∈S,∑j∈S,w i*w j*dot Q f i j) =
  ∑a∈Q,(∑i∈S,w i*f i a)^2:=by
 calc
  _ = ∑p∈S×ˢS,∑a∈Q,(w p.1*f p.1 a)*(w p.2*f p.2 a):=by
   rw[Finset.sum_product]
   refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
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
theorem eyf:Pos S (dot Q f):=by
 intro w
 rw[form]
 exact Finset.sum_nonneg fun _ _=>sq_nonneg _
theorem Pos.times {G:I->I→ℝ} (h:Pos S G):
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
theorem eqt (w:I→ℝ):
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
end ProximityPrize.SubmissionBinaryLower.Ew
section
namespace ProximityPrize.SubmissionBinaryLower.Ew
open Polynomial ubi NQ
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
section
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2]
namespace u3i
noncomputable section
section
variable {I J:Type*} (S:Finset I) (Q:Finset J) (f:I->J→ℝ)
def kO (b c:J) (x:ℝ):ℝ:=x^2+2*(if b=c then 0 else x^2)
theorem epg (b c:J) (x:ℝ):0<=kO b c x:=by
 unfold kO
 split_ifs<;>positivity
theorem row (b:J) (z:J→ℝ) (T:Finset J) (count:T.card<=2097152):
  3*(∑c∈T,z c)^2<=2097154*∑c∈T,kO b c (z c):=by
 let ys:=∑c∈T,z c
 have eq (c:J):
   6*2097154*ys*z c<=2097154^2*kO b c (z c)+3*ys^2+
   (if b=c then 6*ys^2 else 0):=by
  unfold kO
  split_ifs
  ·linarith only[sq_nonneg (2097154*z c-3*ys)]
  ·linarith only[sq_nonneg (2097154*z c-ys)]
 have sum:=Finset.sum_le_sum (s:=T) fun c _=>eq c
 simp only[<-Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
  Finset.sum_ite_eq] at sum
 have ct:(T.card:ℝ)<=2097152:=by exact_mod_cast count
 have extra:(if b∈T then 6*ys^2 else 0)<=6*ys^2:=by split_ifs<;>first | exact le_rfl | positivity
 unfold ys at *
 linarith only[sum,extra,mul_le_mul_of_nonneg_right ct (sq_nonneg (∑c∈T,z c))]
theorem triples (F:J->J->J→ℝ) (ab:∀b c d,F b c d=F c b d)
  (ac:∀b c d,F b c d=F d c b):
  (∑b∈Q,∑c∈Q,kO b c (F b c c)) <= ∑b∈Q,∑c∈Q,∑d∈Q,F b c d^2:=by
 let zs (b c:J):=if b=c then 0 else F b c c^2
 have eq (b c:J) (hb:b∈Q) (hc:c∈Q):
   zs b c+zs c b+(if b=c then∑d∈Q,F d b b^2 else 0) <= ∑d∈Q,F b c d^2:=by
  by_cases h:b=c
  ·subst c
   simp only[zs,if_true,zero_add]
   exact le_of_eq (Finset.sum_congr rfl fun d _=>by rw[ac])
  ·have h':c≠b:=Ne.symm h
   have hh:=Finset.sum_le_sum (s:=Q) (f:=fun d=>(if c=d then F b c c^2 else 0)+
    (if b=d then F c b b^2 else 0)) (g:=fun d=>F b c d^2) (by
     intro d hd
     by_cases h1:c=d
     ·subst d
      simp[h]
     by_cases h2:b=d
     ·subst d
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
 simp only[kO,Finset.sum_add_distrib,<-Finset.mul_sum]
 unfold zs at both
 linarith only[both]
end
section
variable {I J:Type*} (S:Finset I) (Q:Finset J) (f:I->J→ℝ)
theorem aUZ (T:Finset J) (sub:T⊆Q) (count:T.card<=2097152)
  (D:ℝ) (diag:∀i∈S,dot T f i i=D):
  Pos S (fun i j=>2097154*dot Q f i j^3-3*D^2*dot Q f i j):=by
 intro w
 simp only[mul_sub,mul_left_comm (w _ *w _) (2097154:ℝ),mul_left_comm (w _ *w _) (3*D^2),
  Finset.sum_sub_distrib,<-Finset.mul_sum,eqt,form]
 let F (b c d:J):= ∑i∈S,w i*(f i b*f i c*f i d)
 have ab (b c d:J):F b c d=F c b d:=Finset.sum_congr rfl fun i _=>by ring
 have ac (b c d:J):F b c d=F d c b:=Finset.sum_congr rfl fun i _=>by ring
 have tt (b:J): ∑c∈T,F b c c=D*(∑i∈S,w i*f i b):=by
  unfold F
  rw[Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi=>?_
  rw[<-diag i hi]
  unfold dot
  rw[Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _=>by ring
 have fQ5 (b:J):3*D^2*(∑i∈S,w i*f i b)^2<=2097154*∑c∈Q,kO b c (F b c c):=by
  rw[mul_assoc,<-mul_pow,<-tt]
  apply(row b (fun c=>F b c c) T count).trans
  exact mul_le_mul_of_nonneg_left
   (Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _=>epg _ _ _) (by norm_num)
 have both:=Finset.sum_le_sum (s:=Q) fun b _=>fQ5 b
 simp only[<-Finset.mul_sum] at both
 exact sub_nonneg.mpr (both.trans (mul_le_mul_of_nonneg_left (triples Q F ab ac) (by norm_num)))
end
section
variable {I J:Type*} (S:Finset I) (Q:Finset J) (f:I->J→ℝ)
end
section
variable {I J:Type*} (S:Finset I) (Q:Finset J) (f:I->J→ℝ)
end
section
variable {I J:Type*} (S:Finset I) (Q:Finset J)
end
section
variable {I J:Type*} (S:Finset I) (Q:Finset J)
def cqv (s:ℤ) (B:ℕ):Prop:=
 (s=516/\1600000000000000000<=B) \/
 (s=510/\489000000000000000<=B) \/
 (s=501/\274000000000000000<=B) \/
 (s=486/\164000000000000000<=B) \/
 (s=452/\93000000000000000<=B) \/
 (s=397/\66000000000000000<=B)
theorem high {budget:ℕ} (f:I->J→ℤ)
  (top:∀i∈S,Ns.gram Q f i i<=(budget:ℤ)*10000000000000000-10000000000000000)
  (pair:∀i∈S,∀j∈S,i≠j->Ns.gram Q f i j<=-10000000000000000):
  S.card<=budget:=by
 let G:=Ns.gram Q f
 have pos:0<=∑i∈S,∑j∈S,G i j:=by
  calc
   _ <= ∑k∈Q,(∑i∈S,f i k)^2:=Finset.sum_nonneg fun _ _=>sq_nonneg _
   _=_:=by
    unfold G Ns.gram
    simp_rw[pow_two,Finset.sum_mul,Finset.mul_sum]
    rw[Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _=>Finset.sum_comm
 have ub (i:I) (hi:i∈S):
   (∑j∈S,G i j)<=(budget:ℤ)*10000000000000000-(S.card:ℤ)*10000000000000000:=by
  calc
   _ <= ∑j∈S,((if i=j then (budget:ℤ)*10000000000000000 else 0)-10000000000000000:ℤ):=by
    refine Finset.sum_le_sum fun j hj=>?_
    split_ifs with h
    ·subst j
     exact top i hi
    ·exact pair i hi j hj h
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
namespace Ns
variable {I J:Type*} (S:Finset I) (Q:Finset J) (f:I->J→ℤ)
def phi (x:ℤ):=x^3+6750000000000*x^2-4*2250000000000^3
theorem amv (x:ℤ):phi x=(x-2250000000000)*(x+4500000000000)^2:=by
 unfold phi
 ring
end Ns
end
section
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2]
namespace Ns
abbrev cfl (L:Type*):=Σ _:Option L,List L
variable (s:Finset (Option L)) (d:Option L->VU L)
noncomputable def active:Finset (cfl L):=s.sigma fun k=>(d k).keys
end Ns
namespace lfu
noncomputable section
variable {I J:Type*} (S:Finset I) (Q:Finset J)
end
end lfu
namespace Ns
variable (s:Finset (Option L)) (d:Option L->VU L)
end Ns
end
end ProximityPrize.SubmissionBinaryLower.Ew
end
section
namespace ProximityPrize.SubmissionBinaryLower.Ew.Ns
open Polynomial ubi NQ lY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open TK
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
section
noncomputable def flag (p:Prop):=if p then (1:ℕ) else 0
noncomputable def exceptional (D:kA) (i:I):=flag (D.k i=2/\a D i=0)
noncomputable def one (D:kA) (i:I):=flag (D.k i=1)
noncomputable def zero (D:kA) (i:I):=flag (D.k i=0)
noncomputable def three (D:kA) (i:I):=flag (3<=D.k i)
noncomputable def hit (D:kA) (P:L[X]) (i:I):=flag (P.eval (x i)=y D i)
noncomputable def regular (D:kA):=Finset.univ.filter fun i=>D.k i=2
noncomputable abbrev uho (D:kA):=resultant (f D) (h D) 5 4
def i2P (D:kA) (P:L[X]):Prop :=
 P.natDegree<=1048575/\(h D).eval P≠0/\(f D).eval P=(h D).eval P*P.derivative
structure Cell (D:kA) (i:I) (d:VU L) (c:ℕ):Prop where
 spend:d.cost+3050000000*zero D i+1420000000*one D i <=
  10000^2*rootMultiplicity (x i) (uho D)+3870250000+3229750000*three D i+
   200000*c
 HO:i∈regular D->[y D i]∈d.keys/\d.wt [y D i]=70500
 aQc:∀ P:L[X],i2P D P->rootMultiplicity (x i) ((h D).eval P)<=H D ->
  10000*rootMultiplicity (x i) ((h D).eval P)+40500*hit D P i+9500*three D i+c <=
   d.acw (taylor (x i) P) /\
  d.count (taylor (x i) P)+2*hit D P i <=
   rootMultiplicity (x i) ((h D).eval P)+4*(zero D i+one D i)
end
section
noncomputable abbrev err (D:kA) := ∑i,exceptional D i
def lgA (D:kA):Prop:=
 ((∃s:pX D,ubQ.uqd s) \/
  2097163+11*(D.n3:ℤ)<=7*((D.W_F:ℤ)-5242874)+8*((D.n0:ℤ)+D.n1)) /\
 1000*(H D+4*(D.n0+D.n1))+1000*D.n0<=4517000000+2680*(D.n0+D.n1+D.n3)
structure aTr (D:kA):Prop where
 low:D.n0+D.n1<=122083
 high:D.n3<=52819
 exc:D.n0+D.n1+D.n3<=122083
 cap:H D<=4576897
 ok:lgA D
 cash80:1000*(H D+4*(D.n0+D.n1))+1000*D.n0<=4517900000+2678*(D.n0+D.n1+D.n3)
theorem cRH (p:I->Prop) [DecidablePred p]:(∑i,flag (p i))=(Finset.univ.filter p).card:=by
 rw[Finset.card_filter]
 exact Finset.sum_congr rfl fun _ _=>by unfold flag;split_ifs<;>rfl
theorem ch6 (D:kA):(∑i,zero D i)=D.n0:=by
 unfold kA.n0 zero
 rw[Finset.card_filter]
 exact Finset.sum_congr rfl fun _ _=>by unfold flag;split_ifs<;>rfl
theorem b5a (D:kA):(∑i,one D i)=D.n1:=by
 unfold kA.n1 one
 rw[Finset.card_filter]
 exact Finset.sum_congr rfl fun _ _=>by unfold flag;split_ifs<;>rfl
theorem b5b (D:kA):(∑i,three D i)=D.n3:=by
 unfold kA.n3 three
 rw[Finset.card_filter]
 exact Finset.sum_congr rfl fun _ _=>by unfold flag;split_ifs<;>rfl
theorem aGG (D:kA) :
  (regular D).card+D.n0+D.n1+D.n3=2097152:=by
 rw[<-ch6,<-b5a,<-b5b,regular,<-cRH]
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
noncomputable def aXJ (i:I):=some (x i)
theorem aer:Function.Injective x:=ι.injective.comp BinaryIRSProfile.domain.injective
theorem iIk:Function.Injective aXJ:=fun _ _ h=>aer (Option.some.inj h)
end
section
end
end ProximityPrize.SubmissionBinaryLower.Ew.Ns
end
section
namespace ProximityPrize.SubmissionBinaryLower.Ew
open Polynomial ubi NQ lY
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority:=high) "X" => Polynomial.X
section
open ubw ucZ ucb
open ubl (wY)
namespace TK
variable {u₀ u₁:I->K} {q:ℕ} {g:Model u₀ u₁ q}
variable {z:K} {P:K[X]} {A:Finset I} (d:Hz g z P A)
theorem ecv:d.D.F.natDegree<=1:=by
 rw[d.aed]
 exact natDegree_map_le.trans g.slope.le
theorem u8o:d.D.F=C d.D.f0+C d.D.f1*X:=by
 apply Polynomial.ext
 intro j
 rcases j with _|⟨j⟩
 ·simp[kA.f0,kA.f1]
 rcases j with _|⟨j⟩
 ·simp[kA.f0,kA.f1,coeff_mul_X]
 rw[coeff_eq_zero_of_natDegree_lt ((ecv d).trans_lt (by omega))]
 simp[coeff_mul_X]
theorem l2u (k j:ℕ):
  (((g.F.coeff k).coeff j).map (bAO z)) =
   ((d.D.F.coeff k).coeff j).map ι:=by
 rw[d.aed]
 simp only[ubu,coeff_map,coe_mapRingHom,Polynomial.map_map]
 rfl
theorem lhk (clean:aXg g z) (v:L):
  residue (tU v 0 (f d.D))≠0\/residue (tU v 0 (h d.D))≠0:=by
 by_contra! e
 have zero (r:BiPoly K) (hr:residue (tU v 0 (r.map (mapRingHom ι)))=0)
   (j:ℕ):((r.coeff j).map ι).eval v=0:=by
  rw[urd] at hr
  have hr':(r.map (mapRingHom ι)).map (evalRingHom v)=0:=by simpa using hr
  have ce:((r.map (mapRingHom ι)).map (evalRingHom v)).coeff j=(0:L[X]).coeff j:=
   congrArg (fun t:L[X]=>t.coeff j) hr'
  rw[coeff_map,coeff_map,coeff_zero] at ce
  exact ce
 apply clean.1 v
 intro k j
 rw[l2u d]
 rcases k with _|⟨k⟩
 ·simpa only [kA.f0] using zero _ e.1 j
 rcases k with _|⟨k⟩
 ·simpa only [kA.f1] using zero _ e.2 j
 rw[coeff_eq_zero_of_natDegree_lt ((ecv d).trans_lt (by omega))]
 simp
theorem ehm {D:kA}
  (prim:∀v:L,residue (tU v 0 (f D))≠0\/residue (tU v 0 (h D))≠0)
  (i:I) (hv:residue (sh D i)=0):residue (sf D i)≠0:=by
 intro fv
 have both:=prim (x i)
 unfold sf at fv
 unfold sh at hv
 rw[urd] at fv hv
 rw[urd,urd] at both
 have ze:=(taylorEquiv (y D i)).injective (by simpa using fv)
 have zh:=(taylorEquiv (y D i)).injective (by simpa using hv)
 exact both.elim (fun v=>v (by simp[ze])) (fun v=>v (by simp[zh]))
theorem lkl (clean:aXg g z):
  amw 1048575 d.D.W_F (f d.D)/\amw 1048575 (H d.D) (h d.D) /\
  (residue (aya 1048575 d.D.W_F (f d.D))≠0\/residue (aya 1048575 (H d.D) (h d.D))≠0):=by
 have eq:wdeg wY d.D.F=d.D.W_F:=by rw[d.aed,d.weight];exact clean.2
 have lo:5242874<=d.D.W_F:=by
  have:=d.D.hWF_lo
  unfold wY at this
  omega
 have bound (k j:ℕ) (nz:(d.D.F.coeff k).coeff j≠0):
   ((d.D.F.coeff k).coeff j).natDegree+j*1048575+k*1048574<=d.D.W_F:=
  (ug4 _ _ _).mp eq.le k j _ (by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr nz)
 have fCap:amw 1048575 d.D.W_F (f d.D):=by
  intro j n
  unfold f kA.f0 at n ⊢
  rw[coeff_map,coe_mapRingHom,Polynomial.map_ne_zero_iff ι.injective] at n
  rw[coeff_map,coe_mapRingHom,natDegree_map_eq_of_injective ι.injective]
  simpa only [zero_mul,add_zero] using bound 0 j n
 have hCap:amw 1048575 (H d.D) (h d.D):=by
  intro j n
  unfold h kA.f1 at n ⊢
  rw[coeff_map,coe_mapRingHom,Polynomial.map_ne_zero_iff ι.injective] at n
  rw[coeff_map,coe_mapRingHom,natDegree_map_eq_of_injective ι.injective]
  exact Nat.le_sub_of_add_le (by simpa only [one_mul] using bound 1 j n)
 refine⟨fCap,hCap,?_⟩
 have top: ∃k j i:ℕ,((d.D.F.coeff k).coeff j).coeff i≠0/\i+j*wY+k*(wY-1)=d.D.W_F:=by
  by_contra! no
  have d':wdeg wY d.D.F<=d.D.W_F-1:=by
   apply(ug4 _ _ _).mpr
   intro k j i n
   have:=(ug4 _ _ _).mp eq.le k j i n
   have:=no k j i n
   omega
  rw[eq] at d'
  omega
 obtain⟨k,j,i,n,e⟩:=top
 have kk:k<=1:=(le_natDegree_of_ne_zero (p:=d.D.F) (n:=k)
  (fun z=>n (by rw[z,coeff_zero,coeff_zero]))).trans (ecv d)
 have nz:(d.D.F.coeff k).coeff j≠0:=fun p=>n (by rw[p,coeff_zero])
 have lower:=le_natDegree_of_ne_zero n
 have upper:=bound k j nz
 unfold wY at e
 have exact':((d.D.F.coeff k).coeff j).natDegree+j*1048575+k*1048574=d.D.W_F:=by omega
 rcases Nat.eq_zero_or_pos k with kz|kp
 ·subst k
  left
  apply efG
  refine⟨j,?_,?_⟩
  ·simpa only [f,kA.f0,coeff_map,coe_mapRingHom,Polynomial.map_ne_zero_iff ι.injective] using nz
  ·simpa only [f,kA.f0,coeff_map,coe_mapRingHom,natDegree_map_eq_of_injective ι.injective,zero_mul,add_zero] using exact'
 ·have ko:k=1:=by omega
  subst k
  right
  apply efG
  refine⟨j,?_,?_⟩
  ·simpa only [h,kA.f1,coeff_map,coe_mapRingHom,Polynomial.map_ne_zero_iff ι.injective] using nz
  ·simp only[h,kA.f1,coeff_map,coe_mapRingHom,natDegree_map_eq_of_injective ι.injective,H]
   omega
theorem mqW (D:kA):
  (f D).natDegree<=5/\(h D).natDegree=4/\resultant (f D) (h D) 5 4≠0 /\
  (resultant (f D) (h D) 5 4).natDegree<=R D:=by
 have inj:Function.Injective (mapRingHom ι):=Polynomial.map_injective ι ι.injective
 unfold f h
 rw[resultant_map_map,coe_mapRingHom,Polynomial.map_ne_zero_iff ι.injective,
  natDegree_map_eq_of_injective ι.injective,natDegree_map_eq_of_injective inj,
  natDegree_map_eq_of_injective inj]
 refine⟨D.uj0,D.uhq,D.aQX,?_⟩
 apply D.cLK.trans
 have l:=D.hWF_lo
 unfold R H
 unfold wY at *
 omega
end TK
end
namespace TK
variable (D:kA) (i:I)
theorem hRv (v w:K) (j:ℕ):
  (tU v w D.f0).coeff (2*j+1)=((tU v w D.f1).coeff (2*j)).derivative /\
  ((tU v w D.f0).coeff (2*j)).derivative=0:=by
 rw[D.uwD,D.u22,finsetSum_coeff,finsetSum_coeff,finsetSum_coeff,
  derivative_sum,derivative_sum]
 constructor
 ·apply Finset.sum_congr rfl
  intro k _
  rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X_pow,
    if_neg (by omega:2*j+1≠2*k.val),zero_add]
  by_cases eq:j=k.val
  ·simp[eq,derivative_add,derivative_mul,uwl]
  ·rw[if_neg (by omega),if_neg (by omega)]
   simp
 ·apply Finset.sum_eq_zero
  intro k _
  rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg (by omega:2*j≠2*k.val+1),add_zero]
  split<;>simp[uwl]
theorem bu1:sf D i=(tU (BinaryIRSProfile.domain i) (D.y i) D.f0).map (mapRingHom ι):=
 (ftS _ _ _ _).symm
theorem bos:sh D i=(tU (BinaryIRSProfile.domain i) (D.y i) D.f1).map (mapRingHom ι):=
 (ftS _ _ _ _).symm
theorem lWW (j:ℕ) (odd:j%2=1):(sh D i).coeff j=0:=by
 rw[bos,coeff_map,l59 D i j odd,map_zero]
theorem lOo (a b:ℕ) (oa:a%2=1) (ob:b%2=1):
  ((sf D i).coeff b).coeff a=0:=by
 rw[bu1,coeff_map,coe_mapRingHom,coeff_map,l58 D i a b oa ob,map_zero]
theorem uAuq (j:ℕ):(sf D i).coeff (2*j+1)=((sh D i).coeff (2*j)).derivative /\
  ((sf D i).coeff (2*j)).derivative=0:=by
 have t:=hRv D (BinaryIRSProfile.domain i) (D.y i) j
 rw[bu1,bos]
 simp only[coeff_map,coe_mapRingHom,derivative_map,t.1,t.2,Polynomial.map_zero,and_self]
theorem uul (p:BiPoly K) (m:ℕ):
  Oi (p.map (mapRingHom ι)) m↔Oi p m:=by
 simp only[Oi,coeff_map,coe_mapRingHom,map_eq_zero_iff ι ι.injective]
theorem hHM (p q:BiPoly K):
  aim (p.map (mapRingHom ι)) (q.map (mapRingHom ι))=
   (aim p q).map (mapRingHom ι):=by
 simp[aim]
theorem u2q (p:BiPoly K):
  residue (p.map (mapRingHom ι))=(residue p).map ι:=by
 unfold residue
 rw[Polynomial.map_map,Polynomial.map_map]
 congr 1
 apply RingHom.ext
 intro t
 change (t.map ι).eval 0=ι (t.eval 0)
 rw[<-Polynomial.eval_map_apply,map_zero]
theorem hTL (D:kA) (i:I) (three:D.k i=3)
  (both:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  let sf:=tU (BinaryIRSProfile.domain i) (D.y i) D.f0
  let sh:=tU (BinaryIRSProfile.domain i) (D.y i) D.f1
  residue sh=0/\(sf.coeff 5).coeff 0≠0 /\
   residue sf=C ((sf.coeff 5).coeff 0)*X^5:=by
 intro sf sh
 have raw:=D.unm i
 have h1 (a b:ℕ) (ab:a+b<5):(sh.coeff b).coeff a=0:=
  raw.2 a b (by rw[three];exact ab)
 have f0 (a b:ℕ) (ab:a+b<5):(sf.coeff b).coeff a=0:=
  raw.1 a b (by rw[three];exact ab)
 have auZ:sh.natDegree<=4:=(uo8 _ _ _).le.trans D.uhq.le
 have fcap:sf.natDegree<=5:=(uo8 _ _ _).le.trans D.uj0
 have zero:residue sh=0:=by
  apply Polynomial.ext
  intro j
  rw[residue,coeff_map,coeff_zero]
  change (sh.coeff j).eval 0=0
  by_cases jsmall:j<5
  ·rw[<-coeff_zero_eq_eval_zero,h1 0 j (by omega)]
  ·rw[coeff_eq_zero_of_natDegree_lt (by omega),eval_zero]
 have fs:residue sf≠0:=by
  intro e
  have h:=zero
  unfold sf at e
  unfold sh at h
  rw[urd] at e h
  have ze:=(taylorEquiv (D.y i)).injective (by simpa using e)
  have zh:=(taylorEquiv (D.y i)).injective (by simpa using h)
  exact both.elim (fun v=>v ze) (fun v=>v zh)
 have sz:(sf.coeff 5).coeff 0≠0:=by
  intro s0
  apply fs
  apply Polynomial.ext
  intro j
  rw[residue,coeff_map,coeff_zero]
  change (sf.coeff j).eval 0=0
  by_cases h5:j=5
  ·rwa [h5,<-coeff_zero_eq_eval_zero]
  by_cases under:j<5
  ·rw[<-coeff_zero_eq_eval_zero,f0 0 j (by omega)]
  ·rw[coeff_eq_zero_of_natDegree_lt (by omega),eval_zero]
 refine⟨zero,sz,?_⟩
 apply Polynomial.ext
 intro j
 rw[residue,coeff_map,coeff_C_mul_X_pow]
 change (sf.coeff j).eval 0=_
 rw[<-coeff_zero_eq_eval_zero]
 split_ifs with eq
 ·rw[eq]
 ·by_cases under:j<5
  ·exact f0 0 j (by omega)
  rw[coeff_eq_zero_of_natDegree_lt (by omega:sf.natDegree< j),coeff_zero]
theorem hTN (three:D.k i=3)
  (both:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  (Oi (sh D i) 5/\¬Oi (sh D i) 6 /\
   Oi (aim (sf D i) (sh D i)) 7) /\
  ∀P:L[X],(f D).eval P=(h D).eval P*P.derivative ->
   P.eval (x i)=y D i:=by
 obtain⟨zero,sz,mono⟩:=hTL D i three both
 constructor
 ·rw[bu1,bos,hHM,uul,uul,uul]
  exact l6n D i three sz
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
 rw[bos,u2q,zero,Polynomial.map_zero,eval_zero] at he
 rw[bu1,u2q,mono,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
  Polynomial.map_X,eval_mul,eval_C,eval_pow,eval_X,gp,eval_mul,<-he,zero_mul] at fe
 have v:=(mul_eq_zero.mp fe).resolve_left ((map_ne_zero_iff ι ι.injective).mpr sz)
 apply sub_eq_zero.mp
 have vr:r.eval 0=0:=by by_contra hn;exact pow_ne_zero 5 hn v
 simpa [r,taylor_eval] using vr
end TK
section
open ubw ucZ ucb
namespace TK
variable {u₀ u₁:I->K} {q:ℕ} {g:Model u₀ u₁ q}
variable {z:K} {P:K[X]} {A:Finset I} (d:Hz g z P A) (i:I)
theorem ftP:
  ¬Oi (sf d.D i) (2*d.D.k i+1)\/¬Oi (sh d.D i) (2*d.D.k i+1):=by
 rw[bu1,bos,uul,uul]
 by_contra! h
 apply d.exactOrder i
 exact fud _ _ d.D.f_coord _ _ (by simpa only [kA.F] using u8o d) h.1 h.2
theorem l13:
  ∃m:ℕ,(m=2*d.D.k i-1\/m=2*d.D.k i) /\
  Oi (sf d.D i) m/\Oi (sh d.D i) m /\
  (¬Oi (sf d.D i) (m+1)\/¬Oi (sh d.D i) (m+1)):=by
 by_cases z:d.D.k i=0
 ·have u:=ftP d i
  rw[z] at u
  exact⟨0,Or.inr (by omega),fun _ _ lt=>(Nat.not_lt_zero _ lt).elim,
   fun _ _ lt=>(Nat.not_lt_zero _ lt).elim,u⟩
 obtain⟨m,shape,fo,ho,exactm⟩:=
  mjx d.D i (u8o d) (d.exactOrder i) (by omega)
 refine⟨m,shape,?_⟩
 rw[bu1,bos,uul,uul,uul,uul]
 exact⟨fo,ho,exactm⟩
theorem m1c (two:d.D.k i=2):residue (sh d.D i)=monomial 4 (a d.D i) /\
  Oi (sf d.D i) 3/\Oi (sh d.D i) 3 /\
  Oi (aim (sf d.D i) (sh d.D i)) 5 /\
  (¬Oi (sf d.D i) 5\/¬Oi (sh d.D i) 5):=by
 have ex:=ftP d i
 rw[two] at ex
 refine⟨?_,?_,?_,?_,ex⟩
 ·rw[bos,u2q,residue,l6c d.D i two,Polynomial.map_monomial]
 ·rw[bu1,uul]
  exact fun a b lt=>(d.D.unm i).1 a b (by rw[two];exact lt)
 ·rw[bos,uul]
  exact fun a b lt=>(d.D.unm i).2 a b (by rw[two];exact lt)
 ·rw[bu1,bos,hHM,uul]
  exact lsi d.D i two
theorem fnJ (clean:aXg g z):adH d.D:=by
 obtain⟨fc,hc,rn,rd⟩:=mqW d.D
 obtain⟨fw,hw,infi⟩:=lkl d clean
 have prim:=lhk d clean
 exact⟨fc,hc,rn,rd,fw,hw,infi,prim,fun i _=>l13 d i,lWW d.D,
  lOo d.D,m1c d,ehm prim,fun i j=>(uAuq d.D i j).1,
  fun i j=>(uAuq d.D i j).2,
  fun i hi=>(hTN d.D i hi (d.primitiveFibre i)).1,
  fun i hi=>(hTN d.D i hi (d.primitiveFibre i)).2⟩
end TK
end
end ProximityPrize.SubmissionBinaryLower.Ew
end
namespace ProximityPrize.SubmissionBinaryLower.Ew
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5100
open u3i (dot Pos aUZ eyf)
namespace umd
noncomputable section
variable {I J:Type*} (S:Finset I) (Q:Finset J)
variable {N:ℕ}
open u3i (kO epg triples eqt form)
private theorem cBO (b:J) (z:J→ℝ) (T:Finset J) (count:T.card<=N):
  3*(∑c∈T,z c)^2<=((N:ℝ)+2)*∑c∈T,kO b c (z c):=by
 let ys:=∑c∈T,z c
 have eq (c:J):
   6*((N:ℝ)+2)*ys*z c<=((N:ℝ)+2)^2*kO b c (z c)+3*ys^2+
   (if b=c then 6*ys^2 else 0):=by
  unfold kO
  split_ifs
  ·linarith only[sq_nonneg (((N:ℝ)+2)*z c-3*ys)]
  ·linarith only[sq_nonneg (((N:ℝ)+2)*z c-ys)]
 have sum:=Finset.sum_le_sum (s:=T) fun c _=>eq c
 simp only[<-Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
  Finset.sum_ite_eq] at sum
 have ct:(T.card:ℝ)<=(N:ℝ):=by exact_mod_cast count
 have extra:(if b∈T then 6*ys^2 else 0)<=6*ys^2:=by split_ifs<;>first | exact le_rfl | positivity
 unfold ys at *
 apply(mul_le_mul_iff_right₀ (show (0:ℝ)<(N:ℝ)+2 by positivity)).mp
 linarith only[sum,extra,mul_le_mul_of_nonneg_right ct (sq_nonneg (∑c∈T,z c))]
private theorem mHg (f:I->J→ℝ) (T:Finset J) (sub:T⊆Q) (count:T.card<=N)
  (D:ℝ) (diag:∀i∈S,dot T f i i=D):
  Pos S (fun i j=>((N:ℝ)+2)*dot Q f i j^3-3*D^2*dot Q f i j):=by
 intro w
 simp only[mul_sub,mul_left_comm (w _ *w _) (((N:ℝ)+2):ℝ),mul_left_comm (w _ *w _) (3*D^2),
  Finset.sum_sub_distrib,<-Finset.mul_sum,eqt,form]
 let F (b c d:J):= ∑i∈S,w i*(f i b*f i c*f i d)
 have ab (b c d:J):F b c d=F c b d:=Finset.sum_congr rfl fun i _=>by ring
 have ac (b c d:J):F b c d=F d c b:=Finset.sum_congr rfl fun i _=>by ring
 have tt (b:J): ∑c∈T,F b c c=D*(∑i∈S,w i*f i b):=by
  unfold F
  rw[Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi=>?_
  rw[<-diag i hi]
  unfold dot
  rw[Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _=>by ring
 have fQ5 (b:J):3*D^2*(∑i∈S,w i*f i b)^2<=((N:ℝ)+2)*∑c∈Q,kO b c (F b c c):=by
  rw[mul_assoc,<-mul_pow,<-tt]
  apply(cBO b (fun c=>F b c c) T count).trans
  exact mul_le_mul_of_nonneg_left
   (Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _=>epg _ _ _) (by positivity)
 have both:=Finset.sum_le_sum (s:=Q) fun b _=>fQ5 b
 simp only[<-Finset.mul_sum] at both
 exact sub_nonneg.mpr (both.trans (mul_le_mul_of_nonneg_left (triples Q F ab ac) (by positivity)))
private theorem mHi (f:I->J→ℝ) (T:Finset J) (sub:T⊆Q) (count:T.card<=N)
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
 have cs:=Finset.sum_mul_sq_le_sq_mul_sq T (fun _=>(1:ℝ)) d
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
 0<D/\0<=s/\0<=M/\0<=a/\0<=b/\((N:ℝ)+2)*p<=3*D^2/\
 0<=c4 s a/\0<=c3 s a b p/\0<=c2 s a b p/\0<=c1 s a b p/\
 (N:ℝ)*cap M a b<(B:ℝ)*(c2 s a b p*D^2-(N:ℝ)*s*b^2)
theorem upper (f:I->J→ℝ) {s a b M:ℝ}
  (sn:0<=s) (mn:0<=M) (an:0<=a) (bn:0<=b)
  (diag:∀i∈S,dot Q f i i<=M) (pair:∀i∈S,∀j∈S,i≠j->dot Q f i j<=s):
  (∑i∈S,∑j∈S,poly s a b (dot Q f i j))<=(S.card:ℝ)*cap M a b:=by
 have each (i:I) (hi:i∈S):(∑j∈S,poly s a b (dot Q f i j))<=cap M a b:=by
  calc
   _<=∑j∈S,if i=j then cap M a b else 0:=by
    refine Finset.sum_le_sum fun j hj=>?_
    unfold poly
    split_ifs with e
    ·subst j
     have n:0<=dot Q f i i:=Finset.sum_nonneg fun _ _=>mul_self_nonneg _
     have h:=diag i hi
     refine mul_le_mul ((sub_le_self _ sn).trans h) ?_ (sq_nonneg _) mn
     exact pow_le_pow_left₀ (by positivity) (add_le_add_left
      (add_le_add (pow_le_pow_left₀ n h _) (mul_le_mul_of_nonneg_left h an)) _) _
    ·exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (pair i hi j hj e)) (sq_nonneg _)
   _=cap M a b:=by simp[hi]
 simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum each
theorem cubic (f:I->J→ℝ) (T:Finset J) (sub:T⊆Q) (count:T.card<=N)
  {D p:ℝ} (diag:∀i∈S,dot T f i i=D) (hp:((N:ℝ)+2)*p<=3*D^2):
  Pos S (fun i j=>dot Q f i j^3-p*dot Q f i j):=by
 intro w
 have ha:=mHg S Q f T sub count D diag w
 have hb:=eyf S Q f w
 have h:=mul_nonneg (sub_nonneg.mpr hp) hb
 have e:(∑i∈S,∑j∈S,w i*w j*(((N:ℝ)+2)*dot Q f i j^3-3*D^2*dot Q f i j))+
   (3*D^2-((N:ℝ)+2)*p)*(∑i∈S,∑j∈S,w i*w j*dot Q f i j)=
   ((N:ℝ)+2)*(∑i∈S,∑j∈S,w i*w j*(dot Q f i j^3-p*dot Q f i j)):=by
  simp only[Finset.mul_sum,<-Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by ring
 apply(mul_le_mul_iff_right₀ (show (0:ℝ)<(N:ℝ)+2 by positivity)).mp
 linarith only[ha,h,e]
theorem lower (f:I->J→ℝ) (T:Finset J) (sub:T⊆Q) (count:T.card<=N)
  {D s a b p:ℝ} (diag:∀i∈S,dot T f i i=D) (hp:((N:ℝ)+2)*p<=3*D^2)
  (h4:0<=c4 s a) (h3:0<=c3 s a b p) (h2:0<=c2 s a b p) (h1:0<=c1 s a b p):
  (S.card:ℝ)^2*(c2 s a b p*D^2-(N:ℝ)*s*b^2)<=
   (N:ℝ)*(∑i∈S,∑j∈S,poly s a b (dot Q f i j)):=by
 let K (i j:I):=dot Q f i j^3-p*dot Q f i j
 have hk:Pos S K:=cubic S Q f T sub count diag hp
 have m5:=((hk.times S Q f).times S Q f) (fun _=>1)
 have m4:=(hk.times S Q f) (fun _=>1)
 have m3:=hk (fun _=>1)
 have m1:=eyf S Q f (fun _=>1)
 simp only[one_mul] at m5 m4 m3 m1
 have eq (i j:I):poly s a b (dot Q f i j)=
   K i j*dot Q f i j*dot Q f i j+c4 s a*(K i j*dot Q f i j)+
    c3 s a b p*K i j+c2 s a b p*(dot Q f i j)^2+c1 s a b p*dot Q f i j-s*b^2:=by
  unfold K poly c1 c2 c3 c4
  ring
 have h:=mul_le_mul_of_nonneg_left (mHi S Q f T sub count D diag) h2
 simp only[eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,
  Finset.sum_const,nsmul_eq_mul]
 have nn:=Nat.cast_nonneg (α:=ℝ) N
 linarith only[mul_nonneg nn m5,mul_nonneg nn (mul_nonneg h4 m4),
  mul_nonneg nn (mul_nonneg h3 m3),mul_nonneg nn (mul_nonneg h1 m1),h]
theorem size (f:I->J→ℝ) (T:Finset J) (sub:T⊆Q) (count:T.card<=N)
  {D s M a b p:ℝ} {B:ℕ} (hl:level B D s M a b p N)
  (diag:∀i∈S,dot T f i i=D) (top:∀i∈S,dot Q f i i<=M)
  (pair:∀i∈S,∀j∈S,i≠j->dot Q f i j<=s):S.card<=B:=by
 obtain⟨_,sn,mn,an,bn,hp,h4,h3,h2,h1,hc⟩:=hl
 have hu:=upper S Q f sn mn an bn top pair
 have hd:=lower S Q f T sub count diag hp h4 h3 h2 h1
 have cn:0<=cap M a b:=mul_nonneg mn (sq_nonneg _)
 have axe:0<=c2 s a b p*D^2-(N:ℝ)*s*b^2:=by
  by_contra! h
  have hc':=mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) B) h.le
  linarith only[hc,hc',mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) cn]
 by_contra! fail
 have bl:(B:ℝ)<=S.card:=by exact_mod_cast fail.le
 have z:0<(S.card:ℝ):=by exact_mod_cast (show 0<S.card by omega)
 have c:=mul_lt_mul_of_pos_left (hc.trans_le (mul_le_mul_of_nonneg_right bl axe)) z
 linarith only[hd,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) N),c]
theorem scale (f:I->J→ℤ) (T:Finset J) (sub:T⊆Q) (count:T.card<=N)
  (D s M:ℤ) (B:ℕ) {a b p:ℝ} (hl:level B ((D:ℝ)/100000000000000) ((s:ℝ)/100000000000000) ((M:ℝ)/100000000000000) a b p N)
  (diag:∀i∈S,D<=Ns.gram T f i i)
  (top:∀i∈S,Ns.gram Q f i i<=M)
  (pair:∀i∈S,∀j∈S,i≠j->Ns.gram Q f i j<=s) :
  S.card<=B:=by
 let c (i:I):=Real.sqrt ((D:ℝ)/(Ns.gram T f i i:ℝ))
 let p (i:I) (j:J):=c i*(f i j:ℝ)/10000000
 have pos (i:I) (hi:i∈S):0<(Ns.gram T f i i:ℝ):=by
  have d:0<(D:ℝ):=by linarith only[hl.1]
  have b:(D:ℝ)<=(Ns.gram T f i i:ℝ):=by exact_mod_cast diag i hi
  linarith
 have le (i:I) (hi:i∈S):c i<=1:=by
  apply Real.sqrt_le_one.mpr
  rw[div_le_iff₀ (pos i hi),one_mul]
  exact_mod_cast diag i hi
 have nonneg (i:I):0<=c i:=Real.sqrt_nonneg _
 have eq (R:Finset J) (i j:I) :
   dot R p i j=c i*c j*(Ns.gram R f i j:ℝ)/100000000000000:=by
  unfold dot p Ns.gram
  push_cast
  rw[Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun k _=>by ring
 have a2C (x m:ℝ) (i j:I) (hi:i∈S) (hj:j∈S) (mn:0<=m)
   (xm:x<=m*100000000000000):c i*c j*x/100000000000000<=m:=by
  rw[div_le_iff₀ (by norm_num:(0:ℝ)<100000000000000)]
  exact(mul_le_mul_of_nonneg_left xm (mul_nonneg (nonneg i) (nonneg j))).trans
   (mul_le_of_le_one_left (by positivity)
    ((mul_le_of_le_one_left (nonneg j) (le i hi)).trans (le j hj)))
 apply size S Q p T sub count hl
 ·intro i hi
  have d:0<(D:ℝ):=by linarith only[hl.1]
  have t:=pos i hi
  rw[eq,<-sq]
  unfold c
  rw[Real.sq_sqrt (by positivity),div_mul_cancel₀ _ t.ne']
 ·intro i hi
  rw[eq]
  apply a2C _ _ _ _ hi hi hl.2.2.1
  rw[div_mul_cancel₀ _ (by norm_num:(100000000000000:ℝ)≠0)]
  exact_mod_cast top i hi
 ·intro i hi j hj ne
  rw[eq]
  apply a2C _ _ _ _ hi hj hl.2.1
  rw[div_mul_cancel₀ _ (by norm_num:(100000000000000:ℝ)≠0)]
  exact_mod_cast pair i hi j hj ne
end
end umd
end ProximityPrize.SubmissionBinaryLower.Ew
namespace ProximityPrize.SubmissionBinaryLower.Ew.Ns
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
def ecX (a:ℤ) (B:ℕ) (lo:ℤ):Prop:=
 ∀z:ℤ,lo<=z->z<=122083 ->
  ∃ (N:ℕ),2097152<=(N:ℤ)+z /\ ∃ (s d m e:ℤ) (x y p:ℝ),m<=850000/\s<=516/\2*d+z<=873180 /\
   516483000+1000*s+2678*z<=m*1000/\10000*s<=10000*e+7*z /\
   ((if z<=7707/\4*a<=132000 then 440000 else 430000):ℤ)-a-z+(if 117800<=z then 11000 else 0)<=1000*s /\
   umd.level (B-8501) d e m x y p N
def u1b (a:ℤ) (B:ℕ):Prop:=
 59000000000<=B/\∀z:ℤ,0<=z->4*a<=1000*z->z<=122083 ->
  ∃ (N:ℕ),2097152<=(N:ℤ)+z /\ ∃ (s d m e:ℤ) (x y p:ℝ),m<=850000/\s<=516/\2*d+z<=873180 /\
   516483000+1000*s+2678*z<=m*1000/\10000*s<=10000*e+7*z /\
   ((if z<=7707/\4*a<=132000 then 440000 else 430000):ℤ)-a-z+(if 117800<=z then 11000 else 0)<=1000*s /\
   umd.level (B-8501) d e m x y p N
def uxU (a:ℤ) (l c:ℕ):Prop:=
 4*l<=c+300/\2*l<=c/\4*a<=1000*(c:ℤ) /\
 8100000*(l:ℤ)+10000*a<=2420250*(c:ℤ) /\
 (c<=1800\/8100000*(l:ℤ)+10000*a+300000000<=2420250*(c:ℤ))
def lft (l c B:ℕ):Prop:=
 ∃a:ℤ,u1b a B/\uxU a l c
private theorem blx {a:ℤ} {B:ℕ} (lo:ℤ) (b:59000000000<=B)
  (h:lo=0\/1000*(lo-1)<4*a) (t:ecX a B lo):u1b a B:=
 ⟨b,fun z zn za zu=>t z (by omega) zu⟩
private theorem biV {a:ℤ} {B:ℕ}:ecX a B 122084:=by
 intro z l u
 omega
private def hG7 (N:ℕ) (a:ℤ) (B:ℕ) (lo hi s d m e x y p:ℤ):Bool :=
 let c4:=2*x-e
 let c3:=x^2+2*y-2*x*e+p
 let c2:=2*x*y-e*(x^2+2*y)+p*c4
 let c1:=y^2-2*x*y*e+p*c3
 decide (2097152<=(N:ℤ)+lo/\m<=850000/\s<=516/\2*d+hi<=873180 /\
  516483000+1000*s+2678*hi<=m*1000/\10000*s<=10000*e+7*lo /\
  ((if lo<=7707/\4*a<=132000 then 440000 else 430000):ℤ)-a-lo+(if 117800<=hi then 11000 else 0)<=1000*s /\
  0<d/\0<=e/\0<=m/\0<=x/\0<=y/\((N:ℤ)+2)*p<=3*d^2 /\
  0<=c4/\0<=c3/\0<=c2/\0<=c1 /\
  (N:ℤ)*(m*(m^2+x*m+y)^2)<((B-8501:ℕ):ℤ)*(c2*d^2-(N:ℤ)*e*y^2))
private theorem aaa {a:ℤ} {B:ℕ} {lo:ℤ} (N:ℕ) (hi s d m e x y p:ℤ)
  (v:hG7 N a B lo hi s d m e x y p=true) (t:ecX a B (hi+1)):ecX a B lo:=by
 intro z hz zu
 by_cases h:z<=hi
 case neg=>exact t z (by omega) zu
 simp only[hG7,decide_eq_true_eq] at v
 obtain⟨u0,u1,u2,u3,u4,u5,u6,dt,en,mn,xn,yn,pp,c4,c3,c2,c1,top⟩:=v
 refine⟨N,by omega,s,d,m,e,x,y,p,u1,u2,by omega,by omega,by omega,by clear*-hz h u6;split_ifs at *<;>omega,?_⟩
 unfold umd.level umd.cap umd.c1 umd.c2 umd.c3 umd.c4
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact_mod_cast dt
 ·exact_mod_cast en
 ·exact_mod_cast mn
 ·exact_mod_cast xn
 ·exact_mod_cast yn
 ·exact_mod_cast pp
 ·exact_mod_cast c4
 ·exact_mod_cast c3
 ·exact_mod_cast c2
 ·exact_mod_cast c1
 ·exact_mod_cast top
theorem bbY:u1b (-23779) 12000000000000000:=by
 refine blx 0 (by decide) (by decide) ?_
 refine aaa 2097152 2870 464 435155 524633 464 663 38671 270881 (by decide +kernel) ?_
 refine aaa 2094281 5659 461 433760 532099 459 675 42202 269516 (by decide +kernel) ?_
 refine aaa 2091492 7390 459 432895 536733 456 688 45920 268800 (by decide +kernel) ?_
 refine aaa 2089761 9503 457 431838 542390 452 688 45920 267710 (by decide +kernel) ?_
 refine aaa 2087648 15923 445 428628 559570 439 726 57080 264012 (by decide +kernel) ?_
 refine aaa 2081228 22027 438 425576 575910 427 764 67725 261069 (by decide +kernel) ?_
 refine aaa 2075124 27107 432 423036 589508 417 802 78697 258720 (by decide +kernel) ?_
 refine aaa 2070044 31182 427 420999 600416 409 842 89870 256864 (by decide +kernel) ?_
 refine aaa 2065969 34730 423 419225 609913 402 882 101035 255206 (by decide +kernel) ?_
 refine aaa 2062421 37794 420 417693 618116 396 921 111925 253780 (by decide +kernel) ?_
 refine aaa 2059357 40855 416 416162 626309 390 952 120543 252298 (by decide +kernel) ?_
 refine aaa 2056296 43477 413 414851 633328 385 984 129695 251084 (by decide +kernel) ?_
 refine aaa 2053674 45616 411 413782 639054 381 1013 137648 250110 (by decide +kernel) ?_
 refine aaa 2051535 47243 409 412968 643409 378 1051 148135 249387 (by decide +kernel) ?_
 refine aaa 2049908 49359 407 411910 649074 374 1076 155144 248308 (by decide +kernel) ?_
 refine aaa 2047792 51028 405 411076 653541 371 1111 164685 247559 (by decide +kernel) ?_
 refine aaa 2046123 52697 403 410241 658009 368 1111 164685 246755 (by decide +kernel) ?_
 refine aaa 2044454 53868 402 409656 661144 366 1139 172505 246253 (by decide +kernel) ?_
 refine aaa 2043283 55530 400 408825 665593 363 1169 180660 245395 (by decide +kernel) ?_
 refine aaa 2041621 56725 399 408227 668792 361 1190 186499 244877 (by decide +kernel) ?_
 refine aaa 2040426 57892 398 407644 671916 359 1222 195328 244321 (by decide +kernel) ?_
 refine aaa 2039259 59619 396 406780 676539 356 1257 204821 243426 (by decide +kernel) ?_
 refine aaa 2037532 60866 395 406157 679878 354 1257 204821 242887 (by decide +kernel) ?_
 refine aaa 2036285 62656 393 405262 684669 351 1294 214921 241965 (by decide +kernel) ?_
 refine aaa 2034495 63956 392 404612 688150 349 1333 225675 241402 (by decide +kernel) ?_
 refine aaa 2033195 65813 390 403683 693121 346 1375 237143 240448 (by decide +kernel) ?_
 refine aaa 2031338 68364 388 402408 699950 342 1435 253428 239150 (by decide +kernel) ?_
 refine aaa 2028787 70434 386 401373 705492 339 1485 267044 238221 (by decide +kernel) ?_
 refine aaa 2026717 73156 384 400012 712779 335 1556 286207 236850 (by decide +kernel) ?_
 refine aaa 2023995 76710 381 398235 722294 330 1655 312929 235066 (by decide +kernel) ?_
 refine aaa 2020441 80510 378 396335 732467 325 1793 349887 233238 (by decide +kernel) ?_
 refine aaa 2016641 86070 374 393555 747353 318 1986 401377 230410 (by decide +kernel) ?_
 refine aaa 2011081 94856 368 389162 770876 308 2341 494976 225918 (by decide +kernel) ?_
 refine aaa 2002295 110453 359 381363 812636 293 3228 724666 217906 (by decide +kernel) ?_
 refine aaa 1986698 122083 355 375548 843777 278 3228 724666 212970 (by decide +kernel) ?_
 exact biV
theorem iaK:u1b (0) 8000000000000000:=by
 refine blx 0 (by decide) (by decide) ?_
 refine aaa 2097152 4548 440 434316 529103 440 755 64118 269837 (by decide +kernel) ?_
 refine aaa 2092603 7989 436 432595 538314 433 781 71500 268285 (by decide +kernel) ?_
 refine aaa 2089162 14812 423 429184 556573 418 845 90106 264506 (by decide +kernel) ?_
 refine aaa 2082339 20586 416 426297 572029 406 907 107626 261814 (by decide +kernel) ?_
 refine aaa 2076565 25472 410 423854 585108 396 968 124727 259542 (by decide +kernel) ?_
 refine aaa 2071679 29475 405 421852 595823 388 1031 142501 257702 (by decide +kernel) ?_
 refine aaa 2067676 33045 401 420067 605379 381 1087 158413 256020 (by decide +kernel) ?_
 refine aaa 2064106 36688 397 418246 615131 374 1142 173634 254245 (by decide +kernel) ?_
 refine aaa 2060463 39435 394 416872 622484 369 1202 190487 253023 (by decide +kernel) ?_
 refine aaa 2057716 42192 391 415494 629865 364 1258 206240 251689 (by decide +kernel) ?_
 refine aaa 2054959 45032 388 414074 637467 359 1320 223514 250307 (by decide +kernel) ?_
 refine aaa 2052119 47971 385 412604 645335 354 1390 242691 248877 (by decide +kernel) ?_
 refine aaa 2049180 50452 383 411364 651977 350 1390 242691 247738 (by decide +kernel) ?_
 refine aaa 2046699 53566 380 409807 660313 345 1467 264090 246164 (by decide +kernel) ?_
 refine aaa 2043585 56867 377 408156 669150 340 1554 288098 244557 (by decide +kernel) ?_
 refine aaa 2040284 60358 374 406411 678496 335 1673 320726 242862 (by decide +kernel) ?_
 refine aaa 2036793 65400 370 403890 691995 328 1813 359073 240270 (by decide +kernel) ?_
 refine aaa 2031751 71780 365 400700 709075 320 2038 420230 237076 (by decide +kernel) ?_
 refine aaa 2025371 81612 359 395784 735399 309 2452 531695 232023 (by decide +kernel) ?_
 refine aaa 2015539 100086 349 386547 784863 292 3350 768720 222399 (by decide +kernel) ?_
 refine aaa 1997065 122083 341 375548 843763 271 3350 768720 211865 (by decide +kernel) ?_
 exact biV
theorem fzW:u1b (16329) 6300000000000000:=by
 refine blx 66 (by decide) (by decide) ?_
 refine aaa 2097086 5464 424 433858 531540 424 835 86671 269277 (by decide +kernel) ?_
 refine aaa 2091687 9252 419 431964 541679 416 879 99158 267620 (by decide +kernel) ?_
 refine aaa 2087899 16838 405 428171 561981 399 974 126475 263418 (by decide +kernel) ?_
 refine aaa 2080313 23189 397 424995 578981 386 1070 153649 260471 (by decide +kernel) ?_
 refine aaa 2073962 28799 391 422190 593998 375 1170 181815 257831 (by decide +kernel) ?_
 refine aaa 2068352 34160 385 419510 608349 365 1269 209647 255258 (by decide +kernel) ?_
 refine aaa 2062991 38756 380 417212 620652 357 1387 242705 253126 (by decide +kernel) ?_
 refine aaa 2058395 44144 375 414518 635076 348 1514 278258 250425 (by decide +kernel) ?_
 refine aaa 2053007 49396 370 411892 649136 340 1688 326636 247911 (by decide +kernel) ?_
 refine aaa 2047755 55726 365 408727 666083 331 1938 395311 244742 (by decide +kernel) ?_
 refine aaa 2041425 65200 358 403990 691447 319 2350 508137 239843 (by decide +kernel) ?_
 refine aaa 2031951 79411 349 396884 729495 304 3315 766562 232559 (by decide +kernel) ?_
 refine aaa 2017740 104870 335 384155 797660 280 3315 766562 219416 (by decide +kernel) ?_
 refine aaa 1992281 122083 320 375548 843742 247 12472 3180715 212373 (by decide +kernel) ?_
 exact biV
theorem mLR:u1b (25644) 5064000000000000:=by
 refine blx 103 (by decide) (by decide) ?_
 refine aaa 2097049 3654 415 434763 526684 415 900 104776 270406 (by decide +kernel) ?_
 refine aaa 2093497 6408 411 433386 534055 409 934 114582 269152 (by decide +kernel) ?_
 refine aaa 2090743 8709 408 432235 540214 404 964 123386 268077 (by decide +kernel) ?_
 refine aaa 2088442 14912 396 429134 556814 390 1060 150833 264535 (by decide +kernel) ?_
 refine aaa 2082239 19874 390 426653 570096 380 1148 175797 262264 (by decide +kernel) ?_
 refine aaa 2077277 24012 385 424584 581173 372 1242 202308 260347 (by decide +kernel) ?_
 refine aaa 2073139 27765 381 422707 591219 365 1340 230167 258565 (by decide +kernel) ?_
 refine aaa 2069386 31674 377 420753 601683 358 1441 258762 256645 (by decide +kernel) ?_
 refine aaa 2065477 35810 373 418685 612756 351 1559 292024 254609 (by decide +kernel) ?_
 refine aaa 2061341 40219 369 416480 624559 344 1699 331387 252440 (by decide +kernel) ?_
 refine aaa 2056932 44928 365 414126 637166 337 1894 385698 250130 (by decide +kernel) ?_
 refine aaa 2052223 50708 360 411236 652640 329 2175 463380 247217 (by decide +kernel) ?_
 refine aaa 2046443 58732 354 407224 674122 319 2648 592872 243101 (by decide +kernel) ?_
 refine aaa 2038419 71609 346 400785 708598 305 2648 592872 236401 (by decide +kernel) ?_
 refine aaa 2025542 98025 333 387577 779327 283 3879 923366 222482 (by decide +kernel) ?_
 refine aaa 1999126 122083 318 375548 843740 250 3760170 1000000000 211646 (by decide +kernel) ?_
 exact biV
theorem fyA:u1b (25057) 5250000000000000:=by
 refine blx 101 (by decide) (by decide) ?_
 refine aaa 2097051 4579 415 434300 529161 415 896 103694 269830 (by decide +kernel) ?_
 refine aaa 2092572 7830 411 432675 537863 408 936 115150 268388 (by decide +kernel) ?_
 refine aaa 2089321 14491 398 429344 555688 393 1039 144869 264683 (by decide +kernel) ?_
 refine aaa 2082660 20354 391 426413 571383 381 1141 173905 261916 (by decide +kernel) ?_
 refine aaa 2076797 25513 385 423833 585192 371 1245 203389 259487 (by decide +kernel) ?_
 refine aaa 2071638 29883 380 421648 596890 363 1358 235280 257458 (by decide +kernel) ?_
 refine aaa 2067268 33880 376 419650 607590 356 1479 269292 255563 (by decide +kernel) ?_
 refine aaa 2063271 38051 372 417564 618756 349 1624 309982 253519 (by decide +kernel) ?_
 refine aaa 2059100 43150 367 415015 632406 341 1624 309982 250940 (by decide +kernel) ?_
 refine aaa 2054001 49379 362 411900 649082 332 1802 359654 247801 (by decide +kernel) ?_
 refine aaa 2047772 57207 356 407986 670040 322 2086 438203 243853 (by decide +kernel) ?_
 refine aaa 2039944 69762 348 401709 703654 308 2567 570092 237315 (by decide +kernel) ?_
 refine aaa 2027389 93050 336 390065 766007 288 3726 881458 225142 (by decide +kernel) ?_
 refine aaa 2004101 122083 323 375548 843745 258 80925 21395871 211121 (by decide +kernel) ?_
 exact biV
theorem ekX:u1b (39514) 3743000000000000:=by
 refine blx 159 (by decide) (by decide) ?_
 refine aaa 2096993 5906 391 433637 532691 391 1093 160169 269015 (by decide +kernel) ?_
 refine aaa 2091245 10707 385 431236 545542 381 1186 186938 266775 (by decide +kernel) ?_
 refine aaa 2086444 14742 380 429219 556343 373 1274 212246 264893 (by decide +kernel) ?_
 refine aaa 2082409 18426 376 427377 566204 366 1364 237879 263134 (by decide +kernel) ?_
 refine aaa 2078725 21217 373 425981 573676 361 1467 267442 261881 (by decide +kernel) ?_
 refine aaa 2075934 24060 370 424560 581286 356 1554 292107 260486 (by decide +kernel) ?_
 refine aaa 2073091 27032 367 423074 589242 351 1650 319463 259021 (by decide +kernel) ?_
 refine aaa 2070119 30154 364 421513 597600 346 1760 350461 257482 (by decide +kernel) ?_
 refine aaa 2066997 34047 361 419566 608022 340 1938 400615 255494 (by decide +kernel) ?_
 refine aaa 2063104 38299 357 417440 619405 334 1938 400615 253389 (by decide +kernel) ?_
 refine aaa 2058852 43650 353 414765 633731 327 2159 462708 250668 (by decide +kernel) ?_
 refine aaa 2053501 52164 347 410508 656526 317 2569 576772 246189 (by decide +kernel) ?_
 refine aaa 2044987 66564 339 403308 695081 303 3383 800052 238618 (by decide +kernel) ?_
 refine aaa 2030587 102302 324 385439 790772 278 6173 1542021 219487 (by decide +kernel) ?_
 refine aaa 1994849 122083 300 375548 843722 229 6173 1542021 212100 (by decide +kernel) ?_
 exact biV
theorem crD:u1b (33222) 4400000000000000:=by
 refine blx 133 (by decide) (by decide) ?_
 refine aaa 2097019 7556 397 432812 537115 397 1024 140406 267989 (by decide +kernel) ?_
 refine aaa 2089595 13307 390 429936 552510 385 1122 168599 265378 (by decide +kernel) ?_
 refine aaa 2083844 18302 384 427439 565880 375 1222 196969 263029 (by decide +kernel) ?_
 refine aaa 2078849 22531 379 425324 577201 367 1317 224029 261058 (by decide +kernel) ?_
 refine aaa 2074620 26407 375 423386 587576 360 1414 251579 259212 (by decide +kernel) ?_
 refine aaa 2070744 30466 371 421357 598442 353 1526 283530 257214 (by decide +kernel) ?_
 refine aaa 2066685 34792 367 419194 610023 346 1660 321213 255080 (by decide +kernel) ?_
 refine aaa 2062359 40083 362 416548 624188 338 1844 372997 252398 (by decide +kernel) ?_
 refine aaa 2057068 46661 357 413259 641799 329 2109 446692 249067 (by decide +kernel) ?_
 refine aaa 2050490 54964 351 409108 664028 319 2550 568700 244871 (by decide +kernel) ?_
 refine aaa 2042187 69758 342 401711 703637 304 3599 853469 237056 (by decide +kernel) ?_
 refine aaa 2027393 102866 328 385157 792287 280 8437 2108505 219512 (by decide +kernel) ?_
 refine aaa 1994285 122083 305 375548 843727 233 8437 2108505 212160 (by decide +kernel) ?_
 exact biV
theorem crF:u1b (52257) 2627000000000000:=by
 refine blx 210 (by decide) (by decide) ?_
 refine aaa 2096942 2460 378 435360 523449 378 1280 214546 271163 (by decide +kernel) ?_
 refine aaa 2094691 3981 376 434599 527521 375 1317 225479 270506 (by decide +kernel) ?_
 refine aaa 2093170 5479 374 433850 531530 372 1356 236775 269771 (by decide +kernel) ?_
 refine aaa 2091672 6530 373 433325 534344 370 1384 244884 269311 (by decide +kernel) ?_
 refine aaa 2090621 7561 372 432809 537104 368 1427 257250 268805 (by decide +kernel) ?_
 refine aaa 2089590 8609 371 432285 539909 366 1458 266283 268287 (by decide +kernel) ?_
 refine aaa 2088542 9674 370 431753 542760 364 1490 275549 267761 (by decide +kernel) ?_
 refine aaa 2087477 10256 369 431462 544318 363 1490 275549 267537 (by decide +kernel) ?_
 refine aaa 2086895 11314 368 430933 547150 361 1524 285241 266956 (by decide +kernel) ?_
 refine aaa 2085837 11904 367 430638 548729 360 1559 295400 266725 (by decide +kernel) ?_
 refine aaa 2085247 12993 366 430093 551645 358 1578 300917 266126 (by decide +kernel) ?_
 refine aaa 2084158 14137 365 429521 554707 356 1616 311592 265557 (by decide +kernel) ?_
 refine aaa 2083014 14760 364 429210 556375 355 1655 323049 265318 (by decide +kernel) ?_
 refine aaa 2082391 15904 363 428638 559437 353 1677 329300 264691 (by decide +kernel) ?_
 refine aaa 2081247 17109 362 428035 562663 351 1719 341404 264092 (by decide +kernel) ?_
 refine aaa 2080042 17766 361 427707 564422 350 1765 354416 263840 (by decide +kernel) ?_
 refine aaa 2079385 18974 360 427103 567656 348 1789 361557 263178 (by decide +kernel) ?_
 refine aaa 2078177 20247 359 426466 571064 346 1838 375360 262547 (by decide +kernel) ?_
 refine aaa 2076904 21554 358 425813 574563 344 1890 390279 261904 (by decide +kernel) ?_
 refine aaa 2075597 22890 357 425145 578140 342 1973 413870 261247 (by decide +kernel) ?_
 refine aaa 2074261 24913 355 424133 583556 339 2034 431530 260172 (by decide +kernel) ?_
 refine aaa 2072238 27066 353 423057 589319 336 2131 458899 259106 (by decide +kernel) ?_
 refine aaa 2070085 29308 351 421936 595321 333 2274 499612 258003 (by decide +kernel) ?_
 refine aaa 2067843 32366 349 420407 603509 329 2483 558616 256414 (by decide +kernel) ?_
 refine aaa 2064785 36444 346 418368 614427 324 2788 644274 254309 (by decide +kernel) ?_
 refine aaa 2060707 42680 342 415250 631123 317 2788 644274 251028 (by decide +kernel) ?_
 refine aaa 2054471 52984 336 410098 658711 307 3393 812646 245581 (by decide +kernel) ?_
 refine aaa 2044167 77694 325 397743 724873 288 5099 1278392 232171 (by decide +kernel) ?_
 refine aaa 2019457 122083 312 375548 843734 258 77210 20329908 209515 (by decide +kernel) ?_
 exact biV
theorem crE:u1b (46455) 3400000000000000:=by
 refine blx 186 (by decide) (by decide) ?_
 refine aaa 2096966 6449 384 433365 534138 384 1169 182258 268681 (by decide +kernel) ?_
 refine aaa 2090702 11424 378 430878 547455 374 1290 217006 266401 (by decide +kernel) ?_
 refine aaa 2085727 15617 373 428781 558679 366 1411 251765 264444 (by decide +kernel) ?_
 refine aaa 2081534 20009 368 426585 570436 358 1541 288880 262269 (by decide +kernel) ?_
 refine aaa 2077142 24737 364 424221 583093 350 1677 327728 259919 (by decide +kernel) ?_
 refine aaa 2072414 29860 359 421660 596808 342 1865 380872 257376 (by decide +kernel) ?_
 refine aaa 2067291 35466 354 418857 611815 334 2134 456616 254595 (by decide +kernel) ?_
 refine aaa 2061685 42437 349 415371 630479 325 2538 569572 251056 (by decide +kernel) ?_
 refine aaa 2054714 53031 342 410074 658843 313 3407 809083 245523 (by decide +kernel) ?_
 refine aaa 2044120 73428 331 399876 713455 294 6931 1746110 234674 (by decide +kernel) ?_
 refine aaa 2023723 117799 311 377690 832260 260 6931 1746110 211466 (by decide +kernel) ?_
 refine aaa 1979352 122083 277 375548 843699 195 6931 1746110 213761 (by decide +kernel) ?_
 exact biV
theorem crG:u1b (72578) 1819000000000000:=by
 refine blx 291 (by decide) (by decide) ?_
 refine aaa 2096861 2772 358 435204 524265 358 1673 330143 270979 (by decide +kernel) ?_
 refine aaa 2094379 5086 355 434047 530459 354 1784 362310 269860 (by decide +kernel) ?_
 refine aaa 2092065 7473 353 432853 536849 350 1911 399111 268674 (by decide +kernel) ?_
 refine aaa 2089678 10590 350 431295 545194 345 2058 441541 267048 (by decide +kernel) ?_
 refine aaa 2086561 13964 347 429608 554226 340 2229 490881 265359 (by decide +kernel) ?_
 refine aaa 2083187 17545 344 427817 563813 335 2473 560881 263577 (by decide +kernel) ?_
 refine aaa 2079606 22896 340 425142 578139 328 2473 560881 260740 (by decide +kernel) ?_
 refine aaa 2074255 30752 335 421214 599172 319 2888 679149 256604 (by decide +kernel) ?_
 refine aaa 2066399 44352 327 414414 635585 306 3719 913329 249330 (by decide +kernel) ?_
 refine aaa 2052799 77488 314 397846 724310 283 6412 1653768 231315 (by decide +kernel) ?_
 refine aaa 2019663 122083 291 375548 843713 237 3906990 1000000000 209494 (by decide +kernel) ?_
 exact biV
theorem cOV:u1b (67008) 2400000000000000:=by
 refine blx 269 (by decide) (by decide) ?_
 refine aaa 2096883 7235 363 432972 536222 363 1502 279176 268204 (by decide +kernel) ?_
 refine aaa 2089916 14107 356 429536 554618 351 1736 346604 264844 (by decide +kernel) ?_
 refine aaa 2083044 21230 349 425975 573686 340 2057 438464 261330 (by decide +kernel) ?_
 refine aaa 2075921 30136 342 421522 597530 328 2567 583164 256773 (by decide +kernel) ?_
 refine aaa 2067015 44766 333 414207 636700 312 3635 881243 249007 (by decide +kernel) ?_
 refine aaa 2052385 76175 319 398502 720799 288 8684 2233804 232125 (by decide +kernel) ?_
 refine aaa 2020976 122083 298 375548 843720 245 8684 2233804 209358 (by decide +kernel) ?_
 exact biV
theorem ejU:u1b (104493) 900000000000000:=by
 refine blx 418 (by decide) (by decide) ?_
 refine aaa 2096734 6871 326 433154 535210 326 3339 822555 268449 (by decide +kernel) ?_
 refine aaa 2090280 17930 319 427625 564819 315 4454 1143366 262447 (by decide +kernel) ?_
 refine aaa 2079221 44406 308 414387 635711 296 8754 2347085 247760 (by decide +kernel) ?_
 refine aaa 2052745 122083 293 375548 843715 262 10000000000 2622373794148 206118 (by decide +kernel) ?_
 exact biV
theorem ifn:u1b (186596) 90000010000:=by
 refine blx 747 (by decide) (by decide) ?_
 refine aaa 2096405 84114 243 394533 741984 243 32921343662281 10000000000000000 222747 (by decide +kernel) ?_
 refine aaa 2013037 122083 171 375548 843593 113 32921343662281 10000000000000000 210184 (by decide +kernel) ?_
 exact biV
private theorem bHk {a t:ℤ} {B C:ℕ} (h:u1b a B) (k:a<=t) (g:B<=C):u1b t C:=by
 refine⟨h.1.trans g,?_⟩
 intro z hz za zu
 obtain⟨N,ns,s,d,m,e,x,y,p,u₁,u₂,u₃,u₄,u₅,a1I,l⟩:=h.2 z hz (by omega) zu
 refine⟨N,ns,s,d,m,e,x,y,p,u₁,u₂,u₃,u₄,u₅,?_,?_⟩
 ·clear*-a1I k
  split_ifs at a1I ⊢<;>omega
 obtain⟨d₁,d₂,m₁,n₁,n₂,d₃,o₁,o₂,o₃,o₄,top⟩:=l
 refine⟨d₁,d₂,m₁,n₁,n₂,d₃,o₁,o₂,o₃,o₄,top.trans_le ?_⟩
 have pos:0<=(N:ℝ)*umd.cap m x y:=by unfold umd.cap;positivity
 apply mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_right g _))
 exact(pos_of_mul_pos_right (pos.trans_lt top) (by positivity)).le
theorem iBP:u1b (25402) 7701200000000000:=bHk fzW (by decide) (by decide)
theorem iBQ:u1b (38146) 4836610000000000:=bHk crD (by decide) (by decide)
theorem iBR:u1b (47417) 3850530000000000:=bHk ekX (by decide) (by decide)
theorem iBS:u1b (50079) 3581000000000000:=bHk crE (by decide) (by decide)
theorem iBT:u1b (57740) 3133100000000000:=bHk crF (by decide) (by decide)
theorem iBU:u1b (64433) 2761190000000000:=bHk crF (by decide) (by decide)
theorem iBV:u1b (70241) 2517000000000000:=bHk cOV (by decide) (by decide)
theorem iBW:u1b (79271) 2250120000000000:=bHk crG (by decide) (by decide)
theorem iBX:u1b (94676) 1882350000000000:=bHk crG (by decide) (by decide)
theorem iBY:u1b (101127) 1745450000000000:=by
 refine blx 405 (by decide) (by decide) ?_
 refine aaa 2096747 19782 329 426699 569789 329 2586 592442 260506 (by decide +kernel) ?_
 refine aaa 2077369 54472 310 409354 662670 297 6109 1570063 241994 (by decide +kernel) ?_
 refine aaa 2042679 117799 275 377690 832224 237 6109 1570063 209503 (by decide +kernel) ?_
 refine aaa 1979352 122083 223 375548 843645 141 6109 1570063 213761 (by decide +kernel) ?_
 exact biV
theorem iBZ:u1b (146366) 1205370000000000:=bHk ejU (by decide) (by decide)
end ProximityPrize.SubmissionBinaryLower.Ew.Ns
end UnitSphere54Tickets
section UnitGroupOfFourthExpMiss47
section
namespace ProximityPrize.SubmissionBinaryLower.Ew.Ns
open Polynomial ubi NQ lY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open TK
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
noncomputable def target (D:kA) (i:I):cfl L:=⟨aXJ i,[y D i]⟩
noncomputable def targets (D:kA):=(regular D).image (target D)
theorem ctT (D:kA):Function.Injective (target D):=
 fun i j h=>iIk (congrArg Sigma.fst h)
end ProximityPrize.SubmissionBinaryLower.Ew.Ns
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl lY Fl ubQ
open jZ BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA} {s:pX D} {p q r:K[X]} {R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
open sY (denominator)
set_option maxHeartbeats 1950000
theorem lSj (unpaid:uqd s)
  (tail:1000000*((D.W_F:ℤ)-5242874)+2416768*(D.n0:ℤ)+1208279*(D.n1:ℤ)-
   1107703*(D.n3:ℤ)-74453*((denominator (D.gj 2)).natDegree:ℤ)+
   33295*(Ef.HV D:ℤ)<297493000000):
  D.n0+D.n1+D.n3<=24100 /\
  ((D.W_F:ℤ)-5242874+6*((D.n0:ℤ)+D.n1)<=522700):=by
 obtain⟨p,q,r,R,T,A,B,input,On,gate,short39,tight42,jR,zero,_,fit,_⟩:=unpaid
 have de:=fit.aoy
 have db:=fit.range
 have dl:=fit.low
 simp only[pU] at dl
 simp only[pU] at de db
 refine⟨by exact_mod_cast de,?_⟩
 ·apply(Int.cast_le (R:=ℚ)).mp
  push_cast at db ⊢
  linarith only[db,dl]
end ProximityPrize.SubmissionBinaryLower.ucl
namespace ProximityPrize.SubmissionBinaryLower.Ew.Ns
open Polynomial ubi NQ lY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open TK
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
section
open ubQ ubQ.ub2 Ef
theorem eBz (D:kA):err D=HV D:=by
 unfold HV
 rw[<-urY]
 unfold ujU err exceptional
 rw[Finset.card_filter]
 apply Finset.sum_congr rfl
 intro i _
 have ea:a D i=0↔(D.gj 2).eval (BinaryIRSProfile.domain i)=0:=
  (map_eq_zero_iff ι ι.injective)
 simp only[flag,ea]
theorem f9m (D:kA):err D<=(ac7 D).card:=by
 rw[eBz]
 unfold HV
 rw[<-urY]
 apply Finset.card_le_card
 intro i hi
 obtain⟨_,two,no⟩:=Finset.mem_filter.mp hi
 exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,two.ge,no⟩
theorem aTr.g47 {s:pX D} (unpaid:uqd s)
  (tail:1000000*((D.W_F:ℤ)-5242874)+2416768*(D.n0:ℤ)+1208279*(D.n1:ℤ)-
   1107703*(D.n3:ℤ)-74453*((sY.denominator (D.gj 2)).natDegree:ℤ)+
   33295*(Ef.HV D:ℤ)<297493000000):aTr D:=by
 obtain⟨u,l,r,_⟩:=unpaid.bound
 obtain⟨en,db⟩:=ucl.lSj unpaid tail
 refine⟨by lia,by lia,by lia,by unfold H;lia,⟨Or.inl ⟨s,unpaid⟩,?_⟩,?_⟩
 all_goals
  obtain⟨_,_,_,_,_,_,_,_,_,_,short,_,_⟩:=unpaid
  have lo:=D.hWF_lo
  norm_num[wY] at lo
  unfold H
  clear*-short lo en;omega
theorem aTr.dRQ {s:pX D} (unpaid:ui1 s):aTr D:=by
 obtain⟨u,l,r,_⟩:=unpaid.narrow
 have en:=unpaid.bRU.2.1
 have wt:=unpaid.uu3.1
 have high:=unpaid.eB1
 obtain⟨_,_,jR,_,short,_,small⟩:=unpaid
 have shB:=small.1
 unfold cost at shB
 norm_num[wY] at shB
 have deg:=DF.unP _ D.GV
 have adeg:=(afM D).1
 have low63:1000000*((D.W_F:ℤ)-5242874)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((sY.denominator (D.gj 2)).natDegree:ℤ)<297683000000:=by
  by_contra paid
  apply jR
  unfold ujH
  iterate 9 right
  left
  iterate 7 right
  left
  have ex:=Int.natCast_nonneg (Ef.HV D)
  lia
 unfold cost at adeg
 norm_num[wY] at adeg
 have lo:=D.hWF_lo
 unfold cost at high short wt
 norm_num[wY] at high lo short wt
 exact⟨l,by lia,en,by unfold H;lia,⟨Or.inr (by lia),by unfold H;lia⟩,by clear*-deg adeg low63 lo en;unfold H;omega⟩
end
section
end
end ProximityPrize.SubmissionBinaryLower.Ew.Ns
namespace ProximityPrize.SubmissionBinaryLower.Ew
open Polynomial ubi NQ
open scoped Classical BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 6300
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2]
noncomputable section
namespace u3Y
section
structure buj (B:ℕ) (p q:BiPoly L) (m n:ℕ) where
 kids:List (TJ L[X] B)
 mass:(kids.map TJ.mass).sum<=n
 adm:TJ.admissible (evalRingHom 0:L[X]→+*L) (h:=B+1) (0,m,kids)
 left:TJ.satisfies (X:L[X]) (h:=B+1) (0,m,kids) p
 right:TJ.satisfies (X:L[X]) (h:=B+1) (0,m,kids) q
 pay: ∀P:L[X],P.eval 0=0->p.eval P≠0->ulg p q P<=B ->
  TJ.acw (h:=B+1) (0,m,kids) P=ulg p q P
theorem hRt (a:BiPoly L):tU 0 0 a=a:=by
 have z:compRingHom (C (0:L)+X)=RingHom.id (L[X]):=by
  apply RingHom.ext
  intro b
  change b.comp (C (0:L)+X)=b
  simp
 unfold tU
 rw[z,Polynomial.map_id]
 simp
theorem jWp (B:ℕ) {p q V W:BiPoly L} {m n:ℕ} (hm:0< m) (hn:n<=m)
  (v:afW p=C (X:L[X])^m*V) (w:afW q=C (X:L[X])^m*W)
  (vn:V≠0) (wn:W≠0)
  (reg:(residue V≠0/\(residue V).natDegree<=n)\/(residue W≠0/\(residue W).natDegree<=n)):
  Nonempty (buj B p q m n):=by
 let e:=(fq0 B V W n vn wn reg).core
 refine⟨⟨e.trees,e.mass,⟨hm,e.mass.trans hn,e.distinct,e.admissible⟩,
  ⟨V,?_,e.left⟩,⟨W,?_,e.right⟩,?_⟩⟩
 ·rw[map_zero,zero_add,C_pow];exact v
 ·rw[map_zero,zero_add,C_pow];exact w
 intro P hit pn le
 have r:=cMa P
 rw[hit] at r
 have eq:=hJF p q V W P (aSP P) m 0 r pn
  (by rw[hRt];exact v) (by rw[hRt];exact w)
 change (if (0:L[X]).eval 0=P.eval 0 then
  m+(e.trees.map (fun t=>t.acw (aSP P))).sum else 0)=_
 rw[if_pos (by simp[hit]),e.earns _ eq.1 (by have:=eq.2;omega)]
 exact eq.2.symm
namespace buj
variable {B m n:ℕ} {p q:BiPoly L} (t:buj B p q m n)
def tree:TJ L[X] (B+1):=(0,m,t.kids)
theorem cc:t.tree.center.eval 0=0:=eval_zero
theorem raw:
  ∃ d:VU L,d.cost=10000^2*t.tree.aCD /\
  (∀P:L[X],d.acw P=10000*t.tree.acw P/\d.count P<=t.tree.acw P) /\
  (∀k,k∈d.keys -> ∃r,k=0::r)/\(∀k,k∈d.keys -> ∃v,(k,v)∈t.tree.entries/\d.wt k=10000*v) /\
  [0]∈d.keys/\d.wt [0]=10000*m:=by
 obtain⟨d,c,r,key,wt⟩:=u8R t.tree.entries (t.tree.fAB t.adm)
  (t.tree.dw5 t.adm) t.tree.cN9
 have head:([0],m)∈t.tree.entries:=by simp[tree,TJ.entries]
 refine⟨d,?_,?_,?_,?_,(key _).mpr ⟨m,head⟩,wt _ head⟩
 ·exact c.trans (congrArg (fun x=>10000^2*x) t.tree.elp)
 ·intro P
  exact(by simpa only [aAQ,t.tree.emN] using r P)
 ·intro k hk
  obtain⟨v,hv⟩:=(key _).mp hk
  obtain⟨r,e⟩:=t.tree.csA _ hv
  exact⟨r,by simpa only [t.cc] using e⟩
 intro k hk
 obtain⟨v,hv⟩:=(key _).mp hk
 exact⟨v,hv,wt _ hv⟩
end buj
end
section
structure aHF (B:ℕ) (p q:BiPoly L) where
 ts:List (TJ L[X] (B+1))
 adm: ∀t∈ts,t.admissible (evalRingHom 0:L[X]→+*L)
 dist:ts.Pairwise (fun t u=>t.center.eval 0≠u.center.eval 0)
 left: ∀t∈ts,t.satisfies (X:L[X]) p
 right: ∀t∈ts,t.satisfies (X:L[X]) q
 off: ∀t∈ts,t.center.eval 0≠0
namespace aHF
variable {B:ℕ} {p q:BiPoly L}
def nil (B:ℕ) (p q:BiPoly L):aHF B p q:=
 ⟨[],by simp,by simp,by simp,by simp,by simp⟩
def one {t:TJ L[X] (B+1)}
 (ad:t.admissible (evalRingHom 0:L[X]→+*L))
 (l:t.satisfies (X:L[X]) p) (r:t.satisfies (X:L[X]) q) (ne:t.center.eval 0≠0):
 aHF B p q:=⟨[t],by simpa,by simp,by simpa,by simpa,by simpa⟩
def mass (a:aHF B p q):=(a.ts.map TJ.mass).sum
def sq (a:aHF B p q):=(a.ts.map TJ.aCD).sum
end aHF
namespace buj
variable {B m n:ℕ} {p q:BiPoly L} (t:buj B p q m n)
theorem budget [Infinite L] (a:aHF B p q) (d e:ℕ)
  (dp:0< d) (ep:0< e) (pd:p.natDegree<=d) (qd:q.natDegree<=e)
  (rn:resultant p q d e≠0)
  (cap:(residue p≠0/\m+a.mass<=d)\/ (residue q≠0/\m+a.mass<=e)):
  t.tree.aCD+a.sq<=rootMultiplicity 0 (resultant p q d e):=by
 let ts:=t.tree::a.ts
 have ad: ∀v∈ts,v.admissible (evalRingHom 0:L[X]→+*L):=
  List.forall_mem_cons.mpr ⟨t.adm,a.adm⟩
 have dist:ts.Pairwise (fun v u=>v.center.eval 0≠u.center.eval 0):=
  List.pairwise_cons.mpr ⟨fun v hv=>by rw[t.cc];exact(a.off v hv).symm,a.dist⟩
 have ls: ∀v∈ts,v.satisfies (X:L[X]) p:=List.forall_mem_cons.mpr ⟨t.left,a.left⟩
 have rs: ∀v∈ts,v.satisfies (X:L[X]) q:=List.forall_mem_cons.mpr ⟨t.right,a.right⟩
 have site (s:L[X]) (ne:s≠0): ∃ c,s.eval c≠0:=by
  by_contra! all
  exact ne (zero_of_eval_zero _ all)
 rw[le_rootMultiplicity_iff rn,map_zero,sub_zero]
 rcases cap with ⟨pn,c⟩|⟨qn,c⟩
 ·have nz:q≠0:=by intro h;apply rn;rw[h,resultant_zero_right];simp[ne_of_gt dp]
  obtain⟨x,xx⟩:=site _ pn
  have r:=egm (d:=e) (e:=d) ts ad dist c rs ls ep dp qd pd nz x xx
  rw[resultant_comm q p] at r
  exact(IsUnit.dvd_mul_left (isUnit_one.neg.pow _)).mp r
 ·have nz:p≠0:=by intro h;apply rn;rw[h,resultant_zero_left];simp[ne_of_gt ep]
  obtain⟨x,xx⟩:=site _ qn
  exact egm (d:=d) (e:=e) ts ad dist c ls rs dp ep pd qd nz x xx
theorem cqn (P:L[X]) (h:P.eval 0≠0):t.tree.acw P=0:=by
 change (if (0:L[X]).eval 0=P.eval 0 then m+(t.kids.map (fun v=>v.acw (aSP P))).sum else 0)=0
 exact if_neg (by rw[eval_zero];exact h.symm)
end buj
end
section
set_option maxHeartbeats 260000
def aq9 (P:L[X]) (m:ℕ) (p:BiPoly L):=
 ∃U V:BiPoly L,p=(X-C P)^2*U+C ((X:L[X])^m)*V
theorem gyA {P:L[X]} {m:ℕ} (p:BiPoly L)
  (e:X^m∣p.eval P) (d:X^m∣p.derivative.eval P):aq9 P m p:=by
 obtain⟨U,eu⟩:=X_sub_C_dvd_sub_C_eval (p:=p) (a:=P)
 have he:=congrArg (fun q:BiPoly L=>q.derivative.eval P) eu
 simp only[derivative_sub,derivative_C,sub_zero,derivative_mul,derivative_X,one_mul,
  eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero] at he
 obtain⟨V,ev⟩:=X_sub_C_dvd_sub_C_eval (p:=U) (a:=P)
 obtain⟨a,ea⟩:=e
 rw[he] at d
 obtain⟨b,eb⟩:=d
 rw[ea,map_mul] at eu
 rw[eb,map_mul] at ev
 exact⟨V,C a+(X-C P)*C b,by linear_combination eu+(X-C P)*ev⟩
theorem aq9.step {P:L[X]} {m:ℕ} {p:BiPoly L} (h:aq9 P (m+2) p):
  ∃q:BiPoly L,p.comp (C P+C X*X)=C ((X:L[X])^2)*q/\aq9 0 m q:=by
 obtain⟨U,V,rfl⟩:=h
 let z:BiPoly L:=C P+C X*X
 refine⟨X^2*U.comp z+C ((X:L[X])^m)*V.comp z,?_,U.comp z,V.comp z,by simp⟩
 rw[add_comp,mul_comp,mul_comp,pow_comp,sub_comp,X_comp,C_comp,C_comp,pow_add,map_mul]
 unfold z
 simp only[map_pow]
 ring
theorem aq9.small {P:L[X]} {m:ℕ} {p:BiPoly L} (h:aq9 P m p) (le:m<=2):
  C ((X:L[X])^m)∣p.comp (C P+C X*X):=by
 obtain⟨U,V,rfl⟩:=h
 rw[add_comp,mul_comp,mul_comp,pow_comp,sub_comp,X_comp,C_comp,C_comp,
  add_sub_cancel_left,mul_pow,<-C_pow]
 have dv:C ((X:L[X])^m)∣(C ((X:L[X])^2):BiPoly L):=by
  rw[map_pow,map_pow];exact pow_dvd_pow _ le
 exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dv _) _) (dvd_mul_right _ _)
theorem apX (B:ℕ) (P:L[X]) (m:ℕ) (pos:0< m) (le:m<=2*(B+1)):
  ∃t:TJ L[X] B,t.center=P/\t.mass<=2 /\
   t.aCD+m%2=2*m/\t.admissible (evalRingHom 0:L[X]→+*L) /\
   ∀ p:BiPoly L,aq9 P m p->t.satisfies X p:=by
 induction B generalizing P m with
 | zero=>
  refine⟨(P,m),rfl,le,?_,pos,?_⟩
  ·change m^2+_=_
   interval_cases m<;>decide
  ·intro p h
   change C ((X:L[X])^m)∣p.comp (C P+C ((X:L[X])^1)*X)
   rw[pow_one]
   exact h.small le
 | succ B ih=>
  by_cases sm:m<=2
  ·refine⟨(P,m,[]),rfl,sm,?_,⟨pos,by simp,by simp,by simp⟩,?_⟩
   ·change m^2+0+_=_
    interval_cases m<;>decide
   intro p h
   obtain⟨q,x⟩:=h.small sm
   exact⟨q,x,by simp⟩
  obtain⟨n,rfl⟩:∃n,m=n+2:=⟨m-2,by omega⟩
  obtain⟨t,c,d,s,a,r⟩:=ih 0 n (by omega) (by omega)
  refine⟨(P,2,[t]),rfl,le_rfl,?_,⟨by exact(by decide:0<2),by simpa using d,by simp,by simpa using a⟩,?_⟩
  ·change 2^2+(t.aCD+0)+_=_
   omega
  intro p h
  obtain⟨q,x,l⟩:=h.step
  exact⟨q,x,by simpa using r q l⟩
end
section
def key (P:L[X]) (n:ℕ):=List.ofFn (fun j:Fin n=>P.coeff j.val)
theorem bPK (P:L[X]) (n:ℕ):(key P n).length=n:=by simp[key]
theorem b1h (P Q:L[X]) (n:ℕ):
  aiG (key P n) Q↔X^n∣Q-P:=by
 rw[X_pow_dvd_iff]
 constructor
 ·intro h j hj
  rw[coeff_sub,sub_eq_zero]
  simpa [key] using h ⟨j,by rw[bPK];exact hj⟩
 intro h i
 have e:=h i.val (by simpa only [bPK] using i.isLt)
 rw[coeff_sub,sub_eq_zero] at e
 exact e.trans (List.get_ofFn (fun j:Fin n=>P.coeff j.val) i).symm
theorem k2V (P:L[X]) (n:ℕ):
  ∃E:List (Event L),E.Pairwise (fun a b=>a.1≠b.1) /\
  (∀e∈E,0< e.2/\∃j,0< j/\j<=(n+1)/2/\e.1=key P j) /\
  aOY E+n%2=2*n /\
  (∀Q:L[X],X^((n+1)/2)∣Q-P->aAQ E Q=n) /\
  (∀Q:L[X],Q.eval 0≠P.eval 0->aAQ E Q=0):=by
 induction n using Nat.twoStepInduction with
 | zero=>exact⟨[],by simp[aOY,aAQ]⟩
 | one=>
  refine⟨[(key P 1,1)],by simp,?_,rfl,?_,?_⟩
  ·intro e he
   obtain rfl:=List.mem_singleton.mp he
   exact⟨by simp,1,by decide,by decide,rfl⟩
  ·intro Q h
   simp only[aAQ,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    if_pos ((b1h P Q 1).mpr h)]
  intro Q h
  have ne:¬aiG (key P 1) Q:=by
   rw[b1h,pow_one,X_dvd_iff,coeff_sub,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero]
   exact sub_ne_zero.mpr h
  simp[aAQ,ne]
 | more n ih _=>
  obtain⟨E,m,keys,c,r,z⟩:=ih
  let j:ℕ:=(n+2+1)/2
  have jp:0< j:=by unfold j;omega
  refine⟨(key P j,2)::E,List.pairwise_cons.mpr ⟨?_,m⟩,?_,?_,?_,?_⟩
  ·intro e he eq
   obtain⟨_,i,_,le,v⟩:=keys _ he
   change key P j=e.1 at eq
   have u:=congrArg List.length (eq.trans v)
   rw[bPK,bPK] at u
   unfold j at u;omega
  ·intro e he
   rcases List.mem_cons.mp he with rfl|ee
   ·exact⟨by simp,j,jp,le_rfl,rfl⟩
   obtain⟨p,i,h,l,v⟩:=keys _ ee
   exact⟨p,i,h,by omega,v⟩
  ·change 2^2+aOY E+_=_
   omega
  ·intro Q h
   have v:X^((n+1)/2)∣Q-P:=(pow_dvd_pow _ (show (n+1)/2<=j by unfold j;omega)).trans h
   change (if aiG (key P j) Q then 2 else 0)+aAQ E Q=_
   rw[if_pos ((b1h P Q j).mpr h),r _ v]
   omega
  intro Q h
  have d:¬aiG (key P j) Q:=by
   rw[b1h]
   intro e
   have a:X∣Q-P:=(dvd_pow_self _ jp.ne').trans e
   rw[X_dvd_iff,coeff_sub,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero] at a
   exact sub_ne_zero.mpr h a
  change (if aiG (key P j) Q then 2 else 0)+aAQ E Q=_
  rw[if_neg d,z Q h,zero_add]
theorem iHS (P:L[X]) (n:ℕ):
  ∃d:VU L,d.cost+10000^2*(n%2)=10000^2*(2*n) /\
  (∀k∈d.keys,∃r,k=P.eval 0::r) /\
  (∀Q:L[X],X^((n+1)/2)∣Q-P->d.acw Q=10000*n/\d.count Q<=n) /\
  (∀Q:L[X],Q.eval 0≠P.eval 0->d.acw Q=0/\d.count Q=0):=by
 obtain⟨E,pr,k,c,r,z⟩:=k2V P n
 have ne (e:Event L) (he:e∈E):e.1≠[]:=by
  obtain⟨_,i,h,_,v⟩:=k _ he
  intro x
  have:=congrArg List.length (x.symm.trans v)
  rw[bPK,List.length_nil] at this
  omega
 obtain⟨d,cost,eq,keys,_⟩:=u8R E pr (fun e h=>(k e h).1) ne
 refine⟨d,by rw[cost,<-mul_add,c],?_,?_,?_⟩
 ·intro j hj
  obtain⟨s,hs⟩:=(keys j).mp hj
  obtain⟨_,i,h,_,v⟩:=k _ hs
  change j=key P i at v
  obtain⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero h.ne'
  rw[v,key,List.ofFn_succ]
  rw[Fin.val_zero,coeff_zero_eq_eval_zero]
  exact⟨_,rfl⟩
 ·intro Q h
  simpa [r _ h] using eq Q
 intro Q h
 obtain⟨x,y⟩:=eq Q
 rw[z Q h] at x y
 exact⟨by simpa using x,by omega⟩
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
 ex: ¬Oi f 5\/¬Oi h 5
theorem site (f h:BiPoly L) (fc:f.natDegree<=5) (hc:h.natDegree=4) (rn:resultant f h 5 4≠0)
  (hr:residue h=0) (fr:residue f≠0)
  (fo:Oi f 3) (ho:Oi h 3)
  (ko:Oi (aim f h) 5)
  (ex:¬Oi f 5\/¬Oi h 5)
  (he:∀j,j%2=1->h.coeff j=0)
  (fe:∀j,f.coeff (2*j+1)=(h.coeff (2*j)).derivative)
  (ec:∀j,(f.coeff (2*j)).derivative=0):
  Nonempty (Site f h):=by
 obtain⟨a,ha⟩:X∣h.coeff 4:=by
  have q:=congrArg (fun p:L[X]=>p.coeff 4) hr
  simp only[residue,coeff_map,coe_evalRingHom,coeff_zero] at q
  exact X_dvd_iff.mpr (by rw[coeff_zero_eq_eval_zero];exact q)
 obtain⟨b,hb⟩:X∣h.coeff 2:=X_dvd_iff.mpr (ho 0 2 (by decide))
 obtain⟨c,hc0⟩:X^3∣h.coeff 0:=X_pow_dvd_iff.mpr fun i hi=>ho i 0 (by omega)
 obtain⟨e,he2⟩:X^2∣f.coeff 2:=by
  apply X_pow_dvd_iff.mpr
  intro i hi
  have k:=ko (i+1) 2 (by omega)
  rw[aim,coeff_add,coeff_C_mul,coeff_X_mul,he 1 (by decide),add_zero,
    coeff_X_mul] at k
  exact k
 obtain⟨g,hg⟩:X^4∣f.coeff 0:=by
  apply X_pow_dvd_iff.mpr
  intro i hi
  have k:=ko (i+1) 0 (by omega)
  rw[aim,coeff_add,coeff_C_mul,coeff_X_mul_zero,add_zero,coeff_X_mul] at k
  exact k
 refine⟨⟨a,b,c,f.coeff 4,e,g,hc,fc,?_,?_,ec 2,fr,rn,ex⟩⟩
 ·apply Polynomial.ext
  intro j
  rw[coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,coeff_C]
  by_cases h4:j<=4
  ·interval_cases j<;>norm_num[ha,hb,hc0,he 1 (by decide),he 3 (by decide)]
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
 ·interval_cases j<;>norm_num[ha,hb,hc0,hg,he2,F1,F3,F5,coeff_C]
 rw[coeff_eq_zero_of_natDegree_lt (by omega:f.natDegree< j)]
 simp[show 1≠j by omega,show j≠0 by omega,show j≠2 by omega,show j≠3 by omega,
  show j≠4 by omega,show j≠5 by omega]
end
section
theorem RA (u:L[X]):derivative (u^2)=0:=by
 rw[sq,derivative_mul,mul_comm u,CharTwo.add_self_eq_zero]
def ord (P:L[X]):=rootMultiplicity 0 P
theorem a5H {p:L[X]} (pn:p≠0) (n:ℕ):n<=ord p↔X^n∣p:=by
 rw[ord,le_rootMultiplicity_iff pn,map_zero,sub_zero]
theorem sC {p q:L[X]} (pn:p≠0) (qn:q≠0):ord (p*q)=ord p+ord q:=
 rootMultiplicity_mul (mul_ne_zero pn qn)
theorem chX:ord (X:L[X])=1:=by simpa [ord] using (rootMultiplicity_X_sub_C_self (x:=(0:L)))
theorem bGt {p:L[X]} (h:p.eval 0≠0):ord p=0:=by
 by_contra x
 have n:p≠0:=by intro e;rw[e,eval_zero] at h;contradiction
 have d:=(a5H n 1).mp (by omega)
 rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero] at d
 exact h d
theorem tI {p:L[X]} (pn:p≠0) (n:ℕ):ord (p^n)=n*ord p:=
 by
  induction n with
  | zero=>simp[ord]
  | succ n ih=>rw[pow_succ,sC (pow_ne_zero _ pn) pn,ih,Nat.succ_mul]
structure Sol (B:ℕ) (f h:BiPoly L) (P:L[X]):Prop where
 hn:h.eval P≠0
 aed:f.eval P=h.eval P*P.derivative
 cap:ord (h.eval P)<=B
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
theorem cB6:s.A.natDegree=4:=by
 have a:=s.hd
 have ne:s.A≠0:=by intro e;rw[s.hA,e,mul_zero,natDegree_zero] at a;contradiction
 rw[s.hA,natDegree_mul (C_ne_zero.mpr X_ne_zero) ne,natDegree_C,zero_add] at a
 exact a
theorem kd:s.Kb.natDegree<=5:=by
 apply(natDegree_add_le _ _).trans
 exact max_le s.fd (natDegree_mul_le.trans (by rw[natDegree_X,s.cB6]))
theorem explicit:
  s.Kb=C (X*s.a.derivative)*X^5+C s.d*X^4+C (X*s.b.derivative)*X^3+
   C (X^2*s.e)*X^2+C (X^3*s.c.derivative)*X+C (X^4*s.g):=by
 refine(congrArg (fun u:BiPoly L=>u+X*s.A) s.ff).trans ?_
 dsimp only[A]
 have d:((X:L[X])^3*s.c).derivative=X^2*s.c+X^3*s.c.derivative:=by
  rw[show (X:L[X])^3=X^2*X by ring,derivative_mul,derivative_mul,RA,
   zero_mul,zero_add,derivative_X,mul_one]
 rw[d,derivative_mul,derivative_mul,derivative_X,one_mul,one_mul]
 simp only[map_add,map_mul,map_pow]
 linear_combination X*(C s.a*X^4+C s.b*X^2+(C (X:L[X]))^2*C s.c)*
  CharTwo.two_eq_zero (R:=BiPoly L)
theorem jUb:resultant s.A s.Kb 4 5=resultant s.A f 4 5:=by
 rw[Kb,mul_comm X s.A,resultant_add_mul_right _ _ _ _ _ (by simp) s.cB6.le]
theorem cxM:resultant h s.Kb 4 5=resultant f h 5 4:=by
 refine(congrArg (fun z:BiPoly L=>resultant z s.Kb 4 5) s.hA).trans ?_
 rw[resultant_C_mul_left,s.jUb,<-resultant_C_mul_left]
 exact(congrArg (fun z:BiPoly L=>resultant z f 4 5) s.hA.symm).trans
  (by simpa [CharTwo.neg_eq] using resultant_comm h f 4 5)
theorem jUa:(X:L[X])^5*resultant s.A s.Kb 4 5=resultant f h 5 4:=by
 have e:=(congrArg (fun z:BiPoly L=>resultant z s.Kb 4 5) s.hA.symm).trans s.cxM
 rwa [resultant_C_mul_left] at e
end Site
end
namespace Site
variable {f h:BiPoly L} (s:Site f h)
def V:BiPoly L:=C (X^2*s.a)*X^4+C s.b*X^2+C s.c
def W:BiPoly L:=C (X^2*s.a.derivative)*X^5+C s.d*X^4+C s.b.derivative*X^3+
 C s.e*X^2+C s.c.derivative*X+C s.g
theorem Vb:afW s.A=C (X:L[X])^2*s.V:=by
 simp only[A,V,afW,coe_compRingHom,mul_comp,add_comp,pow_comp,C_comp,X_comp,map_mul,map_pow]
 ring
theorem Wb:afW s.Kb=C (X:L[X])^4*s.W:=by
 rw[s.explicit]
 simp only[W,afW,coe_compRingHom,mul_comp,add_comp,pow_comp,C_comp,X_comp,map_mul,map_pow]
 ring
theorem V0:residue s.V=C (s.b.eval 0)*X^2+C (s.c.eval 0):=by
 simp[V,residue]
theorem W0:residue s.W=C (s.d.eval 0)*X^4+C (s.b.derivative.eval 0)*X^3+
  C (s.e.eval 0)*X^2+C (s.c.derivative.eval 0)*X+C (s.g.eval 0):=by
 simp[W,residue]
theorem hb:afW h=C (X:L[X])^3*s.V:=by
 have e:=congrArg afW s.hA
 rw[e,map_mul,s.Vb]
 have z:afW (C (X:L[X]))=C X:=by simp[afW]
 rw[z];ring
theorem wh (J:L[X]):
  h.eval (X*J)=X^3*s.V.eval J/\s.Kb.eval (X*J)=X^4*s.W.eval J:=by
 have v:=congrArg (fun q:BiPoly L=>q.eval J) s.hb
 have w:=congrArg (fun q:BiPoly L=>q.eval J) s.Wb
 simp only[afW,coe_compRingHom,eval_comp,eval_mul,eval_C,eval_X,eval_pow] at v w
 exact⟨v,w⟩
theorem slope {B:ℕ} (J:L[X]) (sol:Sol B f h (X*J)):
  s.V.eval J≠0/\s.W.eval J=s.V.eval J*J.derivative /\
  ord (h.eval (X*J))=3+ord (s.V.eval J):=by
 obtain⟨v,w⟩:=s.wh J
 have n:=sol.hn
 rw[v] at n
 have nv:=right_ne_zero_of_mul n
 refine⟨nv,?_,?_⟩
 ·have c:=sol.aed
  have d:=s.hA
  have u:=congrArg (fun p:BiPoly L=>p.eval (X*J)) d
  simp only[eval_mul,eval_C] at u
  rw[derivative_mul,derivative_X,one_mul,v] at c
  rw[Kb,eval_add,eval_mul,eval_X] at w
  apply mul_left_cancel₀ (pow_ne_zero 4 (X_ne_zero (R:=L)))
  linear_combination -w+c-J*u+J*v+X^3*J*s.V.eval J*CharTwo.two_eq_zero (R:=L[X])
 ·rw[v,sC (pow_ne_zero _ X_ne_zero) nv,tI X_ne_zero,chX,mul_one]
theorem cEG {B:ℕ} {P:L[X]} (sol:Sol B f h P):
  s.A.eval P≠0/\h.eval P=X*s.A.eval P/\ord (h.eval P)=1+ord (s.A.eval P):=by
 have e:=congrArg (fun p:BiPoly L=>p.eval P) s.hA
 simp only[eval_mul,eval_C] at e
 have n:=sol.hn
 rw[e] at n
 have a:=right_ne_zero_of_mul n
 exact⟨a,e,by rw[e,sC X_ne_zero a,chX]⟩
theorem hvZ {B:ℕ} {P:L[X]} (sol:Sol B f h P):
  s.Kb.eval P=s.A.eval P*(P+X*P.derivative):=by
 rw[Kb,eval_add,eval_mul,eval_X,sol.aed,(s.cEG sol).2.1]
 ring
end Site
section
theorem eo0 {m:ℕ} {a b:BiPoly L} (e:afW a=C (X:L[X])^m*b) (J:L[X]):
  a.eval (X*J)=X^m*b.eval J:=by
 have v:=congrArg (fun q:BiPoly L=>q.eval J) e
 simp only[afW,coe_compRingHom,eval_comp,eval_mul,eval_C,eval_X,eval_pow] at v
 exact v
theorem iyz {a b V W:BiPoly L} {m:ℕ} {α:L}
  (va:afW a=C (X:L[X])^m*(V*(X-C (C α))))
  (wb:afW b=C (X:L[X])^m*W) (unit:(residue W).eval α≠0)
  (J:L[X]) (vn:V.eval J≠0) (jn:J≠C α) (dv:V.eval J∣W.eval J):
  a.eval (X*J)≠0/\ulg a b (X*J)=m+ord (V.eval J):=by
 have av:=eo0 va J
 have bw:=eo0 wb J
 rw[eval_mul,eval_sub,eval_X,eval_C] at av
 have an:a.eval (X*J)≠0:=by
  rw[av]
  exact mul_ne_zero (pow_ne_zero _ X_ne_zero) (mul_ne_zero vn (sub_ne_zero.mpr jn))
 refine⟨an,le_antisymm ?_ ?_⟩
 ·have eq:=(eeo a b (X*J) an (ulg a b (X*J))).mp le_rfl
  by_cases e:J.eval 0=α
  ·have h:(W.eval J).eval 0≠0:=by rw[ute,e];exact unit
   have n:W.eval J≠0:=by intro z;rw[z,eval_zero] at h;contradiction
   have d:=(a5H (show b.eval (X*J)≠0 by rw[bw];exact mul_ne_zero (pow_ne_zero _ X_ne_zero) n) _).mpr eq.2
   rw[bw,sC (pow_ne_zero _ X_ne_zero) n,tI X_ne_zero,chX,bGt h] at d
   omega
  have d:=(a5H an _).mpr eq.1
  rw[av,sC (pow_ne_zero _ X_ne_zero) (mul_ne_zero vn (sub_ne_zero.mpr jn)),
   sC vn (sub_ne_zero.mpr jn),tI X_ne_zero,chX,bGt
    (show (J-C α).eval 0≠0 by rw[eval_sub,eval_C];exact sub_ne_zero.mpr e)] at d
  omega
 ·have d:=(a5H vn (ord (V.eval J))).mp le_rfl
  rw[eeo _ _ _ an,pow_add,av,bw]
  exact⟨mul_dvd_mul dvd_rfl (dvd_mul_of_dvd_left d _),mul_dvd_mul dvd_rfl (d.trans dv)⟩
namespace Site
variable {f h:BiPoly L} (s:Site f h)
theorem clip {m:ℕ} {α:L} {p q H:BiPoly L} (mp:0< m) (small:m<=4)
  (dv:afW p=C (X:L[X])^m*(s.V*(X-C (C α))))
  (dw:afW q=C (X:L[X])^m*H)
  (nc:s.W.eval (C α)≠0) (un:(residue H).eval α≠0)
  (eq:∀ J:L[X],s.W.eval J=s.V.eval J*J.derivative->s.V.eval J∣H.eval J)
  (B:ℕ):
  ∃ t:buj (B+4) p q m m,∀P:L[X],Sol B f h P->P.eval 0=0->
   t.tree.acw P+3=m+ord (h.eval P):=by
 have vn:s.V≠0:=by
  intro z
  have n:=congrArg (fun v:BiPoly L=>v.coeff 4) z
  simp only[V,coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_zero] at n
  norm_num at n
  exact s.an n
 have hn:residue H≠0:=fun h=>un (by rw[h,eval_zero])
 have nz:H≠0:=fun h=>hn (by simp[h,residue])
 obtain⟨t⟩:=jWp (B+4) mp le_rfl dv dw (mul_ne_zero vn (X_sub_C_ne_zero _)) nz
  (Or.inr ⟨hn,uzK _ _ _ dw⟩)
 refine⟨t,?_⟩
 intro P sol fit
 obtain⟨J,rfl⟩:=(X_dvd_iff (f:=P)).mpr (by rw[coeff_zero_eq_eval_zero];exact fit)
 obtain⟨n,k,r⟩:=s.slope J sol
 have jn:J≠C α:=by
  intro z;subst J;apply nc;rw[k,derivative_C,mul_zero]
 obtain⟨an,ordc⟩:=iyz dv dw un J n jn (eq _ k)
 have:=sol.cap
 have pay:=t.pay _ fit an (by omega)
 change t.tree.acw _=_ at pay
 omega
end Site
end
section
theorem boost_ok₀:10000<=10000/\5∣10000:=⟨by decide,by decide⟩
theorem boost_ok₁:10000<=40500/\5∣40500:=⟨by decide,by decide⟩
theorem boost_ok₂:10000<=30500/\5∣30500:=⟨by decide,by decide⟩
def Goal (B:ℕ) (f h:BiPoly L):Prop:=
 ∃d:VU L,d.cost+2*10000^2<=10000^2*ord (resultant f h 5 4)+40500^2+6*40500*10000 /\
 [0]∈d.keys/\d.wt [0]=70500 /\
 ∀P:L[X],Sol B f h P->10000*ord (h.eval P)+(if P.eval 0=0 then 40500 else 0)<=d.acw P /\
  d.count P+(if P.eval 0=0 then 2 else 0)<=ord (h.eval P)
def Off (B:ℕ) (f h:BiPoly L) (d:VU L):Prop:=
 (∀k∈d.keys,∀r,k≠0::r) /\
 ∀P:L[X],Sol B f h P->P.eval 0≠0->10000*ord (h.eval P)<=d.acw P/\d.count P<=ord (h.eval P)
theorem Off.zero {B:ℕ} {f h:BiPoly L} {e:VU L} (o:Off B f h e)
  (P:L[X]) (hit:P.eval 0=0):e.count P=0:=by
 apply Finset.sum_eq_zero
 intro k hk
 apply if_neg
 intro h
 cases k with
 | nil=>exact e.pos _ hk rfl
 | cons x r=>
  have u:=(us6 _ _ _).mp h
  exact o.1 _ hk r (congrArg (fun y=>y::r) (u.1.trans hit))
theorem aOn (U:Finset L) (nz:0∉U):
  ∃d:VU L,d.cost=10000^2*U.card /\
   (∀k∈d.keys,∀r,k≠0::r) /\
   (∀P:L[X],P.eval 0∈U->d.acw P=10000/\d.count P=1):=by
 let j:L->List L:=fun z=>[z]
 have inj:Function.Injective j:=by intro x y e;exact(List.cons.inj e).1
 let d:VU L:=⟨U.image j,fun _=>10000,by
  intro k hk
  obtain⟨x,_,rfl⟩:=Finset.mem_image.mp hk
  exact List.cons_ne_nil _ _,fun _ _=>boost_ok₀⟩
 have sm (P:L[X]) (h:P.eval 0∈U) (w:ℕ):
   (∑k∈d.keys,if aiG k P then w else 0)=w:=by
  change (∑k∈U.image j,if aiG k P then w else 0)=w
  rw[Finset.sum_image inj.injOn,Finset.sum_eq_single_of_mem (P.eval 0) h]
  ·apply if_pos
   exact(us6 _ _ _).mpr ⟨rfl,fun i=>Fin.elim0 i⟩
  intro z _ ne
  exact if_neg (fun m=>ne ((us6 _ _ _).mp m).1)
 refine⟨d,?_,?_,fun P h=>⟨sm P h 10000,sm P h 1⟩⟩
 ·change (∑_∈U.image j,(10000:ℕ)^2)=_
  rw[Finset.sum_const,Finset.card_image_of_injective U inj,smul_eq_mul,mul_comm]
 intro k hk r e
 obtain⟨x,hx,rfl⟩:=Finset.mem_image.mp hk
 exact nz ((List.cons.inj e).1 ▸ hx)
namespace buj
variable {B m n:ℕ} {p q:BiPoly L} (t:buj B p q m n)
theorem lI {f h:BiPoly L} {N:ℕ} {e:VU L} (o:Off N f h e) (w:ℕ) (hw:10000<=w/\5∣w)
  (head:10000*m+w=70500)
  (fit:∀P:L[X],Sol N f h P->P.eval 0=0->t.tree.acw P+3=m+ord (h.eval P))
  (cost:10000^2*t.tree.aCD+w^2+2*(10000*m*w)+e.cost+2*10000^2<=
   10000^2*ord (resultant f h 5 4)+40500^2+6*40500*10000):Goal N f h:=by
 obtain⟨d,c,r,key,wt,top,val⟩:=t.raw
 let b:VU L:=⟨{[0]},fun _=>w,by simp,fun _ _=>hw⟩
 have sm (P:L[X]) (v:ℕ):
   (∑k∈b.keys,if aiG k P then v else 0)=(if P.eval 0=0 then v else 0):=by
  have empty:aiG [] (aSP P):=fun i=>Fin.elim0 i
  simp only[b,Finset.sum_singleton,us6,empty,and_true,eq_comm]
 have bc:b.cost=w^2:=by simp[VU.cost,b]
 have mix:(∑k∈e.keys,if k∈(d.aBR b).keys then (d.aBR b).wt k*e.wt k else 0)=0:=by
  apply Finset.sum_eq_zero
  intro k hk
  apply if_neg
  intro h
  rcases Finset.mem_union.mp h with u|u
  ·obtain⟨a,ha⟩:=key _ u
   exact o.1 _ hk _ ha
  exact o.1 _ hk _ (Finset.mem_singleton.mp u)
 have no:[0]∉e.keys:=fun h=>o.1 _ h [] rfl
 have yes:[0]∈(d.aBR b).keys:=Finset.mem_union.mpr (Or.inl top)
 refine⟨(d.aBR b).aBR e,?_,Finset.mem_union.mpr (Or.inl yes),?_,?_⟩
 ·rw[VU.u7x,mix,VU.u7x,bc,c,mul_zero,add_zero]
  simpa only [b,Finset.sum_singleton,if_pos top,val] using cost
 ·simp[VU.aBR,top,no,b,val,head]
 intro P sol
 have abl:(d.aBR b).count P=d.count P:=by
  have q:(d.aBR b).keys=d.keys:=Finset.union_eq_left.mpr
   (show b.keys⊆d.keys from Finset.singleton_subset_iff.mpr top)
  unfold VU.count;rw[q]
 have le:=VU.u48 (d.aBR b) e P
 rw[abl] at le
 have br:b.acw P=if P.eval 0=0 then w else 0:=sm P w
 have bc:b.count P=if P.eval 0=0 then 1 else 0:=sm P 1
 rw[VU.u49,VU.u49,(r P).1,br]
 by_cases hit:P.eval 0=0
 ·have l:=fit P sol hit
  rw[if_pos hit,if_pos hit,if_pos hit]
  rw[o.zero P hit] at le
  have exactHead:aiG [0] P:=(us6 _ _ _).mpr ⟨hit.symm,fun i=>Fin.elim0 i⟩
  have dc:10000*d.count P+10000*m<=d.acw P+10000:=by
   have z:=(Finset.sum_le_sum (s:=d.keys)
     (f:=fun k=>10000*(if aiG k P then 1 else 0)+(if [0]=k then 10000*m else 0))
     (g:=fun k=>(if aiG k P then d.wt k else 0)+(if [0]=k then 10000 else 0)) (by
    intro k hk
    by_cases no:[0]=k
    ·subst k;rw[if_pos exactHead,if_pos exactHead,if_pos rfl,if_pos rfl,val];omega
    obtain⟨v,hv,vw⟩:=wt k hk
    have vpos:0< v:=t.tree.dw5 t.adm _ hv
    rw[if_neg no,if_neg no,vw]
    split_ifs<;>omega))
   simp only[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_ite_eq,if_pos top] at z
   exact z
  have rr:=(r P).1
  omega
 obtain⟨l,u⟩:=o.2 P sol hit
 have obs:=(r P).2
 rw[t.cqn P hit] at obs
 rw[if_neg hit,if_neg hit,if_neg hit]
 omega
theorem cover {f h:BiPoly L} {N:ℕ} {e:VU L} (o:Off N f h e) (mm:m=3\/m=4)
  (fit:∀P:L[X],Sol N f h P->P.eval 0=0->t.tree.acw P+3=m+ord (h.eval P))
  (cost:10000^2*(t.tree.aCD+2)+e.cost<=
   10000^2*(ord (resultant f h 5 4)+(if m=3 then 0 else 7))):Goal N f h:=by
 rcases mm with rfl|rfl
 ·refine t.lI o 40500 boost_ok₁ (by decide) fit ?_
  rw[if_pos rfl] at cost
  omega
 refine t.lI o 30500 boost_ok₂ (by decide) fit ?_
 rw[if_neg (show (4:ℕ)≠3 by decide)] at cost
 omega
end buj
end
namespace Site
variable {f h:BiPoly L} (s:Site f h)
theorem ar:residue s.A=C (s.a.eval 0)*X^4+C (s.b.eval 0)*X^2:=by simp[A,residue]
theorem kr:residue s.Kb=C (s.d.eval 0)*X^4:=by rw[s.explicit];simp[residue]
theorem aMR {B:ℕ} {P:L[X]} (sol:Sol B f h P) (nz:P.eval 0≠0):
  (s.A.eval P).eval 0=s.d.eval 0*P.eval 0^3 /\
  s.a.eval 0*P.eval 0^2+s.d.eval 0*P.eval 0+s.b.eval 0=0:=by
 have e:=congrArg (fun p:L[X]=>p.eval 0) (s.hvZ sol)
 rw[ute,s.kr,eval_mul,eval_C,eval_pow,eval_X,eval_mul,eval_add,eval_mul,eval_X,
  zero_mul,add_zero] at e
 have u:(s.A.eval P).eval 0=s.d.eval 0*P.eval 0^3:=by
  apply mul_right_cancel₀ nz
  rw[<-e]
  ring
 refine⟨u,?_⟩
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
theorem jR {B:ℕ} {P:L[X]} (d:s.d.eval 0=0) (sol:Sol B f h P) (nz:P.eval 0≠0):
  s.a.eval 0≠0/\s.b.eval 0≠0/\2<=ord (h.eval P):=by
 obtain⟨u,e⟩:=s.aMR sol nz
 rw[d,zero_mul,add_zero] at e
 rw[d,zero_mul] at u
 have an:s.a.eval 0≠0:=by
  intro z
  rw[z,zero_mul,zero_add] at e
  apply s.prim d
  rw[s.ar,z,e,map_zero,zero_mul,zero_mul,add_zero]
 have bn:s.b.eval 0≠0:=by
  intro z;rw[z,add_zero] at e;exact mul_ne_zero an (pow_ne_zero _ nz) e
 obtain⟨n,_,v⟩:=s.cEG sol
 exact⟨an,bn,by rw[v];exact Nat.add_le_add_left ((a5H n 1).mpr
  (by rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero];exact u)) 1⟩
theorem simple (B:ℕ) (d:s.d.eval 0≠0):
  ∃e:VU L,Off B f h e/\e.cost<=10000^2*(if s.a.eval 0=0 then 1 else 2):=by
 let g:=C (s.a.eval 0)*X^2+C (s.d.eval 0)*X+C (s.b.eval 0)
 have gn:g≠0:=by
  intro z
  have e:=congrArg (fun p:L[X]=>p.coeff 1) z
  apply d
  simpa [g,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C] using e
 have dg:g.natDegree<=(if s.a.eval 0=0 then 1 else 2):=by
  split_ifs with h
  ·simp only[g,h,map_zero,zero_mul,zero_add]
   exact(natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by simp)) (by simp))
  exact(natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
   (max_le (natDegree_mul_le.trans (by simp)) (natDegree_mul_le.trans (by simp)))) (by simp))
 let U:=g.roots.toFinset.erase 0
 obtain⟨e,c,k,p⟩:=aOn U (Finset.notMem_erase _ _)
 have card:U.card<=(if s.a.eval 0=0 then 1 else 2):=
  (Finset.card_erase_le).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans dg))
 refine⟨e,⟨k,?_⟩,by rw[c];exact Nat.mul_le_mul_left _ card⟩
 intro P sol nz
 obtain⟨u,v⟩:=s.aMR sol nz
 have e0:(s.A.eval P).eval 0≠0:=by rw[u];exact mul_ne_zero d (pow_ne_zero _ nz)
 have hu:P.eval 0∈U:=by
  refine Finset.mem_erase.mpr ⟨nz,Multiset.mem_toFinset.mpr ((mem_roots gn).mpr ?_)⟩
  change g.eval (P.eval 0)=0
  simpa [g] using v
 obtain⟨r,j⟩:=p P hu
 rw[(s.cEG sol).2.2,bGt e0,r,j]
 norm_num
end Site
end u3Y
end
end ProximityPrize.SubmissionBinaryLower.Ew
end
end UnitGroupOfFourthExpMiss47
section UnitFourthCloseCost47
section
namespace ProximityPrize.SubmissionBinaryLower.Ew
open Polynomial ubi NQ
open scoped Classical BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 6300
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2]
noncomputable section
namespace u3Y
section
def aJ1 (p:BiPoly L) (α:L):=p*(X-C (X*C α))
theorem cQe {p:BiPoly L} (d:p.natDegree=4) (α:L) :
  (aJ1 p α).natDegree=5:=by
 have n:p≠0:=by intro e;rw[e,natDegree_zero] at d;contradiction
 rw[aJ1,natDegree_mul n (X_sub_C_ne_zero _),natDegree_X_sub_C,d]
theorem egA {p V:BiPoly L} {m:ℕ} (e:afW p=C (X:L[X])^m*V) (α:L) :
  afW (aJ1 p α)=C (X:L[X])^(m+1)*(V*(X-C (C α))):=by
 rw[aJ1,map_mul,e]
 have z:afW (X-C (X*C α))=C (X:L[X])*(X-C (C α)):=by
  simp only[afW,coe_compRingHom,sub_comp,X_comp,C_comp,mul_comp,map_mul]
  ring
 rw[z]
 ring
theorem epG {p q H:BiPoly L} {e m:ℕ} {α:L}
  (d:p.natDegree=4) (v:q.natDegree<=e)
  (b:afW q=C (X:L[X])^m*H) (u:(residue H).eval α≠0) (rn:resultant p q 4 e≠0) :
  resultant (aJ1 p α) q 5 e≠0 /\
  ord (resultant (aJ1 p α) q 5 e)=ord (resultant p q 4 e)+m:=by
 have n:p≠0:=by intro z;rw[z,natDegree_zero] at d;contradiction
 have k:=hOx p q 4 e n d.le v (X*C α) 1
 rw[pow_one,pow_one,eo0 b (C α)] at k
 have unit:(H.eval (C α)).eval 0≠0:=by rw[ute,eval_C];exact u
 have un:H.eval (C α)≠0:=by intro z;rw[z,eval_zero] at unit;contradiction
 have nn:=mul_ne_zero (pow_ne_zero m (X_ne_zero (R:=L))) un
 change resultant (aJ1 p α) q 5 e=_ at k
 rw[k]
 exact⟨mul_ne_zero rn nn,by rw[sC rn nn,sC (pow_ne_zero _ X_ne_zero) un,
  tI X_ne_zero,chX,bGt unit,mul_one,add_zero]⟩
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
  rw[aUF,coeff_zero,mul_eq_zero] at e
  rw[coeff_zero]
  exact e.resolve_left (pow_ne_zero _ X_ne_zero)
 apply s.rn
 rw[<-s.cxM,k,resultant_zero_right];simp
theorem good [Infinite L] {H:BiPoly L} (u:residue H≠0) :
  ∃α:L,s.W.eval (C α)≠0/\(residue H).eval α≠0:=by
 have t:=(finite_setOfPred_isRoot u).union ((finite_setOfPred_isRoot s.wn).preimage
  (C_injective (R:=L)).injOn)
 obtain⟨α,h⟩:=t.exists_notMem
 exact⟨α,fun z=>h (Or.inr z),fun z=>h (Or.inl z)⟩
theorem sep (dn:s.d.eval 0≠0):residue s.W≠0/\residue s.Kb≠0:=by
 refine⟨?_,?_⟩
 ·intro z
  rw[s.W0] at z
  have e:=congrArg (fun q:L[X]=>q.coeff 4) z
  apply dn
  simpa [coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C] using e
 rw[s.kr]
 exact mul_ne_zero (C_ne_zero.mpr dn) (pow_ne_zero _ X_ne_zero)
theorem alW (α:L):(aJ1 h α).coeff 5=X*s.a:=by
 rw[aJ1,mul_sub,coeff_sub,coeff_mul_X,coeff_mul_C,coeff_eq_zero_of_natDegree_lt
  (show h.natDegree<5 by rw[s.hd];decide),zero_mul,sub_zero]
 have eq:=congrArg (fun p:BiPoly L=>p.coeff 4) s.hh
 simp only[coeff_add,coeff_C_mul_X_pow,coeff_C] at eq
 simpa using eq
end Site
end
namespace Site
variable {f h:BiPoly L} (s:Site f h)
section
def trim (α:L):BiPoly L:=C s.a*s.Kb+aJ1 h α*C s.a.derivative
def cap (α:L):BiPoly L:=C s.a*s.W+s.V*(X-C (C α))*C s.a.derivative
theorem fUs (α:L):(s.trim α).natDegree<=4:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro j blq
 rw[trim,coeff_add,coeff_C_mul,coeff_mul_C]
 by_cases e:j=5
 ·subst j
  rw[s.alW]
  have c:s.Kb.coeff 5=X*s.a.derivative:=by
   rw[s.explicit]
   simp only[coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C]
   norm_num
  rw[c]
  linear_combination X*s.a*s.a.derivative*CharTwo.two_eq_zero (R:=L[X])
 rw[coeff_eq_zero_of_natDegree_lt (show s.Kb.natDegree< j from lt_of_le_of_lt s.kd (by omega)),
  coeff_eq_zero_of_natDegree_lt (show (aJ1 h α).natDegree< j by rw[cQe s.hd];omega)]
 simp
theorem iIA (α:L):afW (s.trim α)=C (X:L[X])^4*s.cap α:=by
 rw[trim,map_add,map_mul,map_mul,s.Wb,egA s.hb]
 have z (a:L[X]):afW (C a)=C a:=by simp[afW]
 rw[z,z,cap]
 norm_num
 ring
theorem iIB (α:L) (an:s.a.eval 0≠0) (dn:s.d.eval 0≠0):residue (s.trim α)≠0:=by
 have p:residue (aJ1 h α)=0:=by
  have hr:=s.hr
  unfold residue at hr
  rw[aJ1,residue,Polynomial.map_mul,hr,zero_mul]
 unfold residue at p
 rw[trim,residue,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,p,zero_mul,
  add_zero,Polynomial.map_C,coe_evalRingHom]
 exact mul_ne_zero (C_ne_zero.mpr an) (s.sep dn).2
theorem iLX {α:L} (an:s.a.eval 0≠0) (u:(residue s.W).eval α≠0) :
  (residue (s.cap α)).eval α≠0:=by
 simp only[cap,residue,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_sub,
  Polynomial.map_X,coe_evalRingHom,eval_C,eval_add,eval_mul,eval_sub,eval_X,
  sub_self,mul_zero,zero_mul,add_zero]
 exact mul_ne_zero an u
theorem iPz {α:L} (an:s.a.eval 0≠0) (u:(residue s.W).eval α≠0) :
  resultant (aJ1 h α) (s.trim α) 5 4≠0 /\
  ord (resultant (aJ1 h α) (s.trim α) 5 4)=ord (resultant f h 5 4)+3:=by
 obtain⟨pn,r⟩:=epG s.hd s.kd s.Wb u (by rw[s.cxM];exact s.rn)
 have e:=resultant_add_right_deg (aJ1 h α) (s.trim α) 5 4 1 (s.fUs α)
 rw[s.alW,pow_one] at e
 have l:resultant (aJ1 h α) (s.trim α) 5 5=s.a^5*resultant (aJ1 h α) s.Kb 5 5:=by
  rw[trim,resultant_add_mul_right _ _ _ _ _ (by simp) (cQe s.hd α).le,
   resultant_C_mul_right]
 rw[<-show (5:ℕ)=4+1 from rfl] at e
 rw[l] at e
 have n:=mul_ne_zero (pow_ne_zero 5 s.an) pn
 rw[e] at n
 have nn:=right_ne_zero_of_mul n
 refine⟨nn,?_⟩
 have v:=congrArg ord e
 rw[sC (pow_ne_zero 5 s.an) pn,sC (mul_ne_zero X_ne_zero s.an) nn,
  sC X_ne_zero s.an,chX,tI s.an,bGt an] at v
 rw[s.cxM] at r
 omega
end
section
theorem separated [Infinite L] (B:ℕ) (d:s.d.eval 0≠0):Goal B f h:=by
 obtain⟨e,o,c⟩:=s.simple B d
 obtain⟨α,w,u⟩:=s.good (s.sep d).1
 by_cases a:s.a.eval 0=0
 ·obtain⟨t,fit⟩:=s.clip (by decide:0<4) (by decide) (egA s.hb α) s.Wb w u
   (fun j k=>⟨j.derivative,k⟩) B
  obtain⟨pn,r⟩:=epG s.hd s.kd s.Wb u (by rw[s.cxM];exact s.rn)
  have z:=t.budget (aHF.nil _ _ _) 5 5 (by decide) (by decide) (cQe s.hd α).le s.kd pn
   (Or.inr ⟨(s.sep d).2,by simp[aHF.nil,aHF.mass]⟩)
  rw[s.cxM] at r
  rw[if_pos a] at c
  change t.tree.aCD+0<=ord _ at z
  apply t.cover o (Or.inr rfl) fit
  rw[if_neg (show (4:ℕ)≠3 by decide)]
  omega
 obtain⟨t,fit⟩:=s.clip (by decide:0<4) (by decide) (egA s.hb α) (s.iIA α)
  w (s.iLX a u) (by
   intro J eq
   rw[cap,eval_add,eval_mul,eval_mul,eval_mul,eq]
   exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)) B
 obtain⟨pn,r⟩:=s.iPz a u
 have z:=t.budget (aHF.nil _ _ _) 5 4 (by decide) (by decide) (cQe s.hd α).le
  (s.fUs α) pn (Or.inr ⟨s.iIB α a d,by simp[aHF.nil,aHF.mass]⟩)
 rw[if_neg a] at c
 change t.tree.aCD+0<=ord _ at z
 apply t.cover o (Or.inr rfl) fit
 rw[if_neg (show (4:ℕ)≠3 by decide)]
 omega
end
end Site
section
theorem fOo {p:BiPoly L} {m:ℕ} (dv:C (X:L[X])^m∣afW p) :
  Oi p m:=by
 rw[<-map_pow,C_dvd_iff_dvd_coeff] at dv
 intro i j ij
 have v:=dv j
 rw[aUF] at v
 have u:=X_pow_dvd_iff.mp v (i+j) (by omega)
 rwa [coeff_X_pow_mul] at u
theorem hJq {p:BiPoly L} (z:residue p=0):C (X:L[X])∣p:=by
 rw[C_dvd_iff_dvd_coeff]
 intro j
 have k:=congrArg (fun q:L[X]=>q.coeff j) z
 simp only[residue,coeff_map,coe_evalRingHom,coeff_zero] at k
 rw[X_dvd_iff,coeff_zero_eq_eval_zero]
 exact k
theorem f1Q {v:L[X]} (z:v.eval 0=0) (d:v.derivative.eval 0=0) :
  X^2∣v:=by
 obtain⟨p,h⟩:X∣v:=by rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact z
 rw[h,derivative_mul,derivative_X,one_mul,eval_add,eval_mul,eval_X,zero_mul,add_zero] at d
 rw[h,sq]
 exact mul_dvd_mul dvd_rfl (by rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact d)
namespace Site
variable {f h:BiPoly L} (s:Site f h)
theorem joint:residue s.W≠0\/residue s.V≠0:=by
 by_contra! h0
 obtain⟨w,v⟩:=h0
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
  obtain⟨u,eu⟩:=f1Q b db
  obtain⟨r,er⟩:=f1Q c dc
  refine⟨C s.a*X^4+C u*X^2+C r,?_⟩
  rw[V,eu,er]
  simp only[map_mul,map_pow]
  ring
 have f5:Oi f 5:=by
  apply fOo
  have d1:C (X:L[X])^5∣afW s.Kb:=by
   rw[s.Wb,show (5:ℕ)=4+1 from rfl,pow_add,pow_one]
   exact mul_dvd_mul dvd_rfl (hJq w)
  have d2:C (X:L[X])^5∣afW (X*s.A):=by
   obtain⟨u,eu⟩:=d
   rw[map_mul,s.Vb,eu]
   have bx:afW (X:BiPoly L)=C (X:L[X])*X:=by simp[afW]
   exact⟨X*u,by rw[bx];ring⟩
  rw[Kb,map_add] at d1
  exact(dvd_add_left d2).mp d1
 have h5:Oi h 5:=by
  apply fOo
  rw[s.hb,show (5:ℕ)=3+2 from rfl,pow_add]
  exact mul_dvd_mul dvd_rfl d
 exact s.ex.elim (fun n=>n f5) (fun n=>n h5)
def b0Z (τ:L):BiPoly L:=s.W+s.V*(C (C τ)*X)
theorem lhJ:∃τ:L,residue (s.b0Z τ)≠0:=by
 by_cases z:residue s.W=0
 ·have u:=s.joint.resolve_left (not_not.mpr z)
  refine⟨1,?_⟩
  unfold residue at z
  rw[b0Z,map_one,map_one,one_mul,residue,Polynomial.map_add,z,zero_add,
   Polynomial.map_mul,Polynomial.map_X]
  exact mul_ne_zero u X_ne_zero
 exact⟨0,by simpa only [b0Z,map_zero,zero_mul,mul_zero,add_zero]⟩
end Site
end
namespace Site
variable {f h:BiPoly L} (s:Site f h)
structure Flat where
 d:s.d.eval 0=0
 l:BiPoly L
 eq:s.Kb=C (X:L[X])*l
 τ:L
 reg:residue (s.b0Z τ)≠0
 α:L
 a1I:s.W.eval (C α)≠0
 unit:(residue (s.b0Z τ)).eval α≠0
theorem flat [Infinite L] (d:s.d.eval 0=0):Nonempty s.Flat:=by
 obtain⟨τ,r⟩:=s.lhJ
 obtain⟨α,e,u⟩:=s.good r
 have z:=s.kr
 rw[d,map_zero,zero_mul] at z
 obtain⟨l,w⟩:=hJq z
 exact⟨⟨d,l,w,τ,r,α,e,u⟩⟩
namespace Flat
variable {s:Site f h} (g:s.Flat)
def p:BiPoly L:=aJ1 s.A g.α
def q:BiPoly L:=g.l+s.A*(C (C g.τ)*X)
theorem pd:g.p.natDegree=5:=cQe s.cB6 _
theorem ld:g.l.natDegree<=5:=by
 by_cases z:g.l=0
 ·rw[z,natDegree_zero];omega
 have v:=s.kd
 rw[g.eq,natDegree_mul (C_ne_zero.mpr X_ne_zero) z,natDegree_C,zero_add] at v
 exact v
theorem qd:g.q.natDegree<=5:=by
 exact(natDegree_add_le _ _).trans (max_le g.ld (natDegree_mul_le.trans
  (by
   have u:(C (C g.τ)*X:BiPoly L).natDegree<=1:=natDegree_mul_le.trans (by simp)
   rw[s.cB6]
   omega)))
theorem prim:residue g.p≠0:=by
 rw[p,aJ1,residue,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
 exact mul_ne_zero (s.prim g.d) (X_sub_C_ne_zero _)
theorem qb:afW g.q=C (X:L[X])^3*s.b0Z g.τ:=by
 have v:=s.Wb
 have z (P:L[X]):afW (C P)=C P:=by simp[afW]
 have x:afW (X:BiPoly L)=C (X:L[X])*X:=by simp[afW]
 rw[g.eq,map_mul,z] at v
 rw[q,map_add,map_mul,s.Vb,map_mul,z,x,b0Z]
 apply mul_left_cancel₀ (C_ne_zero.mpr (X_ne_zero (R:=L)))
 linear_combination v
theorem res:resultant g.p g.q 5 5≠0 /\
  ord (resultant g.p g.q 5 5)+6=ord (resultant f h 5 4):=by
 have e:X^9*resultant s.A g.q 4 5=resultant f h 5 4:=by
  refine Eq.trans ?_ s.jUa
  rw[q,resultant_add_mul_right _ _ _ _ _ (by
   have u:(C (C g.τ)*X:BiPoly L).natDegree<=1:=natDegree_mul_le.trans (by simp)
   omega) s.cB6.le,g.eq,resultant_C_mul_right]
  ring
 have n:=s.rn
 rw[<-e] at n
 have an:=right_ne_zero_of_mul n
 obtain⟨pn,r⟩:=epG s.cB6 g.qd g.qb g.unit an
 refine⟨pn,?_⟩
 rw[p,r,<-e,sC (pow_ne_zero _ X_ne_zero) an,tI X_ne_zero,chX]
 omega
theorem aQc (B:ℕ) :
  ∃ t:buj (B+4) g.p g.q 3 3,∀P:L[X],Sol B f h P->P.eval 0=0->
   t.tree.acw P+3=3+ord (h.eval P):=by
 refine s.clip (by decide:0<3) (by decide) (egA s.Vb g.α) g.qb g.a1I g.unit ?_ B
 intro J e
 rw[b0Z,eval_add,eval_mul,e]
 exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)
end Flat
end Site
section
theorem aIM {R:Type*} [CommRing R] [CharP R 2] (u:R[X]) :
  derivative (u^2)=0:=by
 rw[sq,derivative_mul,mul_comm u,CharTwo.add_self_eq_zero]
theorem GW {R:Type*} [CommRing R] [CharP R 2] (u:R[X]) :
  derivative (u^4)=0:=by
 rw[show (4:ℕ)=2*2 from rfl,pow_mul,aIM]
theorem iMq {P:L[X]} {n:ℕ} (dv:X^(n+1)∣P):X^n∣P.derivative:=by
 obtain⟨U,h⟩:=dv
 rw[h,derivative_mul,derivative_pow]
 refine dvd_add (dvd_mul_of_dvd_left ?_ _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
 simp
namespace Site
variable {f h:BiPoly L} (s:Site f h)
theorem gcp:s.A.derivative=0:=by
 simp only[A,derivative_add,derivative_mul,derivative_C,GW,aIM,zero_mul,mul_zero,
  add_zero]
theorem cdT (P:L[X]):s.Kb.derivative.eval P=X*(s.A.eval P).derivative:=by
 rw[s.explicit,A,show (X:BiPoly L)^5=X^4*X by ring,show (X:BiPoly L)^3=X^2*X by ring]
 simp only[derivative_add,derivative_mul,derivative_C,derivative_X,GW,aIM,
  zero_mul,mul_zero,add_zero,zero_add,mul_one,eval_add,eval_mul,eval_C,eval_pow,eval_X]
 ring
namespace Flat
variable {s:Site f h} (g:s.Flat)
def bOK (P:L[X]):=P+X*P.derivative+X*(C g.τ*P)
theorem erl (P:L[X]):(g.bOK P).eval 0=P.eval 0:=by simp[bOK]
theorem eqP {B:ℕ} {P:L[X]} (sol:Sol B f h P) :
  X*g.q.eval P=s.A.eval P*g.bOK P:=by
 have v:=s.hvZ sol
 rw[g.eq,eval_mul,eval_C] at v
 rw[q,eval_add,eval_mul,eval_mul,eval_C,eval_X,bOK]
 linear_combination v
theorem jaX (P:L[X]) :
  g.q.derivative.eval P=(s.A.eval P).derivative+s.A.eval P*C g.τ:=by
 have e:=s.cdT P
 rw[g.eq,derivative_mul,derivative_C,zero_mul,zero_add,eval_mul,eval_C] at e
 have a:=mul_left_cancel₀ X_ne_zero e
 rw[q,derivative_add,derivative_mul,s.gcp,zero_mul,zero_add,derivative_mul,
  derivative_C,zero_mul,zero_add,derivative_X,mul_one,eval_add,a,eval_mul,eval_C]
theorem jaO (P:L[X]):g.p.derivative.eval P=s.A.eval P:=by
 rw[p,aJ1,derivative_mul,s.gcp,zero_mul,zero_add,derivative_sub,derivative_X,
  derivative_C,sub_zero,mul_one]
theorem eaQ {B m:ℕ} {P:L[X]} (sol:Sol B f h P)
  (le:m+2<=ord (h.eval P)) :
  aq9 P m g.p/\aq9 P m g.q:=by
 obtain⟨an,_,r⟩:=s.cEG sol
 have a:X^(m+1)∣s.A.eval P:=(a5H an _).mp (by omega)
 have b:X^m∣s.A.eval P:=(pow_dvd_pow _ (by omega:m<=m+1)).trans a
 refine⟨gyA _ ?_ ?_,gyA _ ?_ ?_⟩
 ·rw[p,aJ1,eval_mul];exact dvd_mul_of_dvd_left b _
 ·rw[g.jaO];exact b
 ·have c:=dvd_mul_of_dvd_left a (g.bOK P)
  rw[<-g.eqP sol,pow_succ',mul_dvd_mul_iff_left X_ne_zero] at c
  exact c
 rw[g.jaX]
 exact dvd_add (iMq a) (dvd_mul_of_dvd_left b _)
end Flat
end Site
end
section
theorem iG5 {u v:L[X]} (un:u≠0) (vn:v≠0) (qn:v-u≠0)
  (lt:ord u< ord (v-u)):ord v=ord u:=by
 apply le_antisymm
 ·by_contra! h
  have d:X^(ord u+1)∣v:=(a5H vn _).mp h
  have e:X^(ord u+1)∣v-u:=(a5H qn _).mp lt
  have f:X^(ord u+1)∣u:=by simpa using dvd_sub d e
  have:=(a5H un _).mpr f
  omega
 have d:X^ord u∣u:=(a5H un _).mp le_rfl
 have e:X^ord u∣v-u:=(a5H qn _).mp lt.le
 exact(a5H vn _).mpr (by simpa using dvd_add e d)
theorem aq9.close {P Q:L[X]} {d:ℕ} (dv:X^d∣Q-P) (dp:0< d) {q:BiPoly L}
  (m:aq9 P (2*d-1) q):X^(2*d)∣q.eval Q-q.eval P:=by
 obtain⟨U,V,rfl⟩:=m
 have vd:X∣V.eval Q-V.eval P:=by
  obtain⟨T,e⟩:=X_sub_C_dvd_sub_C_eval (p:=V) (a:=P)
  have r:=congrArg (fun p:BiPoly L=>p.eval Q) e
  simp only[eval_sub,eval_C,eval_mul,eval_X] at r
  rw[r]
  exact dvd_mul_of_dvd_left ((dvd_pow_self _ dp.ne').trans dv) _
 simp only[eval_add,eval_mul,eval_pow,eval_sub,eval_X,eval_C,sub_self,zero_pow (by decide:2≠0),
  zero_mul,zero_add,add_sub_assoc,<-mul_sub]
 apply dvd_add
 ·apply dvd_mul_of_dvd_left
  rw[mul_comm 2 d,pow_mul]
  exact pow_dvd_pow_of_dvd dv 2
 have z:=mul_dvd_mul (dvd_refl ((X:L[X])^(2*d-1))) vd
 rw[<-pow_succ,show 2*d-1+1=2*d by omega] at z
 exact z
theorem eis {p:L[X]} (n:p.eval 0≠0):p≠0:=by
 intro z;rw[z,eval_zero] at n;contradiction
namespace Site
variable {f h:BiPoly L} (s:Site f h)
namespace Flat
variable {s:Site f h} (g:s.Flat)
theorem abl {B:ℕ} {P Q:L[X]} (sol:Sol B f h P) (nz:P.eval 0≠0)
  (toq:Sol B f h Q) (qz:Q.eval 0≠0) (d:s.d.eval 0=0) :
  Q.eval 0=P.eval 0:=by
 have an:=(s.jR d sol nz).1
 have r:=(s.aMR sol nz).2
 have u:=(s.aMR toq qz).2
 rw[d,zero_mul,add_zero] at r u
 have eq:=mul_left_cancel₀ an (add_right_cancel (u.trans r.symm))
 have vv:(Q.eval 0-P.eval 0)^2=0:=by
  rw[sub_eq_add_neg,CharTwo.neg_eq,add_pow_char _ _ 2,eq,CharTwo.add_self_eq_zero]
 exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero vv)
theorem iQe (P Q:L[X]) (z:(Q-P).eval 0=0) (n:Q-P≠0) (b:s.b.eval 0≠0) :
  s.A.eval Q-s.A.eval P≠0/\ord (s.A.eval Q-s.A.eval P)=2*ord (Q-P):=by
 have a:s.A.eval Q-s.A.eval P=(Q-P)^2*(s.a*(Q-P)^2+s.b):=by
  simp only[A,eval_add,eval_mul,eval_C,eval_pow,eval_X]
  have e:(Q-P)^2=Q^2+P^2:=by rw[sub_eq_add_neg,CharTwo.neg_eq,add_pow_char _ _ 2]
  rw[e]
  simp only[sub_eq_add_neg,CharTwo.neg_eq]
  linear_combination -(s.a*Q^2*P^2-X^2*s.c)*CharTwo.two_eq_zero (R:=L[X])
 have u:(s.a*(Q-P)^2+s.b).eval 0≠0:=by simpa [z] using b
 rw[a,sC (pow_ne_zero _ n) (eis u),tI n,bGt u,add_zero]
 exact⟨mul_ne_zero (pow_ne_zero _ n) (eis u),rfl⟩
end Flat
end Site
end
namespace Site
variable {f h:BiPoly L} (s:Site f h)
namespace Flat
variable {s:Site f h} (g:s.Flat)
include g in
theorem isM {B:ℕ} {P Q:L[X]} (sol:Sol B f h P) (nz:P.eval 0≠0)
  (toq:Sol B f h Q) (qz:Q.eval 0≠0) :
  X^((ord (h.eval P)+1)/2)∣Q-P/\ord (h.eval Q)=ord (h.eval P):=by
 by_cases n:Q-P=0
 ·have:=sub_eq_zero.mp n
  exact⟨by rw[n];exact dvd_zero _,by rw[this]⟩
 have sm:=abl sol nz toq qz g.d
 have z:(Q-P).eval 0=0:=by rw[eval_sub,sm,sub_self]
 have dp:0< ord (Q-P):=(a5H n 1).mpr
  (by rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero];exact z)
 have dv:X^ord (Q-P)∣Q-P:=(a5H n _).mp le_rfl
 obtain⟨cn,r⟩:=iQe P Q z n (s.jR g.d sol nz).2.1
 obtain⟨an,_,u⟩:=s.cEG sol
 obtain⟨bn,_,v⟩:=s.cEG toq
 have lt:ord (s.A.eval P)< ord (s.A.eval Q-s.A.eval P):=by
  by_contra! h
  obtain⟨_,me⟩:=g.eaQ (m:=2*ord (Q-P)-1) sol (by omega)
  have d1:=mul_dvd_mul (dvd_refl (X:L[X])) (me.close dv dp)
  rw[<-pow_succ',mul_sub,g.eqP toq,g.eqP sol] at d1
  have d2:X^(2*ord (Q-P)+1)∣s.A.eval P*(g.bOK Q-g.bOK P):=by
   rw[pow_succ]
   apply mul_dvd_mul ((a5H an _).mp (by omega))
   rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,g.erl,g.erl,sm,sub_self]
  have w:(g.bOK Q).eval 0≠0:=by rw[g.erl];exact qz
  have dn:=(mul_ne_zero cn (eis w))
  have d3:X^(2*ord (Q-P)+1)∣(s.A.eval Q-s.A.eval P)*g.bOK Q:=by
   convert dvd_sub d1 d2 using 1
   ring
  have le:=(a5H dn _).mpr d3
  rw[sC cn (eis w),bGt w] at le
  omega
 exact⟨(pow_dvd_pow _ (show (ord (h.eval P)+1)/2<=ord (Q-P) by omega)).trans dv,
  by rw[v,u,iG5 an bn cn lt]⟩
theorem pack {B:ℕ} {P:L[X]} (sol:Sol B f h P) (nz:P.eval 0≠0) :
  ∃a:aHF (B+4) g.p g.q,a.mass<=2 /\
  a.sq+4+ord (h.eval P)%2=2*ord (h.eval P):=by
 have le:=(s.jR g.d sol nz).2.2
 by_cases eq:ord (h.eval P)=2
 ·exact⟨aHF.nil _ _ _,by simp[aHF.nil,aHF.mass],by simp[aHF.nil,aHF.sq,eq]⟩
 obtain⟨t,c,m,v,ad,st⟩:=apX (B+4+1) P (ord (h.eval P)-2) (by omega)
  (by have:=sol.cap;omega)
 obtain⟨p,q⟩:=g.eaQ (m:=ord (h.eval P)-2) sol (by omega)
 let a:aHF (B+4) g.p g.q:=aHF.one ad (st _ p) (st _ q) (by rw[c];exact nz)
 refine⟨a,?_,?_⟩
 ·simpa only [a,aHF.mass,aHF.one,List.map_singleton,List.sum_singleton] using m
 simp only[a,aHF.sq,aHF.one,List.map_singleton,List.sum_singleton]
 omega
theorem off (B:ℕ) :
  ∃a:aHF (B+4) g.p g.q,∃e:VU L,a.mass<=2/\Off B f h e/\e.cost<=10000^2*(a.sq+4):=by
 by_cases jR:∃P:L[X],Sol B f h P/\P.eval 0≠0
 ·obtain⟨P,sol,nz⟩:=jR
  obtain⟨a,m,v⟩:=g.pack sol nz
  obtain⟨e,c,k,w,_⟩:=iHS P (ord (h.eval P))
  refine⟨a,e,m,⟨?_,?_⟩,by omega⟩
  ·intro j hj r eq
   obtain⟨_,h⟩:=k _ hj
   exact nz (List.cons.inj (h.symm.trans eq)).1
  intro Q toq qz
  obtain⟨d,r⟩:=g.isM sol nz toq qz
  obtain⟨u,b⟩:=w Q d
  rw[r,u]
  omega
 obtain⟨e,c,k,_⟩:=aOn (∅:Finset L) (by simp)
 refine⟨aHF.nil _ _ _,e,by simp[aHF.nil,aHF.mass],
  ⟨k,fun P sol nz=>False.elim (jR ⟨P,sol,nz⟩)⟩,?_⟩
 rw[c,Finset.card_empty,mul_zero]
 exact Nat.zero_le _
include g in
theorem solve [Infinite L] (B:ℕ):Goal B f h:=by
 obtain⟨t,fit⟩:=g.aQc B
 obtain⟨a,e,m,o,c⟩:=g.off B
 have u:=t.budget a 5 5 (by decide) (by decide) g.pd.le g.qd g.res.1
  (Or.inl ⟨g.prim,by omega⟩)
 apply t.cover o (Or.inl rfl) fit
 rw[if_pos rfl]
 change t.tree.aCD+a.sq<=ord _ at u
 have:=g.res.2
 omega
end Flat
include s in
theorem solve [Infinite L] (B:ℕ):Goal B f h:=by
 by_cases h:s.d.eval 0=0
 ·obtain⟨g⟩:=s.flat h
  exact g.solve B
 exact s.separated B h
end Site
section
def relabel (y:L):List L->List L
 | []=>[]
 | a::r=>(a+y)::r
theorem ehy (y:L) (r:List L):relabel (-y) (relabel y r)=r:=by
 cases r<;>simp[relabel]
theorem mkb (y:L) (r:List L) (P:L[X]) :
  aiG (relabel y r) P↔aiG r (P-C y):=by
 cases r with
 | nil=>exact iff_of_true (fun i=>Fin.elim0 i) (fun i=>Fin.elim0 i)
 | cons a r =>
  have e:aSP (P-C y)=aSP P:=by
   apply Polynomial.ext
   intro i
   rw[u2w,u2w,coeff_sub,coeff_C]
   simp
  rw[relabel,us6,us6,e,eval_sub,eval_C,eq_sub_iff_add_eq]
theorem translate (d:VU L) (y:L) :
  ∃e:VU L,e.cost=d.cost/\([0]∈d.keys->[y]∈e.keys)/\e.wt [y]=d.wt [0] /\
  ∀P:L[X],e.acw P=d.acw (P-C y)/\e.count P=d.count (P-C y):=by
 let e:VU L:=⟨d.keys.image (relabel y),fun k=>d.wt (relabel (-y) k),by
  intro k hk
  obtain⟨r,h,rfl⟩:=Finset.mem_image.mp hk
  have:=d.pos r h
  cases r
  ·contradiction
  exact List.cons_ne_nil _ _,by
  intro k hk
  obtain⟨r,h,rfl⟩:=Finset.mem_image.mp hk
  rw[ehy]
  exact d.unit _ h⟩
 have inj:Function.Injective (relabel y):=Function.LeftInverse.injective (ehy y)
 refine⟨e,?_,?_,?_,?_⟩
 ·simp only[VU.cost,e,Finset.sum_image inj.injOn,ehy]
 ·intro hm
  exact Finset.mem_image.mpr ⟨[0],hm,by simp[relabel]⟩
 ·simp[e,relabel]
 intro P
 simp only[VU.acw,VU.count,e,Finset.sum_image inj.injOn,ehy,mkb,and_self]
theorem u2b {P:L[X]} (pn:P≠0) (x:L):ord (taylor x P)=rootMultiplicity x P:=by
 have tn:taylor x P≠0:=fun z=>pn ((taylorEquiv x).injective (by simpa using z))
 have e (m:ℕ):m<=ord (taylor x P)↔m<=rootMultiplicity x P:=by
  rw[a5H tn,le_rootMultiplicity_iff pn]
  exact uqU _ _ _
 exact le_antisymm ((e _).mp le_rfl) ((e _).mpr le_rfl)
theorem swap (f h:BiPoly L):resultant h f 4 5=resultant f h 5 4:=by
 simpa only [show (-1:L[X])^(4*5:ℕ)=1 by norm_num,one_mul] using
  (resultant_comm h f 4 5)
theorem erj (f h:BiPoly L) (x y:L) (fc:f.natDegree<=5) (hc:h.natDegree=4) :
  resultant (tU x y f) (tU x y h) 5 4=taylor x (resultant f h 5 4):=by
 rw[<-swap,djO h f x y 4 5 hc fc,swap]
 simp[taylor_apply,add_comm]
end
end u3Y
end
end ProximityPrize.SubmissionBinaryLower.Ew
end
section
namespace ProximityPrize.SubmissionBinaryLower.Ew
open Polynomial ubi NQ
open scoped Classical BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 6300
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2]
noncomputable section
open u3Y
theorem lNf [Infinite L] (B:ℕ) (f h:BiPoly L) (x y:L)
  (fc:f.natDegree<=5) (hc:h.natDegree=4) (rn:resultant f h 5 4≠0)
  (hr:residue (tU x y h)=0) (fr:residue (tU x y f)≠0)
  (fo:Oi (tU x y f) 3) (ho:Oi (tU x y h) 3)
  (ko:Oi (aim (tU x y f) (tU x y h)) 5)
  (ex:¬Oi (tU x y f) 5\/¬Oi (tU x y h) 5)
  (he:∀j,j%2=1->(tU x y h).coeff j=0)
  (fe:∀j,(tU x y f).coeff (2*j+1)=((tU x y h).coeff (2*j)).derivative)
  (ec:∀j,((tU x y f).coeff (2*j)).derivative=0) :
  ∃(d:VU L)(c:ℕ),c=0 /\
   d.cost+2*10000^2<=10000^2*rootMultiplicity x (resultant f h 5 4)+40500^2+
    6*40500*10000+2*100000*c /\
   [y]∈d.keys/\d.wt [y]=70500 /\
   ∀P:L[X],h.eval P≠0->f.eval P=h.eval P*P.derivative->rootMultiplicity x (h.eval P)<=B ->
   10000*rootMultiplicity x (h.eval P)+(if P.eval x=y then 40500 else 0)+c<=d.acw (taylor x P) /\
   d.count (taylor x P)+(if P.eval x=y then 2 else 0)<=rootMultiplicity x (h.eval P):=by
 have er:=erj f h x y fc hc
 have n:resultant (tU x y f) (tU x y h) 5 4≠0:=by
  rw[er]
  exact fun z=>rn ((taylorEquiv x).injective (by simpa using z))
 obtain⟨s⟩:=site _ _ ((uo8 f x y).le.trans fc) ((uo8 h x y).trans hc)
  n hr fr fo ho ko ex he fe ec
 obtain⟨d,c,key,wt,r⟩:=s.solve B
 obtain⟨e,co,top,w,eq⟩:=translate d y
 refine⟨e,0,rfl,?_,top key,w.trans wt,?_⟩
 ·rw[co,mul_zero,add_zero]
  rw[er,u2b rn] at c
  exact c
 intro P hn graph le
 have a:=unu P h x y
 have un:(tU x y h).eval (taylor x P-C y)≠0:=by
  rw[a]
  exact fun z=>hn ((taylorEquiv x).injective (by simpa using z))
 have b:=unu P f x y
 have sl:Sol B (tU x y f) (tU x y h) (taylor x P-C y):=by
  refine⟨un,?_,by rw[a,u2b hn];exact le⟩
  rw[a,b,graph,taylor_mul,taylor_derivative,derivative_sub,derivative_C,sub_zero]
 have z:=r _ sl
 have y0:(taylor x P-C y).eval 0=0↔P.eval x=y:=by
  simp[taylor_apply,eval_comp,sub_eq_zero]
 rw[a,u2b hn,if_congr y0 rfl rfl,if_congr y0 rfl rfl] at z
 rw[add_zero,(eq _).1,(eq _).2]
 exact z
end
end ProximityPrize.SubmissionBinaryLower.Ew
namespace ProximityPrize.SubmissionBinaryLower.Ew.Ns
open Polynomial ubi NQ lY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open TK
open scoped Classical BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
end ProximityPrize.SubmissionBinaryLower.Ew.Ns
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
section
open ucb ucZ ucK ubw
open Ew
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I->K} {g:Model u₀ u₁ q} {P:K->K[X]} {Az:K->Finset I}
variable {f:ubr S q} {w:f.abH} {j:f.HE} {p:j.Iu} {v:p.NO}
def dhm (D:kA) := ∃s:pX D,unx s\/ui1 s
structure Pin (f:ubr S q) (w:f.abH) (g:Model u₀ u₁ q) (P:K->K[X]) (Az:K->Finset I) where
 d:∀z∈S,Hz g z (P z) (Az z)
 FL:∀z h,dhm (d z h).D
 side:(∀z h,∃s:pX (d z h).D,unx s) \/
  (∀z h,∃s:pX (d z h).D,ui1 s)
 RG:∀z h,adH (d z h).D
 aoy:∀z h,Ns.aTr (d z h).D
 kcap:∀z h i,(d z h).D.k i<=3
 a:∀z h,f.a z=(d z h).D.gj 2
 b:∀z h,f.H*f.b z=(d z h).D.gj 1
 c:∀z h,f.c z=(d z h).D.gj 0
 m0:∀z h,w.M0 z=Mi (d z h).D 0
 m1:∀z h,w.M1 z=Mi (d z h).D 1
 m2:∀z h,w.M2 z=Mi (d z h).D 2
 msg:∀z h,w.P z=(d z h).D.P
 high:∀z h,f.H=loc (ugY (d z h).D)
 denFix77:∃nn:ℕ,∀z h,(sY.denominator ((d z h).D.gj 2)).natDegree=nn
def Pin.restrict (x:Pin f w g P Az) {U:Finset K} (sub:U⊆S) :
  Pin (f.restrict sub) (w.restrict sub) g P Az :=
 ⟨fun z h=>x.d z (sub h),fun z h=>x.FL z (sub h),
  x.side.imp (fun t z h=>t z (sub h)) (fun t z h=>t z (sub h)),
  fun z h=>x.RG z (sub h),fun z h=>x.aoy z (sub h),fun z h=>x.kcap z (sub h),
  fun z h=>x.a z (sub h),fun z h=>x.b z (sub h),fun z h=>x.c z (sub h),
  fun z h=>x.m0 z (sub h),fun z h=>x.m1 z (sub h),fun z h=>x.m2 z (sub h),
  fun z h=>x.msg z (sub h),fun z h=>x.high z (sub h),by obtain⟨nn,T⟩:=x.denFix77;exact⟨nn,fun z h=>T z (sub h)⟩⟩
end ubr
end
section
set_option maxHeartbeats 1300000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace HE
variable {f} (j:f.HE)
namespace Iu
variable {j} (p:j.Iu)
open DF
namespace NO
variable {p} (v:p.NO)
namespace Equiv
variable {v} {w:f.abH} (u:v.Equiv w)
def ac3 (y:K):=p.r u.z*v.t*w.P y+v.u u.z y
def denom (_u:v.Equiv w) (y:K):=p.r y*v.t
theorem dn {y:K} (hy:y∈u.V):u.denom y≠0:=mul_ne_zero (u.good y hy).rn v.tn
theorem dn0:u.denom u.z≠0:=mul_ne_zero u.hz.rn v.tn
end Equiv
end NO
end Iu
end HE
end
end ubr
end
section
set_option maxHeartbeats 900000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace HE
variable {f} (j:f.HE)
namespace Iu
variable {j} (p:j.Iu)
open DF
namespace NO
variable {p} (v:p.NO)
end NO
end Iu
end HE
end
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I->K} {g:Model u₀ u₁ q} {P:K->K[X]} {Az:K->Finset I}
variable {f:ubr S q} {w:f.abH} {j:f.HE} {p:j.Iu} {v:p.NO}
noncomputable section
def acq (D:kA) (B C:K[X]):=
 D.gj 2*B^4+D.gj 1*B^2*C^2+D.gj 0*C^4
def liftF (D:kA) (B C:K[X]):=
 Mi D 0*C^5+Mi D 1*B^2*C^3+Mi D 2*B^4*C+
  (D.gj 0).derivative*B*C^4+(D.gj 1).derivative*B^3*C^2+(D.gj 2).derivative*B^5
def alz (D:kA) (B C:K[X]):=
 C*liftF D B C+(B.derivative*C+B*C.derivative)*acq D B C
theorem bLE (D:kA) (B:K[X]):acq D B 1=D.f1.eval B:=by
 rw[D.umE,Fin.sum_univ_three]
 norm_num[acq]
 ring
theorem cED (D:kA) (B:K[X]):liftF D B 1=D.f0.eval B:=by
 rw[D.uwq,Fin.sum_univ_three]
 norm_num[liftF,Mi,ulj]
 ring
theorem bUs (D:kA) (B:K[X]):
  alz D B 1=D.f0.eval B+B.derivative*D.f1.eval B:=by
 simp[alz,cED,bLE]
namespace Pin
variable (x:Pin f w g P Az)
include x
theorem aXr (p:j.Iu) (z:K) (h:z∈S) (B C:K[X]):
  j.h z*p.form z B C=acq (x.d z h).D B C:=by
 rw[acq,<-x.a z h,<-x.b z h,<-x.c z h,j.ea z h,p.br z h,
  show f.c z=j.h z*j.Pz z from j.ec z h,HE.Iu.form]
 ring
theorem aRv (p:j.Iu) (z:K) (h:z∈S) (B C:K[X]):
  p.con w z B C=alz (x.d z h).D B C:=by
 rw[HE.Iu.con,x.m0 z h,x.m1 z h,x.m2 z h,
  show j.h z*C*B*p.form z B C=C*B*(j.h z*p.form z B C) by ring,x.aXr p z h]
 simp only[alz,liftF,acq,derivative_mul,derivative_add,RA,ufG]
 ring
theorem i5U (p:j.Iu) (z:K) (h:z∈S):p.con w z (w.P z) 1=0:=by
 rw[x.aRv p z h,bUs,x.msg z h]
 let d:=x.d z h
 have hv:evalContact d.D.F d.D.P=0:=by
  unfold kA.F
  exact d.D.hFvan
 rw[TK.u8o d] at hv
 simp only[evalContact,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
   eval_add,eval_mul,eval_C,eval_X,Polynomial.coe_evalRingHom] at hv
 simpa [d,mul_comm] using hv
end Pin
namespace HE.Iu.NO.Equiv
variable (u:v.Equiv w)
theorem down (y:K) (B:K[X]):
  p.r y*v.t*(p.r u.z*v.t*B+v.u u.z y)+v.u u.z y*u.denom y=u.denom u.z*u.denom y*B:=by
 unfold denom
 linear_combination p.r y*v.t*v.u u.z y*CharTwo.two_eq_zero (R:=K[X])
theorem bsM (x:Pin f w g P Az) {y:K} (hy:y∈u.V):
  p.con w u.z (u.ac3 y) (u.denom y)=0:=by
 have E:=u.pull y hy (u.ac3 y) (u.denom y)
 rw[show p.r y*v.t*u.ac3 y+v.u u.z y*u.denom y=u.denom u.z*u.denom y*w.P y from
  u.down y (w.P y),show p.r u.z*v.t*u.denom y=u.denom u.z*u.denom y*1 by rw[mul_one];rfl,
  p.b01,x.i5U p y (u.good y hy).mem,mul_zero,mul_zero] at E
 have xn (a:K) (h:p.Tt a):p.xh a≠0:=mul_ne_zero (j.hn a h.mem) h.rn
 exact(mul_eq_zero.mp E.symm).resolve_left (mul_ne_zero
  (mul_ne_zero (mul_ne_zero (xn _ u.hz) (xn _ (u.good y hy)))
   (pow_ne_zero 4 (u.good y hy).rn)) (pow_ne_zero 6 v.tn))
end HE.Iu.NO.Equiv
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
local notation (priority:=high) "X" => Polynomial.X
open ucb BCHKSSubstitutionVanish
open ubx (uhQ)
namespace eHD
end eHD
end
section
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I->K} {g:Model u₀ u₁ q} {P:K->K[X]} {Az:K->Finset I}
variable {f:ubr S q} {w:f.abH} {j:f.HE} {p:j.Iu} {v:p.NO}
theorem mbw (hq:q=1\/q=2) (win:Xo g) (hs:S.Nonempty)
  (clean: ∀z∈S,TK.aXg g z)
  (denFix77:∃nn:ℕ,∀z∈S,∀d:Hz g z (P z) (Az z),(sY.denominator (d.D.gj 2)).natDegree=nn)
  (rate:ℕ)
  (lab:((∀z∈S,upe g P Az (@unx) z)/\rate=1700000000000000000) \/
   ((∀z∈S,upe g P Az (@ui1) z)/\rate=280000000000000000)):
  ∃f:ubr S q,f.atD/\f.axo/\(f.urN\/f.utM)/\∃w:f.abH,∃x:Pin f w g P Az,
  ((∀z h,∃s:pX (x.d z h).D,unx s)/\rate=1700000000000000000) \/
  ((∀z h,∃s:pX (x.d z h).D,ui1 s)/\rate=280000000000000000):=by
 have start: ∃ T:kA->Prop,(((∀D,T D->∃s:pX D,unx s)/\rate=1700000000000000000) \/
   ((∀D,T D->∃s:pX D,ui1 s)/\rate=280000000000000000))/\∃ f:ubr S q,f.atD/\f.axo/\(f.urN\/f.utM) /\
   ∃ r:f.abH,∀z∈S,∃d:Hz g z (P z) (Az z),
   T d.D/\f.a z=d.D.gj 2/\f.H*f.b z=d.D.gj 1/\f.c z=d.D.gj 0 /\
   r.M0 z=Mi d.D 0/\r.M1 z=Mi d.D 1/\r.M2 z=Mi d.D 2/\r.P z=d.D.P /\
   f.H=loc (ugY d.D):=by
  rcases lab with ⟨gl,bud⟩|⟨al,bud⟩
  ·obtain⟨f,h,b,l,r,m⟩:=l41 (g:=g) (P:=P) (Az:=Az) hq win.height hs (fun D=>∃s:pX D,unx s)
    (fun z hz=>by obtain⟨d,s,t⟩:=gl z hz;exact⟨d,s,t.1,s,t⟩)
   exact⟨(fun D=>∃s:pX D,unx s), .inl ⟨fun _ x=>x,bud⟩,f,h,b,.inl l,r,m⟩
  ·obtain⟨f,h,b,l,r,m⟩:=l40 (g:=g) (P:=P) (Az:=Az) hq win.height hs (fun D=>∃s:pX D,ui1 s)
    (fun z hz=>by obtain⟨d,s,t⟩:=al z hz;exact⟨d,s,t,s,t⟩)
   exact⟨(fun D=>∃s:pX D,ui1 s), .inr ⟨fun _ x=>x,bud⟩,f,h,b,.inr l,r,m⟩
 obtain⟨T,side,f,afX,aIp,l,w,pp⟩:=start
 have s0:=side.imp And.left And.left
 choose d tag a b c m0 m1 m2 msg high using pp
 have FL (z:K) (h:z∈S):dhm (d z h).D:=by
  rcases s0 with a|b
  ·obtain⟨s,t⟩:=a _ (tag z h)
   exact⟨s,.inl t⟩
  ·obtain⟨s,t⟩:=b _ (tag z h)
   exact⟨s,.inr t⟩
 refine⟨f,afX,aIp,l,w,⟨d,FL,s0.imp (fun t z h=>t _ (tag z h)) (fun t z h=>t _ (tag z h)),
  fun z h=>TK.fnJ (d z h) (clean z h),?_,?_,
  a,b,c,m0,m1,m2,msg,high,by obtain⟨nn,T⟩:=denFix77;exact⟨nn,fun z hz=>T z hz (d z hz)⟩⟩,?_⟩
 ·intro z hz
  obtain⟨s,t|l⟩:=FL z hz
  ·exact Ns.aTr.g47 t.1 t.2
  ·exact Ns.aTr.dRQ l
 ·intro z hz i
  rw[(d z hz).orders]
  exact bg7.uv1 (by decide) _ _ g.fc g.F g.eq g.irreducible g.slope g.degree (g.ord i)
 ·exact side.imp (fun h=>⟨fun z hz=>h.1 _ (tag z hz),h.2⟩) (fun h=>⟨fun z hz=>h.1 _ (tag z hz),h.2⟩)
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFourthCloseCost47
section UnitPackOfFourthTVal47
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I->K} {g:Model u₀ u₁ q} {P:K->K[X]} {Az:K->Finset I}
variable {f:ubr S q} {w:f.abH} {j:f.HE} {p:j.Iu} {v:p.NO}
noncomputable section
namespace S47
def sc (p:K[X][X]) (a:K[X]) (d:ℕ):K[X][X]:=C (a^(d-p.natDegree))*p.scaleRoots a
theorem hsc (D:kA) (a:K[X]):sc D.f1 a 4=D.f1.scaleRoots a:=by
 simp[sc,D.uhq]
theorem unique (p q:K[X][X]) (a:K[X]) (n:a≠0) (d:ℕ) (k:p.natDegree<=d)
  (e:∀b:K[X],q.eval (a*b)=a^d*p.eval b):sc p a d=q:=by
 apply eq_of_infinite_eval_eq
 have inj:Function.Injective (fun b:K[X]=>a*b):=fun _ _ h=>mul_left_cancel₀ n h
 apply(Set.infinite_range_of_injective inj).mono
 rintro _ ⟨b,rfl⟩
 change (sc p a d).eval (a*b)=q.eval (a*b)
 rw[e,sc,eval_mul,eval_C,scaleRoots_eval_mul,<-mul_assoc,<-pow_add,Nat.sub_add_cancel k]
theorem a2C (D:kA) (a b:K[X]):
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
def val (D:kA) (i:I) (b:K):Prop:=
 (D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).eval b=0 /\
 (D.f1.map (evalRingHom (BinaryIRSProfile.domain i))).eval b=0
theorem few {z:K} {B:K[X]} {A:Finset I} (d:Hz g z B A) (i:I):
  ∃R:Finset K,R.card<=5/\∀b:K,val d.D i b->b∈R:=by
 let e:=evalRingHom (BinaryIRSProfile.domain i)
 rcases d.primitiveFibre i with hn|hn
 ·exact⟨(d.D.f0.map e).roots.toFinset,(Multiset.toFinset_card_le _).trans
   ((card_roots' _).trans ((natDegree_map_le).trans d.D.uj0)),
   fun b h=>Multiset.mem_toFinset.mpr ((mem_roots hn).mpr h.1)⟩
 ·exact⟨(d.D.f1.map e).roots.toFinset,(Multiset.toFinset_card_le _).trans
   ((card_roots' _).trans ((natDegree_map_le).trans (d.D.uhq.le.trans (by decide)))),
   fun b h=>Multiset.mem_toFinset.mpr ((mem_roots hn).mpr h.2)⟩
theorem bnp (F:BiPoly K) (B:K[X]) (a:K):
 (F.eval B).eval a=(F.map (evalRingHom a)).eval (B.eval a):=
 (Polynomial.eval_map_apply (f:=evalRingHom a) (p:=F) B).symm
theorem dz2 (D:kA) (i:I) (hk:1<=D.k i):val D i (D.y i):=by
 let a:=BinaryIRSProfile.domain i
 let b:=D.y i
 have eq (F:BiPoly K) (m:ave a b F (2*D.k i-1)):
   (F.map (evalRingHom a)).eval b=0:=by
  have e:(F.eval (C b)).comp (C a+X)=(tU a b F).coeff 0:=by
   rw[coeff_zero_eq_eval_zero]
   unfold tU
   rw[eval_comp,eval_add,eval_C,eval_X,add_zero]
   have h:=(Polynomial.eval_map_apply (f:=compRingHom (C a+X)) (p:=F) (C b)).symm
   simpa only [coe_compRingHom,C_comp] using h
  have t:=m 0 0 (by omega)
  rw[<-e,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero,bnp,eval_C] at t
  exact t
 exact⟨eq _ (D.unm i).1,eq _ (D.unm i).2⟩
theorem dwC (D:kA) (i:I) (b:K):
  val D i b↔∀B:K[X],B.eval (BinaryIRSProfile.domain i)=b ->
   (alz D B 1).eval (BinaryIRSProfile.domain i)=0:=by
 let a:=BinaryIRSProfile.domain i
 constructor
 ·intro r B h
  rw[bUs,eval_add,eval_mul,bnp,bnp,h,r.1,r.2,mul_zero,add_zero]
 ·intro h
  have e:=h (C b) (eval_C)
  have t:(C b+(X-C a)).eval (BinaryIRSProfile.domain i)=b:=by simp[a]
  have w:=h _ t
  rw[bUs,eval_add,bnp,eval_C,derivative_C,zero_mul,eval_zero,add_zero] at e
  rw[bUs,eval_add,bnp,t,e,zero_add,eval_mul,bnp,t,derivative_add,derivative_C,
   derivative_sub,derivative_X,derivative_C,sub_zero,zero_add,eval_one,one_mul] at w
  exact⟨e,w⟩
theorem witness {z:K} {B:K[X]} {A:Finset I} (d:Hz g z B A) (i:I) (T:Finset K) (sz:6<=T.card):
  ∃R:K[X],(alz d.D R 1).eval (BinaryIRSProfile.domain i)≠0:=by
 by_contra! h
 obtain⟨R,k,l⟩:=few d i
 have t:T⊆R:=fun b _=>l b ((dwC _ _ _).mpr (fun B _=>h B))
 have:=Finset.card_le_card t
 omega
end upD
namespace upD
theorem lXr {D:kA} {i:I} {b:K} (r:val D i b)
  (B Q:K[X]) (e:B.eval (BinaryIRSProfile.domain i)=b*Q.eval (BinaryIRSProfile.domain i)):
  (alz D B Q).eval (BinaryIRSProfile.domain i)=0:=by
 let a:=BinaryIRSProfile.domain i
 have t:(acq D (C b) 1).eval a=0:=by rw[bLE,bnp,eval_C];exact r.2
 have s:(liftF D (C b) 1).eval a=0:=by rw[cED,bnp,eval_C];exact r.1
 have h:(acq D B Q).eval a=(Q.eval a)^4*(acq D (C b) 1).eval a:=by
  change B.eval a=b*Q.eval a at e
  simp only[acq,eval_mul,eval_add,eval_pow,eval_C,eval_one,e]
  ring
 have f:(liftF D B Q).eval a=(Q.eval a)^5*(liftF D (C b) 1).eval a:=by
  change B.eval a=b*Q.eval a at e
  simp only[liftF,eval_mul,eval_add,eval_pow,eval_C,eval_one,e]
  ring
 change (alz D B Q).eval a=0
 rw[alz,eval_add,eval_mul,eval_mul,f,h,t,s]
 ring
end upD
namespace HE.Iu.NO.Equiv
variable (u:v.Equiv w)
theorem ag3 {y:K} (hy:y∈u.V) (B T:K[X]):
  p.con w u.z B 1*((u.denom u.z*u.denom y)^6*p.con w y T 1) =
  p.con w u.z (p.r u.z*v.t*T+v.u u.z y) (u.denom y)*
   p.con w y (p.r y*v.t*B+v.u u.z y) (u.denom u.z):=by
 have E:=u.pull y hy (p.r u.z*v.t*T+v.u u.z y) (u.denom y)
 rw[u.down,show p.r u.z*v.t*u.denom y=u.denom u.z*u.denom y*1 by rw[mul_one];rfl,
  p.b01] at E
 have F:=u.pull y hy B 1
 rw[mul_one,mul_one] at F
 apply mul_left_cancel₀ (pow_ne_zero 2 (j.hn u.z u.hz.mem))
 rw[mul_left_comm _ (p.con w u.z B 1),E,mul_left_comm _ (p.con w u.z _ _),show
  u.denom u.z=p.r u.z*v.t from rfl,F]
 ring
open upD
theorem transfer (x:Pin f w g P Az) {y:K} (hy:y∈u.V) (i:I)
  (hk:1<=g.k i) (yn:(u.denom y).eval (BinaryIRSProfile.domain i)≠0)
  (zn:(u.denom u.z).eval (BinaryIRSProfile.domain i)≠0) (b:K)
  (hit:(u.denom y).eval (BinaryIRSProfile.domain i)*b+(v.u u.z y).eval (BinaryIRSProfile.domain i)=
   (u₀ i+y^q*u₁ i)*(u.denom u.z).eval (BinaryIRSProfile.domain i)):
  val (x.d u.z u.hz.mem).D i b:=by
 let a:=BinaryIRSProfile.domain i
 have yh:=(u.good y hy).mem
 let d:=x.d y yh
 obtain⟨T,tn⟩:=witness d i u.V (by have:=u.size;omega)
 have kt:1<=d.D.k i:=by rw[d.orders];exact hk
 apply(dwC _ _ _).mpr
 intro B eb
 have e:=congrArg (fun r:K[X]=>r.eval a) (u.ag3 hy B T)
 have eh:(p.con w y (p.r y*v.t*B+v.u u.z y) (u.denom u.z)).eval a=0:=by
  rw[x.aRv p y yh]
  apply lXr (dz2 d.D i kt)
  rw[d.received,eval_add,eval_mul,eb]
  exact hit
 rw[eval_mul,eval_mul,eval_pow,eval_mul,eval_mul,eh,mul_zero,
   x.aRv p y yh,x.aRv p u.z u.hz.mem] at e
 exact(mul_eq_zero.mp e).resolve_right (mul_ne_zero (pow_ne_zero 6 (mul_ne_zero zn yn)) tn)
end HE.Iu.NO.Equiv
namespace HE.Iu.NO.Equiv
variable (u:v.Equiv w)
section
private theorem iII (hq:q=1\/q=2) {y r:K} (ne:y≠r)
  (A B T:K) (s:A+y^q*B=0) (t:A+r^q*B=0):A+T^q*B=0:=by
 have n:y^q-r^q≠0:=by
  intro e
  have d:=(uoh hq ne).ne_zero
  apply d
  unfold Mt
  rw[sub_eq_zero.mp e,sub_self]
 have e:(y^q-r^q)*B=0:=by linear_combination s-t
 have b:=(mul_eq_zero.mp e).resolve_left n
 simpa [b] using s
open upD
theorem dNR (x:Pin f w g P Az) (hq:q=1\/q=2)
  {U:Finset K} (sub:U⊆u.V) (large:6<=U.card)
  (i:I) (hk:1<=g.k i) (yn:∀y∈U,(u.denom y).eval (BinaryIRSProfile.domain i)≠0)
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
 obtain⟨R,k,l⟩:=few (x.d u.z u.hz.mem) i
 have sm:U.image b⊆R:=by
  intro w h
  obtain⟨y,hy,rfl⟩:=Finset.mem_image.mp h
  exact l _ (u.transfer x (sub hy) i hk (yn y hy) zn (b y) (e y hy))
 obtain⟨y,hy,r,hr,ne,m⟩: ∃y∈U,∃r∈U,y≠r/\b y=b r:=by
  by_contra! h
  have inj:Set.InjOn b U:=fun y cy r cr m=>Classical.byContradiction fun ne=>h y cy r cr ne m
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
 have t (w:K):=(id w).mpr (iII hq ne A B w ((id y).mp (e y hy))
  ((id r).mp (by rw[show c=b r from m];exact e r hr)))
 have d:=t u.z
 have vz:v.u u.z u.z=0:=by
  unfold HE.Iu.NO.u
  rw[CharTwo.add_self_eq_zero,zero_mul]
 rw[vz,eval_zero,add_zero,mul_comm (u₀ i+u.z^q*u₁ i)] at d
 have zc:=mul_left_cancel₀ zn d
 rw[<-zc]
 exact t y₀
end
section
def avV (a b:K):=
 w.P a*u.denom b+w.P b*u.denom a+v.u a b
def abB (a:K):RatK:=
 (algebraMap K[X] RatK) (u.ac3 a)/(algebraMap K[X] RatK) (u.denom a)
theorem dC3 (a b:K):
  u.ac3 a*u.denom b+u.ac3 b*u.denom a=u.denom u.z*u.avV a b:=by
 let c:=fun r:K=>C (r^q)
 change ((p.r₀+c u.z*p.r₁)*v.t*w.P a+(c u.z+c a)*v.V)*((p.r₀+c b*p.r₁)*v.t)+
   ((p.r₀+c u.z*p.r₁)*v.t*w.P b+(c u.z+c b)*v.V)*((p.r₀+c a*p.r₁)*v.t)=
   (p.r₀+c u.z*p.r₁)*v.t*(w.P a*((p.r₀+c b*p.r₁)*v.t)+w.P b*((p.r₀+c a*p.r₁)*v.t)+(c a+c b)*v.V)
 linear_combination (p.r₀*c u.z+p.r₁*c a*c b)*v.V*v.t*CharTwo.two_eq_zero (R:=K[X])
theorem tags {a b:K} (ha:a∈u.V) (hb:b∈u.V):
  u.abB a=u.abB b↔u.ac3 a*u.denom b=u.ac3 b*u.denom a:=by
 let i:=algebraMap K[X] RatK
 have inj:Function.Injective i:=IsFractionRing.injective K[X] RatK
 unfold abB
 rw[div_eq_div_iff ((map_ne_zero_iff i inj).mpr (u.dn ha)) ((map_ne_zero_iff i inj).mpr (u.dn hb)),
  <-map_mul,<-map_mul]
 exact inj.eq_iff
theorem gln {a b:K} (ha:a∈u.V) (hb:b∈u.V) (e:u.abB a≠u.abB b):u.avV a b≠0:=by
 intro eq
 have t:=u.dC3 a b
 rw[eq,mul_zero] at t
 exact e ((u.tags ha hb).mpr ((eq_neg_of_add_eq_zero_left t).trans (CharTwo.neg_eq _)))
theorem u2I {a:K} (ha:a∈u.V):
  (u.denom a).natDegree=(p.r u.z).natDegree+v.t.natDegree:=by
 rw[denom,natDegree_mul (u.good a ha).rn v.tn,u.abl a ha]
end
end HE.Iu.NO.Equiv
namespace S47
theorem ao9 (D:kA) {a:K[X]} (n:a≠0) (b:K[X]):
  (sc D.f1 a 4).eval b=acq D b a:=by
 let L:K[X][X]:=C (D.gj 2)*X^4+C (D.gj 1*a^2)*X^2+C (D.gj 0*a^4)
 have e (x:K[X]):L.eval x=acq D x a:=by
  simp[L,acq]
<;>ring
 rw[unique _ L a n 4 D.uhq.le (fun x=>by rw[e,<-bLE];unfold acq;ring),e]
theorem b7g (D:kA) {a:K[X]} (n:a≠0) (b:K[X]):
  (sc D.f0 a 5).eval b=liftF D b a:=by
 let L:K[X][X]:=C (Mi D 0*a^5)+C (Mi D 1*a^3)*X^2+C (Mi D 2*a)*X^4+
  C ((D.gj 0).derivative*a^4)*X+C ((D.gj 1).derivative*a^2)*X^3+C ((D.gj 2).derivative)*X^5
 have e (x:K[X]):L.eval x=liftF D x a:=by
  simp[L,liftF]
<;>ring
 rw[unique _ L a n 5 D.uj0 (fun x=>by rw[e,<-cED];unfold liftF;ring),e]
end S47
namespace HE.Iu.NO.Equiv
variable (u:v.Equiv w)
theorem iM9 {y:K} (hy:y∈u.V) (B:K[X]):
  j.h u.z*u.denom y*p.con w y (B+v.u u.z y) (u.denom u.z)=
   j.h y*u.denom u.z*p.con w u.z B (u.denom y):=by
 let a:=u.denom y
 let c:=u.denom u.z
 have E:=u.pull y hy B a
 rw[show p.r y*v.t*B+v.u u.z y*a=a*(B+v.u u.z y) by change a*B+_=_;ring,
  show p.r u.z*v.t*a=a*c by change c*a=a*c;ring,p.b01,
  show p.xh u.z*p.xh y*p.r y^4*v.t^6=j.h u.z*j.h y*c*a^5 by
   unfold c a HE.Iu.xh denom;ring] at E
 have n:=mul_ne_zero (j.hn u.z u.hz.mem) (pow_ne_zero 5 (u.dn hy))
 apply mul_left_cancel₀ n
 change j.h u.z*a^5*(j.h u.z*a*_)=j.h u.z*a^5*(j.h y*c*_)
 linear_combination E
theorem aCN {y:K} (hy:y∈u.V) (B:K[X]):
  p.form y (B+v.u u.z y) (u.denom u.z)=p.form u.z B (u.denom y):=by
 let a:=u.denom y
 have E:=v.cQG u.z y B a
 rw[show p.r y*v.t*B+v.u u.z y*a=a*(B+v.u u.z y) by change a*B+_=_;ring,
  show p.r u.z*v.t*a=a*u.denom u.z by rw[mul_comm];rfl,
  show p.form y (a*(B+v.u u.z y)) (a*u.denom u.z)=a^4*p.form y (B+v.u u.z y) (u.denom u.z)
   by unfold HE.Iu.form;ring,<-mul_pow] at E
 exact mul_left_cancel₀ (pow_ne_zero 4 (u.dn hy)) E
theorem eyn (x:Pin f w g P Az) {y:K} (hy:y∈u.V) (B:K[X]):
  j.h u.z*acq (x.d y (u.good y hy).mem).D (B+v.u u.z y) (u.denom u.z)=
   j.h y*acq (x.d u.z u.hz.mem).D B (u.denom y):=by
 rw[<-x.aXr p,<-x.aXr p,u.aCN hy]
 ring
def u7F (a b c:K[X]):K[X][X]:=
 X*C (a.derivative*c)-C (a*b.derivative*c)-C (a*c.derivative)*(X+C b)
theorem f1V (x:Pin f w g P Az) {y:K} (hy:y∈u.V) (B:K[X]):
  j.h u.z*(u.denom y*u.denom u.z)*liftF (x.d y (u.good y hy).mem).D (B+v.u u.z y) (u.denom u.z)=
   j.h y*(u.denom y*u.denom u.z)*liftF (x.d u.z u.hz.mem).D B (u.denom y)+
   j.h y*acq (x.d u.z u.hz.mem).D B (u.denom y)*
    (u7F (u.denom y) (v.u u.z y) (u.denom u.z)).eval B:=by
 have E:=u.iM9 hy B
 rw[x.aRv p y (u.good y hy).mem,x.aRv p u.z u.hz.mem,alz,alz,derivative_add] at E
 simp only[u7F,eval_add,eval_sub,eval_mul,eval_C,eval_X]
 linear_combination E-u.denom y*((B.derivative+(v.u u.z y).derivative)*u.denom u.z+
  (B+v.u u.z y)*(u.denom u.z).derivative)*u.eyn x hy B
end HE.Iu.NO.Equiv
namespace HE.Iu.NO.Equiv
variable (u:v.Equiv w)
open S47
private theorem kkE (a b c:K[X]):(u7F a b c).natDegree<=1:=by
 apply(natDegree_sub_le _ _).trans
 apply max_le
 ·apply(natDegree_sub_le _ _).trans
  exact max_le (natDegree_mul_le.trans (by rw[natDegree_C,natDegree_X,add_zero])) ((natDegree_C _).le.trans (by decide))
 ·apply natDegree_mul_le.trans
  rw[natDegree_C,zero_add]
  exact(natDegree_add_le _ _).trans (by simp)
theorem iYr (x:Pin f w g P Az) {y:K} (hy:y∈u.V):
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
  rw[eval_mul,eval_C,taylor_eval,eval_mul,eval_C,taylor_eval,add_zero,ao9 _ u.dn0,ao9 _ (u.dn hy)]
  exact u.eyn x hy W
 have E:C (J*T)*f₁=C (I₁*T)*f₂+(C I₁*h₂)*u7F a b c:=by
  apply Polynomial.funext
  intro W
  unfold f₁ f₂ h₂
  simp only[eval_add,eval_mul,eval_C,taylor_eval,add_zero]
  rw[b7g _ u.dn0,b7g _ (u.dn hy),ao9 _ (u.dn hy)]
  exact u.f1V x hy W
 have hdeg:(C I₁*h₂).natDegree<=4:=by
  unfold h₂
  apply natDegree_mul_le.trans
  rw[natDegree_C,zero_add,natDegree_taylor,hsc,natDegree_scaleRoots,e.uhq]
 have R:(J*T)^4*J^5*(c^20*d.ResY)=(I₁*T)^4*I₁^5*(a^20*e.ResY):=by
  calc
   _=resultant (C (J*T)*f₁) (C J*h₁) 5 4:=by
    rw[resultant_C_mul_left,resultant_C_mul_right]
    unfold f₁ h₁ kA.ResY
    rw[a2C,mul_assoc]
   _=resultant (C (I₁*T)*f₂) (C I₁*h₂) 5 4:=by
    rw[H,E,resultant_add_mul_left _ _ _ _ _ (Nat.add_le_add_right (kkE a b c) 4) hdeg]
   _=_:=by
    rw[resultant_C_mul_left,resultant_C_mul_right]
    unfold f₂ h₂ kA.ResY
    rw[a2C,mul_assoc]
 have tn:T≠0:=mul_ne_zero (u.dn hy) u.dn0
 apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 4 tn) (pow_ne_zero 20 v.tn))
 change T^4*v.t^20*(J^9*p.r u.z^20*d.ResY)=T^4*v.t^20*(I₁^9*p.r y^20*e.ResY)
 unfold a c denom at R
 linear_combination R
end HE.Iu.NO.Equiv
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
section
set_option maxHeartbeats 2150000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace HE
variable {f} (j:f.HE)
namespace Iu
variable {j} (p:j.Iu)
open DF
namespace NO
variable {p} (v:p.NO)
namespace Equiv
variable {v} {w:f.abH} (u:v.Equiv w)
section
structure aU0 (w:f.abH) (z:K) {D:kA} (σ:pX D):Prop where
 a:f.a z=D.gj 2
 b:f.H*f.b z=D.gj 1
 c:f.c z=D.gj 0
 m1:w.M1 z=Mi D 1
 m2:w.M2 z=Mi D 2
def net (p:j.Iu) (w:f.abH) (z:K):=
 j.A*w.M1 z+f.H*p.g*(p.r z)^2*w.M2 z
theorem cramer (p:j.Iu) {z:K} (hz:z∈S) {σ:pX D} (ok:aU0 w z σ):
  delta σ*net p w z=j.h z*(p.r z)^2*p.q0*σ.R:=by
 let m:=j.h z*σ.R
 have ea:=uk2 σ 2
 have eb:=uk2 σ 1
 rw[<-ok.a,j.ea z hz,show j.h z*j.A*σ.R=j.A*m by unfold m;ring] at ea
 rw[<-ok.b,p.br z hz,show f.H*(j.h z*p.g*(p.r z)^2)*σ.R=
  (p.r z)^2*(f.H*p.g*m) by unfold m;ring,
  derivative_mul,RA,zero_mul,zero_add] at eb
 have id:j.h z*(p.r z)^2*p.q0*σ.R=
   f.H*p.g*(p.r z)^2*(j.A*m).derivative+j.A*((p.r z)^2*(f.H*p.g*m).derivative):=by
  rw[q0,mul_assoc j.A f.H p.g,derivative_mul,
    derivative_mul (f:=j.A) (g:=m),derivative_mul (f:=f.H*p.g) (g:=m)]
  linear_combination -(j.A*f.H*p.g*(p.r z)^2*m.derivative)*CharTwo.two_eq_zero (R:=K[X])
 rw[id,ea,eb,net,ok.m1,ok.m2]
 unfold delta Mi
 ring
theorem jlR (v:p.NO) (z y:K):
  j.A*v.t^2*(f.H*j.h y*p.r z*p.ofs z y).derivative+
  f.H*p.g*(v.pc z y*j.A).derivative=p.q0*v.pc z y:=by
 have e:f.H*p.g*v.pc z y=v.t^2*(f.H*j.h y*p.r z*p.ofs z y):=by
  unfold pc
  linear_combination f.H*j.h y*p.r z*v.t*v.gu z y
 have d:=congrArg derivative e
 rw[derivative_mul (f:=v.t^2),RA,zero_mul,zero_add] at d
 rw[mul_assoc j.A (v.t^2),<-d,q0]
 simp only[derivative_mul]
 linear_combination j.A*f.H*p.g*(v.pc z y).derivative*CharTwo.two_eq_zero (R:=K[X])
theorem bnx {y:K} (hy:y∈u.V):
  j.h u.z^2*p.r u.z^4*v.t^2*net p w y+
  p.xh u.z*p.xh y*p.r y^2*v.t^2*net p w u.z+
  j.h u.z^2*p.r u.z^2*p.r y^2*p.q0*v.pc u.z y=0:=by
 have a:=u.ce y hy
 obtain⟨s⟩:=u.strip y hy
 have b:=p.glf w _ _ s u.hz (u.good y hy) (u.abl y hy) (u.flat y hy)
 unfold cE xh at a
 unfold cG xh at b
 unfold net xh
 linear_combination j.A*v.t^2*b+f.H*p.g*p.r u.z^2*p.r y^2*a-
  j.h u.z^2*p.r u.z^2*p.r y^2*jlR v u.z y
theorem izY {D₀:kA} {σ₀:pX D₀} (a:aU0 w u.z σ₀)
  {y:K} (hy:y∈u.V) {σ:pX D} (b:aU0 w y σ):
  delta σ₀*(p.r u.z*v.t*σ.R+delta σ*v.u u.z y)=delta σ*p.r y*v.t*σ₀.R:=by
 have A:=cramer p u.hz.mem a
 have B:=cramer p (u.good y hy).mem b
 have eq:=u.bnx hy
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
theorem epj (p:j.Iu) (y:K) (b c d:K[X]):
 p.form y (d*b) (d*c)=d^4*p.form y b c:=by unfold form;ring
theorem eyj (p:j.Iu) {σ:pX D} {y:K} (hy:y∈S) (b:aU0 w y σ):
  ph σ=j.h y*p.form y σ.R (delta σ):=by
 rw[ph,aGE,<-b.a,<-b.b,<-b.c,j.ea _ hy,p.br _ hy,
  show f.c y=j.h y*j.Pz y from j.ec y hy,form]
 ring
theorem iXa {D₀:kA} {σ₀:pX D₀} (a:aU0 w u.z σ₀)
  {y:K} (hy:y∈u.V) {σ:pX D} (b:aU0 w y σ):
  (delta σ₀*p.r u.z*v.t)^4*ph σ=
   (p.r y*v.t*delta σ)^4*(j.h y*p.form u.z σ₀.R (delta σ₀)):=by
 have pm:=u.izY a hy b
 have v0:=v.cQG u.z y (delta σ*σ₀.R) (delta σ*delta σ₀)
 have ex:p.r y*v.t*(delta σ*σ₀.R)+v.u u.z y*(delta σ*delta σ₀)=
   (delta σ₀*p.r u.z*v.t)*σ.R:=by
  linear_combination -pm+v.u u.z y*delta σ*delta σ₀*CharTwo.two_eq_zero (R:=K[X])
 rw[ex,show p.r u.z*v.t*(delta σ*delta σ₀)=delta σ₀*p.r u.z*v.t*delta σ by ring,
   epj,epj] at v0
 rw[eyj p (u.good y hy).mem b]
 linear_combination j.h y*v0
theorem jTh (σ:pX D) (κ:K[X]) (mh:hasseDeriv 2 jF=κ*jF.derivative):
  op (D.gj 2) κ (jF*ph σ)=delta σ^2*atw σ κ:=by
 have e:jF*ph σ=σ.R^4*(D.gj 2*jF)+
   delta σ^2*(jF*(D.gj 1*σ.R^2+D.gj 0*(delta σ)^2)):=by
  unfold ph aGE;ring
 have dh:hasseDeriv 2 (delta σ^2)=0:=by
  rw[ulk,show (delta σ).derivative=0 from uif _]
  simp
 rw[e,op_add,ukk _ _ _ _ (ufG _) (uku _),
   ukk _ _ _ _ (RA _) dh,a6w _ _ _ mh,mul_zero,zero_add]
 rfl
end
section
theorem fTz (t A κ M:K[X]):op (t^4*A) κ M=t^8*op A κ M:=by
 unfold op
 simp only[unR,derivative_mul,ufG,uku]
 ring
end
section
theorem glI (v:p.NO):v.t^2∣p.g:=by
 apply(show IsCoprime (v.t^2) (v.V^2) from v.XA.pow).dvd_of_dvd_mul_right
 exact⟨j.P,v.tp.symm⟩
end
section
structure Head (p:j.Iu) (z:K) (k:ℕ):Prop where
 mid:f.H.natDegree+p.g.natDegree+2*(p.r z).natDegree<=j.A.natDegree+2*wY+2*k+1
 low:(j.Pz z).natDegree<=j.A.natDegree+4*wY+2*k+1
end
section
end
end Equiv
end NO
end Iu
end HE
end
end ubr
end
section
open ucb ucZ ucK ubw
open Ew
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I->K} {g:Model u₀ u₁ q} {P:K->K[X]} {Az:K->Finset I}
variable {f:ubr S q} {w:f.abH} {j:f.HE} {p:j.Iu} {v:p.NO}
noncomputable section
namespace T47
open Matrix
theorem solve {n:ℕ} (a b p:Fin n->K[X]) (t:K[X])
  (XA:∀i j,i≠j->IsCoprime t (a j*b i-a i*b j))
  (h:∀i,t∣(projVandermonde a b i ⬝ᵥ p)) (j:Fin n):t∣p j:=by
 let M:=projVandermonde a b
 have d:IsCoprime t M.det:=by
  rw[show M=projVandermonde a b from rfl,det_projVandermonde]
  exact IsCoprime.prod_right (fun i _=>IsCoprime.prod_right
   (fun j hj=>XA i j (ne_of_lt (Finset.mem_Ioi.mp hj))))
 choose c e using h
 have v:M *ᵥ p=t • c:=funext e
 have w:=congrArg (fun r=>M.adjugate *ᵥ r) v
 rw[Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,
  Matrix.one_mulVec,Matrix.mulVec_smul] at w
 exact d.dvd_of_dvd_mul_left ⟨_,congrFun w j⟩
def row (t A B c M₁ M₂:K[X]):Fin 7->K[X]:=
 ![0,t^4*(t.derivative*c),t^4*M₁,t^4*(t.derivative*B),t^2*M₂,t^4*(t.derivative*A),0]
theorem glp (D:kA) (t A B:K[X]) (a b:Fin 7->K[X]) (i:Fin 7)
  (pa:D.gj 2=t^4*A) (pb:D.gj 1=t^2*B) (graph:alz D (a i) (b i*t)=0):
  t^5∣(projVandermonde a b i ⬝ᵥ row t A B (D.gj 0) (Mi D 1) (Mi D 2)):=by
 have e:(projVandermonde a b i ⬝ᵥ row t A B (D.gj 0) (Mi D 1) (Mi D 2)) =
   t^4*(t.derivative*D.gj 0)*(a i)*(b i)^5+t^4*Mi D 1*(a i)^2*(b i)^4+
   t^4*(t.derivative*B)*(a i)^3*(b i)^3+t^2*Mi D 2*(a i)^4*(b i)^2+
   t^4*(t.derivative*A)*(a i)^5*(b i):=by
  norm_num[row,dotProduct,Fin.sum_univ_succ,projVandermonde_apply,Fin.rev]
<;>ring
 rw[e]
 refine⟨-(Mi D 0*(b i)^6*t+(D.gj 0).derivative*a i*(b i)^5+
  B.derivative*(a i)^3*(b i)^3+A.derivative*(a i)^5*b i+
  ((a i).derivative*b i+a i*(b i).derivative)*(A*(a i)^4+B*(a i)^2*(b i)^2+D.gj 0*(b i)^4)),?_⟩
 simp only[alz,liftF,acq,pa,pb,derivative_mul,ufG,RA] at graph
 linear_combination graph
end T47
namespace HE.Iu.NO.Equiv
variable (u:v.Equiv w)
theorem eLx (hq:q=1\/q=2) (rt:IsCoprime (p.r u.z) v.t) {a b:K} (ne:a≠b):
  IsCoprime v.t (u.ac3 a*p.r b-u.ac3 b*p.r a):=by
 have ee:u.ac3 a*p.r b-u.ac3 b*p.r a=p.r u.z*u.avV a b:=by
  apply mul_right_cancel₀ v.tn
  rw[sub_eq_add_neg,CharTwo.neg_eq,add_mul,mul_assoc,mul_assoc]
  exact(u.dC3 a b).trans (by unfold denom;ring)
 rw[ee]
 apply rt.symm.mul_right
 have h:IsUnit (C (a^q)+C (b^q)):=by
  have e:=(uoh hq ne)
  unfold Mt at e
  rw[sub_eq_add_neg,CharTwo.neg_eq,<-add_pow_char _ _ 2,pow_two] at e
  exact isUnit_of_mul_isUnit_left e
 have c:IsCoprime v.t (C (a^q)+C (b^q)):=by
  obtain⟨x,hx⟩:=isUnit_iff_exists_inv.mp h
  exact⟨0,x,by rw[zero_mul,zero_add,mul_comm,hx]⟩
 have e:u.avV a b=(C (a^q)+C (b^q))*v.V+v.t*(w.P a*p.r b+w.P b*p.r a):=by
  unfold avV denom
  change _+((C (a^q)+C (b^q))*v.V)=_
  ring
 rw[e]
 exact(c.mul_right v.XA).add_mul_left_right _
theorem eik (x:Pin f w g P Az) (hq:q=1\/q=2) (rt:IsCoprime (p.r u.z) v.t):
  v.t^3∣w.M2 u.z/\v.t∣w.M1 u.z/\∃A B:K[X],f.a u.z=v.t^4*A/\f.H*f.b u.z=v.t^2*B /\
   v.t∣v.t.derivative*A/\v.t∣v.t.derivative*B/\v.t∣v.t.derivative*f.c u.z:=by
 let d:=x.d u.z u.hz.mem
 obtain⟨A,pa⟩:v.t^4∣f.a u.z:=by rw[j.ea _ u.hz.mem];exact dvd_mul_of_dvd_right v.at4 _
 obtain⟨B,pb⟩:v.t^2∣f.H*f.b u.z:=by
  rw[p.br _ u.hz.mem]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (glI v) _) _) _
 have l:7<=u.V.card:=le_trans (by decide) u.size
 let e:Fin 7 ↪ ↥u.V:=(Fin.castLEEmb l).trans (Fintype.equivFinOfCardEq (Fintype.card_coe u.V)).symm.toEmbedding
 let z:=fun l:Fin 7=>(e l).val
 let m:=fun l:Fin 7=>u.ac3 (z l)
 let n:=fun l:Fin 7=>p.r (z l)
 have XA (i l:Fin 7) (h:i≠l):IsCoprime (v.t^5) (m l*n i-m i*n l):=by
  exact(u.eLx hq rt (fun w=>h (e.injective (Subtype.ext w.symm)))).pow_left
 have ok (i:Fin 7):=T47.glp d.D v.t A B m n i
  ((x.a u.z u.hz.mem).symm.trans pa) ((x.b u.z u.hz.mem).symm.trans pb)
  ((x.aRv p u.z u.hz.mem _ _).symm.trans (u.bsM x (e i).property))
 have sols:=T47.solve m n _ _ XA ok
 have one (R:K[X]) (h:v.t^5∣v.t^4*R):v.t∣R:=
  (mul_dvd_mul_iff_left (pow_ne_zero 4 v.tn)).mp (by rwa [<-pow_succ])
 refine⟨?_,?_,A,B,pa,pb,one _ (sols 5),one _ (sols 3),?_⟩
 ·rw[x.m2 u.z u.hz.mem]
  exact(mul_dvd_mul_iff_left (pow_ne_zero 2 v.tn)).mp (by rw[<-pow_add];exact sols 4)
 ·rw[x.m1 u.z u.hz.mem]
  exact one _ (sols 2)
 ·rw[x.c u.z u.hz.mem]
  exact one _ (sols 1)
end HE.Iu.NO.Equiv
namespace upD
theorem gzq (D:kA) (i:I) (hk:2<=D.k i) (t:K[X])
  (m1:t∣Mi D 1) (m2:t^3∣Mi D 2)
  (pa:t^4∣D.gj 2) (pb:t^2∣D.gj 1)
  (pr:∃W:K[X],(alz D W 1).eval (BinaryIRSProfile.domain i)≠0)
  (zero:t.eval (BinaryIRSProfile.domain i)=0):False:=by
 let a:=BinaryIRSProfile.domain i
 let π:=X-C a
 have dt:π∣t:=dvd_iff_isRoot.mpr zero
 have da:π^2∣D.gj 2:=(pow_dvd_pow_of_dvd dt 2).trans ((pow_dvd_pow _ (by decide:2<=4)).trans pa)
 have db:π^2∣D.gj 1:=(pow_dvd_pow_of_dvd dt 2).trans pb
 have j:=ftn D i hk (C (D.y i)) eval_C
 have dc:π^2∣D.gj 0:=by
  have r:=(pow_dvd_pow π (by decide:2<=3)).trans j.1
  exact(dvd_add_left (dvd_mul_of_dvd_left da _)).mp
   ((dvd_add_left (dvd_mul_of_dvd_left db _)).mp r)
 have van (B:K[X]) (h:π^2∣B):B.eval a=0/\B.derivative.eval a=0:=by
  obtain⟨R,eq⟩:=h
  rw[eq,derivative_mul,RA]
  simp[π]
 have i1:(Mi D 1).eval a=0:=dvd_iff_isRoot.mp (dt.trans m1)
 have i2:(Mi D 2).eval a=0:=dvd_iff_isRoot.mp (dt.trans ((dvd_pow_self _ (by decide:3≠0)).trans m2))
 have s (W:K[X]):(alz D W 1).eval a=(Mi D 0).eval a:=by
  simp only[alz,acq,liftF,eval_add,eval_mul,eval_pow,eval_one,
   (van _ da).1,(van _ db).1,(van _ dc).1,(van _ da).2,(van _ db).2,(van _ dc).2,i1,i2]
  ring
 obtain⟨B,h⟩:=pr
 apply h
 rw[s,<-s (C (D.y i))]
 exact(dwC D i _).mp (dz2 D i (by omega)) _ eval_C
end upD
namespace HE.Iu.NO.Equiv
variable (u:v.Equiv w)
theorem fwq (x:Pin f w g P Az) (hq:q=1\/q=2) (i:I) (hk:2<=g.k i)
  (rt:IsCoprime (p.r u.z) v.t):v.t.eval (BinaryIRSProfile.domain i)≠0:=by
 obtain⟨m2,m1,A,B,pa,pb,_⟩:=u.eik x hq rt
 rw[x.m1 u.z u.hz.mem] at m1
 rw[x.m2 u.z u.hz.mem] at m2
 let d:=x.d u.z u.hz.mem
 exact upD.gzq d.D i (by rw[d.orders];exact hk) _ m1 m2
  ⟨A,(x.a u.z u.hz.mem).symm.trans pa⟩ ⟨B,(x.b u.z u.hz.mem).symm.trans pb⟩
  (upD.witness d i u.V (le_trans (by decide) u.size))
end HE.Iu.NO.Equiv
end
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
namespace ProximityPrize.SubmissionBinaryLower.jZ
open Polynomial lY Fl ubQ ubQ.ub2
open ubQ.ub2.ubr Hv VE
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "ext" => extend (algebraMap K L)
local notation "ii" => algebraMap K L
private theorem gyB (x:L) {p:K[X]} (f:p.derivative=0):v4 ii x p%2=0:=by
 by_cases z:p=0
 ·simp[v4,mult,z]
 obtain⟨a,e⟩:=(uiP _).mp f
 have n:a≠0:=by intro u;simp[e,u] at z
 rw[e,Qg ii x n]
 norm_num
theorem hBl (D:kA) (x:L) (i:Fin 3):ord x (ext (ji (Mi D i)))%2=0:=by
 rw[LD]
 exact gyB x (p:=Mi D i) (uif _)
private theorem paid (x:L) {t a:K[X]} (tn:t≠0) (an:a≠0) (h:t∣t.derivative*a):
  v4 ii x t %2<=v4 ii x a:=by
 by_cases ev:v4 ii x t%2=0
 ·rw[ev];exact FM ii x a
 have nd:t.derivative≠0:=fun v=>ev (gyB x v)
 have lo:0< v4 ii x t:=by have:=FM ii x t;omega
 have nz:((t.map ii).rootMultiplicity x:L)≠0:=by
  rw[Ne,CharP.cast_eq_zero_iff L 2]
  unfold v4 mult at ev
  omega
 have hi:=derivative_rootMultiplicity_of_root_of_mem_nonZeroDivisors
  (p:=t.map ii) (t:=x) ((aol ii x tn).mp lo) (mem_nonZeroDivisors_of_ne_zero nz)
 have pay:=agM ii x (mul_ne_zero nd an) h
 rw[Kh ii x nd an] at pay
 unfold v4 mult at pay ev lo ⊢
 rw[<-derivative_map] at pay
 omega
theorem jdm (x:L) {t a b c m2 m1:K[X]} (tn:t≠0) (an:a≠0) (bn:b≠0)
  (m2ev:ord x (ext (ji m2))%2=0) (m1ev:ord x (ext (ji m1))%2=0)
  (att:t^3∣m2/\t∣m1/\∃A B:K[X],a=t^4*A/\b=t^2*B/\t∣t.derivative*A /\
   t∣t.derivative*B/\t∣t.derivative*c):
  let d:=ord x (ext (ji t))
  4*d+d%2<=ord x (ext (ji a))/\2*d+d%2<=ord x (ext (ji b)) /\
   (c=0\/d%2<=ord x (ext (ji c)))/\(m2=0\/3*d+d%2<=ord x (ext (ji m2))) /\
   (m1=0\/d+d%2<=ord x (ext (ji m1))):=by
 have o (a:K[X]):ord x (ext (ji a))=v4 ii x a:=LD x a
 simp only[o] at m2ev m1ev ⊢
 obtain⟨d2,d1,A,B,rfl,rfl,ha,hb,hc⟩:=att
 have nA:=right_ne_zero_of_mul an
 have nB:=right_ne_zero_of_mul bn
 rw[Kh ii x (pow_ne_zero 4 tn) nA,Kh ii x (pow_ne_zero 2 tn) nB,Qg ii x tn,Qg ii x tn]
 norm_num
 refine⟨by have:=paid x tn nA ha;omega,by have:=paid x tn nB hb;omega,?_,?_,?_⟩
 ·exact or_iff_not_imp_left.mpr fun n=>paid x tn n hc
 ·apply or_iff_not_imp_left.mpr
  intro n
  have e:=agM ii x n d2
  rw[Qg ii x tn] at e
  norm_num at e
  omega
 ·apply or_iff_not_imp_left.mpr
  intro n
  have e:=agM ii x n d1
  omega
end ProximityPrize.SubmissionBinaryLower.jZ
end
end UnitPackOfFourthTVal47
