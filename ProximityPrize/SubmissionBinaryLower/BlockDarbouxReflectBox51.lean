import ProximityPrize.SubmissionBinaryLower.GroupOfPrefixFlatten6407
import Mathlib.Algebra.Polynomial.Reverse
set_option linter.all false


set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
section
open Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 1900000
variable {K:Type*} [Field K] [CharP K 2]
private theorem list_sum_map_flatMap {A B:Type*} (f:A→ List B) (g:B→ℕ) (l:List A):
  ((l.flatMap f).map g).sum=(l.map (fun a=> ((f a).map g).sum)).sum:=by
 induction l with
 | nil=> rfl
 | cons x xs ih=> simp[List.flatMap_cons,List.map_append,List.sum_append,ih]
private theorem singleton_entries {h:ℕ} (t:JetTree K[X] h):
  (t.entries.map (fun e=> if e.1.length=1 then e.2 else 0)).sum=t.mass:=by
 cases h with
 | zero=> simp[JetTree.entries,JetTree.mass]
 | succ h=>
  simp only[JetTree.entries,JetTree.mass,List.map_cons,List.sum_cons,List.length_cons,List.length_nil,
   Nat.zero_add,if_true,list_sum_map_flatMap]
  suffices g:(t.2.2.map (fun a=>
    ((a.entries.map fun e=> (t.1.eval 0::e.1,e.2)).map
     (fun e=> if e.1.length=1 then e.2 else 0)).sum)).sum=0 by
     exact (congrArg (t.2.1 + ·) g).trans (Nat.add_zero _)
  have z (c:JetTree K[X] h):
    ((c.entries.map fun e=> (t.1.eval 0::e.1,e.2)).map
     (fun e=> if e.1.length=1 then e.2 else 0)).sum=0:=by
   rw[List.map_map]
   have e:(c.entries.map
     ((fun e:Event K=> if e.1.length=1 then e.2 else 0) ∘
      fun e=> (t.1.eval 0::e.1,e.2)))=c.entries.map (fun _=> 0):=by
    apply List.map_congr_left
    intro e he
    have ne:=JetTree.entries_nonempty_key c e he
    have l:0< e.1.length:=List.length_pos_iff.mpr ne
    change (if e.1.length+1=1 then e.2 else 0)=0
    rw[if_neg (by omega)]
   rw[e]
   simp
  simp only[List.map_map] at z
  simp[z]
theorem JetTree.second_key_mass {h:ℕ} (t:JetTree K[X] h)
  (ad:t.admissible (evalRingHom 0:K[X]→+*K)):
  (t.entries.map (fun e=> if e.1.length=2 then e.2 else 0)).sum≤ t.mass:=by
 cases h with
 | zero=> simp[JetTree.entries,JetTree.mass]
 | succ h=>
  simp only[JetTree.entries,JetTree.mass,List.map_cons,List.sum_cons,List.length_cons,List.length_nil,
   Nat.zero_add,show (1:ℕ)≠2 by decide,if_false,zero_add,list_sum_map_flatMap]
  have e:(t.2.2.map (fun a=>
    ((a.entries.map fun e=> (t.1.eval 0::e.1,e.2)).map
     (fun e=> if e.1.length=2 then e.2 else 0)).sum))=t.2.2.map JetTree.mass:=by
   apply List.map_congr_left
   intro c _
   rw[List.map_map]
   have ee:((fun e:Event K=> if e.1.length=2 then e.2 else 0) ∘
     (fun e:Event K=> (t.1.eval 0::e.1,e.2)))=
     (fun e:Event K=> if e.1.length=1 then e.2 else 0):=by
    funext e
    change (if e.1.length+1=2 then e.2 else 0)=_
    have iff:e.1.length+1=2↔e.1.length=1:=by omega
    simp[iff]
   rw[ee]
   exact singleton_entries c
  rw[e]
  exact ad.2.1
theorem JetTree.entries_weight_le {h:ℕ} (t:JetTree K[X] h)
  (ad:t.admissible (evalRingHom 0:K[X]→+*K)):
  ∀ e∈t.entries,e.2≤ t.mass:=by
 induction h with
 | zero=>
  intro e he
  change e∈[([t.1.eval 0],t.2)] at he
  obtain rfl:=List.mem_singleton.mp he
  exact le_rfl
 | succ h ih=>
  intro e he
  change e∈_::_ at he
  rcases List.mem_cons.mp he with rfl | he
  ·exact le_rfl
  ·obtain ⟨c,ct,ce⟩:=List.mem_flatMap.mp he
   obtain ⟨v,vc,rfl⟩:=List.mem_map.mp ce
   have cMass:c.mass≤(t.2.2.map JetTree.mass).sum:=by
    apply List.le_sum_of_mem
    exact List.mem_map.mpr ⟨c,ct,rfl⟩
   exact (ih c (ad.2.2.2 _ ct) v vc).trans (cMass.trans ad.2.1)
end
section
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
variable {K:Type*} [Field K] [CharP K 2]
noncomputable def eventCost (L:List (Event K)):ℕ:=(L.map (fun e=> e.2^2)).sum
noncomputable def eventReward (L:List (Event K)) (P:K[X]):ℕ:=
 (L.map (fun e=> if keyMatches e.1 P then e.2 else 0)).sum
private theorem sum_map_flatMap {A B:Type*} (L:List A) (f:A→ List B) (g:B→ℕ):
  ((L.flatMap f).map g).sum=(L.map (fun a=> ((f a).map g).sum)).sum:=by
 induction L with
 | nil=> rfl
 | cons x xs ih=> simp[List.flatMap_cons,List.map_append,List.sum_append,ih]
structure LocalReceipt (B:ℕ) (p q:BiPoly K) (d e:ℕ) where
 events:List (Event K)
 distinct:events.Pairwise (fun x y=> x.1≠y.1)
 positive: ∀ x∈events,0< x.2
 nonemptyKey: ∀ x∈events,x.1≠[]
 spend:(Polynomial.X:K[X])^(eventCost events)∣resultant p q d e
 earn: ∀ s:K[X],p.eval s≠0→commonEvalOrder p q s≤ B →
  eventReward events s=commonEvalOrder p q s
 weightUpper: ∀ j∈events,j.2≤ max d e
theorem local_receipt [Infinite K] (B:ℕ) (p q:BiPoly K) (d e:ℕ)
  (dp:0< d) (ep:0< e) (pd:p.natDegree≤ d) (qd:q.natDegree≤ e)
  (pn:p≠0) (qn:q≠0) (prim:residue p≠0∨residue q≠0):
  Nonempty (LocalReceipt B p q d e):=by
 obtain ⟨cap,hcap,Er,spend⟩:=extract_local_budget_roots B p q d e dp ep pd qd pn qn prim
 let E:=Er.core
 let L:=E.trees.flatMap JetTree.entries
 refine ⟨⟨L,forest_entries_distinct E.trees E.admissible E.distinct,?_,?_,?_,?_,?_⟩⟩
 ·intro x mem
  obtain ⟨t,ht,xt⟩:=List.mem_flatMap.mp mem
  exact t.entries_pos (E.admissible t ht) x xt
 ·intro x mem
  obtain ⟨t,_,xt⟩:=List.mem_flatMap.mp mem
  exact t.entries_nonempty_key x xt
 ·unfold eventCost
  rw[sum_map_flatMap]
  have eq:(E.trees.map (fun t=> (t.entries.map (fun e=> e.2^2)).sum))=
    E.trees.map JetTree.squareMass:=by
   apply List.map_congr_left
   intro c _
   exact c.entries_squareMass
  rw[eq]
  exact spend
 ·intro s sn le
  unfold eventReward
  rw[sum_map_flatMap]
  have eq:(E.trees.map (fun t=> (t.entries.map (fun e=> if keyMatches e.1 s then e.2 else 0)).sum))=
    E.trees.map (fun t=> t.reward s):=by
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
theorem prepended_event_reward (L:List (Event K)) (P U:K[X]) (y:K)
  (h:P=C y+Polynomial.X*U):
  eventReward (L.map (fun e=> (y::e.1,e.2))) P=eventReward L U:=by
 have val:P.eval 0=y:=by rw[h];simp
 have tail:sectionTail P=U:=by
  have e:=sectionTail_eq P
  rw[val] at e
  have z:(Polynomial.X:K[X])*sectionTail P=Polynomial.X*U:=
   add_left_cancel (e.symm.trans h)
  exact mul_left_cancel₀ X_ne_zero z
 unfold eventReward
 rw[List.map_map]
 apply congrArg List.sum
 apply List.map_congr_left
 intro e _
 simp[Function.comp_def,matches_cons,val,tail]
theorem prepended_event_no_reward (L:List (Event K)) (P:K[X]) (y:K)
  (h:P.eval 0≠y):
  eventReward (L.map (fun e=> (y::e.1,e.2))) P=0:=by
 unfold eventReward
 rw[List.map_map]
 have k:((fun e:Event K=> if keyMatches e.1 P then e.2 else 0) ∘
   (fun e:Event K=> (y::e.1,e.2)))=fun _=> 0:=by
  funext e
  simp[Function.comp_def,matches_cons,Ne.symm h]
 rw[k]
 simp
end
section
open Polynomial B6401ContactKerD B6401QuotInterp
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
section Coeff
variable {K:Type*} [Field K]
def WeightedCap (w W:ℕ) (Q:BiPoly K):Prop:=
 ∀ j,Q.coeff j≠0→(Q.coeff j).natDegree+j*w≤ W
noncomputable def infinityChart (w W:ℕ) (Q:BiPoly K):BiPoly K:=
 ∑ j∈Finset.range (Q.natDegree+1),monomial j (reflect (W-j*w) (Q.coeff j))
theorem infinity_coeff (w W:ℕ) (Q:BiPoly K) (j:ℕ):
  (infinityChart w W Q).coeff j=reflect (W-j*w) (Q.coeff j):=by
 unfold infinityChart
 simp only[finsetSum_coeff,coeff_monomial,Finsupp.single_apply]
 rw[Finset.sum_eq_single j]
 ·simp
 ·intro i _ ne
  simp[ne]
 ·intro out
  have lt:Q.natDegree< j:=by
   by_contra! h
   exact out (Finset.mem_range.mpr (by omega))
  rw[coeff_eq_zero_of_natDegree_lt lt,reflect_zero]
  simp
theorem infinity_ordinate (w W:ℕ) (Q:BiPoly K):
  (infinityChart w W Q).natDegree≤ Q.natDegree:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro j hj
 rw[infinity_coeff,coeff_eq_zero_of_natDegree_lt hj,reflect_zero]
private theorem reflect_sum {I:Type*} (s:Finset I) (W:ℕ) (f:I→ K[X]):
  reflect W (∑ i∈s,f i)=∑ i∈s,reflect W (f i):=by
 induction s using Finset.induction_on with
 | empty=> simp only[Finset.sum_empty,reflect_zero]
 | @insert a s h ih=>
  rw[Finset.sum_insert h,reflect_add,ih,Finset.sum_insert h]
private theorem reflect_pow (p:K[X]) (w n:ℕ) (hp:p.natDegree≤ w):
  reflect (n*w) (p^n)=(reflect w p)^n:=by
 induction n with
 | zero=> simp[reflect_C]
 | succ n ih=>
  rw[Nat.succ_mul,pow_succ,reflect_mul _ _ (natDegree_pow_le_of_le _ hp) hp,ih,pow_succ]
private theorem eval_sum {R:Type*} [CommSemiring R] (Q:R[X]) (v:R) (s:ℕ)
  (h:Q.natDegree≤ s):Q.eval v=∑ j∈Finset.range (s+1),Q.coeff j*v^j:=by
 unfold Polynomial.eval
 simpa only [RingHom.id_apply] using
  Q.eval₂_eq_sum_range' (RingHom.id R) (Nat.lt_succ_of_le h) v
theorem infinity_eval (w W:ℕ) (Q:BiPoly K) (P:K[X])
  (hp:P.natDegree≤ w) (cap:WeightedCap w W Q):
  (infinityChart w W Q).eval (reflect w P)=reflect W (Q.eval P):=by
 rw[eval_sum _ _ Q.natDegree (infinity_ordinate w W Q),eval_sum Q P Q.natDegree le_rfl,reflect_sum]
 apply Finset.sum_congr rfl
 intro j _
 rw[infinity_coeff]
 by_cases z:Q.coeff j=0
 ·simp[z,reflect_zero]
 have b:=cap j z
 conv_rhs=> rw[←show (W-j*w)+j*w=W by omega]
 rw[reflect_mul _ _ (by omega) (natDegree_pow_le_of_le _ hp),reflect_pow _ _ _ hp]
theorem eval_degree_le_of_cap (w W:ℕ) (Q:BiPoly K) (P:K[X])
  (hp:P.natDegree≤ w) (cap:WeightedCap w W Q):(Q.eval P).natDegree≤ W:=by
 rw[eval_sum Q P Q.natDegree le_rfl]
 apply natDegree_sum_le_of_forall_le
 intro j _
 by_cases e:Q.coeff j=0
 ·simp[e]
 exact natDegree_mul_le.trans ((Nat.add_le_add_left (natDegree_pow_le_of_le j hp) _).trans (cap j e))
theorem reflection_order (P:K[X]) (W:ℕ) (pn:P≠0) (pw:P.natDegree≤ W):
  rootMultiplicity 0 (reflect W P)=W-P.natDegree:=by
 have rn:reflect W P≠0:=fun e=> pn (reflect_eq_zero_iff.mp e)
 have lower:W-P.natDegree≤ rootMultiplicity 0 (reflect W P):=by
  apply (le_rootMultiplicity_iff rn).mpr
  simp only[C_0,sub_zero]
  apply X_pow_dvd_iff.mpr
  intro i il
  rw[coeff_reflect,revAt_le (by omega)]
  exact coeff_eq_zero_of_natDegree_lt (by omega)
 have upper:rootMultiplicity 0 (reflect W P)≤ W-P.natDegree:=by
  by_contra! high
  have dvd:=(le_rootMultiplicity_iff rn).mp
   (show W-P.natDegree+1≤ rootMultiplicity 0 (reflect W P) by omega)
  simp only[C_0,sub_zero] at dvd
  have zero:=(X_pow_dvd_iff.mp dvd) (W-P.natDegree) (by omega)
  rw[coeff_reflect,revAt_le (by omega),show W-(W-P.natDegree)=P.natDegree by omega,
   coeff_natDegree] at zero
  exact leadingCoeff_ne_zero.mpr pn zero
 exact Nat.le_antisymm upper lower
end Coeff
section Graph
variable {K:Type*} [Field K] [CharP K 2]
private theorem coeff_euler (P:K[X]) (i:ℕ):
  (X*P.derivative).coeff i=P.coeff i*(i:K):=by
 cases i with
 | zero=> simp[coeff_X_mul]
 | succ j=>
  rw[mul_comm,coeff_mul_X,coeff_derivative]
  simp
theorem derivative_at_infinity (P:K[X]) (w:ℕ) (wpos:0< w) (hp:P.natDegree≤ w):
  reflect (w-1) P.derivative=C (w:K)*reflect w P+X*(reflect w P).derivative:=by
 apply Polynomial.ext
 intro i
 rw[coeff_add,coeff_C_mul,coeff_euler,coeff_reflect,coeff_reflect]
 by_cases il:i< w
 ·rw[revAt_le il.le,revAt_le (by omega:i≤ w-1),coeff_derivative]
  rw[show w-1-i+1=w-i by omega]
  have num:((((w-1-i):ℕ):K)+1)=(w:K)+(i:K):=by
   have e:w-1-i+1+i=w:=by omega
   have ec:=congrArg (fun n:ℕ=> (n:K)) e
   push_cast at ec
   linear_combination ec-CharTwo.add_self_eq_zero (i:K)
  rw[num]
  ring
 ·rw[revAt_eq_self_of_lt (by omega:w-1 < i)]
  have n0:=(natDegree_derivative_le P).trans (Nat.sub_le_sub_right hp 1)
  rw[coeff_eq_zero_of_natDegree_lt (by omega:P.derivative.natDegree < i)]
  rcases eq_or_lt_of_le (Nat.le_of_not_gt il) with rfl|hi
  ·linear_combination -(P.coeff (revAt w w))*CharTwo.add_self_eq_zero (w:K)
  ·rw[revAt_eq_self_of_lt hi,coeff_eq_zero_of_natDegree_lt (hp.trans_lt hi)]
   simp
theorem infinity_graph (w H:ℕ) (wpos:0< w) (f h:BiPoly K) (P:K[X])
  (hp:P.natDegree≤ w) (fc:WeightedCap w (H+(w-1)) f) (hc:WeightedCap w H h)
  (root:f.eval P=h.eval P*P.derivative):
  let P':=reflect w P
  (infinityChart w (H+(w-1)) f).eval P'=
   (infinityChart w H h).eval P'*(C (w:K)*P'+X*P'.derivative):=by
 dsimp only
 rw[infinity_eval _ _ f P hp fc,infinity_eval _ _ h P hp hc,root,
  reflect_mul _ _ (eval_degree_le_of_cap w H h P hp hc)
   ((natDegree_derivative_le P).trans (Nat.sub_le_sub_right hp 1)),
  derivative_at_infinity P w wpos hp]
end Graph
end
section
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
section
set_option maxHeartbeats 2000000
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
theorem commonEvalOrder_powers (v w:BiPoly K) (u:K[X]) (nz:v.eval u≠0) (i:ℕ):
  i≤ commonEvalOrder v w u↔X^i∣v.eval u∧X^i∣w.eval u:=by
 have e (p:K[X]) (pn:p≠0):i≤ rootMultiplicity 0 p↔X^i∣p:=by
  simpa only [C_0,sub_zero] using (le_rootMultiplicity_iff (n:=i) (a:=0) pn)
 unfold commonEvalOrder
 by_cases z:w.eval u=0
 ·simp[z,e _ nz]
 ·rw[if_neg z,le_min_iff,e _ nz,e _ z]
theorem regular_opening_reward (f h V W:BiPoly K) (P:K[X]) (x y:K)
  (fit:P.eval x=y) (root:f.eval P=h.eval P*P.derivative)
  (nz:h.eval P≠0) (ho:OrdinaryOrder (shiftBi x y h) 3)
  (ko:OrdinaryOrder (corrected (shiftBi x y f) (shiftBi x y h)) 5)
  (dv:blow (shiftBi x y h)=C (X:K[X])^3*V)
  (dw:blow (corrected (shiftBi x y f) (shiftBi x y h))=C (X:K[X])^5*W):
  ∃ U:K[X],X*U=taylor x P-C y∧V.eval U≠0 ∧
   3+commonEvalOrder V W U=rootMultiplicity x (h.eval P):=by
 obtain ⟨_,V',W',dv',dw',U,_,u,each⟩:=chart_witness P x y fit root ho ko
 have eV:V'=V:=mul_left_cancel₀ (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero)) (dv'.symm.trans dv)
 have eW:W'=W:=mul_left_cancel₀ (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero)) (dw'.symm.trans dw)
 rw[eV,eW] at each
 have v:(X:K[X])^3*V.eval U=taylor x (h.eval P):=by
  have h₀:=congrArg (fun Q:BiPoly K=> Q.eval U) dv
  have inner:(C (X:K[X])*X:BiPoly K).eval U=taylor x P-C y:=by
   rw[eval_mul,eval_C,eval_X,u]
  simp only[blow,coe_compRingHom,eval_comp,inner,eval_mul,eval_pow,eval_C,shifted_eval] at h₀
  exact h₀.symm
 have vn:V.eval U≠0:=by
  intro hf
  rw[hf,mul_zero] at v
  exact nz ((taylorEquiv x).injective (by simpa using v.symm))
 have cond (j:ℕ):j≤ commonEvalOrder V W U↔j+3≤ rootMultiplicity x (h.eval P):=by
  rw[commonEvalOrder_powers V W U vn,each,taylor_power_dvd]
  exact (le_rootMultiplicity_iff nz).symm
 have lo:=(cond (commonEvalOrder V W U)).mp le_rfl
 have hi:rootMultiplicity x (h.eval P)≤ commonEvalOrder V W U+3:=by
  by_contra! g
  exact (Nat.not_succ_le_self _) ((cond (commonEvalOrder V W U+1)).mpr (by omega))
 exact ⟨U,u,vn,by omega⟩
theorem graph_reward (h f:BiPoly K) (P W:K[X]) (hn:h.eval P≠0)
  (hf:f.eval P=h.eval P*W):
  commonEvalOrder h f P=rootMultiplicity 0 (h.eval P):=by
 unfold commonEvalOrder
 split_ifs with z
 ·rfl
 ·rw[hf,rootMultiplicity_mul (by rwa [←hf]),min_eq_left]
  omega
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
private def colDegree {m n:ℕ} (j:Fin (m+n)):ℕ:=
 j.addCases (fun i:Fin m=> i.val) (fun i:Fin n=> i.val)
private theorem colDegree_sum (m n:ℕ):
  (∑ j:Fin (m+n),colDegree (m:=m) (n:=n) j)=(∑ i∈Finset.range m,i)+(∑ i∈Finset.range n,i):=by
 calc
  _ = ∑ j:Fin m⊕Fin n,colDegree (m:=m) (n:=n) (finSumFinEquiv j):=
   (Fintype.sum_equiv (finSumFinEquiv:(Fin m⊕Fin n)≃Fin (m+n)) _ _ (fun _=> rfl)).symm
  _=_:=by
   rw[Fintype.sum_sum_type]
   simp only[colDegree,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,
    Fin.addCases_left,Fin.addCases_right,
    Fin.sum_univ_eq_sum_range (fun i:ℕ=> i)]
private theorem row_col_difference (m n:ℕ):
  (∑ i:Fin (m+n),i.val)=(∑ j:Fin (m+n),colDegree (m:=m) (n:=n) j)+m*n:=by
 have es:(∑ i∈Finset.range n,(m+i))=n*m+∑ i∈Finset.range n,i:=by
  rw[Finset.sum_add_distrib]
  simp only[Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id]
 rw[Fin.sum_univ_eq_sum_range (fun i:ℕ=> i),colDegree_sum,Finset.sum_range_add,es]
 ring
private theorem prod_pow_over {R V:Type*} [CommMonoid R]
  (s:Finset V) (r:R) (b:V→ℕ):
  (∏ x∈s,r^(b x))=r^(∑ x∈s,b x):=by
 induction s using Finset.induction_on with
 | empty=> simp
 | @insert x s h ih=> rw[Finset.prod_insert h,Finset.sum_insert h,ih,pow_add]
theorem resultant_scale_variable {R:Type*} [CommRing R] [IsDomain R]
  (f g:R[X]) (m n:ℕ) (a:R) (an:a≠0):
  resultant (f.comp (C a*X)) (g.comp (C a*X)) m n=a^(m*n)*resultant f g m n:=by
 let rdiag:Matrix (Fin (m+n)) (Fin (m+n)) R:=Matrix.diagonal (fun i=> a^i.val)
 let cdiag:Matrix (Fin (m+n)) (Fin (m+n)) R:=Matrix.diagonal (fun j=> a^(colDegree (m:=m) (n:=n) j))
 have eq:sylvester (f.comp (C a*X)) (g.comp (C a*X)) m n*cdiag=
   rdiag*sylvester f g m n:=by
  apply Matrix.ext
  intro i j
  dsimp only[rdiag,cdiag]
  rw[Matrix.mul_diagonal,Matrix.diagonal_mul]
  induction j using Fin.addCases with
  | left j=>
   simp only[colDegree,sylvester,Matrix.of_apply,Fin.addCases_left,comp_C_mul_X_coeff]
   split_ifs with h
   ·have e:(i.val-j.val)+j.val=i.val:=Nat.sub_add_cancel h.1
    rw[mul_assoc,←pow_add,e,mul_comm]
   ·simp
  | right j=>
   simp only[colDegree,sylvester,Matrix.of_apply,Fin.addCases_right,comp_C_mul_X_coeff]
   split_ifs with h
   ·have e:(i.val-j.val)+j.val=i.val:=Nat.sub_add_cancel h.1
    rw[mul_assoc,←pow_add,e,mul_comm]
   ·simp
 have d:=congrArg Matrix.det eq
 rw[Matrix.det_mul,Matrix.det_mul] at d
 unfold rdiag cdiag at d
 rw[Matrix.det_diagonal,Matrix.det_diagonal,prod_pow_over,prod_pow_over,row_col_difference,pow_add] at d
 change resultant (f.comp (C a*X)) (g.comp (C a*X)) m n*
  a^(∑ j:Fin (m+n),colDegree (m:=m) (n:=n) j)=
   a^(∑ j:Fin (m+n),colDegree (m:=m) (n:=n) j)*a^(m*n)*resultant f g m n at d
 rw[mul_assoc] at d
 conv_lhs at d=> rw[mul_comm]
 exact mul_left_cancel₀ (pow_ne_zero _ an) d
section Original
variable {K:Type*} [Field K] [CharP K 2]
theorem corrected_resultant (f h:BiPoly K) (hd:h.natDegree≤4):
  resultant h (corrected f h) 4 5=(X:K[X])^4*resultant h f 4 5:=by
 unfold corrected
 rw[mul_comm X h,resultant_add_mul_right _ _ _ _ _ (by simp) hd,resultant_C_mul_right]
theorem regular_opening_resultant (f h V W:BiPoly K) (hd:h.natDegree≤4)
  (hv:blow h=C (X:K[X])^3*V)
  (hw:blow (corrected f h)=C (X:K[X])^5*W):
  (X:K[X])^11*resultant V W 4 5=resultant h f 4 5:=by
 have r:resultant (blow h) (blow (corrected f h)) 4 5=
   (X:K[X])^(4*5)*resultant h (corrected f h) 4 5:=
  resultant_scale_variable h (corrected f h) 4 5 X X_ne_zero
 rw[hv,hw,←C_pow,←C_pow,resultant_C_mul_left,resultant_C_mul_right,corrected_resultant f h hd] at r
 simp only[←pow_mul,←mul_assoc,←pow_add] at r
 have l:(5*4+3*5:ℕ)=24+11:=by decide
 have rr:(4*5+4:ℕ)=24:=by decide
 have eq:(X:K[X])^24*(X^11*resultant V W 4 5)=X^24*resultant h f 4 5:=by
  simpa only [l,rr,pow_add,mul_assoc] using r
 exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) eq
end Original
end
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end
section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6401ContactKerD
open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)
open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Mirror51
open B6407Prefix Grove
local notation (priority := high) "X" => Polynomial.X
local notation "ξ" => (φ (X:K[X]))
section
omit [CharP K 2] in
theorem xin:(φ (X:K[X]))≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr X_ne_zero
def recP (K:Type) [Field K]:K[X]→+*FractionRing K[X]:=
 eval₂RingHom ((algebraMap K[X] _).comp C) ((algebraMap K[X] _) X)⁻¹
omit [CharP K 2] in
theorem invRefl (p:K[X]) {n:ℕ} (pc:p.natDegree≤ n):
  φ (reflect n p)=ξ^n*recP K p:=by
 let _:Invertible ξ:=invertibleOfNonzero xin
 have cap:(reflect n p).natDegree≤ n:=natDegree_reflect_le.trans (max_le le_rfl pc)
 have e:=eval₂_reflect_mul_pow ((φ).comp (C:K→+*K[X])) ξ n (reflect n p) cap
 have eq:eval₂RingHom ((φ).comp (C:K→+*K[X])) ξ=φ:=by
  apply ringHom_ext<;>simp
 rw[reflect_reflect,invOf_eq_inv] at e
 change _*ξ^n=eval₂RingHom ((φ).comp C) ξ (reflect n p) at e
 rw[eq,mul_comm] at e
 exact e.symm
omit [CharP K 2] in
theorem recInj:Function.Injective (recP K):=by
 intro a b eq
 have f:=invRefl (a-b) le_rfl
 rw[map_sub,eq,sub_self,mul_zero] at f
 exact sub_eq_zero.mp (reflect_eq_zero_iff.mp
  (IsFractionRing.injective K[X] E (f.trans (map_zero φ).symm)))
def rev (K:Type) [Field K]:FractionRing K[X]→+*FractionRing K[X]:=
 IsFractionRing.lift (g:=recP K) recInj
omit [CharP K 2] in
theorem revMap (p:K[X]):rev K (φ p)=recP K p:=
 IsFractionRing.lift_algebraMap (K:=FractionRing K[X]) (g:=recP K) recInj p
omit [CharP K 2] in
theorem revC (x:K):rev K (φ (C x))=φ (C x):=by
 rw[revMap,recP,coe_eval₂RingHom,eval₂_C];rfl
omit [CharP K 2] in
theorem revX:rev K ξ=ξ⁻¹:=by
 rw[revMap,recP,coe_eval₂RingHom,eval₂_X]
end
section
local notation "ρ" => rev K
include N in
theorem dx:d.d1 ξ=1∧d.d2 ξ=0:=by
 rw[N.map1,N.map2,hasseDeriv_one,derivative_X,hasseDeriv_X 2 (by decide),map_zero,map_one]
 trivial
include N in
theorem invdx:d.d1 (ξ⁻¹)=(ξ⁻¹)^2∧d.d2 (ξ⁻¹)=(ξ⁻¹)^3:=by
 obtain ⟨a,b⟩:=dx N
 have n:ξ≠0:=xin
 have z:d.d1 1=0∧d.d2 1=0:=by
  simpa only [map_one,one_pow,mul_zero] using And.intro (d.sq1 1) ((d.pow4 1).2.1)
 have f:=congrArg d.d1 (mul_inv_cancel₀ n)
 have g:=congrArg d.d2 (mul_inv_cancel₀ n)
 rw[d.m1,a,one_mul,z.1] at f
 have e:d.d1 (ξ⁻¹)=(ξ⁻¹)^2:=by
  have e:=(add_eq_zero_iff_eq_neg.mp f).trans (CharTwo.neg_eq _)
  apply mul_left_cancel₀ n
  rw[sq,←mul_assoc,mul_inv_cancel₀ n,one_mul,e]
 rw[d.m2,a,b,zero_mul,add_zero,one_mul,e,z.2] at g
 refine ⟨e,mul_left_cancel₀ n ?_⟩
 rw[pow_succ',←mul_assoc,mul_inv_cancel₀ n,one_mul]
 exact (add_eq_zero_iff_eq_neg.mp g).trans (CharTwo.neg_eq _)
include N in
theorem revPoly (p:K[X]):
  d.d1 (ρ (φ p))=(ξ⁻¹)^2*ρ (d.d1 (φ p)) ∧
  d.d2 (ρ (φ p))=(ξ⁻¹)^4*ρ (d.d2 (φ p))+(ξ⁻¹)^3*ρ (d.d1 (φ p)):=by
 induction p using Polynomial.induction_on with
 | C a=>
   simp only[revC,N.map1,N.map2,hasseDeriv_C 1 _ (by decide),hasseDeriv_C 2 _ (by decide),
    map_zero,mul_zero,add_zero,and_self]
 | add p q hp hq=>
   simp only[map_add,hp.1,hp.2,hq.1,hq.2]
   constructor<;>ring
 | monomial n a h=>
   rw[pow_succ,←mul_assoc]
   generalize hb:C a*X^n=P at h ⊢
   obtain ⟨u,v⟩:=dx N
   obtain ⟨l,r⟩:=invdx N
   simp only[map_mul,map_add,revX,d.m1,d.m2,l,r,h.1,h.2,u,v,map_one,map_zero]
   constructor<;>ring
end
section
local notation "ρ" => rev K
include N in
theorem revRat (y:E):
  d.d1 (ρ y)=(ξ⁻¹)^2*ρ (d.d1 y) ∧
  d.d2 (ρ y)=(ξ⁻¹)^4*ρ (d.d2 y)+(ξ⁻¹)^3*ρ (d.d1 y):=by
  obtain ⟨p,q,hq,ey⟩:=IsFractionRing.div_surjective K[X] y
  have qn:φ q≠0:=(_root_.map_ne_zero_iff φ (IsFractionRing.injective K[X] E)).mpr
   (nonZeroDivisors.ne_zero hq)
  have n:ρ (φ q)≠0:=(_root_.map_ne_zero _).mpr qn
  have e:φ (q^3*p)=(φ q)^4*y:=by
   rw[←ey,map_mul,map_pow]
   field_simp
  have b:=revPoly N (q^3*p)
  have f (a x:E):d.d1 (a^4*x)=a^4*d.d1 x:=by rw[d.m1,(d.pow4 _).1,zero_mul,add_zero]
  have g (a x:E):d.d2 (a^4*x)=a^4*d.d2 x:=by
   rw[d.m2,(d.pow4 _).1,(d.pow4 _).2.1,zero_mul,zero_mul,add_zero,add_zero]
  simp only[e,f,g,map_mul,map_pow] at b
  constructor<;>apply mul_left_cancel₀ (pow_ne_zero 4 n)
  ·exact b.1.trans (by ring)
  ·exact b.2.trans (by ring)
include N in
theorem euler (n:ℕ) (y:E):
  ξ*d.d1 (ξ^n*ρ y)=ξ^n*((n:E)*ρ y+ξ⁻¹*ρ (d.d1 y)):=by
  have x:ξ≠0:=xin
  have b:ξ*d.d1 (ξ^n)=(n:E)*ξ^n:=by
   induction n with
   | zero=>simpa using d.sq1 (1:E)
   | succ n ih=>
    rw[pow_succ,d.m1,(dx N).1,Nat.cast_succ];linear_combination ξ*ih
  rw[d.m1,(revRat N y).1,mul_add,←mul_assoc ξ (d.d1 (ξ^n)),b]
  field_simp
  <;> ring
include N in
theorem euler2 (n:ℕ) (y:E) (dy:d.d1 y=0):
  ξ^2*d.d2 (ξ^(2*n)*ρ y)=
   ξ^(2*n)*((n:E)^2*ρ y+(ξ⁻¹)^2*ρ (d.d2 y)):=by
  have x:ξ≠0:=xin
  have b:ξ*d.d1 (ξ^n)=(n:E)*ξ^n:=by
   have k:d.d1 1=0:=by simpa using d.sq1 (1:E)
   simpa only [k,map_one,map_zero,mul_zero,add_zero,mul_one,one_mul,mul_comm (ξ^n)] using euler N n 1
  rw[mul_comm (2:ℕ) n,pow_mul,d.m2,d.sq1,d.sq2,(revRat N y).2,dy,map_zero,zero_mul,add_zero,
   mul_zero,add_zero]
  field_simp
  <;> linear_combination ξ^2*ρ y*congrArg (fun z=>z^2) b
end
section
local notation "ρ" => rev K
section
def revTag (w:ℕ) (y:E):=ξ^w*ρ y
omit [CharP K 2] in
theorem revChart {w t:ℕ} (p:BiPoly K) (y:E) (cap:WeightedCap w t p):
  V(revTag w y) (infinityChart w t p)=ξ^t*ρ (V(y) p):=by
  change eval₂ φ _ _ =_ *ρ (eval₂ φ _ _)
  rw[(infinityChart w t p).eval₂_eq_sum_range' φ (by have a:=infinity_ordinate w t p;omega:
   (infinityChart w t p).natDegree< p.natDegree+1),p.eval₂_eq_sum_range,
   map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw[infinity_coeff]
  by_cases e:p.coeff i=0
  ·simp[e,reflect_zero]
  have b:=cap i e
  rw[invRefl _ (by omega),map_mul,map_pow,revMap,revTag,mul_pow,←pow_mul,
    show ξ^t=ξ^(t-i*w)*ξ^(w*i) by rw[←pow_add,mul_comm w,Nat.sub_add_cancel (by omega)]]
  ring
structure View (w t:ℕ) (h f h' f':BiPoly K):Prop where
 pos:2≤ t
 even:Even (t+w)
 hc:WeightedCap w t h
 fc:WeightedCap w (t+w-1) f
 he:h'=infinityChart w t h
 fe:C X*f'=infinityChart w (t+w-1) f+C (C (w:K))*X*h'
 pl:Plane51 h f
 pl':Plane51 h' f'
namespace View
variable {w t:ℕ} {h' f':BiPoly K} (v:View w t h f h' f')
include v in
theorem hEq (y:E):V(revTag w y) h'=ξ^t*ρ (V(y) h):=by
  rw[v.he,revChart h y v.hc]
include v in
theorem fEq (y:E):ξ*V(revTag w y) f'=
  ξ^t*ξ^w*ξ⁻¹*ρ (V(y) f)+(w:E)*revTag w y*V(revTag w y) h':=by
  conv_lhs=> rw[←evC (revTag w y),←map_mul,v.fe,map_add,map_mul,map_mul,evC,evX,revChart f y v.fc]
  have n:ξ≠0:=xin
  rw[map_natCast,map_natCast]
  rw[show ξ^t*ξ^w*ξ⁻¹=ξ^(t+w-1) by
   rw[←pow_add,show ξ^(t+w)=ξ^(t+w-1)*ξ by rw[←pow_succ,Nat.sub_add_cancel (by have:=v.pos;omega)],
    mul_assoc,mul_inv_cancel₀ n,mul_one]]
end View
end
namespace View
variable {w t:ℕ} {h' f':BiPoly K} (v:View w t h f h' f')
include N v in
theorem dir (y:E) (dy:V(y) f=V(y) h*d.d1 y):
  V(revTag w y) f'=V(revTag w y) h'*d.d1 (revTag w y):=by
  apply mul_left_cancel₀ (xin (K:=K))
  rw[v.fEq,dy,map_mul,mul_left_comm ξ (V(revTag w y) h'),v.hEq]
  unfold revTag
  rw[euler N];ring
include N v in
theorem dh (y:E):
  ξ*V(revTag w y) (dXBi h')=
  ξ^t*((w:E)*ρ (V(y) h)+ξ⁻¹*ρ (V(y) (dXBi h))):=by
  have b:=(chain N y h).1
  have a:=(chain N (revTag w y) h').1
  simp only[v.pl.hy,v.pl'.hy,map_zero,mul_zero,add_zero] at a b
  have c:(t:E)=(w:E):=by
   obtain ⟨i,eq⟩:=v.even
   have k:(t:E)+(w:E)=0:=by rw[←Nat.cast_add,eq,Nat.cast_add,CharTwo.add_self_eq_zero]
   exact (add_eq_zero_iff_eq_neg.mp k).trans (CharTwo.neg_eq _)
  rw[←a,v.hEq,euler N,b,c]
include N v in
theorem rVal (y:E):
  V(revTag w y) (R51 h' f')=ξ^(t+w)*ρ (V(y) (R51 h f)):=by
  simp only[R51,map_add,map_mul,evC,evX,revX]
  rw[mul_add,mul_left_comm ξ (revTag w y),v.fEq,v.dh N,v.hEq]
  unfold revTag
  rw[pow_add]
  linear_combination ξ^t*ξ^w*(w:E)*ρ y*ρ (V(y) h)*CharTwo.two_eq_zero (R:=E)
include N in
theorem hess (p:Plane51 h f) (y:E) (dy:V(y) f=V(y) h*d.d1 y):
  value51 h f d y=d.d2 ((V(y) h)^2*V(y) (R51 h f)):=by
  have b:=(chain N y h).1
  rw[p.hy,map_zero,mul_zero,add_zero] at b
  rw[evSecond N p y dy,d.m2,d.sq1,d.sq2,b,zero_mul,add_zero]
end View
section
def shaft (w t:ℕ) (h:BiPoly K):=
 (C (C (((3*t+w)/2:ℕ):K))*h)^2
namespace View
variable {w t:ℕ} {h' f':BiPoly K} (v:View w t h f h' f')
include N v in
theorem vVal (y:E) (dy:V(y) f=V(y) h*d.d1 y):
  ξ^2*value51 h' f' d (revTag w y)+
  V(revTag w y) (shaft w t h')*V(revTag w y) (R51 h' f')=
   ξ^(3*t+w-2)*ρ (value51 h f d y):=by
  let a:=V(y) h^2*V(y) (R51 h f)
  let k:=(3*t+w)/2
  have e:3*t+w=2*k:=by
   obtain ⟨i,eq⟩:=v.even
   unfold k;omega
  have da:d.d1 a=0:=by
   unfold a;rw[d.m1,d.sq1,evFirst N v.pl y dy,mul_zero,zero_mul,add_zero]
  have b:=euler2 N k a da
  rw[←e] at b
  have u:V(revTag w y) h'^2*V(revTag w y) (R51 h' f')= ξ^(3*t+w)*ρ a:=by
   rw[v.hEq,v.rVal N]
   unfold a
   rw[map_mul,map_pow,pow_add,pow_add,show 3*t=t*3 by ring,pow_mul];ring
  have s:V(revTag w y) (shaft w t h')*V(revTag w y) (R51 h' f')=
   ξ^(3*t+w)*(k:E)^2*ρ a:=by
   rw[shaft,map_pow,map_mul,evC,map_natCast,map_natCast,mul_pow,mul_assoc,u]
   unfold k;ring
  have x:ξ≠0:=xin
  have c:ξ^(3*t+w)*(ξ⁻¹)^2=ξ^(3*t+w-2):=by
   rw[show ξ^(3*t+w)=ξ^(3*t+w-2)*ξ^2 by
     rw[←pow_add,Nat.sub_add_cancel (by have:=v.pos;omega)],
    mul_assoc,←mul_pow,mul_inv_cancel₀ x,one_pow,mul_one]
  rw[hess N v.pl' _ (v.dir N y dy),hess N v.pl _ dy,u,b,s,←c]
  change _=ξ^(3*t+w)*(ξ⁻¹)^2*ρ (d.d2 a)
  linear_combination ξ^(3*t+w)*(k:E)^2*ρ a*CharTwo.two_eq_zero (R:=E)
end View
end
section
open Move51
section
structure Span (q:Layout) (w H b z δ:ℕ):Prop where
 wt:2≤ H
 me:q.M=70
 de:q.D=b+z
 ws:q.ws=w+b+2*z
 wr:q.R=q.ws+(H+δ+4*z)
 wv:q.W=q.ws+3*(H+δ+4*z)-2
 bw:b≤ w
 even:Even (H+δ+w)
def jWt (w H δ:ℕ):=3*(H+δ)+w-2
def kWt (w H δ:ℕ):=H+δ+w
def full (q:Layout) (z:ℕ):=2*q.L+12*q.D-2*q.M*z
def bill (q:Layout) (w H z δ:ℕ) (j:Fin 3) (k:Fin 2):=
  full q z-4*j.val*jWt w H δ-k.val*kWt w H δ
namespace Span
variable {q:Layout} {w H b z δ:ℕ} (a:Span q w H b z δ)
include a in
theorem allowance (j:Fin 3) (k:Fin 2):
  2*q.P j k+2*(q.M-24*j.val-2*k.val)*b+
   4*j.val*jWt w H δ+k.val*kWt w H δ+2*q.M*z≤2*q.L+12*q.D:=by
  have p:=q.pay j k
  have n:=q.den j k
  have m₀:24*j.val≤ q.M:=by omega
  have m₁:2*k.val≤ q.M-24*j.val:=by omega
  obtain ⟨wt,me,de,ws,wr,wv,bw,ev⟩:=a
  rw[de,wr,wv,ws] at p
  rw[de,jWt,kWt]
  have d:2≤ w+b+2*z+3*(H+δ+4*z):=by omega
  have e:2≤3*(H+δ)+w:=by omega
  zify [d,e,m₀,m₁] at p ⊢
  nlinarith only[p,Int.natCast_nonneg (j.val*z),Int.natCast_nonneg (k.val*z)]
include a in
theorem caps (j:Fin 3) (k:Fin 2):
  bill q w H z δ j k+4*j.val*jWt w H δ+k.val*kWt w H δ=full q z ∧
  2*q.P j k+2*(q.M-24*j.val-2*k.val)*b≤ bill q w H z δ j k ∧
  full q z+2*q.M*z=2*q.L+12*q.D ∧
  Even (bill q w H z δ j k):=by
  have e:=a.allowance j k
  have ei:Even (4*j.val*jWt w H δ):=by
   apply Even.mul_left
   have t:=Nat.even_iff.mp a.even
   rw[Nat.even_iff,jWt];have:=a.wt;omega
  have ek:Even (k.val*kWt w H δ):=Even.mul_left a.even _
  have ez:Even (2*q.M*z):=by rw[mul_assoc];exact even_two_mul _
  unfold bill full
  rw[Nat.even_iff] at ei ek ez ⊢
  omega
end Span
end
section
omit [CharP K 2] in
theorem turnLinear (w t:ℕ): ∃F:BiPoly K→ₗ[K] BiPoly K,∀a,F a=infinityChart w t a:=by
  refine ⟨{ toFun:=infinityChart w t,map_add':=?_,map_smul':=?_},fun a=>rfl⟩
  ·intro a b;apply Polynomial.ext;intro i
   rw[infinity_coeff,coeff_add,coeff_add,infinity_coeff,infinity_coeff,reflect_add]
  ·intro c a;rw[RingHom.id_apply,Move51.mulScalar,Move51.mulScalar]
   apply Polynomial.ext;intro i
   rw[infinity_coeff,coeff_C_mul,coeff_C_mul,infinity_coeff,reflect_C_mul]
theorem oddCoeff {R:Type} [CommRing R] [CharP R 2] (a:R[X]) (da:a.derivative=0) (i:ℕ)
  (e:i%2=1):a.coeff i=0:=by
  have h:=congrArg (·.coeff (i-1)) da
  rw[coeff_derivative,←Nat.cast_succ,show Nat.succ (i-1)=i by omega,CharTwo.natCast_eq_mod,
    e,Nat.cast_one,mul_one,coeff_zero,show i-1+1=i by omega] at h
  exact h
theorem evenFlat {R:Type} [CommRing R] [CharP R 2] (a:R[X])
  (odd:∀i:ℕ,i%2=1→ a.coeff i=0):a.derivative=0:=by
  apply Polynomial.ext;intro i
  rw[coeff_derivative,←Nat.cast_succ,CharTwo.natCast_eq_mod,coeff_zero]
  rcases (show i.succ%2=0∨i.succ%2=1 by omega) with u|u
  ·rw[u,Nat.cast_zero,mul_zero]
  rw[odd _ u,zero_mul]
theorem revFlat {w t:ℕ} (a:BiPoly K) (da:dXBi a=0) (ad:a.derivative=0)
  (te:Even t):
  dXBi (infinityChart w t a)=0∧(infinityChart w t a).derivative=0:=by
  have y (i:ℕ) (e:i%2=1):(infinityChart w t a).coeff i=0:=by
   rw[infinity_coeff,oddCoeff a ad _ e,reflect_zero]
  refine ⟨?_,evenFlat _ y⟩
  apply Polynomial.ext;intro i
  rw[coeff_dXBi,coeff_zero]
  by_cases ei:i%2=1
  ·rw[y i ei,map_zero]
  rw[infinity_coeff]
  have d:=(congrArg (·.coeff i) da)
  rw[coeff_dXBi,coeff_zero] at d
  apply evenFlat
  intro j hj
  rw[coeff_reflect]
  apply oddCoeff _ d
  rw[Nat.even_iff] at te
  have p:(i*w)%2=0:=by rw[Nat.mul_mod,show i%2=0 by omega,zero_mul,Nat.zero_mod]
  rcases le_or_gt j (t-i*w) with u|u
  ·rw[revAt_le u];omega
  rw[revAt_eq_self_of_lt u];omega
end
section
omit [CharP K 2] in
theorem capAdd {w t:ℕ} (a:WeightedCap w t A) (b:WeightedCap w t B):
  WeightedCap w t (A+B):=by
  intro i h
  rw[coeff_add] at h ⊢
  by_cases e:A.coeff i=0
  ·rw[e,zero_add] at h ⊢;exact b i h
  by_cases f:B.coeff i=0
  ·rw[f,add_zero];exact a i e
  have:=a i e;have:=b i f;have:=natDegree_add_le (A.coeff i) (B.coeff i);omega
omit [CharP K 2] in
theorem capSum {w t:ℕ} {I:Type} (s:Finset I) (P:I→ BiPoly K) (h:∀i∈s,WeightedCap w t (P i)):
  WeightedCap w t (∑i∈s,P i):=by
 induction s using Finset.induction_on with
 | empty=>intro j hj;simp at hj
 | @insert i s hi ih=>
  rw[Finset.sum_insert hi]
  exact capAdd (h i (Finset.mem_insert_self _ _))
   (ih fun l hl=>h l (Finset.mem_insert_of_mem hl))
omit [CharP K 2] in
theorem capTurn {w t b P n m:ℕ} {r μ:K[X]} (md:μ.natDegree≤ w) (rd:r.natDegree≤ b)
  (bw:b≤ w) (nm:n≤ m)
  (ad:∀l≤ n,(A.coeff (2*l)).natDegree+2*l*(w-b)≤2*P)
  (limit:2*P+2*m*b≤ t):
  WeightedCap w t (turn r μ n m A):=by
  apply capSum
  intro l hl i ci
  have le:l≤ n:=Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  have lm:=le.trans nm
  rw[←map_mul,coeff_C_mul,coeff_X_add_C_pow] at ci ⊢
  have li:i≤2*l:=by
   by_contra! h
   rw[Nat.choose_eq_zero_of_lt h,Nat.cast_zero,mul_zero,mul_zero] at ci
   contradiction
  apply (Nat.add_le_add_right natDegree_mul_le _).trans
  have a:=natDegree_mul_le (p:=A.coeff (2*l)) (q:=r^(2*(m-l)))
  have c:=natDegree_mul_le (p:=μ^(2*l-i)) (q:=((2*l).choose i:K[X]))
  rw[natDegree_pow] at a c
  have dz:(((2*l).choose i:K[X])).natDegree=0:=by
   rw[←map_natCast (C:K→+*K[X]),natDegree_C]
  rw[dz,add_zero] at c
  have h:=ad l le
  have wr:=Nat.mul_le_mul_left (2*(m-l)) rd
  have wm:=Nat.mul_le_mul_left (2*l-i) md
  zify [li,lm,bw] at a c h wr wm limit ⊢
  linear_combination a+c+h+wr+wm+limit
namespace Span
variable {q:Layout} {w H b z δ:ℕ} (a:Span q w H b z δ)
include a in
theorem cap (j:Fin 3) (k:Fin 2) (u:q.space K) {r μ:K[X]}
  (md:μ.natDegree≤ w) (rd:r.natDegree≤ b):
  WeightedCap w (bill q w H z δ j k) (q.pol r μ j k u):=by
  refine capTurn (A:=q.base j k u) (n:=q.n j k) md rd a.bw (by have:=q.den j k;omega) ?_ (a.caps j k).2.1
  intro l hl
  let f:Fin (q.n j k+1):=⟨l,Nat.lt_succ_of_le hl⟩
  have e:(q.base j k u).coeff (2*l)=stream (u j k f):=stream_coeff _ f
  rw[e]
  have d:=stream_deg (u j k f)
  have b1:=q.fit j k
  have b2:=Nat.mul_le_mul_right (q.ws-2*q.D) hl
  have u:q.ws-2*q.D=w-b:=by rw[a.ws,a.de];omega
  change _≤2*(q.P j k+1-l*(q.ws-2*q.D)-1) at d
  rw[u] at b1 b2
  conv_rhs at d=>rw[u]
  rw[mul_assoc 2]
  omega
end Span
end
section
def core (q:Layout) (w H z δ:ℕ) (r m:K[X]):Box K (q.space K):=
  fun j k=>(turnLinear w (bill q w H z δ j k)).choose.comp (q.pol r m j k)
def amplify (F:Box K M):Box K M:=
  fun j k=>scale ((C (X^(4*j.val)))^2) (F j k)
def upper (q:Layout) (w H z δ:ℕ) (r m:K[X]) (h f:BiPoly K):Box K (q.space K):=
  amplify (tilt (core q w H z δ r m) (shaft w (H+δ) h) (R51 h f))
variable {q:Layout} {w H b z δ:ℕ}
theorem Span.pure [IsAlgClosed K] (a:Span q w H b z δ) (r m:K[X]) (h f:BiPoly K):
  smooth (upper q w H z δ r m h f):=by
  have p:smooth (core q w H z δ r m):=by
   intro j k u
   have c:=q.clean r m j k u
   have cl:=revFlat (w:=w) _ c.1 c.2 (a.caps j k).2.2.2
   rw[core,LinearMap.comp_apply,(turnLinear w (bill q w H z δ j k)).choose_spec]
   exact square_of_flat root51 _ cl.2 cl.1
  have e:=p.tilt (R51 h f) (A:=shaft w (H+δ) h) ⟨_,rfl⟩
  intro j k;exact (e j k).scale ⟨_,rfl⟩
omit [CharP K 2] [FiniteDimensional K M] in
theorem amplify_val (F:Box K M) (u:M) (y R z:E) (i:Fin 2):
  vals (amplify F) u y R z i=ξ^(8*i.val)*vals F u y R (ξ^2*z) i:=by
  have e (j:Fin 3):row (amplify F) u y R j=(ξ^(4*j.val))^2*row F u y R j:=by
   simp only[row,amplify,scale_apply,map_mul,map_pow,evC];ring
  rw[vals,vals]
  simp only[e]
  fin_cases i
  ·simp only[Fin.zero_eta,Fin.val_zero,Matrix.cons_val_zero,mul_zero,pow_zero,one_mul];norm_num;ring
  ·simp only[Fin.mk_one,Fin.val_one,Matrix.cons_val_one,Matrix.cons_val_zero,mul_one];ring
theorem Span.read (a:Span q w H b z δ) {r m:K[X]} (md:m.natDegree≤ w) (rd:r.natDegree≤ b)
  (u:q.space K) (j:Fin 3) (k:Fin 2) (y:E):
  V(revTag w y) (core q w H z δ r m j k u)=
   ξ^(bill q w H z δ j k)*ρ (V(y) (q.pol r m j k u)):=by
  rw[core,LinearMap.comp_apply,(turnLinear w (bill q w H z δ j k)).choose_spec]
  exact revChart _ _ (a.cap j k u md rd)
