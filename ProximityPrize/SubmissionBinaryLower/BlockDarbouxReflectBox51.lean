import ProximityPrize.SubmissionBinaryLower.GroupOfPrefixFlatten6407
import Mathlib.Algebra.Polynomial.Reverse
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.Ew
section
open Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 1900000
variable {K:Type*} [Field K] [CharP K 2]
private lemma diV {A B:Type*} (f:A->List B) (g:B->ℕ) (l:List A):
  ((l.flatMap f).map g).sum=(l.map (fun a=> ((f a).map g).sum)).sum:=by
 induction l with
 | nil=> rfl
 | cons x xs ih=> simp[List.flatMap_cons,List.map_append,List.sum_append,ih]
private lemma mnE {h:ℕ} (t:TJ K[X] h):
  (t.entries.map (fun e=> if e.1.length=1 then e.2 else 0)).sum=t.mass:=by
 cases h with
 | zero=> simp[TJ.entries,TJ.mass]
 | succ h=>
  simp only[TJ.entries,TJ.mass,List.map_cons,List.sum_cons,List.length_cons,List.length_nil,
   Nat.zero_add,if_true,diV]
  suffices g:(t.2.2.map (fun a=>
    ((a.entries.map fun e=> (t.1.eval 0::e.1,e.2)).map
     (fun e=> if e.1.length=1 then e.2 else 0)).sum)).sum=0 by
     exact(congrArg (t.2.1 + ·) g).trans (Nat.add_zero _)
  have z (c:TJ K[X] h):
    ((c.entries.map fun e=> (t.1.eval 0::e.1,e.2)).map
     (fun e=> if e.1.length=1 then e.2 else 0)).sum=0:=by
   rw[List.map_map]
   have e:(c.entries.map
     ((fun e:Event K=> if e.1.length=1 then e.2 else 0) ∘
      fun e=> (t.1.eval 0::e.1,e.2)))=c.entries.map (fun _=> 0):=by
    apply List.map_congr_left
    intro e b
    have d:=TJ.cN9 c e b
    have l:0< e.1.length:=List.length_pos_iff.mpr d
    change (if e.1.length+1=1 then e.2 else 0)=0
    rw[if_neg (by omega)]
   rw[e]
   simp
  simp only[List.map_map] at z
  simp[z]
lemma TJ.ieb {h:ℕ} (t:TJ K[X] h)
  (d:t.admissible (evalRingHom 0:K[X]→+*K)):
  (t.entries.map (fun e=> if e.1.length=2 then e.2 else 0)).sum≤ t.mass:=by
 cases h with
 | zero=> simp[TJ.entries,TJ.mass]
 | succ h=>
  simp only[TJ.entries,TJ.mass,List.map_cons,List.sum_cons,List.length_cons,List.length_nil,
   Nat.zero_add,show (1:ℕ)≠2 by decide,if_false,zero_add,diV]
  have e:(t.2.2.map (fun a=>
    ((a.entries.map fun e=> (t.1.eval 0::e.1,e.2)).map
     (fun e=> if e.1.length=2 then e.2 else 0)).sum))=t.2.2.map TJ.mass:=by
   apply List.map_congr_left
   intro c _
   rw[List.map_map]
   have f:((fun e:Event K=> if e.1.length=2 then e.2 else 0) ∘
     (fun e:Event K=> (t.1.eval 0::e.1,e.2)))=
     (fun e:Event K=> if e.1.length=1 then e.2 else 0):=by
    funext e
    change (if e.1.length+1=2 then e.2 else 0)=_
    have b:e.1.length+1=2↔e.1.length=1:=by omega
    simp[b]
   rw[f]
   exact mnE c
  rw[e]
  exact d.2.1
lemma TJ.elv {h:ℕ} (t:TJ K[X] h)
  (d:t.admissible (evalRingHom 0:K[X]→+*K)):
  ∀ e∈t.entries,e.2≤ t.mass:=by
 induction h with
 | zero=>
  intro e b
  change e∈[([t.1.eval 0],t.2)] at b
  obtain rfl:=List.mem_singleton.mp b
  exact le_rfl
 | succ h ih=>
  intro e b
  change e∈_::_ at b
  rcases List.mem_cons.mp b with rfl | b
  ·exact le_rfl
  ·obtain⟨c,f,g⟩:=List.mem_flatMap.mp b
   obtain⟨v,j,rfl⟩:=List.mem_map.mp g
   have a:c.mass≤(t.2.2.map TJ.mass).sum:=by
    apply List.le_sum_of_mem
    exact List.mem_map.mpr ⟨c,f,rfl⟩
   exact(ih c (d.2.2.2 _ f) v j).trans (a.trans d.2.1)
end
section
open Polynomial ubi NQ
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
variable {K:Type*} [Field K] [CharP K 2]
noncomputable def aOY (L:List (Event K)):ℕ:=(L.map (fun e=> e.2^2)).sum
noncomputable def aAQ (L:List (Event K)) (P:K[X]):ℕ:=
 (L.map (fun e=> if aiG e.1 P then e.2 else 0)).sum
private lemma cMk {A B:Type*} (L:List A) (f:A->List B) (g:B->ℕ):
  ((L.flatMap f).map g).sum=(L.map (fun a=> ((f a).map g).sum)).sum:=by
 induction L with
 | nil=> rfl
 | cons x xs ih=> simp[List.flatMap_cons,List.map_append,List.sum_append,ih]
structure fHU (B:ℕ) (p q:BiPoly K) (d e:ℕ) where
 events:List (Event K)
 distinct:events.Pairwise (fun x y=> x.1≠y.1)
 positive: ∀ x∈events,0< x.2
 nonemptyKey: ∀ x∈events,x.1≠[]
 spend:(Polynomial.X:K[X])^(aOY events)∣resultant p q d e
 aQc: ∀ s:K[X],p.eval s≠0->ulg p q s≤ B →
  aAQ events s=ulg p q s
 weightUpper: ∀ j∈events,j.2≤ max d e
lemma egp [Infinite K] (B:ℕ) (p q:BiPoly K) (d e:ℕ)
  (r:0< d) (u:0< e) (z:p.natDegree≤ d) (C:q.natDegree≤ e)
  (A:p≠0) (D:q≠0) (h:residue p≠0\/residue q≠0):
  Nonempty (fHU B p q d e):=by
 obtain⟨o,g,n,f⟩:=uAup B p q d e r u z C A D h
 let E:=n.core
 let L:=E.trees.flatMap TJ.entries
 refine⟨⟨L,hKt E.trees E.admissible E.distinct,?_,?_,?_,?_,?_⟩⟩
 ·intro x b
  obtain⟨t,k,m⟩:=List.mem_flatMap.mp b
  exact t.dw5 (E.admissible t k) x m
 ·intro x b
  obtain⟨t,_,m⟩:=List.mem_flatMap.mp b
  exact t.cN9 x m
 ·unfold aOY
  rw[cMk]
  have l:(E.trees.map (fun t=> (t.entries.map (fun e=> e.2^2)).sum))=
    E.trees.map TJ.aCD:=by
   apply List.map_congr_left
   intro c _
   exact c.elp
  rw[l]
  exact f
 ·intro s G y
  unfold aAQ
  rw[cMk]
  have l:(E.trees.map (fun t=> (t.entries.map (fun e=> if aiG e.1 s then e.2 else 0)).sum))=
    E.trees.map (fun t=> t.acw s):=by
   apply List.map_congr_left
   intro c _
   exact c.emN s
  rw[l]
  exact E.earns s G y
 ·intro j w
  obtain⟨a,k,v⟩:=List.mem_flatMap.mp w
  have H:a.mass≤(E.trees.map TJ.mass).sum:=by
   apply List.le_sum_of_mem
   exact List.mem_map.mpr ⟨a,k,rfl⟩
  exact(a.elv (E.admissible a k) j v).trans
   (H.trans (E.mass.trans g))
lemma hOK (L:List (Event K)) (P U:K[X]) (y:K)
  (h:P=C y+Polynomial.X*U):
  aAQ (L.map (fun e=> (y::e.1,e.2))) P=aAQ L U:=by
 have b:P.eval 0=y:=by rw[h];simp
 have a:aSP P=U:=by
  have e:=cMa P
  rw[b] at e
  have z:(Polynomial.X:K[X])*aSP P=Polynomial.X*U:=
   add_left_cancel (e.symm.trans h)
  exact mul_left_cancel₀ X_ne_zero z
 unfold aAQ
 rw[List.map_map]
 apply congrArg List.sum
 apply List.map_congr_left
 intro e _
 simp[Function.comp_def,us6,b,a]
lemma lKS (L:List (Event K)) (P:K[X]) (y:K)
  (h:P.eval 0≠y):
  aAQ (L.map (fun e=> (y::e.1,e.2))) P=0:=by
 unfold aAQ
 rw[List.map_map]
 have k:((fun e:Event K=> if aiG e.1 P then e.2 else 0) ∘
   (fun e:Event K=> (y::e.1,e.2)))=fun _=> 0:=by
  funext e
  simp[Function.comp_def,us6,Ne.symm h]
 rw[k]
 simp
end
section
open Polynomial ubi ubw
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority:= high) "X" => Polynomial.X
section agc
variable {K:Type*} [Field K]
def amw (w W:ℕ) (Q:BiPoly K):Prop:=
 ∀ j,Q.coeff j≠0->(Q.coeff j).natDegree+j*w≤ W
noncomputable def aya (w W:ℕ) (Q:BiPoly K):BiPoly K:=
 ∑ j∈Finset.range (Q.natDegree+1),monomial j (reflect (W-j*w) (Q.coeff j))
lemma usI (w W:ℕ) (Q:BiPoly K) (j:ℕ):
  (aya w W Q).coeff j=reflect (W-j*w) (Q.coeff j):=by
 unfold aya
 simp only[finsetSum_coeff,coeff_monomial,Finsupp.single_apply]
 rw[Finset.sum_eq_single j]
 ·simp
 ·intro i _ c
  simp[c]
 ·intro a
  have b:Q.natDegree< j:=by
   by_contra! h
   exact a (Finset.mem_range.mpr (by omega))
  rw[coeff_eq_zero_of_natDegree_lt b,reflect_zero]
  simp
lemma uuZ (w W:ℕ) (Q:BiPoly K):
  (aya w W Q).natDegree≤ Q.natDegree:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro j a
 rw[usI,coeff_eq_zero_of_natDegree_lt a,reflect_zero]
private lemma mjk {I:Type*} (s:Finset I) (W:ℕ) (f:I->K[X]):
  reflect W (∑ i∈s,f i)=∑ i∈s,reflect W (f i):=by
 induction s using Finset.induction_on with
 | empty=> simp only[Finset.sum_empty,reflect_zero]
 | @insert a s h ih=>
  rw[Finset.sum_insert h,reflect_add,ih,Finset.sum_insert h]
private lemma mj1 (p:K[X]) (w n:ℕ) (a:p.natDegree≤ w):
  reflect (n*w) (p^n)=(reflect w p)^n:=by
 induction n with
 | zero=> simp[reflect_C]
 | succ n ih=>
  rw[Nat.succ_mul,pow_succ,reflect_mul _ _ (natDegree_pow_le_of_le _ a) a,ih,pow_succ]
private lemma eval_sum {R:Type*} [CommSemiring R] (Q:R[X]) (v:R) (s:ℕ)
  (h:Q.natDegree≤ s):Q.eval v=∑ j∈Finset.range (s+1),Q.coeff j*v^j:=by
 unfold Polynomial.eval
 simpa only[RingHom.id_apply] using
  Q.eval₂_eq_sum_range' (RingHom.id R) (Nat.lt_succ_of_le h) v
lemma ftj (w W:ℕ) (Q:BiPoly K) (P:K[X])
  (a:P.natDegree≤ w) (cap:amw w W Q):
  (aya w W Q).eval (reflect w P)=reflect W (Q.eval P):=by
 rw[eval_sum _ _ Q.natDegree (uuZ w W Q),eval_sum Q P Q.natDegree le_rfl,mjk]
 apply Finset.sum_congr rfl
 intro j _
 rw[usI]
 by_cases z:Q.coeff j=0
 ·simp[z,reflect_zero]
 have b:=cap j z
 conv_rhs=> rw[←show (W-j*w)+j*w=W by omega]
 rw[reflect_mul _ _ (by omega) (natDegree_pow_le_of_le _ a),mj1 _ _ _ a]
lemma u7G (w W:ℕ) (Q:BiPoly K) (P:K[X])
  (a:P.natDegree≤ w) (cap:amw w W Q):(Q.eval P).natDegree≤ W:=by
 rw[eval_sum Q P Q.natDegree le_rfl]
 apply natDegree_sum_le_of_forall_le
 intro j _
 by_cases e:Q.coeff j=0
 ·simp[e]
 exact natDegree_mul_le.trans ((Nat.add_le_add_left (natDegree_pow_le_of_le j a) _).trans (cap j e))
lemma uuo (P:K[X]) (W:ℕ) (f:P≠0) (j:P.natDegree≤ W):
  rootMultiplicity 0 (reflect W P)=W-P.natDegree:=by
 have g:reflect W P≠0:=fun e=> f (reflect_eq_zero_iff.mp e)
 have a:W-P.natDegree≤ rootMultiplicity 0 (reflect W P):=by
  apply(le_rootMultiplicity_iff g).mpr
  simp only[C_0,sub_zero]
  apply X_pow_dvd_iff.mpr
  intro i h
  rw[coeff_reflect,revAt_le (by omega)]
  exact coeff_eq_zero_of_natDegree_lt (by omega)
 have b:rootMultiplicity 0 (reflect W P)≤ W-P.natDegree:=by
  by_contra! d
  have c:=(le_rootMultiplicity_iff g).mp
   (show W-P.natDegree+1≤ rootMultiplicity 0 (reflect W P) by omega)
  simp only[C_0,sub_zero] at c
  have zero:=(X_pow_dvd_iff.mp c) (W-P.natDegree) (by omega)
  rw[coeff_reflect,revAt_le (by omega),show W-(W-P.natDegree)=P.natDegree by omega,
   coeff_natDegree] at zero
  exact leadingCoeff_ne_zero.mpr f zero
 exact Nat.le_antisymm b a
end agc
section Graph
variable {K:Type*} [Field K] [CharP K 2]
private lemma lpg (P:K[X]) (i:ℕ):
  (X*P.derivative).coeff i=P.coeff i*(i:K):=by
 cases i with
 | zero=> simp[coeff_X_mul]
 | succ j=>
  rw[mul_comm,coeff_mul_X,coeff_derivative]
  simp
lemma hIu (P:K[X]) (w:ℕ) (g:0< w) (d:P.natDegree≤ w):
  reflect (w-1) P.derivative=C (w:K)*reflect w P+X*(reflect w P).derivative:=by
 apply Polynomial.ext
 intro i
 rw[coeff_add,coeff_C_mul,lpg,coeff_reflect,coeff_reflect]
 by_cases f:i< w
 ·rw[revAt_le f.le,revAt_le (by omega:i≤ w-1),coeff_derivative]
  rw[show w-1-i+1=w-i by omega]
  have a:((((w-1-i):ℕ):K)+1)=(w:K)+(i:K):=by
   have e:w-1-i+1+i=w:=by omega
   have b:=congrArg (fun n:ℕ=> (n:K)) e
   push_cast at b
   linear_combination b-CharTwo.add_self_eq_zero (i:K)
  rw[a]
  ring
 ·rw[revAt_eq_self_of_lt (by omega:w-1 < i)]
  have h:=(natDegree_derivative_le P).trans (Nat.sub_le_sub_right d 1)
  rw[coeff_eq_zero_of_natDegree_lt (by omega:P.derivative.natDegree < i)]
  rcases eq_or_lt_of_le (Nat.le_of_not_gt f) with rfl|c
  ·linear_combination -(P.coeff (revAt w w))*CharTwo.add_self_eq_zero (w:K)
  ·rw[revAt_eq_self_of_lt c,coeff_eq_zero_of_natDegree_lt (d.trans_lt c)]
   simp
lemma lXK (w H:ℕ) (c:0< w) (f h:BiPoly K) (P:K[X])
  (a:P.natDegree≤ w) (g:amw w (H+(w-1)) f) (e:amw w H h)
  (b:f.eval P=h.eval P*P.derivative):
  let d:=reflect w P
  (aya w (H+(w-1)) f).eval d=
   (aya w H h).eval d*(C (w:K)*d+X*d.derivative):=by
 dsimp only
 rw[ftj _ _ f P a g,ftj _ _ h P a e,b,
  reflect_mul _ _ (u7G w H h P a e)
   ((natDegree_derivative_le P).trans (Nat.sub_le_sub_right a 1)),
  hIu P w c a]
end Graph
end
section
open Polynomial ubi NQ
open scoped Classical BigOperators
section
set_option maxHeartbeats 2000000
local notation (priority:= high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
lemma eeo (v w:BiPoly K) (u:K[X]) (b:v.eval u≠0) (i:ℕ):
  i≤ ulg v w u↔X^i∣v.eval u/\X^i∣w.eval u:=by
 have e (p:K[X]) (pn:p≠0):i≤ rootMultiplicity 0 p↔X^i∣p:=by
  simpa only[C_0,sub_zero] using (le_rootMultiplicity_iff (n:=i) (a:=0) pn)
 unfold ulg
 by_cases z:w.eval u=0
 ·simp[z,e _ b]
 ·rw[if_neg z,le_min_iff,e _ b,e _ z]
lemma mj9 (f h V W:BiPoly K) (P:K[X]) (x y:K)
  (m:P.eval x=y) (e:f.eval P=h.eval P*P.derivative)
  (o:h.eval P≠0) (B:Oi (tU x y h) 3)
  (D:Oi (aim (tU x y f) (tU x y h)) 5)
  (n:afW (tU x y h)=C (X:K[X])^3*V)
  (t:afW (aim (tU x y f) (tU x y h))=C (X:K[X])^5*W):
  ∃ U:K[X],X*U=taylor x P-C y/\V.eval U≠0 ∧
   3+ulg V W U=rootMultiplicity x (h.eval P):=by
 obtain⟨_,r,s,k,l,U,_,u,b⟩:=loS P x y m e B D
 have w:r=V:=mul_left_cancel₀ (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero)) (k.symm.trans n)
 have z:s=W:=mul_left_cancel₀ (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero)) (l.symm.trans t)
 rw[w,z] at b
 have v:(X:K[X])^3*V.eval U=taylor x (h.eval P):=by
  have c:=congrArg (fun Q:BiPoly K=> Q.eval U) n
  have d:(C (X:K[X])*X:BiPoly K).eval U=taylor x P-C y:=by
   rw[eval_mul,eval_C,eval_X,u]
  simp only[afW,coe_compRingHom,eval_comp,d,eval_mul,eval_pow,eval_C,unu] at c
  exact c.symm
 have q:V.eval U≠0:=by
  intro A
  rw[A,mul_zero] at v
  exact o ((taylorEquiv x).injective (by simpa using v.symm))
 have a (j:ℕ):j≤ ulg V W U↔j+3≤ rootMultiplicity x (h.eval P):=by
  rw[eeo V W U q,b,uqU]
  exact(le_rootMultiplicity_iff o).symm
 have H:=(a (ulg V W U)).mp le_rfl
 have G:rootMultiplicity x (h.eval P)≤ ulg V W U+3:=by
  by_contra! g
  exact(Nat.not_succ_le_self _) ((a (ulg V W U+1)).mpr (by omega))
 exact⟨U,u,q,by omega⟩
lemma fsj (h f:BiPoly K) (P W:K[X]) (b:h.eval P≠0)
  (a:f.eval P=h.eval P*W):
  ulg h f P=rootMultiplicity 0 (h.eval P):=by
 unfold ulg
 split_ifs with z
 ·rfl
 ·rw[a,rootMultiplicity_mul (by rwa [←a]),min_eq_left]
  omega
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority:= high) "X" => Polynomial.X
private def bOC {m n:ℕ} (j:Fin (m+n)):ℕ:=
 j.addCases (fun i:Fin m=> i.val) (fun i:Fin n=> i.val)
private lemma lqL (m n:ℕ):
  (∑ j:Fin (m+n),bOC (m:=m) (n:=n) j)=(∑ i∈Finset.range m,i)+(∑ i∈Finset.range n,i):=by
 calc
  _= ∑ j:Fin m⊕Fin n,bOC (m:=m) (n:=n) (finSumFinEquiv j):=
   (Fintype.sum_equiv (finSumFinEquiv:(Fin m⊕Fin n)≃Fin (m+n)) _ _ (fun _=> rfl)).symm
  _=_:=by
   rw[Fintype.sum_sum_type]
   simp only[bOC,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,
    Fin.addCases_left,Fin.addCases_right,
    Fin.sum_univ_eq_sum_range (fun i:ℕ=> i)]
private lemma mlE (m n:ℕ):
  (∑ i:Fin (m+n),i.val)=(∑ j:Fin (m+n),bOC (m:=m) (n:=n) j)+m*n:=by
 have a:(∑ i∈Finset.range n,(m+i))=n*m+∑ i∈Finset.range n,i:=by
  rw[Finset.sum_add_distrib]
  simp only[Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id]
 rw[Fin.sum_univ_eq_sum_range (fun i:ℕ=> i),lqL,Finset.sum_range_add,a]
 ring
private lemma hO3 {R V:Type*} [CommMonoid R]
  (s:Finset V) (r:R) (b:V->ℕ):
  (∏ x∈s,r^(b x))=r^(∑ x∈s,b x):=by
 induction s using Finset.induction_on with
 | empty=> simp
 | @insert x s h ih=> rw[Finset.prod_insert h,Finset.sum_insert h,ih,pow_add]
lemma ehB {R:Type*} [CommRing R] [IsDomain R]
  (f g:R[X]) (m n:ℕ) (a:R) (k:a≠0):
  resultant (f.comp (C a*X)) (g.comp (C a*X)) m n=a^(m*n)*resultant f g m n:=by
 let c:Matrix (Fin (m+n)) (Fin (m+n)) R:=Matrix.diagonal (fun i=> a^i.val)
 let b:Matrix (Fin (m+n)) (Fin (m+n)) R:=Matrix.diagonal (fun j=> a^(bOC (m:=m) (n:=n) j))
 have l:sylvester (f.comp (C a*X)) (g.comp (C a*X)) m n*b=
   c*sylvester f g m n:=by
  apply Matrix.ext
  intro i j
  dsimp only[c,b]
  rw[Matrix.mul_diagonal,Matrix.diagonal_mul]
  induction j using Fin.addCases with
  | left j=>
   simp only[bOC,sylvester,Matrix.of_apply,Fin.addCases_left,comp_C_mul_X_coeff]
   split_ifs with h
   ·have e:(i.val-j.val)+j.val=i.val:=Nat.sub_add_cancel h.1
    rw[mul_assoc,←pow_add,e,mul_comm]
   ·simp
  | right j=>
   simp only[bOC,sylvester,Matrix.of_apply,Fin.addCases_right,comp_C_mul_X_coeff]
   split_ifs with h
   ·have e:(i.val-j.val)+j.val=i.val:=Nat.sub_add_cancel h.1
    rw[mul_assoc,←pow_add,e,mul_comm]
   ·simp
 have d:=congrArg Matrix.det l
 rw[Matrix.det_mul,Matrix.det_mul] at d
 unfold c b at d
 rw[Matrix.det_diagonal,Matrix.det_diagonal,hO3,hO3,mlE,pow_add] at d
 change resultant (f.comp (C a*X)) (g.comp (C a*X)) m n*
  a^(∑ j:Fin (m+n),bOC (m:=m) (n:=n) j)=
   a^(∑ j:Fin (m+n),bOC (m:=m) (n:=n) j)*a^(m*n)*resultant f g m n at d
 rw[mul_assoc] at d
 conv_lhs at d=> rw[mul_comm]
 exact mul_left_cancel₀ (pow_ne_zero _ k) d
section Original
variable {K:Type*} [Field K] [CharP K 2]
lemma hHP (f h:BiPoly K) (a:h.natDegree≤4):
  resultant h (aim f h) 4 5=(X:K[X])^4*resultant h f 4 5:=by
 unfold aim
 rw[mul_comm X h,resultant_add_mul_right _ _ _ _ _ (by simp) a,resultant_C_mul_right]
lemma mj8 (f h V W:BiPoly K) (b:h.natDegree≤4)
  (c:afW h=C (X:K[X])^3*V)
  (d:afW (aim f h)=C (X:K[X])^5*W):
  (X:K[X])^11*resultant V W 4 5=resultant h f 4 5:=by
 have r:resultant (afW h) (afW (aim f h)) 4 5=
   (X:K[X])^(4*5)*resultant h (aim f h) 4 5:=
  ehB h (aim f h) 4 5 X X_ne_zero
 rw[c,d,←C_pow,←C_pow,resultant_C_mul_left,resultant_C_mul_right,hHP f h b] at r
 simp only[←pow_mul,←mul_assoc,←pow_add] at r
 have l:(5*4+3*5:ℕ)=24+11:=by decide
 have e:(4*5+4:ℕ)=24:=by decide
 have a:(X:K[X])^24*(X^11*resultant V W 4 5)=X^24*resultant h f 4 5:=by
  simpa only[l,e,pow_add,mul_assoc] using r
 exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) a
end Original
end
end
end ProximityPrize.SubmissionBinaryLower.Ew
end
section
namespace ProximityPrize.SubmissionBinaryLower.Gy
open Polynomial
open scoped Classical
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open Gj
namespace Od
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Om (FractionRing K[X])}
variable (N:Ra (F:=K) d)
open anM
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace ug1
open Ew SV
local notation (priority:= high) "X" => Polynomial.X
local notation "ξ" => (φ (X:K[X]))
section
omit [CharP K 2] in
lemma xin:(φ (X:K[X]))≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr X_ne_zero
def coY (K:Type) [Field K]:K[X]→+*FractionRing K[X]:=
 eval₂RingHom ((algebraMap K[X] _).comp C) ((algebraMap K[X] _) X)⁻¹
omit [CharP K 2] in
lemma cvE (p:K[X]) {n:ℕ} (c:p.natDegree≤ n):
  φ (reflect n p)=ξ^n*coY K p:=by
 let _:Invertible ξ:=invertibleOfNonzero xin
 have a:(reflect n p).natDegree≤ n:=natDegree_reflect_le.trans (max_le le_rfl c)
 have e:=eval₂_reflect_mul_pow ((φ).comp (C:K→+*K[X])) ξ n (reflect n p) a
 have b:eval₂RingHom ((φ).comp (C:K→+*K[X])) ξ=φ:=by
  apply ringHom_ext<;>simp
 rw[reflect_reflect,invOf_eq_inv] at e
 change _*ξ^n=eval₂RingHom ((φ).comp C) ξ (reflect n p) at e
 rw[b,mul_comm] at e
 exact e.symm
omit [CharP K 2] in
lemma gba:Function.Injective (coY K):=by
 intro a b c
 have f:=cvE (a-b) le_rfl
 rw[map_sub,c,sub_self,mul_zero] at f
 exact sub_eq_zero.mp (reflect_eq_zero_iff.mp
  (IsFractionRing.injective K[X] E (f.trans (map_zero φ).symm)))
def rev (K:Type) [Field K]:FractionRing K[X]→+*FractionRing K[X]:=
 IsFractionRing.lift (g:=coY K) gba
omit [CharP K 2] in
lemma ceQ (p:K[X]):rev K (φ p)=coY K p:=
 IsFractionRing.lift_algebraMap (K:=FractionRing K[X]) (g:=coY K) gba p
omit [CharP K 2] in
lemma k2T (x:K):rev K (φ (C x))=φ (C x):=by
 rw[ceQ,coY,coe_eval₂RingHom,eval₂_C];rfl
omit [CharP K 2] in
lemma hyC:rev K ξ=ξ⁻¹:=by
 rw[ceQ,coY,coe_eval₂RingHom,eval₂_X]
end
section
local notation "ρ" => rev K
include N in
lemma dx:d.d1 ξ=1/\d.d2 ξ=0:=by
 rw[N.map1,N.map2,hasseDeriv_one,derivative_X,hasseDeriv_X 2 (by decide),map_zero,map_one]
 trivial
include N in
lemma jm0:d.d1 (ξ⁻¹)=(ξ⁻¹)^2/\d.d2 (ξ⁻¹)=(ξ⁻¹)^3:=by
 obtain⟨a,b⟩:=dx N
 have n:ξ≠0:=xin
 have z:d.d1 1=0/\d.d2 1=0:=by
  simpa only[map_one,one_pow,mul_zero] using And.intro (d.sq1 1) ((d.awO 1).2.1)
 have f:=congrArg d.d1 (mul_inv_cancel₀ n)
 have g:=congrArg d.d2 (mul_inv_cancel₀ n)
 rw[d.m1,a,one_mul,z.1] at f
 have e:d.d1 (ξ⁻¹)=(ξ⁻¹)^2:=by
  have e:=(add_eq_zero_iff_eq_neg.mp f).trans (CharTwo.neg_eq _)
  apply mul_left_cancel₀ n
  rw[sq,←mul_assoc,mul_inv_cancel₀ n,one_mul,e]
 rw[d.m2,a,b,zero_mul,add_zero,one_mul,e,z.2] at g
 refine⟨e,mul_left_cancel₀ n ?_⟩
 rw[pow_succ',←mul_assoc,mul_inv_cancel₀ n,one_mul]
 exact(add_eq_zero_iff_eq_neg.mp g).trans (CharTwo.neg_eq _)
include N in
lemma iYt (p:K[X]):
  d.d1 (ρ (φ p))=(ξ⁻¹)^2*ρ (d.d1 (φ p)) ∧
  d.d2 (ρ (φ p))=(ξ⁻¹)^4*ρ (d.d2 (φ p))+(ξ⁻¹)^3*ρ (d.d1 (φ p)):=by
 induction p using Polynomial.induction_on with
 | C a=>
   simp only[k2T,N.map1,N.map2,hasseDeriv_C 1 _ (by decide),hasseDeriv_C 2 _ (by decide),
    map_zero,mul_zero,add_zero,and_self]
 | add p q hp hq=>
   simp only[map_add,hp.1,hp.2,hq.1,hq.2]
   constructor<;>ring
 | monomial n a h=>
   rw[pow_succ,←mul_assoc]
   generalize hb:C a*X^n=P at h ⊢
   obtain⟨u,v⟩:=dx N
   obtain⟨l,r⟩:=jm0 N
   simp only[map_mul,map_add,hyC,d.m1,d.m2,l,r,h.1,h.2,u,v,map_one,map_zero]
   constructor<;>ring
end
section
local notation "ρ" => rev K
include N in
lemma gbb (y:E):
  d.d1 (ρ y)=(ξ⁻¹)^2*ρ (d.d1 y) ∧
  d.d2 (ρ y)=(ξ⁻¹)^4*ρ (d.d2 y)+(ξ⁻¹)^3*ρ (d.d1 y):=by
  obtain⟨p,q,h,c⟩:=IsFractionRing.div_surjective K[X] y
  have j:φ q≠0:=(_root_.map_ne_zero_iff φ (IsFractionRing.injective K[X] E)).mpr
   (nonZeroDivisors.ne_zero h)
  have n:ρ (φ q)≠0:=(_root_.map_ne_zero _).mpr j
  have e:φ (q^3*p)=(φ q)^4*y:=by
   rw[←c,map_mul,map_pow]
   field_simp
  have b:=iYt N (q^3*p)
  have f (a x:E):d.d1 (a^4*x)=a^4*d.d1 x:=by rw[d.m1,(d.awO _).1,zero_mul,add_zero]
  have g (a x:E):d.d2 (a^4*x)=a^4*d.d2 x:=by
   rw[d.m2,(d.awO _).1,(d.awO _).2.1,zero_mul,zero_mul,add_zero,add_zero]
  simp only[e,f,g,map_mul,map_pow] at b
  constructor<;>apply mul_left_cancel₀ (pow_ne_zero 4 n)
  ·exact b.1.trans (by ring)
  ·exact b.2.trans (by ring)
include N in
lemma bRX (n:ℕ) (y:E):
  ξ*d.d1 (ξ^n*ρ y)=ξ^n*((n:E)*ρ y+ξ⁻¹*ρ (d.d1 y)):=by
  have x:ξ≠0:=xin
  have b:ξ*d.d1 (ξ^n)=(n:E)*ξ^n:=by
   induction n with
   | zero=>simpa using d.sq1 (1:E)
   | succ n ih=>
    rw[pow_succ,d.m1,(dx N).1,Nat.cast_succ];linear_combination ξ*ih
  rw[d.m1,(gbb N y).1,mul_add,←mul_assoc ξ (d.d1 (ξ^n)),b]
  field_simp
  <;> ring
include N in
lemma i73 (n:ℕ) (y:E) (dy:d.d1 y=0):
  ξ^2*d.d2 (ξ^(2*n)*ρ y)=
   ξ^(2*n)*((n:E)^2*ρ y+(ξ⁻¹)^2*ρ (d.d2 y)):=by
  have x:ξ≠0:=xin
  have b:ξ*d.d1 (ξ^n)=(n:E)*ξ^n:=by
   have k:d.d1 1=0:=by simpa using d.sq1 (1:E)
   simpa only[k,map_one,map_zero,mul_zero,add_zero,mul_one,one_mul,mul_comm (ξ^n)] using bRX N n 1
  rw[mul_comm (2:ℕ) n,pow_mul,d.m2,d.sq1,d.sq2,(gbb N y).2,dy,map_zero,zero_mul,add_zero,
   mul_zero,add_zero]
  field_simp
  <;> linear_combination ξ^2*ρ y*congrArg (fun z=>z^2) b
end
section
local notation "ρ" => rev K
section
def aul (w:ℕ) (y:E):=ξ^w*ρ y
omit [CharP K 2] in
lemma esG {w t:ℕ} (p:BiPoly K) (y:E) (cap:amw w t p):
  V(aul w y) (aya w t p)=ξ^t*ρ (V(y) p):=by
  change eval₂ φ _ _=_ *ρ (eval₂ φ _ _)
  rw[(aya w t p).eval₂_eq_sum_range' φ (by have a:=uuZ w t p;omega:
   (aya w t p).natDegree< p.natDegree+1),p.eval₂_eq_sum_range,
   map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw[usI]
  by_cases e:p.coeff i=0
  ·simp[e,reflect_zero]
  have b:=cap i e
  rw[cvE _ (by omega),map_mul,map_pow,ceQ,aul,mul_pow,←pow_mul,
    show ξ^t=ξ^(t-i*w)*ξ^(w*i) by rw[←pow_add,mul_comm w,Nat.sub_add_cancel (by omega)]]
  ring
structure View (w t:ℕ) (h f h' f':BiPoly K):Prop where
 pos:2≤ t
 even:Even (t+w)
 hc:amw w t h
 fc:amw w (t+w-1) f
 he:h'=aya w t h
 fe:C X*f'=aya w (t+w-1) f+C (C (w:K))*X*h'
 pl:Plane51 h f
 pl':Plane51 h' f'
namespace View
variable {w t:ℕ} {h' f':BiPoly K} (v:View w t h f h' f')
include v in
lemma hEq (y:E):V(aul w y) h'=ξ^t*ρ (V(y) h):=by
  rw[v.he,esG h y v.hc]
include v in
lemma fEq (y:E):ξ*V(aul w y) f'=
  ξ^t*ξ^w*ξ⁻¹*ρ (V(y) f)+(w:E)*aul w y*V(aul w y) h':=by
  conv_lhs=> rw[←evC (aul w y),←map_mul,v.fe,map_add,map_mul,map_mul,evC,evX,esG f y v.fc]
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
lemma dir (y:E) (dy:V(y) f=V(y) h*d.d1 y):
  V(aul w y) f'=V(aul w y) h'*d.d1 (aul w y):=by
  apply mul_left_cancel₀ (xin (K:=K))
  rw[v.fEq,dy,map_mul,mul_left_comm ξ (V(aul w y) h'),v.hEq]
  unfold aul
  rw[bRX N];ring
include N v in
lemma dh (y:E):
  ξ*V(aul w y) (KN h')=
  ξ^t*((w:E)*ρ (V(y) h)+ξ⁻¹*ρ (V(y) (KN h))):=by
  have b:=(chain N y h).1
  have a:=(chain N (aul w y) h').1
  simp only[v.pl.hy,v.pl'.hy,map_zero,mul_zero,add_zero] at a b
  have c:(t:E)=(w:E):=by
   obtain⟨i,d⟩:=v.even
   have k:(t:E)+(w:E)=0:=by rw[←Nat.cast_add,d,Nat.cast_add,CharTwo.add_self_eq_zero]
   exact(add_eq_zero_iff_eq_neg.mp k).trans (CharTwo.neg_eq _)
  rw[←a,v.hEq,bRX N,b,c]
include N v in
lemma hyv (y:E):
  V(aul w y) (R51 h' f')=ξ^(t+w)*ρ (V(y) (R51 h f)):=by
  simp only[R51,map_add,map_mul,evC,evX,hyC]
  rw[mul_add,mul_left_comm ξ (aul w y),v.fEq,v.dh N,v.hEq]
  unfold aul
  rw[pow_add]
  linear_combination ξ^t*ξ^w*(w:E)*ρ y*ρ (V(y) h)*CharTwo.two_eq_zero (R:=E)
include N in
lemma gOq (p:Plane51 h f) (y:E) (dy:V(y) f=V(y) h*d.d1 y):
  uiC h f d y=d.d2 ((V(y) h)^2*V(y) (R51 h f)):=by
  have b:=(chain N y h).1
  rw[p.hy,map_zero,mul_zero,add_zero] at b
  rw[esb N p y dy,d.m2,d.sq1,d.sq2,b,zero_mul,add_zero]
end View
section
def c0P (w t:ℕ) (h:BiPoly K):=
 (C (C (((3*t+w)/2:ℕ):K))*h)^2
namespace View
variable {w t:ℕ} {h' f':BiPoly K} (v:View w t h f h' f')
include N v in
lemma m1v (y:E) (dy:V(y) f=V(y) h*d.d1 y):
  ξ^2*uiC h' f' d (aul w y)+
  V(aul w y) (c0P w t h')*V(aul w y) (R51 h' f')=
   ξ^(3*t+w-2)*ρ (uiC h f d y):=by
  let a:=V(y) h^2*V(y) (R51 h f)
  let k:=(3*t+w)/2
  have e:3*t+w=2*k:=by
   obtain⟨i,j⟩:=v.even
   unfold k;omega
  have g:d.d1 a=0:=by
   unfold a;rw[d.m1,d.sq1,f1T N v.pl y dy,mul_zero,zero_mul,add_zero]
  have b:=i73 N k a g
  rw[←e] at b
  have u:V(aul w y) h'^2*V(aul w y) (R51 h' f')= ξ^(3*t+w)*ρ a:=by
   rw[v.hEq,v.hyv N]
   unfold a
   rw[map_mul,map_pow,pow_add,pow_add,show 3*t=t*3 by ring,pow_mul];ring
  have s:V(aul w y) (c0P w t h')*V(aul w y) (R51 h' f')=
   ξ^(3*t+w)*(k:E)^2*ρ a:=by
   rw[c0P,map_pow,map_mul,evC,map_natCast,map_natCast,mul_pow,mul_assoc,u]
   unfold k;ring
  have x:ξ≠0:=xin
  have c:ξ^(3*t+w)*(ξ⁻¹)^2=ξ^(3*t+w-2):=by
   rw[show ξ^(3*t+w)=ξ^(3*t+w-2)*ξ^2 by
     rw[←pow_add,Nat.sub_add_cancel (by have:=v.pos;omega)],
    mul_assoc,←mul_pow,mul_inv_cancel₀ x,one_pow,mul_one]
  rw[gOq N v.pl' _ (v.dir N y dy),gOq N v.pl _ dy,u,b,s,←c]
  change _=ξ^(3*t+w)*(ξ⁻¹)^2*ρ (d.d2 a)
  linear_combination ξ^(3*t+w)*(k:E)^2*ρ a*CharTwo.two_eq_zero (R:=E)
end View
end
section
open ufD
section
structure Span (q:agW) (w H b z δ:ℕ):Prop where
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
def full (q:agW) (z:ℕ):=2*q.L+12*q.D-2*q.M*z
def OZ (q:agW) (w H z δ:ℕ) (j:Fin 3) (k:Fin 2):=
  full q z-4*j.val*jWt w H δ-k.val*kWt w H δ
namespace Span
variable {q:agW} {w H b z δ:ℕ} (a:Span q w H b z δ)
include a in
lemma ail (j:Fin 3) (k:Fin 2):
  2*q.P j k+2*(q.M-24*j.val-2*k.val)*b+
   4*j.val*jWt w H δ+k.val*kWt w H δ+2*q.M*z≤2*q.L+12*q.D:=by
  have p:=q.pay j k
  have n:=q.den j k
  have c:24*j.val≤ q.M:=by omega
  have f:2*k.val≤ q.M-24*j.val:=by omega
  obtain⟨t,s,g,l,h,m,o,r⟩:=a
  rw[g,h,m,l] at p
  rw[g,jWt,kWt]
  have d:2≤ w+b+2*z+3*(H+δ+4*z):=by omega
  have e:2≤3*(H+δ)+w:=by omega
  zify [d,e,c,f] at p ⊢
  nlinarith only[p,Int.natCast_nonneg (j.val*z),Int.natCast_nonneg (k.val*z)]
include a in
lemma aKA (j:Fin 3) (k:Fin 2):
  OZ q w H z δ j k+4*j.val*jWt w H δ+k.val*kWt w H δ=full q z ∧
  2*q.P j k+2*(q.M-24*j.val-2*k.val)*b≤ OZ q w H z δ j k ∧
  full q z+2*q.M*z=2*q.L+12*q.D ∧
  Even (OZ q w H z δ j k):=by
  have e:=a.ail j k
  have c:Even (4*j.val*jWt w H δ):=by
   apply Even.mul_left
   have t:=Nat.even_iff.mp a.even
   rw[Nat.even_iff,jWt];have:=a.wt;omega
  have d:Even (k.val*kWt w H δ):=Even.mul_left a.even _
  have f:Even (2*q.M*z):=by rw[mul_assoc];exact even_two_mul _
  unfold OZ full
  rw[Nat.even_iff] at c d f ⊢
  omega
end Span
end
section
omit [CharP K 2] in
lemma ep2 (w t:ℕ): ∃F:BiPoly K→ₗ[K] BiPoly K,∀a,F a=aya w t a:=by
  refine⟨{toFun:=aya w t,map_add':=?_,map_smul':=?_},fun a=>rfl⟩
  ·intro a b;apply Polynomial.ext;intro i
   rw[usI,coeff_add,coeff_add,usI,usI,reflect_add]
  ·intro c a;rw[RingHom.id_apply,ufD.a8T,ufD.a8T]
   apply Polynomial.ext;intro i
   rw[usI,coeff_C_mul,coeff_C_mul,usI,reflect_C_mul]
lemma fTv {R:Type} [CommRing R] [CharP R 2] (a:R[X]) (b:a.derivative=0) (i:ℕ)
  (e:i%2=1):a.coeff i=0:=by
  have h:=congrArg (·.coeff (i-1)) b
  rw[coeff_derivative,←Nat.cast_succ,show Nat.succ (i-1)=i by omega,CharTwo.natCast_eq_mod,
    e,Nat.cast_one,mul_one,coeff_zero,show i-1+1=i by omega] at h
  exact h
lemma esd {R:Type} [CommRing R] [CharP R 2] (a:R[X])
  (b:∀i:ℕ,i%2=1->a.coeff i=0):a.derivative=0:=by
  apply Polynomial.ext;intro i
  rw[coeff_derivative,←Nat.cast_succ,CharTwo.natCast_eq_mod,coeff_zero]
  rcases(show i.succ%2=0\/i.succ%2=1 by omega) with u|u
  ·rw[u,Nat.cast_zero,mul_zero]
  rw[b _ u,zero_mul]
lemma iYs {w t:ℕ} (a:BiPoly K) (c:KN a=0) (b:a.derivative=0)
  (g:Even t):
  KN (aya w t a)=0/\(aya w t a).derivative=0:=by
  have y (i:ℕ) (e:i%2=1):(aya w t a).coeff i=0:=by
   rw[usI,fTv a b _ e,reflect_zero]
  refine⟨?_,esd _ y⟩
  apply Polynomial.ext;intro i
  rw[coeff_dXBi,coeff_zero]
  by_cases f:i%2=1
  ·rw[y i f,map_zero]
  rw[usI]
  have d:=(congrArg (·.coeff i) c)
  rw[coeff_dXBi,coeff_zero] at d
  apply esd
  intro j h
  rw[coeff_reflect]
  apply fTv _ d
  rw[Nat.even_iff] at g
  have p:(i*w)%2=0:=by rw[Nat.mul_mod,show i%2=0 by omega,zero_mul,Nat.zero_mod]
  obtain u|u:=le_or_gt j (t-i*w)
  ·rw[revAt_le u];omega
  rw[revAt_eq_self_of_lt u];omega
end
section
omit [CharP K 2] in
lemma i4R {w t:ℕ} (a:amw w t A) (b:amw w t B):
  amw w t (A+B):=by
  intro i h
  rw[coeff_add] at h ⊢
  by_cases e:A.coeff i=0
  ·rw[e,zero_add] at h ⊢;exact b i h
  by_cases f:B.coeff i=0
  ·rw[f,add_zero];exact a i e
  have:=a i e;have:=b i f;have:=natDegree_add_le (A.coeff i) (B.coeff i);omega
omit [CharP K 2] in
lemma i4Z {w t:ℕ} {I:Type} (s:Finset I) (P:I->BiPoly K) (h:∀i∈s,amw w t (P i)):
  amw w t (∑i∈s,P i):=by
 induction s using Finset.induction_on with
 | empty=>intro j a;simp at a
 | @insert i s hi ih=>
  rw[Finset.sum_insert hi]
  exact i4R (h i (Finset.mem_insert_self _ _))
   (ih fun l b=>h l (Finset.mem_insert_of_mem b))
omit [CharP K 2] in
lemma iVe {w t b P n m:ℕ} {r μ:K[X]} (x:μ.natDegree≤ w) (z:r.natDegree≤ b)
  (k:b≤ w) (y:n≤ m)
  (j:∀l≤ n,(A.coeff (2*l)).natDegree+2*l*(w-b)≤2*P)
  (limit:2*P+2*m*b≤ t):
  amw w t (bgG r μ n m A):=by
  apply i4Z
  intro l s i d
  have e:l≤ n:=Nat.le_of_lt_succ (Finset.mem_range.mp s)
  have v:=e.trans y
  rw[←map_mul,coeff_C_mul,coeff_X_add_C_pow] at d ⊢
  have u:i≤2*l:=by
   by_contra! h
   rw[Nat.choose_eq_zero_of_lt h,Nat.cast_zero,mul_zero,mul_zero] at d
   contradiction
  apply(Nat.add_le_add_right natDegree_mul_le _).trans
  have a:=natDegree_mul_le (p:=A.coeff (2*l)) (q:=r^(2*(m-l)))
  have c:=natDegree_mul_le (p:=μ^(2*l-i)) (q:=((2*l).choose i:K[X]))
  rw[natDegree_pow] at a c
  have o:(((2*l).choose i:K[X])).natDegree=0:=by
   rw[←map_natCast (C:K→+*K[X]),natDegree_C]
  rw[o,add_zero] at c
  have h:=j l e
  have g:=Nat.mul_le_mul_left (2*(m-l)) z
  have f:=Nat.mul_le_mul_left (2*l-i) x
  zify [u,v,k] at a c h g f limit ⊢
  linear_combination a+c+h+g+f+limit
namespace Span
variable {q:agW} {w H b z δ:ℕ} (a:Span q w H b z δ)
include a in
lemma cap (j:Fin 3) (k:Fin 2) (u:q.space K) {r μ:K[X]}
  (m:μ.natDegree≤ w) (o:r.natDegree≤ b):
  amw w (OZ q w H z δ j k) (q.Bk r μ j k u):=by
  refine iVe (A:=q.base j k u) (n:=q.n j k) m o a.bw (by have:=q.den j k;omega) ?_ (a.aKA j k).2.1
  intro l c
  let f:Fin (q.n j k+1):=⟨l,Nat.lt_succ_of_le c⟩
  have e:(q.base j k u).coeff (2*l)=stream (u j k f):=cMi _ f
  rw[e]
  have d:=epW (u j k f)
  have g:=q.fit j k
  have h:=Nat.mul_le_mul_right (q.ws-2*q.D) c
  have u:q.ws-2*q.D=w-b:=by rw[a.ws,a.de];omega
  change _≤2*(q.P j k+1-l*(q.ws-2*q.D)-1) at d
  rw[u] at g h
  conv_rhs at d=>rw[u]
  rw[mul_assoc 2]
  omega
end Span
end
section
def core (q:agW) (w H z δ:ℕ) (r m:K[X]):Box K (q.space K):=
  fun j k=>(ep2 w (OZ q w H z δ j k)).choose.comp (q.Bk r m j k)
def dCQ (F:Box K M):Box K M:=
  fun j k=>scale ((C (X^(4*j.val)))^2) (F j k)
def upper (q:agW) (w H z δ:ℕ) (r m:K[X]) (h f:BiPoly K):Box K (q.space K):=
  dCQ (ag3 (core q w H z δ r m) (c0P w (H+δ) h) (R51 h f))
variable {q:agW} {w H b z δ:ℕ}
lemma Span.pure [IsAlgClosed K] (a:Span q w H b z δ) (r m:K[X]) (h f:BiPoly K):
  aXe (upper q w H z δ r m h f):=by
  have p:aXe (core q w H z δ r m):=by
   intro j k u
   have c:=q.clean r m j k u
   have d:=iYs (w:=w) _ c.1 c.2 (a.aKA j k).2.2.2
   rw[core,LinearMap.comp_apply,(ep2 w (OZ q w H z δ j k)).choose_spec]
   exact uux b2p _ d.2 d.1
  have e:=p.ag3 (R51 h f) (A:=c0P w (H+δ) h) ⟨_,rfl⟩
  intro j k;exact(e j k).scale ⟨_,rfl⟩
omit [CharP K 2] [FiniteDimensional K M] in
lemma lhG (F:Box K M) (u:M) (y R z:E) (i:Fin 2):
  awT (dCQ F) u y R z i=ξ^(8*i.val)*awT F u y R (ξ^2*z) i:=by
  have e (j:Fin 3):row (dCQ F) u y R j=(ξ^(4*j.val))^2*row F u y R j:=by
   simp only[row,dCQ,u8k,map_mul,map_pow,evC];ring
  rw[awT,awT]
  simp only[e]
  fin_cases i
  ·simp only[Fin.zero_eta,Fin.val_zero,Matrix.cons_val_zero,mul_zero,pow_zero,one_mul];norm_num;ring
  ·simp only[Fin.mk_one,Fin.val_one,Matrix.cons_val_one,Matrix.cons_val_zero,mul_one];ring
lemma Span.read (a:Span q w H b z δ) {r m:K[X]} (c:m.natDegree≤ w) (d:r.natDegree≤ b)
  (u:q.space K) (j:Fin 3) (k:Fin 2) (y:E):
  V(aul w y) (core q w H z δ r m j k u)=
   ξ^(OZ q w H z δ j k)*ρ (V(y) (q.Bk r m j k u)):=by
  rw[core,LinearMap.comp_apply,(ep2 w (OZ q w H z δ j k)).choose_spec]
  exact esG _ _ (a.cap j k u c d)
