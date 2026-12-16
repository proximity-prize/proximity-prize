import ProximityPrize.SubmissionBinaryLower.GroupOfPrefixFlatten6407
import ProximityPrize.SubmissionBinaryLower.GroupOfPrefixFiniteChart6407
import Mathlib.Algebra.Polynomial.Reverse
import ProximityPrize.SubmissionBinaryLower.PrefixBranch6407
import ProximityPrize.SubmissionBinaryLower.GroupOfHomogeneousShearDivisibility6407
import Mathlib.RingTheory.Polynomial.Resultant.Basic

-- Source unit PrefixRootFeatures6407.lean
section UnitOfPrefixRootFeatures6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {K : Type*} [Field K] [CharP K 2]

theorem JetTree.entries_singleton_weight {h : ℕ} (t : JetTree K[X] h) :
    ∀ e∈t.entries,e.1.length=1 → e=([t.center.eval 0],t.mass) := by
  cases h with
  | zero =>
    intro e mem _
    exact List.mem_singleton.mp mem
  | succ h =>
    intro e mem one
    change e ∈ _ :: _ at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · rfl
    · obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp mem
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
      have p := entries_nonempty_key c d hd
      have l : 0< d.1.length := List.length_pos_iff.mpr p
      simp only [List.length_cons] at one
      omega

private theorem list_sum_map_flatMap {A B : Type*} (f : A→ List B) (g : B→ℕ) (l : List A) :
    ((l.flatMap f).map g).sum=(l.map (fun a => ((f a).map g).sum)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons,List.map_append,List.sum_append,ih]

private theorem singleton_entries {h : ℕ} (t : JetTree K[X] h) :
    (t.entries.map (fun e => if e.1.length=1 then e.2 else 0)).sum=t.mass := by
  cases h with
  | zero => simp [JetTree.entries,JetTree.mass]
  | succ h =>
    simp only [JetTree.entries,JetTree.mass,List.map_cons,List.sum_cons,List.length_cons,List.length_nil,
      Nat.zero_add,if_true,list_sum_map_flatMap]
    suffices g : (t.2.2.map (fun a =>
        ((a.entries.map fun e => (t.1.eval 0::e.1,e.2)).map
          (fun e => if e.1.length=1 then e.2 else 0)).sum)).sum=0 by
          exact (congrArg (t.2.1 + ·) g).trans (Nat.add_zero _)
    have z (c : JetTree K[X] h) :
        ((c.entries.map fun e => (t.1.eval 0::e.1,e.2)).map
          (fun e => if e.1.length=1 then e.2 else 0)).sum=0 := by
      rw [List.map_map]
      have e : (c.entries.map
          ((fun e : Event K => if e.1.length=1 then e.2 else 0) ∘
            fun e => (t.1.eval 0::e.1,e.2)))=c.entries.map (fun _ => 0) := by
        apply List.map_congr_left
        intro e he
        have ne := JetTree.entries_nonempty_key c e he
        have l : 0< e.1.length := List.length_pos_iff.mpr ne
        change (if e.1.length+1=1 then e.2 else 0)=0
        rw [if_neg (by omega)]
      rw [e]
      simp
    simp only [List.map_map] at z
    simp [z]

theorem JetTree.second_key_mass {h : ℕ} (t : JetTree K[X] h)
    (ad : t.admissible (evalRingHom 0 : K[X]→+*K)) :
    (t.entries.map (fun e => if e.1.length=2 then e.2 else 0)).sum≤ t.mass := by
  cases h with
  | zero => simp [JetTree.entries,JetTree.mass]
  | succ h =>
    simp only [JetTree.entries,JetTree.mass,List.map_cons,List.sum_cons,List.length_cons,List.length_nil,
      Nat.zero_add,show (1:ℕ)≠2 by decide,if_false,zero_add,list_sum_map_flatMap]
    have e : (t.2.2.map (fun a =>
        ((a.entries.map fun e => (t.1.eval 0::e.1,e.2)).map
          (fun e => if e.1.length=2 then e.2 else 0)).sum))=t.2.2.map JetTree.mass := by
      apply List.map_congr_left
      intro c _
      rw [List.map_map]
      have ee : ((fun e : Event K => if e.1.length=2 then e.2 else 0) ∘
          (fun e : Event K => (t.1.eval 0::e.1,e.2)))=
          (fun e : Event K => if e.1.length=1 then e.2 else 0) := by
        funext e
        change (if e.1.length+1=2 then e.2 else 0)=_
        have iff : e.1.length+1=2 ↔ e.1.length=1 := by omega
        simp [iff]
      rw [ee]
      exact singleton_entries c
    rw [e]
    exact ad.2.1

theorem JetTree.entries_weight_le {h : ℕ} (t : JetTree K[X] h)
    (ad : t.admissible (evalRingHom 0 : K[X]→+*K)) :
    ∀ e∈t.entries,e.2≤ t.mass := by
  induction h with
  | zero =>
    intro e he
    change e∈[([t.1.eval 0],t.2)] at he
    obtain rfl := List.mem_singleton.mp he
    exact le_rfl
  | succ h ih =>
    intro e he
    change e ∈ _ :: _ at he
    rcases List.mem_cons.mp he with rfl | he
    · exact le_rfl
    · obtain ⟨c,ct,ce⟩ := List.mem_flatMap.mp he
      obtain ⟨v,vc,rfl⟩ := List.mem_map.mp ce
      have cMass : c.mass≤(t.2.2.map JetTree.mass).sum := by
        apply List.le_sum_of_mem
        exact List.mem_map.mpr ⟨c,ct,rfl⟩
      exact (ih c (ad.2.2.2 _ ct) v vc).trans (cMass.trans ad.2.1)

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfPrefixRootFeatures6407

-- Source unit PrefixLocalReceipt6407.lean
section UnitOfPrefixLocalReceipt6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3400000

variable {K : Type*} [Field K] [CharP K 2]

noncomputable def eventCost (L : List (Event K)) : ℕ := (L.map (fun e => e.2^2)).sum
noncomputable def eventReward (L : List (Event K)) (P : K[X]) : ℕ :=
  (L.map (fun e => if keyMatches e.1 P then e.2 else 0)).sum

private theorem sum_map_flatMap {A B : Type*} (L : List A) (f : A→ List B) (g : B→ℕ) :
    ((L.flatMap f).map g).sum=(L.map (fun a => ((f a).map g).sum)).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons,List.map_append,List.sum_append,ih]

structure LocalReceipt (B : ℕ) (p q : BiPoly K) (d e : ℕ) where
  events : List (Event K)
  distinct : events.Pairwise (fun x y => x.1≠y.1)
  positive : ∀ x∈events,0< x.2
  nonemptyKey : ∀ x∈events,x.1≠[]
  spend : (Polynomial.X:K[X])^(eventCost events)∣resultant p q d e
  earn : ∀ s : K[X],p.eval s≠0 → commonEvalOrder p q s≤ B →
    eventReward events s=commonEvalOrder p q s
  weightUpper : ∀ j∈events,j.2≤ max d e

theorem local_receipt [Infinite K] (B : ℕ) (p q : BiPoly K) (d e : ℕ)
    (dp : 0< d) (ep : 0< e) (pd : p.natDegree≤ d) (qd : q.natDegree≤ e)
    (pn : p≠0) (qn : q≠0) (prim : residue p≠0 ∨ residue q≠0) :
    Nonempty (LocalReceipt B p q d e) := by
  obtain ⟨cap,hcap,Er,spend⟩ := extract_local_budget_roots B p q d e dp ep pd qd pn qn prim
  let E := Er.core
  let L := E.trees.flatMap JetTree.entries
  refine ⟨⟨L,forest_entries_distinct E.trees E.admissible E.distinct,?_,?_,?_,?_,?_⟩⟩
  · intro x mem
    obtain ⟨t,ht,xt⟩ := List.mem_flatMap.mp mem
    exact t.entries_pos (E.admissible t ht) x xt
  · intro x mem
    obtain ⟨t,_,xt⟩ := List.mem_flatMap.mp mem
    exact t.entries_nonempty_key x xt
  · unfold eventCost
    rw [sum_map_flatMap]
    have eq : (E.trees.map (fun t => (t.entries.map (fun e => e.2^2)).sum))=
        E.trees.map JetTree.squareMass := by
      apply List.map_congr_left
      intro c _
      exact c.entries_squareMass
    rw [eq]
    exact spend
  · intro s sn le
    unfold eventReward
    rw [sum_map_flatMap]
    have eq : (E.trees.map (fun t => (t.entries.map (fun e => if keyMatches e.1 s then e.2 else 0)).sum))=
        E.trees.map (fun t => t.reward s) := by
      apply List.map_congr_left
      intro c _
      exact c.entries_reward s
    rw [eq]
    exact E.earns s sn le
  · intro j hj
    obtain ⟨tree,ht,he⟩ := List.mem_flatMap.mp hj
    have tm : tree.mass≤(E.trees.map JetTree.mass).sum := by
      apply List.le_sum_of_mem
      exact List.mem_map.mpr ⟨tree,ht,rfl⟩
    exact (tree.entries_weight_le (E.admissible tree ht) j he).trans
      (tm.trans (E.mass.trans hcap))


theorem prepended_event_reward (L : List (Event K)) (P U : K[X]) (y : K)
    (h : P=C y+Polynomial.X*U) :
    eventReward (L.map (fun e => (y::e.1,e.2))) P=eventReward L U := by
  have val : P.eval 0=y := by rw [h]; simp
  have tail : sectionTail P=U := by
    have e := sectionTail_eq P
    rw [val] at e
    have z : (Polynomial.X:K[X])*sectionTail P=Polynomial.X*U :=
      add_left_cancel (e.symm.trans h)
    exact mul_left_cancel₀ X_ne_zero z
  unfold eventReward
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  simp [Function.comp_def,matches_cons,val,tail]

theorem prepended_event_no_reward (L : List (Event K)) (P : K[X]) (y : K)
    (h : P.eval 0≠y) :
    eventReward (L.map (fun e => (y::e.1,e.2))) P=0 := by
  unfold eventReward
  rw [List.map_map]
  have k : ((fun e : Event K => if keyMatches e.1 P then e.2 else 0) ∘
      (fun e : Event K => (y::e.1,e.2)))=fun _ => 0 := by
    funext e
    simp [Function.comp_def,matches_cons,Ne.symm h]
  rw [k]
  simp

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfPrefixLocalReceipt6407

-- Source unit PrefixInfinity6407.lean
section UnitOfPrefixInfinity6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6401ContactKerD B6401QuotInterp
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X

section Coeff
variable {K : Type*} [Field K]

def WeightedCap (w W : ℕ) (Q : BiPoly K) : Prop :=
  ∀ j,Q.coeff j≠0 → (Q.coeff j).natDegree+j*w≤ W

noncomputable def infinityChart (w W : ℕ) (Q : BiPoly K) : BiPoly K :=
  ∑ j∈Finset.range (Q.natDegree+1),monomial j (reflect (W-j*w) (Q.coeff j))

theorem infinity_coeff (w W : ℕ) (Q : BiPoly K) (j : ℕ) :
    (infinityChart w W Q).coeff j=reflect (W-j*w) (Q.coeff j) := by
  unfold infinityChart
  simp only [finsetSum_coeff,coeff_monomial,Finsupp.single_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ ne
    simp [ne]
  · intro out
    have lt : Q.natDegree< j := by
      by_contra! h
      exact out (Finset.mem_range.mpr (by omega))
    rw [coeff_eq_zero_of_natDegree_lt lt,reflect_zero]
    simp

theorem infinity_ordinate (w W : ℕ) (Q : BiPoly K) :
    (infinityChart w W Q).natDegree≤ Q.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [infinity_coeff,coeff_eq_zero_of_natDegree_lt hj,reflect_zero]

private theorem reflect_sum {I : Type*} (s : Finset I) (W : ℕ) (f : I→ K[X]) :
    reflect W (∑ i∈s,f i)=∑ i∈s,reflect W (f i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,reflect_zero]
  | @insert a s h ih =>
    rw [Finset.sum_insert h,reflect_add,ih,Finset.sum_insert h]

private theorem reflect_pow (p : K[X]) (w n : ℕ) (hp : p.natDegree≤ w) :
    reflect (n*w) (p^n)=(reflect w p)^n := by
  induction n with
  | zero => simp [reflect_C]
  | succ n ih =>
    rw [Nat.succ_mul,pow_succ,reflect_mul _ _ (natDegree_pow_le_of_le _ hp) hp,ih,pow_succ]

private theorem eval_sum {R : Type*} [CommSemiring R] (Q : R[X]) (v : R) (s : ℕ)
    (h : Q.natDegree≤ s) : Q.eval v=∑ j∈Finset.range (s+1),Q.coeff j*v^j := by
  unfold Polynomial.eval
  simpa only [RingHom.id_apply] using
    Q.eval₂_eq_sum_range' (RingHom.id R) (Nat.lt_succ_of_le h) v

theorem infinity_eval (w W : ℕ) (Q : BiPoly K) (P : K[X])
    (hp : P.natDegree≤ w) (cap : WeightedCap w W Q) :
    (infinityChart w W Q).eval (reflect w P)=reflect W (Q.eval P) := by
  rw [eval_sum _ _ Q.natDegree (infinity_ordinate w W Q),eval_sum Q P Q.natDegree le_rfl,reflect_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [infinity_coeff]
  by_cases z : Q.coeff j=0
  · simp [z,reflect_zero]
  have b := cap j z
  conv_rhs => rw [←show (W-j*w)+j*w=W by omega]
  rw [reflect_mul _ _ (by omega) (natDegree_pow_le_of_le _ hp),reflect_pow _ _ _ hp]

theorem eval_degree_le_of_cap (w W : ℕ) (Q : BiPoly K) (P : K[X])
    (hp : P.natDegree≤ w) (cap : WeightedCap w W Q) : (Q.eval P).natDegree≤ W := by
  rw [eval_sum Q P Q.natDegree le_rfl]
  apply natDegree_sum_le_of_forall_le
  intro j _
  by_cases e : Q.coeff j=0
  · simp [e]
  exact natDegree_mul_le.trans ((Nat.add_le_add_left (natDegree_pow_le_of_le j hp) _).trans (cap j e))

theorem reflection_order (P : K[X]) (W : ℕ) (pn : P≠0) (pw : P.natDegree≤ W) :
    rootMultiplicity 0 (reflect W P)=W-P.natDegree := by
  have rn : reflect W P≠0 := fun e => pn (reflect_eq_zero_iff.mp e)
  have lower : W-P.natDegree≤ rootMultiplicity 0 (reflect W P) := by
    apply (le_rootMultiplicity_iff rn).mpr
    simp only [C_0,sub_zero]
    apply X_pow_dvd_iff.mpr
    intro i il
    rw [coeff_reflect,revAt_le (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have upper : rootMultiplicity 0 (reflect W P)≤ W-P.natDegree := by
    by_contra! high
    have dvd := (le_rootMultiplicity_iff rn).mp
      (show W-P.natDegree+1≤ rootMultiplicity 0 (reflect W P) by omega)
    simp only [C_0,sub_zero] at dvd
    have zero := (X_pow_dvd_iff.mp dvd) (W-P.natDegree) (by omega)
    rw [coeff_reflect,revAt_le (by omega),show W-(W-P.natDegree)=P.natDegree by omega,
      coeff_natDegree] at zero
    exact leadingCoeff_ne_zero.mpr pn zero
  exact Nat.le_antisymm upper lower

end Coeff

section Graph
variable {K : Type*} [Field K] [CharP K 2]

private theorem coeff_euler (P : K[X]) (i : ℕ) :
    (X*P.derivative).coeff i=P.coeff i*(i:K) := by
  cases i with
  | zero => simp [coeff_X_mul]
  | succ j =>
    rw [mul_comm,coeff_mul_X,coeff_derivative]
    simp

theorem derivative_at_infinity (P : K[X]) (w : ℕ) (wpos : 0< w) (hp : P.natDegree≤ w) :
    reflect (w-1) P.derivative=C (w:K)*reflect w P+X*(reflect w P).derivative := by
  apply Polynomial.ext
  intro i
  rw [coeff_add,coeff_C_mul,coeff_euler,coeff_reflect,coeff_reflect]
  by_cases il : i< w
  · rw [revAt_le il.le,revAt_le (by omega : i≤ w-1),coeff_derivative]
    rw [show w-1-i+1=w-i by omega]
    have num : ((((w-1-i):ℕ):K)+1)=(w:K)+(i:K) := by
      have e : w-1-i+1+i=w := by omega
      have ec := congrArg (fun n : ℕ => (n:K)) e
      push_cast at ec
      linear_combination ec-CharTwo.add_self_eq_zero (i:K)
    rw [num]
    ring
  · rw [revAt_eq_self_of_lt (by omega : w-1 < i)]
    have n0 := (natDegree_derivative_le P).trans (Nat.sub_le_sub_right hp 1)
    rw [coeff_eq_zero_of_natDegree_lt (by omega : P.derivative.natDegree < i)]
    rcases eq_or_lt_of_le (Nat.le_of_not_gt il) with rfl|hi
    · linear_combination -(P.coeff (revAt w w))*CharTwo.add_self_eq_zero (w:K)
    · rw [revAt_eq_self_of_lt hi,coeff_eq_zero_of_natDegree_lt (hp.trans_lt hi)]
      simp

/-- The section at infinity is polynomial, and the quotient of the two
evaluated equations is the regular contact expression. -/
theorem infinity_graph (w H : ℕ) (wpos : 0< w) (f h : BiPoly K) (P : K[X])
    (hp : P.natDegree≤ w) (fc : WeightedCap w (H+(w-1)) f) (hc : WeightedCap w H h)
    (root : f.eval P=h.eval P*P.derivative) :
    let P' := reflect w P
    (infinityChart w (H+(w-1)) f).eval P'=
      (infinityChart w H h).eval P'*(C (w:K)*P'+X*P'.derivative) := by
  dsimp only
  rw [infinity_eval _ _ f P hp fc,infinity_eval _ _ h P hp hc,root,
    reflect_mul _ _ (eval_degree_le_of_cap w H h P hp hc)
      ((natDegree_derivative_le P).trans (Nat.sub_le_sub_right hp 1)),
    derivative_at_infinity P w wpos hp]

end Graph

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfPrefixInfinity6407

-- Source unit PrefixNativeRewards6407.lean
section UnitOfPrefixNativeRewards6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
local notation (priority := high) "X" => Polynomial.X

variable {K : Type*} [Field K] [CharP K 2]

theorem commonEvalOrder_powers (v w : BiPoly K) (u : K[X]) (nz : v.eval u≠0) (i : ℕ) :
    i≤ commonEvalOrder v w u ↔ X^i∣v.eval u ∧ X^i∣w.eval u := by
  have e (p : K[X]) (pn : p≠0) : i≤ rootMultiplicity 0 p ↔ X^i∣p := by
    simpa only [C_0,sub_zero] using (le_rootMultiplicity_iff (n := i) (a := 0) pn)
  unfold commonEvalOrder
  by_cases z : w.eval u=0
  · simp [z,e _ nz]
  · rw [if_neg z,le_min_iff,e _ nz,e _ z]

theorem regular_opening_reward (f h V W : BiPoly K) (P : K[X]) (x y : K)
    (fit : P.eval x=y) (root : f.eval P=h.eval P*P.derivative)
    (nz : h.eval P≠0) (ho : OrdinaryOrder (shiftBi x y h) 3)
    (ko : OrdinaryOrder (corrected (shiftBi x y f) (shiftBi x y h)) 5)
    (dv : blow (shiftBi x y h)=C (X:K[X])^3*V)
    (dw : blow (corrected (shiftBi x y f) (shiftBi x y h))=C (X:K[X])^5*W) :
    ∃ U : K[X], X*U=taylor x P-C y ∧ V.eval U≠0 ∧
      3+commonEvalOrder V W U=rootMultiplicity x (h.eval P) := by
  obtain ⟨_,V',W',dv',dw',U,_,u,each⟩ := chart_witness P x y fit root ho ko
  have eV : V'=V := mul_left_cancel₀ (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero)) (dv'.symm.trans dv)
  have eW : W'=W := mul_left_cancel₀ (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero)) (dw'.symm.trans dw)
  rw [eV,eW] at each
  have v : (X:K[X])^3*V.eval U=taylor x (h.eval P) := by
    have h₀ := congrArg (fun Q : BiPoly K => Q.eval U) dv
    have inner : (C (X:K[X])*X : BiPoly K).eval U=taylor x P-C y := by
      rw [eval_mul,eval_C,eval_X,u]
    simp only [blow,coe_compRingHom,eval_comp,inner,eval_mul,eval_pow,eval_C,shifted_eval] at h₀
    exact h₀.symm
  have vn : V.eval U≠0 := by
    intro hf
    rw [hf,mul_zero] at v
    exact nz ((taylorEquiv x).injective (by simpa using v.symm))
  have cond (j : ℕ) : j≤ commonEvalOrder V W U ↔ j+3≤ rootMultiplicity x (h.eval P) := by
    rw [commonEvalOrder_powers V W U vn,each,taylor_power_dvd]
    exact (le_rootMultiplicity_iff nz).symm
  have lo := (cond (commonEvalOrder V W U)).mp le_rfl
  have hi : rootMultiplicity x (h.eval P)≤ commonEvalOrder V W U+3 := by
    by_contra! g
    exact (Nat.not_succ_le_self _) ((cond (commonEvalOrder V W U+1)).mpr (by omega))
  exact ⟨U,u,vn,by omega⟩

/-- For an uncorrected graph chart the slope equation already accounts
for the entire common evaluation order. -/
theorem graph_reward (h f : BiPoly K) (P W : K[X]) (hn : h.eval P≠0)
    (hf : f.eval P=h.eval P*W) :
    commonEvalOrder h f P=rootMultiplicity 0 (h.eval P) := by
  unfold commonEvalOrder
  split_ifs with z
  · rfl
  · rw [hf,rootMultiplicity_mul (by rwa [←hf]),min_eq_left]
    omega

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfPrefixNativeRewards6407

-- Source unit PrefixResultantScale6407.lean
section UnitOfPrefixResultantScale6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X

private def colDegree {m n : ℕ} (j : Fin (m+n)) : ℕ :=
  j.addCases (fun i : Fin m => i.val) (fun i : Fin n => i.val)

private theorem colDegree_sum (m n : ℕ) :
    (∑ j : Fin (m+n),colDegree (m:=m) (n:=n) j)=(∑ i∈Finset.range m,i)+(∑ i∈Finset.range n,i) := by
  calc
    _ = ∑ j : Fin m⊕Fin n,colDegree (m:=m) (n:=n) (finSumFinEquiv j) :=
      (Fintype.sum_equiv (finSumFinEquiv : (Fin m⊕Fin n)≃Fin (m+n)) _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_sum_type]
      simp only [colDegree,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,
        Fin.addCases_left,Fin.addCases_right,
        Fin.sum_univ_eq_sum_range (fun i : ℕ => i)]

private theorem row_col_difference (m n : ℕ) :
    (∑ i : Fin (m+n),i.val)=(∑ j : Fin (m+n),colDegree (m:=m) (n:=n) j)+m*n := by
  have es : (∑ i∈Finset.range n,(m+i))=n*m+∑ i∈Finset.range n,i := by
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i),colDegree_sum,Finset.sum_range_add,es]
  ring

private theorem prod_pow_over {R V : Type*} [CommMonoid R]
    (s : Finset V) (r : R) (b : V→ℕ) :
    (∏ x∈s,r^(b x))=r^(∑ x∈s,b x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s h ih => rw [Finset.prod_insert h,Finset.sum_insert h,ih,pow_add]

/-- Padded resultant under a common linear ordinate scaling. The proof uses
diagonal row and column scalings of the Sylvester matrix. -/
theorem resultant_scale_variable {R : Type*} [CommRing R] [IsDomain R]
    (f g : R[X]) (m n : ℕ) (a : R) (an : a≠0) :
    resultant (f.comp (C a*X)) (g.comp (C a*X)) m n=a^(m*n)*resultant f g m n := by
  let rdiag : Matrix (Fin (m+n)) (Fin (m+n)) R := Matrix.diagonal (fun i => a^i.val)
  let cdiag : Matrix (Fin (m+n)) (Fin (m+n)) R := Matrix.diagonal (fun j => a^(colDegree (m:=m) (n:=n) j))
  have eq : sylvester (f.comp (C a*X)) (g.comp (C a*X)) m n*cdiag=
      rdiag*sylvester f g m n := by
    apply Matrix.ext
    intro i j
    dsimp only [rdiag,cdiag]
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    induction j using Fin.addCases with
    | left j =>
      simp only [colDegree,sylvester,Matrix.of_apply,Fin.addCases_left,comp_C_mul_X_coeff]
      split_ifs with h
      · have e : (i.val-j.val)+j.val=i.val := Nat.sub_add_cancel h.1
        rw [mul_assoc,←pow_add,e,mul_comm]
      · simp
    | right j =>
      simp only [colDegree,sylvester,Matrix.of_apply,Fin.addCases_right,comp_C_mul_X_coeff]
      split_ifs with h
      · have e : (i.val-j.val)+j.val=i.val := Nat.sub_add_cancel h.1
        rw [mul_assoc,←pow_add,e,mul_comm]
      · simp
  have d := congrArg Matrix.det eq
  rw [Matrix.det_mul,Matrix.det_mul] at d
  unfold rdiag cdiag at d
  rw [Matrix.det_diagonal,Matrix.det_diagonal,prod_pow_over,prod_pow_over,row_col_difference,pow_add] at d
  change resultant (f.comp (C a*X)) (g.comp (C a*X)) m n*
    a^(∑ j : Fin (m+n),colDegree (m:=m) (n:=n) j)=
      a^(∑ j : Fin (m+n),colDegree (m:=m) (n:=n) j)*a^(m*n)*resultant f g m n at d
  rw [mul_assoc] at d
  conv_lhs at d => rw [mul_comm]
  exact mul_left_cancel₀ (pow_ne_zero _ an) d

section Original
variable {K : Type*} [Field K] [CharP K 2]

theorem corrected_resultant (f h : BiPoly K) (hd : h.natDegree≤4) :
    resultant h (corrected f h) 4 5=(X:K[X])^4*resultant h f 4 5 := by
  unfold corrected
  rw [mul_comm X h,resultant_add_mul_right _ _ _ _ _ (by simp) hd,resultant_C_mul_right]

/-- The initial order-two site chart spends exactly eleven units of the
padded slope-free/slope resultant's spatial order. -/
theorem regular_opening_resultant (f h V W : BiPoly K) (hd : h.natDegree≤4)
    (hv : blow h=C (X:K[X])^3*V)
    (hw : blow (corrected f h)=C (X:K[X])^5*W) :
    (X:K[X])^11*resultant V W 4 5=resultant h f 4 5 := by
  have r : resultant (blow h) (blow (corrected f h)) 4 5=
      (X:K[X])^(4*5)*resultant h (corrected f h) 4 5 :=
    resultant_scale_variable h (corrected f h) 4 5 X X_ne_zero
  rw [hv,hw,←C_pow,←C_pow,resultant_C_mul_left,resultant_C_mul_right,corrected_resultant f h hd] at r
  simp only [←pow_mul,←mul_assoc,←pow_add] at r
  have l : (5*4+3*5:ℕ)=24+11 := by decide
  have rr : (4*5+4:ℕ)=24 := by decide
  have eq : (X:K[X])^24*(X^11*resultant V W 4 5)=X^24*resultant h f 4 5 := by
    simpa only [l,rr,pow_add,mul_assoc] using r
  exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) eq

end Original

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfPrefixResultantScale6407
