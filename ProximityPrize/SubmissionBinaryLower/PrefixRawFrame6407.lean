import ProximityPrize.SubmissionBinaryLower.PrefixKeyWeights6407
import ProximityPrize.SubmissionBinaryLower.PrefixRawProfile6407
set_option Elab.async false

-- merged module PrefixForestKeys6407
section Merged_PrefixForestKeys6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option Elab.async false

variable {L : Type*} [Field L] [CharP L 2]

noncomputable def ExtractionRoots.flat {B : ℕ} {p q : BiPoly L} {cap : ℕ}
    (E : ExtractionRoots B p q cap) : List (Event L) := E.core.trees.flatMap JetTree.entries

theorem ExtractionRoots.flat_distinct {B : ℕ} {p q : BiPoly L} {cap : ℕ}
    (E : ExtractionRoots B p q cap) : E.flat.Pairwise (fun a b => a.1≠b.1) :=
  forest_entries_distinct E.core.trees E.core.admissible E.core.distinct

noncomputable def ExtractionRoots.weight {B : ℕ} {p q : BiPoly L} {cap : ℕ}
    (E : ExtractionRoots B p q cap) (key : List L) : ℕ :=
  eventWeight E.flat E.flat_distinct key

theorem root_entry {B : ℕ} (t : JetTree L[X] B) :
    ([t.center.eval 0],t.mass)∈t.entries := by
  cases B <;> simp [JetTree.entries,JetTree.mass,JetTree.center]

/-- The full common-root forest contains all genuine first coordinates,
and its root weights are the actual common local multiplicities. -/
theorem ExtractionRoots.first_weight {B : ℕ} {p q : BiPoly L} {cap : ℕ}
    (E : ExtractionRoots B p q cap) (Bpos : 0<B) (x : L) (m : ℕ)
    (pos : 0<m) (op : OrdinaryOrder (shiftBi 0 x p) m) (oq : OrdinaryOrder (shiftBi 0 x q) m)
    (precise : ¬OrdinaryOrder (shiftBi 0 x p) (m+1) ∨ ¬OrdinaryOrder (shiftBi 0 x q) (m+1)) :
    [x]∈eventKeys E.flat ∧ E.weight [x]=m := by
  have hp := (shift_order_one_iff p x).mp (ordinaryOrder_mono _ (by omega) op)
  have hq := (shift_order_one_iff q x).mp (ordinaryOrder_mono _ (by omega) oq)
  obtain ⟨t,ht,tx⟩ := E.roots x Bpos hp hq
  obtain ⟨y,ty,pOrd,qOrd,exact⟩ := E.exactRoots t ht
  have xy : x=y := C_injective (tx.symm.trans ty)
  subst y
  have same : t.mass=m := by
    apply le_antisymm
    · by_contra! big
      exact precise.elim (fun z => z (ordinaryOrder_mono _ big pOrd))
        (fun z => z (ordinaryOrder_mono _ big qOrd))
    · by_contra! big
      exact exact.elim (fun z => z (ordinaryOrder_mono _ big op))
        (fun z => z (ordinaryOrder_mono _ big oq))
  have loc : ([x],m)∈t.entries := by
    have e := root_entry t
    rwa [tx,eval_C,same] at e
  have member : ([x],m)∈E.flat := List.mem_flatMap.mpr ⟨t,ht,loc⟩
  exact ⟨Finset.mem_image.mpr ⟨([x],m),List.mem_toFinset.mpr member,rfl⟩,
    eventWeight_mem E.flat E.flat_distinct _ member⟩

theorem ExtractionRoots.first_exact {B : ℕ} {p q : BiPoly L} {cap : ℕ}
    (E : ExtractionRoots B p q cap) (x : L) (mem : [x]∈eventKeys E.flat) :
    let m := E.weight [x]
    0<m ∧ OrdinaryOrder (shiftBi 0 x p) m ∧ OrdinaryOrder (shiftBi 0 x q) m := by
  intro m
  have got : ([x],m)∈E.flat := eventWeight_cover E.flat E.flat_distinct [x] mem
  obtain ⟨t,ht,atT⟩ := List.mem_flatMap.mp got
  have e := t.entries_singleton_weight _ atT (by rfl)
  have e1 : x=t.center.eval 0 := (List.cons.inj (congrArg Prod.fst e)).1
  have e2 : m=t.mass := congrArg Prod.snd e
  obtain ⟨y,ty,op,oq,_⟩ := E.exactRoots t ht
  rw [ty,eval_C] at e1
  subst y
  rw [e2]
  exact ⟨t.admissible_mass (evalRingHom 0) (E.core.admissible t ht),op,oq⟩

theorem ExtractionRoots.nonroot_absent {B : ℕ} {p q : BiPoly L} {cap : ℕ}
    (E : ExtractionRoots B p q cap) (x : L)
    (no : ¬((residue p).eval x=0 ∧ (residue q).eval x=0)) :
    [x]∉eventKeys E.flat := by
  intro mem
  have ⟨pos,op,oq⟩ := E.first_exact x mem
  exact no ⟨(shift_order_one_iff _ _).mp (ordinaryOrder_mono _ (by omega) op),
    (shift_order_one_iff _ _).mp (ordinaryOrder_mono _ (by omega) oq)⟩

private theorem sum_map_flatMap {A B : Type*} (f : A→List B) (g : B→ℕ) (l : List A) :
    ((l.flatMap f).map g).sum=(l.map (fun a => ((f a).map g).sum)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons,List.map_append,List.sum_append,ih]

private theorem list_fixed_head_cost {B : ℕ} (fs : List (JetTree L[X] B))
    (sep : fs.Pairwise (fun f g => f.center.eval 0≠g.center.eval 0)) (T : JetTree L[X] B)
    (found : T∈fs) (x : L) (site : T.center.eval 0=x) :
    ((fs.flatMap JetTree.entries).map
      (fun j => if j.1.length=2 ∧ j.1.head?=some x then j.2 else 0)).sum=
      (T.entries.map (fun j => if j.1.length=2 then j.2 else 0)).sum := by
  classical
  let g (f : JetTree L[X] B) :=
    (f.entries.map (fun j => if j.1.length=2 ∧ j.1.head?=some x then j.2 else 0)).sum
  have good : g T=(T.entries.map (fun j => if j.1.length=2 then j.2 else 0)).sum := by
    unfold g
    apply congrArg List.sum
    apply List.map_congr_left
    intro e here
    obtain ⟨_,k⟩ := T.entries_head _ here
    rw [k]
    simp [site]
  have no (t : JetTree L[X] B) (ne : t.center.eval 0≠x) : g t=0 := by
    unfold g
    have e : t.entries.map (fun j => if j.1.length=2 ∧ j.1.head?=some x then j.2 else 0)=
        t.entries.map (fun _ => 0) := by
      apply List.map_congr_left
      intro j hj
      obtain ⟨_,k⟩ := t.entries_head _ hj
      simp [k,ne]
    rw [e]
    simp
  rw [sum_map_flatMap,←good]
  change (fs.map g).sum=g T
  induction fs with
  | nil => simp at found
  | cons t fs ih =>
    obtain ⟨distinct,all⟩ := List.pairwise_cons.mp sep
    rcases List.mem_cons.mp found with rfl | stay
    · simp only [List.map_cons,List.sum_cons]
      have e : fs.map g=fs.map (fun _ => 0) := by
        apply List.map_congr_left
        intro j hj
        exact no _ (fun eq => distinct _ hj (by rw [eq,site]))
      rw [e]
      simp
    · have n : t.center.eval 0≠x := (distinct _ stay).trans_eq site
      simp only [List.map_cons,List.sum_cons,no t n,zero_add]
      exact ih all stay

theorem ExtractionRoots.second_mass {B : ℕ} {p q : BiPoly L} {cap : ℕ}
    (E : ExtractionRoots B p q cap) (x : L) (mem : [x]∈eventKeys E.flat) :
    (∑ k∈(eventKeys E.flat).filter (fun k => k.length=2 ∧ k.head?=some x),E.weight k)
      ≤E.weight [x] := by
  classical
  have got := eventWeight_cover E.flat E.flat_distinct [x] mem
  obtain ⟨T,hT,rt⟩ := List.mem_flatMap.mp got
  have eq := T.entries_singleton_weight _ rt (by rfl)
  have key := (List.cons.inj (congrArg Prod.fst eq)).1
  have w := congrArg Prod.snd eq
  rw [Finset.sum_filter]
  unfold ExtractionRoots.weight
  rw [eventWeight_sum E.flat E.flat_distinct (fun k m =>
    if k.length=2 ∧ k.head?=some x then m else 0)]
  unfold ExtractionRoots.flat
  have split := list_fixed_head_cost E.core.trees E.core.distinct T hT x key.symm
  rw [split]
  exact (T.second_key_mass (E.core.admissible T hT)).trans_eq w.symm

end ProximityPrize.SubmissionBinaryLower.B6407Prefix

end Merged_PrefixForestKeys6407

-- merged module PrefixRawFrame6407
section Merged_PrefixRawFrame6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5500
set_option Elab.async false
local notation (priority := high) "X" => Polynomial.X

variable {L : Type*} [Field L] [CharP L 2] [Infinite L]

theorem double_shift (q : BiPoly L) (x y : L) :
    shiftBi 0 y (shiftBi x 0 q)=shiftBi x y q := by
  have z : compRingHom (C (0:L)+X)=RingHom.id (L[X]) := by
    apply RingHom.ext
    intro r
    change r.comp (C (0:L)+X)=r
    simp
  unfold shiftBi
  rw [z,Polynomial.map_id]
  simp

structure RawFrame (B : ℕ) (x : L) (f h : BiPoly L) where
  cap : ℕ
  cap_le : cap≤5
  tree : ExtractionRoots B (shiftBi x 0 h) (shiftBi x 0 f) cap
  spending : (X:L[X])^((tree.core.trees.map JetTree.squareMass).sum)∣
    taylor x (resultant f h 5 4)
  earned : ∀ P : L[X],h.eval P≠0 → f.eval P=h.eval P*P.derivative →
    rootMultiplicity x (h.eval P)≤B →
    eventReward tree.flat (taylor x P)=rootMultiplicity x (h.eval P)

private theorem swapped (f h : BiPoly L) : resultant h f 4 5=resultant f h 5 4 := by
  simpa only [show (-1 : L[X])^(4*5:ℕ)=1 by norm_num,one_mul] using resultant_comm h f 4 5

theorem finite_raw_frame (B : ℕ) (f h : BiPoly L) (x : L)
    (fc : f.natDegree≤5) (hc : h.natDegree=4)
    (ir : Irreducible (C f+C h*X : ContactPoly L)) (rn : resultant f h 5 4≠0) :
    Nonempty (RawFrame B x f h) := by
  let fX := shiftBi x 0 f
  let hX := shiftBi x 0 h
  have hd : hX.natDegree=4 := (shift_degree h x 0).trans hc
  have fd : fX.natDegree≤5 := (shift_degree f x 0).le.trans fc
  have ee : resultant hX fX 4 5=taylor x (resultant f h 5 4) := by
    rw [shift_resultant_exact_left h f x 0 4 5 hc fc,swapped]
    simp [taylor_apply,add_comm]
  have no : resultant hX fX 4 5≠0 := by
    rw [ee]
    exact fun z => rn ((taylorEquiv x).injective (by simpa using z))
  have fne : fX≠0 := by
    intro z
    apply no
    rw [z,resultant_zero_right]
    simp
  have hne : hX≠0 := by
    intro z
    apply no
    rw [z,resultant_zero_left]
    simp
  have hn : h≠0 := by
    intro z
    rw [z,natDegree_zero] at hc
    omega
  obtain ⟨cap,cap_le,E,budget⟩ := extract_local_budget_roots B hX fX 4 5
    (by decide) (by decide) hd.le fd hne fne (spatial_shift_primitive f h hn ir x).symm
  rw [ee] at budget
  refine ⟨⟨cap,by simpa using cap_le,E,budget,?_⟩⟩
  intro P nz graph bound
  have he : hX.eval (taylor x P)=taylor x (h.eval P) := by
    simpa only [C_0,sub_zero] using shifted_eval P h x 0
  have fe : fX.eval (taylor x P)=taylor x (f.eval P) := by
    simpa only [C_0,sub_zero] using shifted_eval P f x 0
  have hn' : hX.eval (taylor x P)≠0 := by
    rw [he]
    exact fun z => nz ((taylorEquiv x).injective (by simpa using z))
  have eq : fX.eval (taylor x P)=hX.eval (taylor x P)*(taylor x P).derivative := by
    rw [he,fe,graph,taylor_mul,taylor_derivative]
  have er : commonEvalOrder hX fX (taylor x P)=rootMultiplicity x (h.eval P) := by
    rw [graph_reward hX fX _ _ hn' eq,he]
    have rel (m : ℕ) : m≤rootMultiplicity 0 (taylor x (h.eval P))↔
        m≤rootMultiplicity x (h.eval P) := by
      have nn : taylor x (h.eval P)≠0 := by rwa [he] at hn'
      rw [le_rootMultiplicity_iff nn,le_rootMultiplicity_iff nz,C_0,sub_zero]
      exact taylor_power_dvd _ _ _
    exact le_antisymm ((rel _).mp le_rfl) ((rel _).mpr le_rfl)
  have flatten (fs : List (JetTree L[X] B)) :
      eventReward (fs.flatMap JetTree.entries) (taylor x P)=
        (fs.map (fun t => t.reward (taylor x P))).sum := by
    induction fs with
    | nil => rfl
    | cons t rest ih =>
      unfold eventReward at ih ⊢
      rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
        t.entries_reward,ih]
  rw [ExtractionRoots.flat,flatten]
  exact (E.core.earns _ hn' (by rw [er]; exact bound)).trans er

theorem RawFrame.cost {B : ℕ} {x : L} {f h : BiPoly L} (R : RawFrame B x f h) :
    eventCost R.tree.flat≤rootMultiplicity x (resultant f h 5 4) ∨ resultant f h 5 4=0 := by
  by_cases n : resultant f h 5 4=0
  · exact Or.inr n
  left
  have eq (fs : List (JetTree L[X] B)) : eventCost (fs.flatMap JetTree.entries)=
      (fs.map JetTree.squareMass).sum := by
    induction fs with
    | nil => rfl
    | cons t rest ih =>
      unfold eventCost at ih ⊢
      rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
        t.entries_squareMass,ih]
  rw [ExtractionRoots.flat,eq,le_rootMultiplicity_iff n,←taylor_power_dvd]
  exact R.spending

end ProximityPrize.SubmissionBinaryLower.B6407Prefix

end Merged_PrefixRawFrame6407
