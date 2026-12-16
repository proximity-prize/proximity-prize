import ProximityPrize.SubmissionBinaryLower.PrefixBranch6407
import ProximityPrize.SubmissionBinaryLower.GroupOfPrefixForestResultant6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
local notation (priority := high) "X" => Polynomial.X

variable {K : Type*} [Field K] [CharP K 2]

noncomputable def sectionTail (s : K[X]) : K[X] := s /ₘ X

theorem sectionTail_eq (s : K[X]) : s=C (s.eval 0)+X*sectionTail s := by
  simpa [sectionTail,modByMonic_X] using (modByMonic_add_div s X).symm

noncomputable def JetTree.reward : {h : ℕ}→ JetTree K[X] h→ K[X]→ℕ
  | 0,t,s => if t.1.eval 0=s.eval 0 then t.2 else 0
  | _+1,t,s => if t.1.eval 0=s.eval 0 then
      t.2.1+(t.2.2.map (fun child => child.reward (sectionTail s))).sum else 0

private theorem native_blow_eq (p : BiPoly K) (y : K) :
    blow (shiftBi 0 y p)=p.comp (C (C y)+C (X:K[X])*X) := by
  have z : compRingHom (C (0:K)+X)=RingHom.id (K[X]) := by
    apply RingHom.ext
    intro q
    change q.comp (C (0:K)+X)=q
    simp
  change (shiftBi 0 y p).comp (C (X:K[X])*X)=_
  unfold shiftBi
  rw [z,Polynomial.map_id,comp_assoc,add_comp,C_comp,X_comp]

private abbrev baseRed : K[X] →+* K := evalRingHom 0

structure Extraction (B : ℕ) (p q : BiPoly K) (cap : ℕ) where
  trees : List (JetTree K[X] B)
  admissible : ∀ t∈trees,t.admissible baseRed
  distinct : trees.Pairwise (fun t u => baseRed t.center≠baseRed u.center)
  mass : (trees.map JetTree.mass).sum≤ cap
  left : ∀ t∈trees,t.satisfies X p
  right : ∀ t∈trees,t.satisfies X q
  earns : ∀ s : K[X],p.eval s≠0 → commonEvalOrder p q s≤ B →
    (trees.map (fun t => t.reward s)).sum=commonEvalOrder p q s

structure ExtractionRoots (B : ℕ) (p q : BiPoly K) (cap : ℕ) where
  core : Extraction B p q cap
  roots : ∀ y : K,0< B → (residue p).eval y=0 → (residue q).eval y=0 →
    ∃ t∈core.trees,t.center=C y
  exactRoots : ∀ t∈core.trees,∃ y : K,t.center=C y ∧
    OrdinaryOrder (shiftBi 0 y p) t.mass ∧ OrdinaryOrder (shiftBi 0 y q) t.mass ∧
    (¬OrdinaryOrder (shiftBi 0 y p) (t.mass+1) ∨ ¬OrdinaryOrder (shiftBi 0 y q) (t.mass+1))

private theorem sum_list_map {A : Type*} (T : Finset A) (f : A→ℕ) :
    (T.toList.map f).sum=∑ a∈T,f a :=
  Multiset.sum_map_toList _ _

/-- A primitive local pair has a finite forest accounting for every
section with common evaluation order at most B. -/
noncomputable def extractForestRoots (B : ℕ) (p q : BiPoly K) (cap : ℕ)
    (pn : p≠0) (qn : q≠0)
    (primitive : (residue p≠0 ∧ (residue p).natDegree≤ cap) ∨
      (residue q≠0 ∧ (residue q).natDegree≤ cap)) :
    ExtractionRoots B p q cap := by
  classical
  induction B generalizing p q cap with
  | zero =>
    exact ⟨⟨[],by simp,by simp,by simp,by simp,by simp,
      fun _ _ h => (Nat.eq_zero_of_le_zero h).symm⟩,
      fun _ pos => False.elim (by omega),by simp⟩
  | succ B ih =>
    let f := if residue p=0 then residue q else residue p
    have fn : f≠0 := by
      unfold f
      split_ifs with z
      · exact (primitive.resolve_left (by simp [z])).1
      · exact z
    let S := f.roots.toFinset.filter (fun y => (residue p).eval y=0 ∧ (residue q).eval y=0)
    have root (y : K) : y∈S ↔ (residue p).eval y=0 ∧ (residue q).eval y=0 := by
      constructor
      · exact fun h => (Finset.mem_filter.mp h).2
      · intro h
        apply Finset.mem_filter.mpr
        refine ⟨Multiset.mem_toFinset.mpr ((mem_roots fn).mpr ?_),h⟩
        unfold IsRoot f
        split_ifs <;> tauto
    have ex (y : S) := normalize_common_residue p q pn qn y.val
      ((root y.val).mp y.property).1 ((root y.val).mp y.property).2
    choose m v w props using ex
    have normalized (y : S) :
        (residue (v y)≠0 ∧ (residue (v y)).natDegree≤ m y) ∨
          (residue (w y)≠0 ∧ (residue (w y)).natDegree≤ m y) := by
      rcases props y with ⟨_,op,oq,ex,ep,eq,_⟩
      exact ex.elim (fun t => Or.inl
        ⟨reduced_nonzero_of_exact _ _ _ op t ep,reduced_degree_le _ _ _ ep⟩)
        (fun t => Or.inr ⟨reduced_nonzero_of_exact _ _ _ oq t eq,reduced_degree_le _ _ _ eq⟩)
    let E (y : S) := (ih (v y) (w y) (m y) (props y).2.2.2.2.2.2.1
      (props y).2.2.2.2.2.2.2.1 (normalized y)).core
    let T (y : S) : JetTree K[X] (B+1) := (C y.val,m y,(E y).trees)
    let L := S.attach.toList.map T
    have site (t : JetTree K[X] (B+1)) (mem : t∈L) : ∃ y : S, T y=t := by
      obtain ⟨y,_,e⟩ := List.mem_map.mp mem
      exact ⟨y,e⟩
    refine ⟨⟨L,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
    · intro t ht
      obtain ⟨y,rfl⟩ := site t ht
      exact ⟨(props y).1,(E y).mass,(E y).distinct,(E y).admissible⟩
    · rw [List.pairwise_map]
      apply List.Pairwise.imp_of_mem _ (Finset.nodup_toList _)
      intro a b _ _ ne
      change (C a.val : K[X]).eval 0≠(C b.val : K[X]).eval 0
      simpa using fun e : a.val=b.val => ne (Subtype.ext e)
    · let M (y : K) := if hy : y∈S then m ⟨y,hy⟩ else 0
      have t : (L.map JetTree.mass).sum=∑ y∈S,M y := by
        simp only [L,List.map_map,sum_list_map]
        rw [←Finset.sum_attach S M]
        apply Finset.sum_congr rfl
        intro y _
        change m y = M y.val
        exact (show M y.val = m ⟨y.val,y.property⟩ from dif_pos y.property).symm
      rw [t]
      rcases primitive with ⟨pn₀,dc⟩ | ⟨qn₀,dc⟩
      · exact (sum_root_weights p pn₀ S M (fun y hy => by
          rw [show M y=m ⟨y,hy⟩ from dif_pos hy]; exact (props ⟨y,hy⟩).2.1)).trans dc
      · exact (sum_root_weights q qn₀ S M (fun y hy => by
          rw [show M y=m ⟨y,hy⟩ from dif_pos hy]; exact (props ⟨y,hy⟩).2.2.1)).trans dc
    · intro t ht
      obtain ⟨y,rfl⟩ := site t ht
      refine ⟨v y,?_,(E y).left⟩
      have z := (props y).2.2.2.2.1
      rw [native_blow_eq,←C_pow] at z
      exact z
    · intro t ht
      obtain ⟨y,rfl⟩ := site t ht
      refine ⟨w y,?_,(E y).right⟩
      have z := (props y).2.2.2.2.2.1
      rw [native_blow_eq,←C_pow] at z
      exact z
    · intro s sn sc
      have sumL : (L.map (fun t => t.reward s)).sum=∑ y∈S.attach,(T y).reward s := by
        simp [L,List.map_map,sum_list_map,Function.comp_def]
      rw [sumL]
      by_cases sr : s.eval 0∈S
      · let y : S := ⟨s.eval 0,sr⟩
        have good := (props y).2.2.2.2.2.2.2.2 s (sectionTail s) (sectionTail_eq s) sn
        rw [Finset.sum_eq_single y]
        · change (if (C y.val : K[X]).eval 0=s.eval 0 then _ else 0)=_
          rw [if_pos (by simp [y])]
          have pos := (props y).1
          rw [(E y).earns _ good.1 (by omega)]
          exact good.2.symm
        · intro z _ ne
          change (if (C z.val : K[X]).eval 0=s.eval 0 then _ else 0)=0
          rw [if_neg (fun eq => ne (Subtype.ext (by simpa [y] using eq)))]
        · simp
      · rw [Finset.sum_eq_zero]
        · apply Eq.symm
          apply Nat.eq_zero_of_not_pos
          intro positive
          exact sr ((root _).mpr ((common_eval_positive p q s sn).mp positive))
        · intro y _
          change (if (C y.val : K[X]).eval 0=s.eval 0 then _ else 0)=0
          rw [if_neg (by intro eq; have e : y.val=s.eval 0 := by simpa using eq
                         exact sr (e ▸ y.property))]

    · intro y _ hp hq
      have ys : y∈S := (root y).mpr ⟨hp,hq⟩
      refine ⟨T ⟨y,ys⟩,?_,rfl⟩
      exact List.mem_map.mpr ⟨⟨y,ys⟩,by simp,rfl⟩
    · intro t ht
      obtain ⟨y,rfl⟩ := site t ht
      exact ⟨y.val,rfl,(props y).2.1,(props y).2.2.1,(props y).2.2.2.1⟩


end ProximityPrize.SubmissionBinaryLower.B6407Prefix
