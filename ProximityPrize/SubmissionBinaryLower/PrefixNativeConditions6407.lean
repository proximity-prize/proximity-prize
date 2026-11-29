import ProximityPrize.SubmissionBinaryLower.PrefixEraseOrigin6407
import ProximityPrize.SubmissionBinaryLower.PrefixTangentBlock6407
import ProximityPrize.SubmissionBinaryLower.PrefixWrongOrdinate6407
set_option Elab.async false

-- merged module PrefixReceiverBlocks6407
section Merged_PrefixReceiverBlocks6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

open Polynomial ProximityPrize.Benchmark
open B6407Prefix B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 6500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation (priority := high) "X" => Polynomial.X

variable {L : Type} [Field L] [CharP L 2] [Infinite L]

structure ReceiverConditions (f h : BiPoly L) (x y : L) (j : Fin 4) where
  zero : j=0 → ¬((residue (shiftBi x 0 h)).eval y=0 ∧ (residue (shiftBi x 0 f)).eval y=0)
  rawOrder : j=1 ∨ j=2 → ∃ m : ℕ,(m=2*j.val-1 ∨ m=2*j.val) ∧
      OrdinaryOrder (shiftBi x y h) m ∧ OrdinaryOrder (shiftBi x y f) m ∧
      (¬OrdinaryOrder (shiftBi x y h) (m+1) ∨ ¬OrdinaryOrder (shiftBi x y f) (m+1))
  offered : ∀ m,0<m → m%2=0 →
    OrdinaryOrder (shiftBi x y h) m → OrdinaryOrder (shiftBi x y f) m →
    (¬OrdinaryOrder (shiftBi x y h) (m+1) ∨ ¬OrdinaryOrder (shiftBi x y f) (m+1)) →
    ∃ A : Finset L,A.card≤m+1 ∧ ∀ P : L[X],
      P.eval x=y → f.eval P=h.eval P*P.derivative → (taylor x P).coeff 1∈A
  twoFibre : j=2 → ∃ a : L,residue (shiftBi x y h)=monomial 4 a
  correction : j=2 → OrdinaryOrder (shiftBi x y h) 3 ∧
      OrdinaryOrder (corrected (shiftBi x y f) (shiftBi x y h)) 5
  third : j=3 → OrdinaryOrder (shiftBi x y h) 5 ∧ ¬OrdinaryOrder (shiftBi x y h) 6 ∧
      OrdinaryOrder (corrected (shiftBi x y f) (shiftBi x y h)) 7

private theorem matches_fit (y : L) (P : L[X]) (x : L) :
    keyMatches [y] (taylor x P) ↔ P.eval x=y := by
  simp [keyMatches,coeff_zero_eq_eval_zero,taylor_eval]

private theorem enlarge_offered (A : Finset L) (limit : ℕ) (lo : 0<limit) (hi : A.card≤limit) :
    ∃ A' : Finset L,A'.Nonempty ∧ A⊆A' ∧ A'.card≤limit := by
  classical
  by_cases e : A.Nonempty
  · exact ⟨A,e,Finset.Subset.rfl,hi⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp e]
    exact ⟨{0},by simp,by simp,by rw [Finset.card_singleton]; omega⟩

/-- Elementary native receiver case assembly from exact local contact
orders. Only roots and the synthesized fitting tangent alphabet enter. -/
theorem receiver_block (S : Finset (K[X])) (ι : K→+*L)
    (B : ℕ) (Bpos : 0<B) (x y : L) (j : Fin 4)
    (f h : BiPoly L) (fc : f.natDegree≤5) (hc : h.natDegree=4)
    (ir : Irreducible (C f+C h*X : ContactPoly L)) (rn : resultant f h 5 4≠0)
    (order : ReceiverConditions f h x y j)
    (graph : ∀ P∈S,h.eval (P.map ι)≠0 ∧
      f.eval (P.map ι)=h.eval (P.map ι)*(P.map ι).derivative)
    (bounds : ∀ P∈S,rootMultiplicity x (h.eval (P.map ι))≤B)
    (forced : j=3 → ∀ P∈S,(P.map ι).eval x=y)
    (fit : K[X] → ℕ)
    (bit : ∀ P∈S,fit P=if (P.map ι).eval x=y then 1 else 0) :
    ∃ blk : CenterBlock S (fun P => taylor x (P.map ι)) (some j)
        (rootMultiplicity x (resultant f h 5 4))
        (fun P => rootMultiplicity x (h.eval (P.map ι))) fit,
      ∃ o : blk.keys,o.val=[y] ∧ 0<blk.center o := by
  classical
  let cost := rootMultiplicity x (resultant f h 5 4)
  let sec (P : K[X]) := taylor x (P.map ι)
  let val (P : K[X]) := rootMultiplicity x (h.eval (P.map ι))
  have bit' (P : K[X]) (hP : P∈S) :
      fit P=if keyMatches [y] (sec P) then 1 else 0 := by simpa [sec,matches_fit] using bit P hP
  have forced' (eq : j=3) (P : K[X]) (hP : P∈S) : keyMatches [y] (sec P) :=
    (matches_fit _ _ _).mpr (forced eq P hP)
  have pure {k : ℕ} (E : ChartEvents (taylor x (resultant f h 5 4)) k)
      (kEq : k=orderDebit j) (no : ∀ e∈E.entries,1<e.1.length)
      (valEq : ∀ P∈S,eventReward E.entries (sec P)+orderWeight j*fit P=val P) :
      ∃ blk : CenterBlock S sec (some j) cost val fit,∃ o : blk.keys,
        o.val=[y] ∧ 0<blk.center o := by
    have paid : eventCost E.entries+orderDebit j≤cost := by
      apply (le_rootMultiplicity_iff rn).mpr
      apply (taylor_power_dvd _ _ _).mp
      rw [add_comm,←kEq]
      exact E.spend
    apply pure_chart_block S sec j val fit cost E.entries y E.distinct _ E.positive E.weight_le
      E.nonemptyKey paid valEq bit' forced'
    intro h
    obtain ⟨a,mem,eq⟩ := Finset.mem_image.mp h
    have z := no a (List.mem_toFinset.mp mem)
    rw [eq,List.length_cons,List.length_nil] at z
    omega
  by_cases order3 : j=3
  · obtain ⟨a,b,c⟩ := order.third order3
    obtain ⟨E,len,reward⟩ := finite_third_chart B f h x y fc hc rn a b c
    apply pure E (by rw [order3]; rfl) len
    intro P hP
    have r := reward (P.map ι) (forced order3 P hP) (graph P hP).1 (graph P hP).2 (bounds P hP)
    rw [bit P hP,if_pos (forced order3 P hP),order3]
    exact r
  by_cases reg2 : j=2 ∧ ∃ a : L,a≠0 ∧ residue (shiftBi x y h)=monomial 4 a
  · obtain ⟨j2,a,an,af⟩ := reg2
    have corr := order.correction j2
    obtain ⟨E,len,reward⟩ := finite_regular_chart B f h x y a fc hc an rn corr.1 corr.2 af
    apply pure E (by rw [j2]; rfl) len
    intro P hP
    rw [bit P hP,j2]
    by_cases b : (P.map ι).eval x=y <;>
      simpa [b,orderWeight,sec,val] using reward (P.map ι) (graph P hP).1 (graph P hP).2 (bounds P hP)
  obtain ⟨R⟩ := finite_raw_frame B f h x fc hc ir rn
  let E := R.tree
  have spend : eventCost E.flat≤cost := R.cost.resolve_right rn
  have weight (P : K[X]) (hP : P∈S) :
      eventReward E.flat (sec P)=val P :=
    R.earned (P.map ι) (graph P hP).1 (graph P hP).2 (bounds P hP)
  have pp (j : Event L) (hj : j∈E.flat) : 0<j.2 := by
    obtain ⟨T,ht,hi⟩ := List.mem_flatMap.mp hj
    exact T.entries_pos (E.core.admissible T ht) _ hi
  have nn (j : Event L) (hj : j∈E.flat) : j.1≠[] := by
    obtain ⟨T,_,hi⟩ := List.mem_flatMap.mp hj
    exact T.entries_nonempty_key _ hi
  have small (j : Event L) (hj : j∈E.flat) : j.2≤5 := by
    obtain ⟨T,ht,hi⟩ := List.mem_flatMap.mp hj
    have tm : T.mass≤(E.core.trees.map JetTree.mass).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨T,ht,rfl⟩)
    exact (T.entries_weight_le (E.core.admissible T ht) _ hi).trans
      (tm.trans (E.core.mass.trans R.cap_le))
  by_cases j0 : j=0
  · have absent : [y]∉eventKeys E.flat := E.nonroot_absent y (order.zero j0)
    apply pure_chart_block S sec j val fit cost E.flat y E.flat_distinct absent pp small nn _ _ bit' forced'
    · rw [j0]; exact spend
    · intro P hP
      rw [j0]
      simpa only [orderWeight,Matrix.cons_val_zero,zero_mul,add_zero] using weight P hP
  have j12 : j=1 ∨ j=2 := by
    fin_cases j <;> simp_all
  obtain ⟨m,ms,hm,fm,precise⟩ := order.rawOrder j12
  have mpos : 0<m := by rcases j12 with e|e <;> rw [e] at ms <;> omega
  have rr := E.first_weight Bpos y m mpos
    (by simpa [double_shift] using hm) (by simpa [double_shift] using fm)
    (by simpa [double_shift] using precise)
  rcases ms with mOdd|mEven
  · by_cases j1 : j=1
    · have we : m=orderWeight j := by rw [j1] at mOdd ⊢; exact mOdd
      have he : ([y],orderWeight j)∈E.flat := by
        have hh : ([y],E.weight [y])∈E.flat := eventWeight_cover E.flat E.flat_distinct _ rr.1
        rwa [rr.2,we] at hh
      exact drop_root_chart_block S sec j val fit cost E.flat y E.flat_distinct he pp small nn
        (by rw [j1]; norm_num [orderWeight,orderDebit]; omega) weight bit' forced'
    · have j2 : j=2 := j12.resolve_left j1
      obtain ⟨a,eq⟩ := order.twoFibre j2
      have a0 : a=0 := by
        by_contra n
        exact reg2 ⟨j2,a,n,eq⟩
      rw [a0,monomial_zero_right] at eq
      have h0 : residue (shiftBi x 0 h)=0 := by
        rw [shifted_fibre] at eq ⊢
        have nq := (taylorEquiv y).injective (by simpa using eq)
        simp [nq]
      have fP : residue (shiftBi x 0 f)≠0 := by
        have hn : h≠0 := by intro z; rw [z,natDegree_zero] at hc; omega
        exact (spatial_shift_primitive f h hn ir x).resolve_right (not_not.mpr h0)
      have fd : (residue (shiftBi x 0 f)).natDegree≤5 :=
        natDegree_map_le.trans ((shift_degree f x 0).le.trans fc)
      have land (P : K[X]) (hP : P∈S) : [(sec P).eval 0]∈eventKeys E.flat := by
        have ho : (residue (shiftBi x 0 h)).eval ((sec P).eval 0)=0 := by rw [h0,eval_zero]
        have fo : (residue (shiftBi x 0 f)).eval ((sec P).eval 0)=0 := by
          rw [←eval_residue]
          have pF : (shiftBi x 0 f).eval (sec P)=taylor x (f.eval (P.map ι)) := by
            simpa only [sec,C_0,sub_zero] using shifted_eval (P.map ι) f x 0
          have pH : (shiftBi x 0 h).eval (sec P)=taylor x (h.eval (P.map ι)) := by
            simpa only [sec,C_0,sub_zero] using shifted_eval (P.map ι) h x 0
          rw [pF,(graph P hP).2,taylor_mul,eval_mul,←pH,eval_residue,ho,zero_mul]
        obtain ⟨t,ht,te⟩ := E.roots _ Bpos ho fo
        have entry := root_entry t
        rw [te,eval_C] at entry
        exact Finset.mem_image.mpr ⟨_,List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨t,ht,entry⟩),rfl⟩
      have mw : E.weight [y]=3 := by rw [rr.2,mOdd,j2] <;> rfl
      rw [j2]
      exact order_two_wrong_block S sec cost val fit y E R.cap_le rr.1 mw fP fd spend weight bit' land
  · have ev : m%2=0 := by omega
    obtain ⟨A,capA,relation⟩ := order.offered m mpos ev hm fm precise
    obtain ⟨A',ne,inc,rest⟩ := enlarge_offered A (m+1) (by omega) capA
    have offered (P : K[X]) (hP : P∈S) (fits : keyMatches [y] (sec P)) :
        (sec P).coeff 1∈A' := inc (relation (P.map ι) ((matches_fit _ _ _).mp fits) (graph P hP).2)
    rcases j12 with j1|j2
    · have w2 : E.weight [y]=(if false then 4 else 2) := by rw [rr.2,mEven,j1] <;> rfl
      rw [j1]
      exact tangent_patch_block S sec false cost val fit y E R.cap_le rr.1 w2 spend weight
        bit' A' ne (by rw [mEven,j1] at rest; exact rest) offered
    · have w4 : E.weight [y]=(if true then 4 else 2) := by rw [rr.2,mEven,j2] <;> rfl
      rw [j2]
      exact tangent_patch_block S sec true cost val fit y E R.cap_le rr.1 w4 spend weight
        bit' A' ne (by rw [mEven,j2] at rest; exact rest) offered

end ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

end Merged_PrefixReceiverBlocks6407

-- merged module PrefixNativeConditions6407
section Merged_PrefixNativeConditions6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407Prefix B6407Table4Common B6401ContactKerD B6401KerDOrders B6401QuotInterp
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5800
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

variable {L : Type} [Field L] [CharP L 2]

private theorem map_order_iff (ι : K→+*L) (p : BiPoly K) (m : ℕ) :
    OrdinaryOrder (p.map (mapRingHom ι)) m ↔ OrdinaryOrder p m := by
  change (∀ a b,a+b<m→_) ↔ _
  simp only [coeff_map,coe_mapRingHom,map_eq_zero,OrdinaryOrder]

private theorem map_corrected (ι : K→+*L) (f h : BiPoly K) :
    (corrected f h).map (mapRingHom ι)=
      corrected (f.map (mapRingHom ι)) (h.map (mapRingHom ι)) := by
  simp [corrected,map_add,map_mul,Polynomial.map_C,Polynomial.map_X]

private theorem map_residue (ι : K→+*L) (h : BiPoly K) :
    residue (h.map (mapRingHom ι))=(residue h).map ι := by
  unfold residue
  rw [Polynomial.map_map,Polynomial.map_map]
  congr 1
  apply RingHom.ext
  intro p
  change (p.map ι).eval 0=ι (p.eval 0)
  rw [eval_map,←map_zero ι,eval₂_at_apply]

private theorem zero_shift (p : BiPoly K) : shiftBi 0 0 p=p := by
  have e : compRingHom (C (0:K)+X)=RingHom.id (K[X]) := by
    apply RingHom.ext
    intro q
    change q.comp (C (0:K)+X)=q
    simp
  unfold shiftBi
  rw [e,Polynomial.map_id]
  simp

theorem native_receiver_conditions [Infinite L] (ι : K→+*L)
    (D : KerD45Data) (i : I) (cap : D.k i≤3)
    (shape : D.F=(C D.f0+C D.f1*X : ContactPoly K))
    (ir : Irreducible (C D.f0+C D.f1*X : ContactPoly K))
    (exactContact : ¬twOrdGE
      (∑ e,locC (D.f_coord e)*kerDLocalPoly (BinaryIRSProfile.domain i) (D.y i) e.val) (D.k i+1)) :
    ReceiverConditions (D.f0.map (mapRingHom ι)) (D.f1.map (mapRingHom ι))
      (ι (BinaryIRSProfile.domain i)) (ι (D.y i)) ⟨D.k i,by omega⟩ := by
  let x := BinaryIRSProfile.domain i
  let y := D.y i
  let sf := shiftBi x y D.f0
  let sh := shiftBi x y D.f1
  let f := D.f0.map (mapRingHom ι)
  let h := D.f1.map (mapRingHom ι)
  let fL := shiftBi (ι x) (ι y) f
  let hL := shiftBi (ι x) (ι y) h
  have fm : sf.map (mapRingHom ι)=fL := map_shiftBi _ _ _ _
  have hm : sh.map (mapRingHom ι)=hL := map_shiftBi _ _ _ _
  have of (m : ℕ) : OrdinaryOrder fL m ↔ OrdinaryOrder sf m := by
    rw [←fm,map_order_iff]
  have oh (m : ℕ) : OrdinaryOrder hL m ↔ OrdinaryOrder sh m := by
    rw [←hm,map_order_iff]
  have cm (k : ℕ) : OrdinaryOrder (corrected fL hL) k ↔ OrdinaryOrder (corrected sf sh) k := by
    rw [←fm,←hm,←map_corrected,map_order_iff]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro j0 both
    have j : D.k i=0 := congrArg Fin.val j0
    have n := zero_native_no_raw_root D i j shape exactContact
    have h1 := (shift_order_one_iff _ _).mpr both.1
    have f1 := (shift_order_one_iff _ _).mpr both.2
    rw [double_shift] at h1 f1
    have ho := (oh 1).mp h1
    have fo := (of 1).mp f1
    have fx : OrdinaryOrder (shiftBi 0 0 sf) 1 := by rw [zero_shift]; exact fo
    have hx : OrdinaryOrder (shiftBi 0 0 sh) 1 := by rw [zero_shift]; exact ho
    exact n ⟨(shift_order_one_iff _ 0).mp fx,(shift_order_one_iff _ 0).mp hx⟩
  · intro e
    have pos : 0<D.k i := by
      rcases e with j|j
      · have h : D.k i=1 := congrArg Fin.val j
        omega
      · have h : D.k i=2 := congrArg Fin.val j
        omega
    obtain ⟨m,rel,a,b,c⟩ := raw_common_order D i shape exactContact pos
    exact ⟨m,rel,(oh _).mpr b,(of _).mpr a,c.elim
      (fun hh => Or.inr (fun zz => hh ((of _).mp zz)))
      (fun hh => Or.inl (fun zz => hh ((oh _).mp zz)))⟩
  · intro m _ even ho fo precise
    obtain ⟨v,dv⟩ := blow_divisible fL m fo
    obtain ⟨w,dw⟩ := blow_divisible hL m ho
    have v_even := residual_even fL v m (fun j odd le => by
      rw [←fm,coeff_map,coe_mapRingHom,coeff_map]
      rw [native_shift_constant_parity D i (m-j) j (by omega) odd,map_zero]) dv
    have w_even := residual_even hL w m (fun j odd _ => by
      rw [←hm,coeff_map,coe_mapRingHom,native_shift_slope_parity D i j odd,Polynomial.map_zero,coeff_zero]) dw
    have prim : residue v≠0 ∨ residue w≠0 :=
      precise.elim (fun a => Or.inr (reduced_nonzero_of_exact _ _ _ ho a dw))
        (fun a => Or.inl (reduced_nonzero_of_exact _ _ _ fo a dv))
    obtain ⟨G,gn,gd,ge⟩ := fitting_tangent_polynomial m f h v w (ι x) (ι y) dv dw v_even w_even prim
    exact ⟨G.roots.toFinset,(Multiset.toFinset_card_le _).trans ((card_roots' _).trans gd),
      fun P hit root => Multiset.mem_toFinset.mpr ((mem_roots gn).mpr (ge P hit root))⟩
  · intro j2
    have j : D.k i=2 := congrArg Fin.val j2
    refine ⟨ι ((D.gj 2).eval x),?_⟩
    change residue hL=monomial 4 (ι ((D.gj 2).eval x))
    rw [←hm,map_residue]
    unfold residue sh x y
    rw [native_slope_fibre D i j,Polynomial.map_monomial]
  · intro j2
    have j : D.k i=2 := congrArg Fin.val j2
    have ho : OrdinaryOrder sh 3 := by
      intro a b lt
      exact (D.local_biMult_f0_f1 i).2 _ _ (by rw [j]; exact lt)
    exact ⟨(oh _).mpr ho,(cm _).mpr (corrected_order_of_native D i j)⟩
  · intro j3
    have j : D.k i=3 := congrArg Fin.val j3
    have h := third_native_pure D i j ir
    exact ⟨(oh _).mpr h.1,(fun a => h.2.1 ((oh _).mp a)),(cm _).mpr h.2.2⟩

end ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

end Merged_PrefixNativeConditions6407
