import ProximityPrize.SubmissionBinaryLower.GroupOfPrefixFiniteChart6407
import ProximityPrize.SubmissionBinaryLower.PrefixLatticeBudget6407
set_option Elab.async false

-- merged module PrefixTreeLocal6407
section Merged_PrefixTreeLocal6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
variable {K : Type*} [Field K] [CharP K 2]

noncomputable abbrev residue (P : BiPoly K) : K[X] := P.map (evalRingHom 0)

private theorem divide_coefficient_after_blow (P Q : BiPoly K) (m j : ℕ)
    (divided : blow P=C (X:K[X])^m*Q) :
    (X:K[X])^j*P.coeff j=(X:K[X])^m*Q.coeff j := by
  have h := congrArg (fun T : BiPoly K=>T.coeff j) divided
  simpa only [blow_coeff,←C_pow,coeff_C_mul] using h

theorem reduced_degree_le (P Q : BiPoly K) (m : ℕ)
    (divided : blow P=C (X:K[X])^m*Q) : (residue Q).natDegree≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j past
  have h := divide_coefficient_after_blow P Q m j divided
  have split : (X:K[X])^m*((X:K[X])^(j-m)*P.coeff j)=(X:K[X])^m*Q.coeff j := by
    rw [←mul_assoc,←pow_add,show m+(j-m)=j by omega]
    exact h
  have e := mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) split
  rw [coeff_map]
  change (Q.coeff j).eval 0=0
  rw [←e,eval_mul,eval_pow,eval_X,zero_pow (by omega),zero_mul]

theorem reduced_nonzero_of_exact (P Q : BiPoly K) (m : ℕ)
    (cap : OrdinaryOrder P m) (precise : ¬OrdinaryOrder P (m+1))
    (divided : blow P=C (X:K[X])^m*Q) : residue Q≠0 := by
  unfold OrdinaryOrder at precise
  push_neg at precise
  obtain ⟨i,j,hij,nz⟩ := precise
  have room : m ≤ i+j := by by_contra! h; exact nz (cap i j h)
  have eq : m=j+i := by omega
  have c := divide_coefficient_after_blow P Q m j divided
  rw [eq,pow_add,mul_assoc] at c
  have cc := mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) c
  have h := congrArg (fun p : K[X] => p.coeff i) cc
  have e : ((X:K[X])^i*Q.coeff j).coeff i=(Q.coeff j).coeff 0 := by
    simpa only [zero_add] using (coeff_X_pow_mul (Q.coeff j) i 0)
  rw [e] at h
  intro z
  have e' := congrArg (fun p : K[X] => p.coeff j) z
  simp only [residue,coeff_map,coe_evalRingHom,coeff_zero] at e'
  rw [coeff_zero_eq_eval_zero,e'] at h
  exact nz h

theorem taylor_power_dvd (x : K) (P : K[X]) (n : ℕ) :
    X^n∣taylor x P ↔ (X-C x)^n∣P := by
  let e := taylorEquiv x
  change X^n∣e P ↔ (X-C x)^n∣P
  have q : e ((X-C x)^n)=X^n := by
    rw [map_pow]
    change (taylor x (X-C x))^n=X^n
    rw [taylor_X_sub_C]
  rw [←q,map_dvd_iff]

theorem child_fibre_power (Q : BiPoly K) (y : K) (m : ℕ)
    (h : OrdinaryOrder (shiftBi 0 y Q) m) : (X-C y)^m∣residue Q := by
  apply (taylor_power_dvd y _ _).mp
  have e : taylor y (residue Q)=residue (shiftBi 0 y Q) := by
    change taylor y (Q.map (evalRingHom 0))=(shiftBi 0 y Q).map (evalRingHom 0)
    unfold shiftBi
    have hId : compRingHom (C (0:K)+X)=RingHom.id (K[X]) := by
      apply RingHom.ext
      intro p
      change p.comp (C (0:K)+X)=p
      simp
    rw [hId,Polynomial.map_id,map_comp,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X]
    simp [taylor_apply,add_comm]
  rw [e,X_pow_dvd_iff]
  intro j hj
  rw [coeff_map]
  change ((shiftBi 0 y Q).coeff j).eval 0=0
  rw [←coeff_zero_eq_eval_zero,h 0 j (by omega)]


end ProximityPrize.SubmissionBinaryLower.B6407Prefix

end Merged_PrefixTreeLocal6407

-- merged module PrefixStep6407
section Merged_PrefixStep6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
local notation (priority := high) "X" => Polynomial.X

variable {K : Type*} [Field K] [CharP K 2]

/-- A nonzero polynomial has a finite exact order in the ordinary
two-variable expansion. -/
theorem ordinaryOrder_exists (p : BiPoly K) (pn : p≠0) :
    ∃ m,OrdinaryOrder p m ∧ ¬OrdinaryOrder p (m+1) := by
  classical
  have H : ∃ j,(p.coeff j)≠0 := by
    by_contra! h
    exact pn (Polynomial.ext fun i => (h i).trans (coeff_zero i).symm)
  obtain ⟨j,hj⟩ := H
  have I : ∃ i,(p.coeff j).coeff i≠0 := by
    by_contra! h
    exact hj (Polynomial.ext fun i => (h i).trans (coeff_zero i).symm)
  obtain ⟨i,hi⟩ := I
  have ex : ∃ n,¬OrdinaryOrder p (n+1) := ⟨i+j,fun h => hi (h i j (by omega))⟩
  refine ⟨Nat.find ex,?_,Nat.find_spec ex⟩
  intro u v small
  by_contra ne
  have h : ¬OrdinaryOrder p (u+v+1) := fun h => ne (h u v (by omega))
  exact (not_le_of_gt small) (Nat.find_min' ex h)

theorem ordinaryOrder_mono (p : BiPoly K) {m n : ℕ} (le : m≤ n)
    (h : OrdinaryOrder p n) : OrdinaryOrder p m :=
  fun i j lt => h i j (lt.trans_le le)

/-- The common positive multiplicity can always be divided out, and one
normalized polynomial has nonzero reduction. -/
theorem common_order_step (p q : BiPoly K) (pn : p≠0) (qn : q≠0)
    (hp : OrdinaryOrder p 1) (hq : OrdinaryOrder q 1) :
    ∃ (m : ℕ) (v w : BiPoly K),0< m ∧
      OrdinaryOrder p m ∧ OrdinaryOrder q m ∧
      (¬OrdinaryOrder p (m+1) ∨ ¬OrdinaryOrder q (m+1)) ∧
      blow p=C (X:K[X])^m*v ∧ blow q=C (X:K[X])^m*w ∧
      ((residue v≠0 ∧ (residue v).natDegree≤ m) ∨
        (residue w≠0 ∧ (residue w).natDegree≤ m)) := by
  obtain ⟨a,oa,ea⟩ := ordinaryOrder_exists p pn
  obtain ⟨b,ob,eb⟩ := ordinaryOrder_exists q qn
  have pa : 0< a := by
    by_contra le
    have z : a=0 := Nat.eq_zero_of_not_pos le
    subst a
    exact ea hp
  have pb : 0< b := by
    by_contra le
    have z : b=0 := Nat.eq_zero_of_not_pos le
    subst b
    exact eb hq
  let m := min a b
  have ma : OrdinaryOrder p m := ordinaryOrder_mono p (min_le_left _ _) oa
  have mb : OrdinaryOrder q m := ordinaryOrder_mono q (min_le_right _ _) ob
  obtain ⟨v,ev⟩ := blow_divisible p m ma
  obtain ⟨w,ew⟩ := blow_divisible q m mb
  have exact₀ : ¬OrdinaryOrder p (m+1) ∨ ¬OrdinaryOrder q (m+1) := by
    rcases le_total a b with h | h
    · exact Or.inl (by simpa [m,min_eq_left h] using ea)
    · exact Or.inr (by simpa [m,min_eq_right h] using eb)
  refine ⟨m,v,w,lt_min pa pb,ma,mb,exact₀,ev,ew,?_⟩
  exact exact₀.elim (fun t => Or.inl
      ⟨reduced_nonzero_of_exact p v m ma t ev,reduced_degree_le p v m ev⟩)
    (fun t => Or.inr ⟨reduced_nonzero_of_exact q w m mb t ew,reduced_degree_le q w m ew⟩)

/-- The same single-step identity tracks a polynomial graph section. -/
theorem step_section_eval (p q : BiPoly K) (m : ℕ) (y : K)
    (P U : K[X]) (sec : P=C y+X*U)
    (e : blow (shiftBi 0 y p)=C (X:K[X])^m*q) :
    p.eval P=(X:K[X])^m*q.eval U := by
  rw [sec]
  have map_zero_translation : compRingHom (C (0:K)+X)=RingHom.id (K[X]) := by
    apply RingHom.ext
    intro a
    change a.comp (C (0:K)+X)=a
    simp
  have comp : (shiftBi 0 y p).eval (X*U)=p.eval (C y+X*U) := by
    unfold shiftBi
    rw [map_zero_translation,Polynomial.map_id,eval_comp]
    simp
  change (shiftBi 0 y p).comp (C (X:K[X])*X)=C (X:K[X])^m*q at e
  have v := congrArg (fun p : BiPoly K => p.eval U) e
  rw [eval_comp,eval_mul,eval_C,eval_X,eval_mul,eval_pow,eval_C,comp] at v
  exact v

theorem sum_root_weights (p : BiPoly K) (pure : residue p≠0)
    (sites : Finset K) (weight : K→ℕ)
    (order : ∀ y∈sites,OrdinaryOrder (shiftBi 0 y p) (weight y)) :
    (∑ y∈sites,weight y)≤(residue p).natDegree := by
  have dvd : (∏ x∈sites,(X-C x)^(weight x))∣residue p := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ ne
      exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
        (sub_ne_zero.mpr ne))).pow
    · exact fun y hy => child_fibre_power p y _ (order y hy)
  have d := natDegree_le_of_dvd dvd pure
  rw [natDegree_prod _ _ (fun _ _ => pow_ne_zero _ (X_sub_C_ne_zero _))] at d
  simpa only [natDegree_pow,natDegree_X_sub_C,mul_one] using d

end ProximityPrize.SubmissionBinaryLower.B6407Prefix

end Merged_PrefixStep6407

-- merged module PrefixBranch6407
section Merged_PrefixBranch6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2600000
local notation (priority := high) "X" => Polynomial.X

variable {K : Type*} [Field K] [CharP K 2]

noncomputable def commonEvalOrder (p q : BiPoly K) (s : K[X]) : ℕ :=
  if q.eval s=0 then rootMultiplicity 0 (p.eval s)
  else min (rootMultiplicity 0 (p.eval s)) (rootMultiplicity 0 (q.eval s))

theorem evaluation_order_step (p q v w : BiPoly K) (s u : K[X]) (m : ℕ)
    (y : K) (sec : s=C y+X*u) (nonzero : p.eval s≠0)
    (left : blow (shiftBi 0 y p)=C (X:K[X])^m*v)
    (right : blow (shiftBi 0 y q)=C (X:K[X])^m*w) :
    v.eval u≠0 ∧ commonEvalOrder p q s=m+commonEvalOrder v w u := by
  have l := step_section_eval p v m y s u sec left
  have r := step_section_eval q w m y s u sec right
  have nz : v.eval u≠0 := by
    intro j
    exact nonzero (by rw [l,j,mul_zero])
  have mulzero : q.eval s=0 ↔ w.eval u=0 := by
    rw [r,mul_eq_zero]
    simp [pow_ne_zero _ X_ne_zero]
  have orders (a : K[X]) (an : a≠0) :
      rootMultiplicity 0 ((X:K[X])^m*a)=m+rootMultiplicity 0 a := by
    conv_lhs => rw [mul_comm,←sub_zero (X:K[X]),←C_0]
    rw [rootMultiplicity_mul_X_sub_C_pow an,add_comm]
  refine ⟨nz,?_⟩
  have e : rootMultiplicity 0 (p.eval s)=m+rootMultiplicity 0 (v.eval u) :=
    l.symm ▸ orders _ nz
  unfold commonEvalOrder
  by_cases h : w.eval u=0
  · simp only [h,mulzero.mpr h,if_true]
    exact e
  · rw [if_neg (by intro z; exact h (mulzero.mp z)),if_neg h,e,r,orders _ h]
    omega

theorem eval_residue (p : BiPoly K) (s : K[X]) :
    (p.eval s).eval 0=(residue p).eval (s.eval 0) := by
  rw [residue,eval_map]
  exact (eval₂_at_apply (p := p) (evalRingHom 0) s).symm

theorem common_eval_positive (p q : BiPoly K) (s : K[X]) (nz : p.eval s≠0) :
    0< commonEvalOrder p q s ↔
      (residue p).eval (s.eval 0)=0 ∧ (residue q).eval (s.eval 0)=0 := by
  have e (p : K[X]) (pn : p≠0) :
      0< rootMultiplicity 0 p ↔ p.eval 0=0 := by
    rw [←Nat.succ_le_iff,le_rootMultiplicity_iff pn,pow_one,dvd_iff_isRoot]
    rfl
  rw [←eval_residue,←eval_residue]
  unfold commonEvalOrder
  by_cases z : q.eval s=0
  · rw [if_pos z, e _ nz, z, eval_zero]; simp
  · rw [if_neg z,lt_min_iff,e _ nz,e _ z]


theorem shift_order_one_iff (p : BiPoly K) (y : K) :
    OrdinaryOrder (shiftBi 0 y p) 1 ↔ (residue p).eval y=0 := by
  have s : ((shiftBi 0 y p).coeff 0).eval 0=(residue p).eval y := by
    unfold shiftBi
    have f : compRingHom (C (0:K)+X)=RingHom.id (K[X]) := by
      apply RingHom.ext
      intro a
      change a.comp (C (0:K)+X)=a
      simp
    rw [f,Polynomial.map_id,coeff_zero_eq_eval_zero,eval_comp]
    simpa using eval_residue p (C y)
  constructor
  · intro h
    rw [←s,←coeff_zero_eq_eval_zero]
    exact h 0 0 (by decide)
  · intro h i j le
    have i0 : i=0 := by omega
    have j0 : j=0 := by omega
    subst i
    subst j
    rwa [coeff_zero_eq_eval_zero,s]

private theorem blow_ne_zero (p : BiPoly K) (pn : p≠0) : blow p≠0 := by
  intro e
  apply pn
  apply Polynomial.ext
  intro j
  have v := congrArg (fun p : BiPoly K => p.coeff j) e
  rw [blow_coeff,coeff_zero,mul_eq_zero] at v
  exact v.resolve_left (pow_ne_zero _ X_ne_zero)

private theorem shift_vertical_ne_zero (p : BiPoly K) (pn : p≠0) (y : K) :
    shiftBi 0 y p≠0 := by
  have zx : compRingHom (C (0:K)+X)=RingHom.id (K[X]) := by
    apply RingHom.ext
    intro q
    change q.comp (C (0:K)+X)=q
    simp
  unfold shiftBi
  rw [zx,Polynomial.map_id]
  have e : C (C y : K[X])+X = X+C (C y) := add_comm _ _
  rw [e,←taylor_apply]
  exact fun v => pn ((taylorEquiv (C y)).injective (by simpa using v))

/-- At each common residue, division uses the same positive multiplicity
for all the witness sections passing through that residue. -/
theorem normalize_common_residue (p q : BiPoly K) (pn : p≠0) (qn : q≠0)
    (y : K) (hy : (residue p).eval y=0) (ky : (residue q).eval y=0) :
    ∃ (m : ℕ) (v w : BiPoly K), 0< m ∧
      OrdinaryOrder (shiftBi 0 y p) m ∧ OrdinaryOrder (shiftBi 0 y q) m ∧
      (¬OrdinaryOrder (shiftBi 0 y p) (m+1) ∨ ¬OrdinaryOrder (shiftBi 0 y q) (m+1)) ∧
      blow (shiftBi 0 y p)=C (X:K[X])^m*v ∧ blow (shiftBi 0 y q)=C (X:K[X])^m*w ∧
      v≠0 ∧ w≠0 ∧
      ∀ s u : K[X],s=C y+X*u → p.eval s≠0 →
        v.eval u≠0 ∧ commonEvalOrder p q s=m+commonEvalOrder v w u := by
  obtain ⟨m,v,w,pos,op,oq,ex,eqp,eqq,_⟩ := common_order_step
    (shiftBi 0 y p) (shiftBi 0 y q) (shift_vertical_ne_zero p pn y)
    (shift_vertical_ne_zero q qn y) ((shift_order_one_iff p y).mpr hy)
    ((shift_order_one_iff q y).mpr ky)
  have vn : v≠0 := by
    intro e
    apply blow_ne_zero _ (shift_vertical_ne_zero p pn y)
    rw [eqp,e,mul_zero]
  have wn : w≠0 := by
    intro e
    apply blow_ne_zero _ (shift_vertical_ne_zero q qn y)
    rw [eqq,e,mul_zero]
  refine ⟨m,v,w,pos,op,oq,ex,eqp,eqq,vn,wn,?_⟩
  intro s u eq sn
  exact evaluation_order_step p q v w s u m y eq sn eqp eqq

end ProximityPrize.SubmissionBinaryLower.B6407Prefix

end Merged_PrefixBranch6407
