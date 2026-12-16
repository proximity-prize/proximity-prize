import ProximityPrize.SubmissionBinaryLower.B6401QuotInterp
set_option Elab.async false

-- merged module GradedTailDimension6407
section Merged_GradedTailDimension6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedTailDimension

open B6401QuotInterp
set_option autoImplicit false

/-- Count a tail constraint by adding free multiplier columns. Injective
multiplication rules out a nonzero kernel vector with zero source. -/
theorem exists_source_with_multipliers {K I J B : Type*} [Field K] [Fintype I] [Fintype J] [Fintype B]
    (source : (I→ K)→ₗ[K](J→ K)) (multipliers : (B→ K)→ₗ[K](J→ K))
    (injective : Function.Injective multipliers)
    (surplus : Fintype.card J < Fintype.card I+Fintype.card B) :
    ∃ u : I→ K,u≠0 ∧ ∃ v : B→ K,source u=multipliers v := by
  let L : (I⊕B→ K)→ₗ[K](J→ K) :=
    { toFun := fun v => source (fun i => v (.inl i))-multipliers (fun b => v (.inr b))
      map_add' := by
        intro a b
        change source ((fun i => a (.inl i))+(fun i => b (.inl i)))-
            multipliers ((fun j => a (.inr j))+(fun j => b (.inr j))) = _
        rw [map_add,map_add]
        abel
      map_smul' := by
        intro a v
        change source (a • fun i => v (.inl i))-multipliers (a • fun b => v (.inr b)) = _
        rw [map_smul,map_smul,smul_sub]
        rfl }
  have count : Fintype.card J< Fintype.card (I⊕B) := by simpa only [Fintype.card_sum] using surplus
  obtain ⟨w,hn,eq⟩ := exists_ne_zero_ker_linearMap L count
  let u (i : I) := w (.inl i)
  let v (b : B) := w (.inr b)
  have e : source u=multipliers v := sub_eq_zero.mp eq
  refine ⟨u,?_ ,v,e⟩
  intro zero
  have ze : v=0 := injective (by rw [←e,zero,map_zero,map_zero])
  apply hn
  funext i
  cases i with
  | inl j => exact congrFun zero j
  | inr b => exact congrFun ze b

end ProximityPrize.SubmissionBinaryLower.B6407GradedTailDimension

end Merged_GradedTailDimension6407

-- merged module GradedTailBox6407
section Merged_GradedTailBox6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedTailBox

open Polynomial
open scoped BigOperators
set_option autoImplicit false

variable {K : Type*} [Field K]

def InBox (P : Polynomial K[X]) (D H : ℕ) : Prop :=
  P.natDegree≤ D ∧ ∀ j,(P.coeff j).natDegree≤ H

abbrev Box (D H : ℕ) := Fin (D+1) × Fin (H+1)

theorem box_mul {P Q : Polynomial K[X]} {D H d h : ℕ}
    (p : InBox P D H) (q : InBox Q d h) : InBox (P*Q) (D+d) (H+h) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add p.1 q.1),?_⟩
  intro j
  rw [coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact natDegree_mul_le.trans (Nat.add_le_add (p.2 i.1) (q.2 i.2))

theorem box_pow {P : Polynomial K[X]} {D H : ℕ} (p : InBox P D H) (e : ℕ) :
    InBox (P^e) (e*D) (e*H) := by
  induction e with
  | zero =>
    simp only [pow_zero,zero_mul]
    refine ⟨by simp,?_⟩
    intro j
    by_cases zj : j=0 <;> simp [coeff_one,zj]
  | succ e ih =>
    simpa only [pow_succ,Nat.succ_mul] using box_mul ih p

noncomputable def decode {D H : ℕ} (v : Box D H→ K) : Polynomial K[X] :=
  ∑ j : Fin (D+1), monomial j.val (∑ a : Fin (H+1), monomial a.val (v (j,a)))

private theorem decode_coeff {D H : ℕ} (v : Box D H→ K) (j : Fin (D+1)) (a : Fin (H+1)) :
    ((decode v).coeff j.val).coeff a.val=v (j,a) := by
  classical
  unfold decode
  rw [Polynomial.finsetSum_coeff,Finset.sum_eq_single j]
  · rw [coeff_monomial,Finsupp.single_eq_same,Polynomial.finsetSum_coeff,Finset.sum_eq_single a]
    · simp
    · intro i _ ne
      have h : i.val≠a.val := fun e => ne (Fin.ext e)
      simp [coeff_monomial,Finsupp.single_apply,h]
    · exact fun n => (n (Finset.mem_univ _)).elim
  · intro i _ ne
    have h : i.val≠j.val := fun e => ne (Fin.ext e)
    simp [coeff_monomial,Finsupp.single_apply,h]
  · exact fun n => (n (Finset.mem_univ _)).elim

theorem decode_box {D H : ℕ} (v : Box D H→ K) : InBox (decode v) D H := by
  constructor
  · unfold decode
    apply natDegree_sum_le_of_forall_le
    intro j _
    exact (natDegree_monomial_le _).trans (by have := j.isLt; omega)
  · intro n
    unfold decode
    rw [Polynomial.finsetSum_coeff]
    apply natDegree_sum_le_of_forall_le
    intro j _
    rw [coeff_monomial,Finsupp.single_apply]
    split
    · apply natDegree_sum_le_of_forall_le
      intro a _
      exact (natDegree_monomial_le _).trans (by have := a.isLt; omega)
    · simp

private theorem boxed_ext {D H : ℕ} {P Q : Polynomial K[X]}
    (p : InBox P D H) (q : InBox Q D H)
    (same : ∀ j : Fin (D+1),∀ a : Fin (H+1),(P.coeff j.val).coeff a.val=(Q.coeff j.val).coeff a.val) :
    P=Q := by
  apply Polynomial.ext
  intro j
  by_cases high : D< j
  · rw [coeff_eq_zero_of_natDegree_lt (p.1.trans_lt high),coeff_eq_zero_of_natDegree_lt (q.1.trans_lt high)]
  apply Polynomial.ext
  intro a
  by_cases h : H< a
  · rw [coeff_eq_zero_of_natDegree_lt ((p.2 j).trans_lt h),coeff_eq_zero_of_natDegree_lt ((q.2 j).trans_lt h)]
  exact same ⟨j,by omega⟩ ⟨a,by omega⟩

theorem decode_injective (D H : ℕ) : Function.Injective (decode (K:=K) (D:=D) (H:=H)) := by
  intro a b equal
  funext u
  rcases u with ⟨j,i⟩
  rw [←decode_coeff a j i,←decode_coeff b j i,equal]

noncomputable def mulRows (T : Polynomial K[X]) (D H d h : ℕ) :
    (Box D H→ K)→ₗ[K](Box (D+d) (H+h)→ K) where
  toFun v i := ((decode v*T).coeff i.1.val).coeff i.2.val
  map_add' a b := by
    have eq : decode (a+b)=decode a+decode b := by
      unfold decode
      simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]
    funext i
    simp only [eq,add_mul,coeff_add,Pi.add_apply]
  map_smul' a b := by
    have eq : decode (a•b)=a•decode b := by
      unfold decode
      simp only [Pi.smul_apply,Finset.smul_sum,smul_monomial]
    funext i
    simp only [eq,smul_mul_assoc,Polynomial.coeff_smul,Pi.smul_apply,RingHom.id_apply]

/-- Tail multiplication gives injective multiplier columns in the enlarged
rectangle. -/
theorem mulRows_injective (T : Polynomial K[X]) (D H d h : ℕ) (nz : T≠0) (cap : InBox T d h) :
    Function.Injective (mulRows T D H d h) := by
  intro a b same
  apply decode_injective D H
  apply mul_right_cancel₀ nz
  apply boxed_ext (box_mul (decode_box a) cap) (box_mul (decode_box b) cap)
  intro j i
  exact congrFun same (j,i)

/-- Row count minus the number of free multiplier columns is at most
the sum of the ordinate and seed strips. -/
theorem rectangle_deficit (D H d h : ℕ) (dd : d≤ D) (hh : h≤ H) :
    (D+1)*(H+1)≤((D-d+1)*(H-h+1))+d*(H+1)+h*(D+1) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le dd
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hh
  rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  nlinarith only [Nat.zero_le (d*h)]

theorem exists_interpolant_with_tail_boxes {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
    (ord : (I→ K)→ₗ[K](J→ K)) (jet : L→(I→ K)→ₗ[K]Polynomial K[X])
    (tail : L→ Polynomial K[X]) (D H d h : L→ℕ)
    (ne : ∀ j,tail j≠0) (cap : ∀ j,InBox (tail j) (d j) (h j))
    (jets : ∀ j u,InBox (jet j u) (D j+d j) (H j+h j))
    (surplus : Fintype.card J+(∑ j,(D j+d j+1)*(H j+h j+1)) <
      Fintype.card I+(∑ j,(D j+1)*(H j+1))) :
    ∃ u : I→ K,u≠0 ∧ ord u=0 ∧ ∀ j,tail j∣jet j u := by
  classical
  let Rows := J ⊕ (Σ j : L,Box (D j+d j) (H j+h j))
  let Extras := Σ j : L,Box (D j) (H j)
  let left : (I→ K)→ₗ[K](Rows→ K) :=
    { toFun := fun u r => match r with
        | .inl j => ord u j
        | .inr ⟨j,a⟩ => ((jet j u).coeff a.1.val).coeff a.2.val
      map_add' := fun u v => by
        funext r
        cases r <;> simp [Polynomial.coeff_add]
      map_smul' := fun c u => by
        funext r
        cases r <;> simp [Polynomial.coeff_smul] }
  let right : (Extras→ K)→ₗ[K](Rows→ K) :=
    { toFun := fun u r => match r with
        | .inl _ => 0
        | .inr ⟨j,a⟩ => mulRows (tail j) (D j) (H j) (d j) (h j) (fun b => u ⟨j,b⟩) a
      map_add' := fun u v => by
        funext r
        cases r with
        | inl j => simp
        | inr j =>
          rcases j with ⟨j,b⟩
          change mulRows (tail j) (D j) (H j) (d j) (h j)
            ((fun a => u ⟨j,a⟩)+(fun a => v ⟨j,a⟩)) b = _
          simp
      map_smul' := fun c u => by
        funext r
        cases r with
        | inl j => simp
        | inr j =>
          rcases j with ⟨j,b⟩
          change mulRows (tail j) (D j) (H j) (d j) (h j) (c • fun a => u ⟨j,a⟩) b = _
          simp }
  have inj : Function.Injective right := by
    intro u v e
    funext ⟨j,a⟩
    have equal : mulRows (tail j) (D j) (H j) (d j) (h j) (fun b => u ⟨j,b⟩) =
        mulRows (tail j) (D j) (H j) (d j) (h j) (fun b => v ⟨j,b⟩) := by
      funext b
      exact congrFun e (.inr ⟨j,b⟩)
    exact congrFun ((mulRows_injective (tail j) (D j) (H j) (d j) (h j) (ne j) (cap j)) equal) a
  have cards : Fintype.card Rows< Fintype.card I+Fintype.card Extras := by
    simpa only [Rows,Extras,Fintype.card_sum,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin] using surplus
  obtain ⟨u,hu,v,eq⟩ := B6407GradedTailDimension.exists_source_with_multipliers left right inj cards
  refine ⟨u,hu,?_,?_⟩
  · funext j
    exact congrFun eq (.inl j)
  · intro j
    let b : Box (D j) (H j)→ K := fun a => v ⟨j,a⟩
    have equal : jet j u=decode b*tail j := by
      apply boxed_ext (jets j u) (box_mul (decode_box b) (cap j))
      intro k a
      exact congrFun eq (.inr ⟨j,k,a⟩)
    refine ⟨decode b,?_⟩
    rw [equal,mul_comm]

end ProximityPrize.SubmissionBinaryLower.B6407GradedTailBox

end Merged_GradedTailBox6407
