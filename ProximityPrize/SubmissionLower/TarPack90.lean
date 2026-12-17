import ProximityPrize.SubmissionLower.TarAux90

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Band78A1.Chart90
open Finset Polynomial Module
open scoped Classical
open K1_14 (FX L seedEmbedding atX liftPoly)
open K1_14_2_4
variable {n : ℕ} {u : Type*} [Fintype u] {v:u→Fin n→L} {e m g : ℕ}

def Narrow (v:u→Fin n→ L) (S:u→ L[X]) (g r:ℕ) (Q:Fin (g+1)→u→ L[X]) : Prop :=
    (∀k i,(fun a=>(Q k a).coeff i)∈tspace v 192) ∧
    (∀k a,(Q k a).natDegree<r) ∧
    (∃k a,Q k a≠0) ∧
    (∀a,(∑ k:Fin (g+1),Q k a*(S a)^k.val)=0)
theorem narrow_shift {r:ℕ} {S:u→ L[X]} {Q:Fin (g+1)→u→ L[X]}
    (h:Narrow v S g r Q) (t:L) :
    Narrow v (fun a=>taylor t (S a)) g r (fun k a=>taylor t (Q k a)) := by
  obtain ⟨cm,cd,⟨k,a,an⟩,sr⟩:=h
  refine ⟨fun j=>shifted_mem _ (cm j) t,fun j a=>?_,⟨k,a,?_⟩,fun a=>?_⟩
  · rw [natDegree_taylor]; exact cd j a
  · intro hn
    have e:=congrArg (taylor (-t)) hn
    rw [taylor_taylor,neg_add_cancel,taylor_zero,map_zero] at e
    contradiction
  · simpa only [map_sum,taylor_mul,taylor_pow,map_zero] using congrArg (taylor t) (sr a)
theorem narrow_clear {r:ℕ} {S:u→ L[X]} {Q:Fin (g+1)→u→ L[X]}
    (h:Narrow v S g r Q) :
    ∃ B, Narrow v S g r B ∧ ∃ k a,(B k a).coeff 0≠0 := by
  induction r generalizing Q with
  | zero =>
    obtain ⟨_,cd,⟨k,a,_⟩,_⟩:=h
    exact (Nat.not_lt_zero _ (cd k a)).elim
  | succ r ih =>
    by_cases ok:∃ k a,(Q k a).coeff 0≠0
    · exact ⟨Q,h,ok⟩
    push Not at ok
    obtain ⟨cm,cd,⟨k,a,an⟩,sr⟩:=h
    let B (i:Fin (g+1)) (b:u):= (Q i b).divX
    have div (i:Fin (g+1)) (b:u) : Polynomial.X * B i b = Q i b := by
      simpa [B,ok] using X_mul_divX_add (Q i b)
    have nz:B k a≠0:=fun de=>an (by rw [←div k a,de,mul_zero])
    have r0:0<r := by
      have de:=cd k a
      rw [←div,natDegree_mul X_ne_zero nz,natDegree_X] at de
      omega
    obtain ⟨D,hd,dh⟩:=ih (Q:=B) (by
      refine ⟨fun i j=>?_,fun i b=>?_,⟨k,a,nz⟩,fun b=>?_⟩
      · simp only [B,coeff_divX]; exact cm i _
      · by_cases bn:B i b=0
        · rw [bn,natDegree_zero];exact r0
        have de:=cd i b
        rw [←div,natDegree_mul X_ne_zero bn,natDegree_X] at de
        omega
      · apply mul_left_cancel₀ (X_ne_zero (R:=L))
        simpa only [Finset.mul_sum,mul_zero,←mul_assoc,div] using
          (show (∑i:Fin (g+1),Q i b*(S b)^i.val) = 0 from sr b))
    exact ⟨D,⟨hd.1,fun i b=>Nat.lt_succ_of_lt (hd.2.1 i b),hd.2.2⟩,dh⟩

open K1_14_2_4_2
theorem narrow_chart {d r:ℕ} (f:FamilyEquation n)
    (hf:FamilyDegree f g) (v:u→Fin n→ L)
    (S:u→ L[X]) (sdeg:∀a,(S a).natDegree≤d)
    (sr:∀a,(specialize f (v a)).eval (S a)=0)
    (sn:∀a,(specialize f (v a)).derivative.eval (S a) ≠0)
    [Nonempty u] (hu:Fintype.card u<2^192) (r0:0<r) (b:2*(g*d)*(g+1)<r+g*d) :
    ∃ B, Narrow v S g r B := by
  let F (i:Fin (g+1)) (a:u) := (specialize f (v a)).coeff i.val
  have sm (a:u) : (specialize f (v a)).natDegree ≤ g := natDegree_map_le.trans hf.1
  apply compressed v F _ _ S sdeg _ hu r0 b
  · intro j i
    exact tspace_mem.mpr ⟨(f.coeff j.val).coeff i, hf.2 _ _, fun a=>by
      simp only [F,specialize,coeff_map]
      exact (coeff_map (MvPolynomial.eval (v a)) i (p:=f.coeff j.val)).symm⟩
  · intro a
    by_contra! h
    apply sn a
    have e : specialize f (v a)=0:=by
      apply Polynomial.ext
      intro i
      rw [coeff_zero]
      by_cases hg:i<g+1
      · exact h ⟨i,hg⟩
      exact coeff_eq_zero_of_natDegree_lt ((sm a).trans_lt (by omega))
    rw [e,map_zero,eval_zero]
  · intro a
    exact (Fin.sum_univ_eq_sum_range
      (fun i=>(specialize f (v a)).coeff i*(S a)^i) _).trans
      ((eval_eq_sum_range' (Nat.lt_succ_of_le (sm a)) (S a)).symm.trans (sr a))

theorem chart_r {g:ℕ} (gc:g≤80) {d:ℕ} (dc:d≤133774) :
    2*(g*d)*(g+1)<1800000000+g*d ∧ 1800000000+g*d<K1.p := by
  have d0:= Nat.mul_le_mul gc dc
  have d1:= Nat.mul_le_mul (Nat.mul_le_mul_left 2 d0) (Nat.add_le_add_right gc 1)
  have pd : 1810701920 < K1.p := by decide
  omega
end Band78A1.Chart90
end

