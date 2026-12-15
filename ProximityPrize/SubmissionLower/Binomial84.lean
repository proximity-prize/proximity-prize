import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-! Nested Taylor constraints with a moving fractional center. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
namespace Koala6984.Fractional
open Finset Polynomial
open scoped Polynomial BigOperators
noncomputable section

private theorem inversion {R : Type*} [CommRing R] (B n a : ℕ) (hn : n ≤ B) :
    (∑ k ∈ range (a+1), (-1:R)^k * (Nat.choose (B-k) (a-k):R) *
      (Nat.choose n k:R)) = Nat.choose (B-n) a := by
  induction n generalizing B a with
  | zero =>
    rw [sum_eq_single 0]
    · simp
    · intro k _ h
      rw [Nat.choose_eq_zero_of_lt (by omega : 0 < k)]
      simp
    · simp
  | succ n ih =>
    cases B with
    | zero => omega
    | succ B =>
      cases a with
      | zero => simp
      | succ a =>
        have step := ih (B+1) (a+1) (by omega)
        have lower := ih B a (by omega)
        rw [sum_range_succ'] at step ⊢
        have h : (∑ k ∈ range (a+1), (-1:R)^(k+1) *
            (Nat.choose (B+1-(k+1)) (a+1-(k+1)):R) * (Nat.choose (n+1) (k+1):R)) =
            (∑ k ∈ range (a+1), (-1:R)^(k+1) *
            (Nat.choose (B+1-(k+1)) (a+1-(k+1)):R) * (Nat.choose n (k+1):R)) -
            ∑ k ∈ range (a+1), (-1:R)^k * (Nat.choose (B-k) (a-k):R) *
            (Nat.choose n k:R) := by
          rw [← sum_sub_distrib]
          refine sum_congr rfl fun k _ => ?_
          simp only [Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
          ring
        rw [h, lower, sub_add_eq_add_sub]
        simp only [Nat.choose_zero_right, Nat.cast_one, mul_one] at step ⊢
        rw [step, show B+1-n = B-n+1 by omega, Nat.choose_succ_succ, Nat.cast_add,
          Nat.succ_sub_succ_eq_sub]
        ring

variable {F : Type*} [Field F] {ι : Type*}
def cleared (B : ℕ) (N D : F[X]) (s : Finset ι) (n : ι → ℕ) (f : ι → F[X]) (a : ℕ) : F[X] :=
  ∑ i ∈ s, (Nat.choose (n i) a : F[X]) * f i * N^(n i-a) * D^(B-n i)

private theorem reverse_sum (B a : ℕ) (N D : F[X]) (s : Finset ι) (n : ι → ℕ) (f : ι → F[X])
    (hn : ∀ i ∈ s, n i ≤ B) :
    (∑ k ∈ range (a+1), (-1:F[X])^k * (Nat.choose (B-k) (a-k):F[X]) *
      N^k * cleared B N D s n f k) =
    (∑ i ∈ s, (Nat.choose (B-n i) a : F[X]) * f i * N^(n i) * D^(B-n i-a)) * D^a := by
  unfold cleared
  simp only [mul_sum]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  calc
    _ = (∑ k ∈ range (a+1), (-1:F[X])^k * (Nat.choose (B-k) (a-k):F[X]) *
        (Nat.choose (n i) k : F[X])) * (f i * N^(n i) * D^(B-n i)) := by
      rw [sum_mul]
      refine sum_congr rfl fun k _ => ?_
      by_cases h : k ≤ n i
      · have hk : N^k * N^(n i-k) = N^(n i) := by
          rw [← pow_add, Nat.add_sub_of_le h]
        rw [← hk]
        ring
      · rw [Nat.choose_eq_zero_of_lt (by omega : n i < k)]
        simp
    _ = _ := by
      rw [inversion _ _ _ (hn _ hi)]
      by_cases h : a ≤ B-n i
      · have hk : D^(B-n i-a) * D^a = D^(B-n i) := by
          rw [← pow_add, Nat.sub_add_cancel h]
        rw [← hk]
        ring
      · rw [Nat.choose_eq_zero_of_lt (by omega : B-n i < a)]
        simp

/-- After vanishing at all lower Taylor indices, fewer seed coefficients
suffice. The coefficient of X⁰ of the center's denominator is a unit. -/
theorem short {B a L C : ℕ} {N D : F[X]} {s : Finset ι} {n : ι → ℕ} {f : ι → F[X]}
    (hN : X ∣ N) (hnz : N ≠ 0) (hD : D.eval 0 ≠ 0)
    (hN1 : N.natDegree ≤ 1) (hD1 : D.natDegree ≤ 1)
    (hn : ∀ i ∈ s, n i ≤ B) (hf : ∀ i ∈ s, (f i).natDegree ≤ C)
    (ha : a ≤ B) (length : C + (B-a) < L+a)
    (lower : ∀ k < a, cleared B N D s n f k = 0)
    (tests : ∀ i < L, (cleared B N D s n f a).coeff i = 0) :
    cleared B N D s n f a = 0 := by
  have eq := reverse_sum B a N D s n f hn
  rw [sum_range_succ, sum_eq_zero (fun k hk => by
    rw [lower k (mem_range.mp hk), mul_zero]), zero_add, Nat.sub_self, Nat.choose_zero_right,
    Nat.cast_one, mul_one] at eq
  let R : F[X] := ∑ i ∈ s, (Nat.choose (B-n i) a : F[X]) * f i * N^(n i) * D^(B-n i-a)
  have rd : R.natDegree ≤ C + (B-a) := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    by_cases h : a ≤ B-n i
    · have h₀ : (N^(n i)).natDegree ≤ n i := natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (n i) hN1)
      have h₁ : (D^(B-n i-a)).natDegree ≤ B-n i-a := natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (B-n i-a) hD1)
      have h₂ : ((Nat.choose (B-n i) a : F[X]) * f i).natDegree ≤ C :=
        natDegree_mul_le.trans (by rw [natDegree_natCast,zero_add]; exact hf i hi)
      refine natDegree_mul_le.trans ((Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add h₂ h₀)) h₁).trans ?_)
      have := hn i hi
      omega
    · rw [Nat.choose_eq_zero_of_lt (by omega : B-n i < a)]
      simp
  have hv : X^(L+a) ∣ R * D^a := by
    rw [← show (-1:F[X])^a * N^a * cleared B N D s n f a = R * D^a from eq]
    rw [pow_add, mul_comm ((_ : F[X]) * N^a)]
    exact mul_dvd_mul (X_pow_dvd_iff.mpr tests) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hN a) _)
  have hdn : ¬ X ∣ D^a := by
    intro h
    obtain ⟨p,hp⟩ := h
    have := congrArg (evalRingHom (0:F)) hp
    simp [pow_ne_zero _ hD] at this
  have hd := prime_X.pow_dvd_of_dvd_mul_right _ hdn hv
  have hz : R = 0 := by
    by_contra h
    have hb := natDegree_le_of_dvd hd h
    rw [natDegree_X_pow] at hb
    omega
  change (-1:F[X])^a * N^a * cleared B N D s n f a = R * D^a at eq
  rw [hz, zero_mul] at eq
  exact (mul_eq_zero.mp eq).resolve_left (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ hnz))
/-- A common denominator power may be removed from a whole family of
Taylor coefficients and from any constant linear combination of them. -/
def Bundle (D:F[X]) (l w:ℕ) (p:F[X]) : Prop :=
  ∃ r : F[X], p = r * D^l ∧ r.natDegree ≤ w

theorem Bundle.zero (D:F[X]) (l w:ℕ) : Bundle D l w 0:=
  ⟨0,by simp,by simp⟩

theorem Bundle.sum {D:F[X]} {l w:ℕ} (s:Finset ι) (p:ι → F[X])
    (h:∀ i ∈ s, Bundle D l w (p i)) : Bundle D l w (∑ i ∈ s, p i):=by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact Bundle.zero .. 
  | @insert i s hi ih =>
    obtain ⟨r,hr,hbr⟩:=h i (mem_insert_self ..)
    obtain ⟨t,ht,hbt⟩:=ih (fun j hj => h j (mem_insert_of_mem hj))
    exact ⟨r+t,by rw [sum_insert hi,hr,ht,add_mul],
      (natDegree_add_le _ _).trans (max_le hbr hbt)⟩

theorem Bundle.scalar {D p:F[X]} {l w:ℕ} (h:Bundle D l w p)
    (s:F[X]) (hs:s.natDegree=0): Bundle D l w (s*p):=by
  obtain ⟨r,hr,hbr⟩:=h
  exact ⟨s*r,by rw [hr,mul_assoc],natDegree_mul_le.trans (by rw [hs,zero_add]; exact hbr)⟩

theorem Bundle.enlarge {D p:F[X]} {l w v e:ℕ} (h:Bundle D l w p)
    (s:F[X]) (hs:s.natDegree≤e) (hv:e+w≤v): Bundle D l v (s*p):=by
  obtain ⟨r,hr,hbr⟩:=h
  exact ⟨s*r,by rw [hr,mul_assoc],natDegree_mul_le.trans ((Nat.add_le_add hs hbr).trans hv)⟩

theorem Bundle.diff {D p q:F[X]} {l w:ℕ} (h:Bundle D l w p) (g:Bundle D l w q):
    Bundle D l w (p-q):=by
  obtain ⟨r,hr,hbr⟩:=h
  obtain ⟨t,ht,hbt⟩:=g
  exact ⟨r-t,by rw [hr,ht,sub_mul],(natDegree_sub_le _ _).trans (max_le hbr hbt)⟩

/-- Only the first l positions need vanish. Reverse binomial inversion in
all higher positions still supplies the same denominator power. -/
theorem common {B a l C : ℕ} {N D : F[X]} {s : Finset ι} {n : ι → ℕ} {f : ι → F[X]}
    (hN1 : N.natDegree ≤ 1) (hD1 : D.natDegree ≤ 1)
    (hn : ∀ i ∈ s, n i ≤ B) (hf : ∀ i ∈ s, (f i).natDegree ≤ C)
    (ha : a ≤ B) (lower : ∀ k < l, cleared B N D s n f k = 0) :
    Bundle D l (C+B-l) (N^a * cleared B N D s n f a) := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases h : a < l
    · rw [lower _ h,mul_zero]
      exact Bundle.zero ..
    have hl : l ≤ a := by omega
    let V := fun i => (Nat.choose (B-n i) a : F[X]) * f i * N^(n i) * D^(B-n i-a)
    have hV : (∑ i ∈ s,V i).natDegree ≤ C+(B-a):=by
      apply natDegree_sum_le_of_forall_le
      intro i hi
      unfold V
      by_cases h : a ≤ B-n i
      · have h₀ : (N^(n i)).natDegree ≤ n i := natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (n i) hN1)
        have h₁ : (D^(B-n i-a)).natDegree ≤ B-n i-a := natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (B-n i-a) hD1)
        have h₂ : ((Nat.choose (B-n i) a : F[X]) * f i).natDegree ≤ C :=
          natDegree_mul_le.trans (by rw [natDegree_natCast,zero_add]; exact hf i hi)
        refine natDegree_mul_le.trans ((Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add h₂ h₀)) h₁).trans ?_)
        have := hn i hi
        omega
      · rw [Nat.choose_eq_zero_of_lt (by omega : B-n i < a)]
        simp
    have right : Bundle D l (C+B-l) ((∑ i ∈ s,V i) * D^a):=by
      refine ⟨(∑ i ∈ s,V i) * D^(a-l),?_,?_⟩
      · rw [mul_assoc,← pow_add,Nat.sub_add_cancel hl]
      · have hdp : (D^(a-l)).natDegree ≤ a-l := natDegree_pow_le.trans
          (by simpa using Nat.mul_le_mul_left (a-l) hD1)
        exact natDegree_mul_le.trans ((Nat.add_le_add hV hdp).trans (by omega))
    let g := fun k => (-1:F[X])^k * (Nat.choose (B-k) (a-k):F[X]) *
      N^k * cleared B N D s n f k
    have prev : Bundle D l (C+B-l) (∑ k ∈ range a,g k):=by
      apply Bundle.sum
      intro k hk
      unfold g
      rw [mul_assoc]
      exact (ih k (mem_range.mp hk) ((mem_range.mp hk).le.trans ha)).scalar _
        (Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by simp)))
    have eq := reverse_sum B a N D s n f hn
    rw [sum_range_succ,Nat.sub_self,Nat.choose_zero_right,Nat.cast_one,mul_one,mul_assoc] at eq
    have top := (right.diff prev).scalar ((-1:F[X])^a) (by simp)
    change (∑ k ∈ range a,g k) + (-1:F[X])^a *
      (N^a * cleared B N D s n f a) = (∑ i ∈ s,V i) * D^a at eq
    rw [← eq,add_sub_cancel_left,← mul_assoc,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul] at top
    exact top

theorem step {B a l C d : ℕ} {N D : F[X]} {s : Finset ι} {n : ι → ℕ} {f : ι → F[X]}
    (hN1 : N.natDegree ≤ 1) (hD1 : D.natDegree ≤ 1)
    (hn : ∀ i ∈ s, n i ≤ B) (hf : ∀ i ∈ s, (f i).natDegree ≤ C)
    (ha : a ≤ B) (hl : l ≤ a)
    (ih : ∀ k<a,Bundle D l (C+B+d-l) (N^(d+k) * cleared B N D s n f k)) :
    Bundle D l (C+B+d-l) (N^(d+a) * cleared B N D s n f a) := by
    let V := fun i => (Nat.choose (B-n i) a : F[X]) * f i * N^(n i) * D^(B-n i-a)
    have hV : (∑ i ∈ s,V i).natDegree ≤ C+(B-a):=by
      apply natDegree_sum_le_of_forall_le
      intro i hi
      unfold V
      by_cases h : a ≤ B-n i
      · have h₀ : (N^(n i)).natDegree ≤ n i := natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (n i) hN1)
        have h₁ : (D^(B-n i-a)).natDegree ≤ B-n i-a := natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (B-n i-a) hD1)
        have h₂ : ((Nat.choose (B-n i) a : F[X]) * f i).natDegree ≤ C :=
          natDegree_mul_le.trans (by rw [natDegree_natCast,zero_add]; exact hf i hi)
        refine natDegree_mul_le.trans ((Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add h₂ h₀)) h₁).trans ?_)
        have := hn i hi
        omega
      · rw [Nat.choose_eq_zero_of_lt (by omega : B-n i < a)]
        simp
    have right : Bundle D l (C+B-l) ((∑ i ∈ s,V i) * D^a):=by
      refine ⟨(∑ i ∈ s,V i) * D^(a-l),?_,?_⟩
      · rw [mul_assoc,← pow_add,Nat.sub_add_cancel hl]
      · have hdp : (D^(a-l)).natDegree ≤ a-l := natDegree_pow_le.trans
          (by simpa using Nat.mul_le_mul_left (a-l) hD1)
        exact natDegree_mul_le.trans ((Nat.add_le_add hV hdp).trans (by omega))
    have hp : (N^d).natDegree ≤ d :=
      natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left d hN1)
    have lifted : Bundle D l (C+B+d-l) (N^d*((∑ i ∈ s,V i) * D^a)) :=
      right.enlarge _ hp (by omega)
    let g := fun k => (-1:F[X])^k * (Nat.choose (B-k) (a-k):F[X]) *
      N^k * cleared B N D s n f k
    have prev : Bundle D l (C+B+d-l) (N^d*(∑ k ∈ range a,g k)):=by
      rw [mul_sum]
      apply Bundle.sum
      intro k hk
      unfold g
      rw [mul_assoc, mul_left_comm,←mul_assoc (N^d) (N^k),←pow_add]
      exact (ih k (mem_range.mp hk)).scalar _
        (Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by simp)))
    have eq := reverse_sum B a N D s n f hn
    rw [sum_range_succ,Nat.sub_self,Nat.choose_zero_right,Nat.cast_one,mul_one,mul_assoc] at eq
    have top := (lifted.diff prev).scalar ((-1:F[X])^a) (by simp)
    change (∑ k ∈ range a,g k) + (-1:F[X])^a *
      (N^a * cleared B N D s n f a) = (∑ i ∈ s,V i) * D^a at eq
    rw [← eq, mul_add, add_sub_cancel_left, mul_left_comm (N^d) ((-1:F[X])^a),
       ← mul_assoc,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul,←mul_assoc,←pow_add] at top
    exact top

theorem Bundle.finish {N D p:F[X]} {q l C t:ℕ}
    (h:Bundle D l (C-l) (N^q*p))
    (hN : X ∣ N) (hnz : N ≠ 0) (hD : D.eval 0 ≠ 0)
    (length : C-l < t+q) (tests : ∀ i < t, p.coeff i = 0) : p = 0 := by
  obtain ⟨R,eq,rd⟩:=h
  have hv : X^(t+q) ∣ R * D^l := by
    rw [← eq,pow_add,mul_comm (N^q)]
    exact mul_dvd_mul (X_pow_dvd_iff.mpr tests) (pow_dvd_pow_of_dvd hN q)
  have hdn : ¬ X ∣ D^l := by
    intro h
    obtain ⟨p,hp⟩ := h
    have := congrArg (evalRingHom (0:F)) hp
    simp [pow_ne_zero _ hD] at this
  have hd := prime_X.pow_dvd_of_dvd_mul_right _ hdn hv
  have hz : R = 0 := by
    by_contra h
    have hb := natDegree_le_of_dvd hd h
    rw [natDegree_X_pow] at hb
    omega
  rw [hz,zero_mul] at eq
  exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ hnz)

end
end Koala6984.Fractional
