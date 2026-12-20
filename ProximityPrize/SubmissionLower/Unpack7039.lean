import ProximityPrize.SubmissionLower.Eliminate7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7039.Projection
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open K1 (K)
open Koala7000.Cascade26A
open Koala7000.FloorBeforeFrob
open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff)
open Koala7014.Bezout4Cap
open Koala7034
open scoped Classical BigOperators

noncomputable section

/-! Place the second seed in position 3, so the available Hasse lemmas
apply in exactly that slot. Position 0 now records the first seed. -/
def turn : Fin 4 ≃ Fin 4 where
  toFun := ![1,2,3,0]
  invFun := ![3,0,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

lemma turn_bound {q : Poly4} {d w a : ℕ} (h : HasCap4 q (planeCap d w,a)) :
    box (rename turn q) ≤ ⟨d,w,0,a⟩ := by
  apply box_le
  intro m hm
  rw [support_rename_of_injective turn.injective] at hm
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hm
  change (Finsupp.mapDomain turn l) (turn 0) + (Finsupp.mapDomain turn l) (turn 1)
    ≤ d ∧ (Finsupp.mapDomain turn l) (turn 1) ≤ w ∧
    (Finsupp.mapDomain turn l) (turn 2) ≤ 0 ∧ (Finsupp.mapDomain turn l) (turn 3) ≤ a
  simp only [Finsupp.mapDomain_apply_of_injective turn.injective]
  have hc := h l hl
  simp only [Support4Cap,Set.mem_ofPred_eq,planeCap] at hc
  omega

lemma turn_eval (v : Fin 4 → BaseField) (q : Poly4) :
    eval v (rename turn q) = eval (fun i => v (turn i)) q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp => simp only [map_mul,hp,rename_X,eval_X]

def spin (J : Fin 4 → BaseField) : Fin 4 → BaseField := ![J 3,J 0,J 1,J 3 ^ p7000]

lemma spin_eval {q : Poly4} (h : q.degreeOf 2 ≤ 0) (J : Fin 4 → BaseField) :
    eval (spin J) (rename turn q) = eval J q := by
  rw [turn_eval, eval_eq',eval_eq']
  refine sum_congr rfl fun m hm => ?_
  have h2 : m 2 = 0 := by
    rw [degreeOf_eq_sup] at h
    exact Nat.eq_zero_of_le_zero ((Finset.le_sup (f := fun l : Fin 4 →₀ ℕ => l 2) hm).trans h)
  rw [Fin.prod_univ_four, Fin.prod_univ_four,h2,pow_zero,pow_zero]
  rfl

def assemble (B : ℕ) (f : ℕ → Poly4) : Poly4 :=
  ∑ i ∈ range (B+1), f i * MvPolynomial.X 3 ^ i

lemma assembled {B : ℕ} {f : ℕ → Poly4} (h : ∀ i, IsZFree (f i))
    (hz : ∀ i, B < i → f i = 0) (j : ℕ) : zCoeff j (assemble B f) = f j := by
  rw [← emb34_coeff_poly4EquivPolyZ, assemble, map_sum, Polynomial.finsetSum_coeff, map_sum]
  have hterm (i : ℕ) : emb34 ((poly4EquivPolyZ (f i * MvPolynomial.X 3 ^ i)).coeff j) =
      if i = j then f i else 0 := by
    have he : poly4EquivPolyZ (f i) = Polynomial.C (proj43 (f i)) := by
      rw [← poly4EquivPolyZ_emb34, emb34_proj43_of_isZFree (h i)]
    rw [map_mul,he,map_pow,poly4EquivPolyZ_X3,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
    by_cases heq : i = j
    · subst j; simp [emb34_proj43_of_isZFree (h i)]
    · simp [heq, Ne.symm heq]
  simp_rw [hterm]
  by_cases hj : j ≤ B
  · simp [mem_range,Nat.lt_succ_iff,hj]
  · simp [mem_range,Nat.lt_succ_iff,hj,hz j (by omega)]

lemma assemble_box {B D w a : ℕ} {f : ℕ → Poly4} (h : ∀ i, box (f i) ≤ ⟨D,w,0,a⟩)
    (hz : ∀ i, B < i → f i = 0) : box (assemble B f) ≤ ⟨D,w,B,a⟩ := by
  have hf : ∀ i, IsZFree (f i) := fun i m hm =>
    Nat.eq_zero_of_le_zero ((box_mem hm).2.2.1.trans (h i).2.2.1)
  apply box_le
  intro m hm
  have ht : m - Finsupp.single 3 (m 3) ∈ (f (m 3)).support := by
    rw [← assembled hf hz (m 3),mem_support_iff,coeff_zCoeff_self]
    exact mem_support_iff.mp hm
  have hm3 : m 3 ≤ B := by
    by_contra! hlt
    rw [hz _ hlt] at ht
    simp at ht
  have hc := box_mem ht
  simp only [Finsupp.tsub_apply,Finsupp.single_apply,Fin.reduceEq,ite_false,Nat.sub_zero] at hc
  exact ⟨hc.1.trans (h _).1,hc.2.1.trans (h _).2.1,hm3,hc.2.2.2.trans (h _).2.2.2⟩

end
end Koala7039.Projection
