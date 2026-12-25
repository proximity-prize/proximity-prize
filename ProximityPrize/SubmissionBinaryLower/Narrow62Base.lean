import ProximityPrize.SubmissionBinaryLower.Narrow61
set_option linter.all false

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Narrow62
open Polynomial
open scoped BigOperators Classical
variable {F : Type} [Field F]

theorem mix256add [CharP F 2] {a b : F[X]} (h : ∃ x : F[X], a = x^256)
    (g : ∃ y : F[X], b = y^256) : ∃ z : F[X], a+b = z^256 := by
  obtain ⟨x,rfl⟩ := h
  obtain ⟨y,rfl⟩ := g
  exact ⟨x+y, by rw [show (256 : ℕ) = 2^8 by decide, add_pow_char_pow _ _ 2]⟩

theorem mix256mul [CharP F 2] {a b : F[X]} (h : ∃ x : F[X], a = x^256)
    (g : ∃ y : F[X], b = y^256) : ∃ z : F[X], a*b = z^256 := by
  obtain ⟨x,rfl⟩ := h
  obtain ⟨y,rfl⟩ := g
  exact ⟨x*y, by rw [mul_pow]⟩

theorem indep256 {ι : Type} [Fintype ι] (w P : ι → F[X])
    (nn : ∀ j, P j ≠ 0)
    (sep : Function.Injective (fun j => (P j).natDegree % 256))
    (eq : (∑ j, (w j)^256*P j) = 0) : ∀ j, w j = 0 := by
  classical
  intro k
  by_contra n
  have ne : (Finset.univ.filter (fun i => w i ≠ 0)).Nonempty :=
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩⟩
  let deg := fun i => ((w i)^256 * P i).natDegree
  have md (i : ι) (h : w i ≠ 0) : deg i % 256 = (P i).natDegree % 256 := by
    unfold deg
    rw [natDegree_mul (pow_ne_zero _ h) (nn i), natDegree_pow]
    omega
  obtain ⟨i,hi,top⟩ := Finset.exists_max_image _ deg ne
  have wi := (Finset.mem_filter.mp hi).2
  have e := congrArg (fun f : F[X] => f.coeff (deg i)) eq
  rw [finsetSum_coeff,coeff_zero,Finset.sum_eq_single i] at e
  · exact (leadingCoeff_ne_zero.mpr (mul_ne_zero (pow_ne_zero 256 wi) (nn i))) e
  · intro j _ hji
    by_cases wj : w j = 0
    · simp [wj]
    apply coeff_eq_zero_of_natDegree_lt
    have le := top j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,wj⟩)
    apply lt_of_le_of_ne le
    intro same
    exact hji (sep (by dsimp only; rw [← md j wj, ← md i wi,same]))
  · simp

set_option maxHeartbeats 1000000 in
theorem indep9 (a b c d e f g h i A B C D E G H J K:F[X])
    (nn: A≠0 ∧ B≠0 ∧ C≠0 ∧ D≠0 ∧ E≠0 ∧ G≠0 ∧ H≠0 ∧ J≠0 ∧ K≠0)
    (sep:Function.Injective (fun j:Fin 9 =>
     ![A.natDegree,B.natDegree,C.natDegree,D.natDegree,E.natDegree,G.natDegree,
       H.natDegree,J.natDegree,K.natDegree] j %256))
    (eq:a^256*A+b^256*B+c^256*C+d^256*D+e^256*E+f^256*G+g^256*H+h^256*J+i^256*K=0):
    a=0∧b=0∧c=0∧d=0∧e=0∧f=0∧g=0∧h=0∧i=0 := by
  let P : Fin 9 → F[X] := ![A,B,C,D,E,G,H,J,K]
  let w : Fin 9 → F[X] := ![a,b,c,d,e,f,g,h,i]
  have nonzero : ∀ j, P j ≠ 0 := by
    simp [P,Fin.forall_fin_succ]
    exact nn
  have distinct : Function.Injective (fun j => (P j).natDegree % 256) := by
    have ident : (fun j => (P j).natDegree % 256) =
        (fun j:Fin 9 => ![A.natDegree,B.natDegree,C.natDegree,D.natDegree,E.natDegree,
          G.natDegree,H.natDegree,J.natDegree,K.natDegree] j %256) := by
      funext j
      fin_cases j <;> rfl
    rw [ident]
    exact sep
  have total : (∑ j, (w j)^256*P j) = 0 := by
    simpa [Fin.sum_univ_succ,w,P,add_assoc] using eq
  have h0 := indep256 w P nonzero distinct total
  exact ⟨h0 0,h0 1,h0 2,h0 3,h0 4,h0 5,h0 6,h0 7,h0 8⟩
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Narrow62
