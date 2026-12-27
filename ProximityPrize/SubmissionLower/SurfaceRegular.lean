import ProximityPrize.SubmissionLower.SurfaceShadow
set_option linter.all false
set_option Elab.async false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P J : Ideal (MvPolynomial Coord E)}
  {R F G Q : MvPolynomial Coord E} {B : Box Coord}
  {d : Derivation ℤ E E} {s v b w l : ℕ}

variable {A : Ideal (MvPolynomial Coord E)} {x : Coord → E}

theorem linear_below (j : Coord) (h : ∀ i, i ≤ 2 → i ≠ j → offset x i ∈ A)
    (h₂ : (thick x 1)^2 ≤ A) (p : MvPolynomial (Fin 3) E) :
    Projection.lower E p-C (eval x (Projection.lower E p))-
      C (eval x (pderiv j (Projection.lower E p)))*offset x j ∈ A := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [Projection.lower]
  | add p q hp hq =>
    rw [map_add,map_add,map_add,map_add,map_add,map_add,add_mul,add_sub_add_comm,
      add_sub_add_comm]
    exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul,show Projection.lower E (MvPolynomial.X i) = MvPolynomial.X i.castSucc by
      simp [Projection.lower]]
    generalize Projection.lower E p = r at hp ⊢
    have hle : i.castSucc ≤ (2 : Coord) := by fin_cases i <;> decide
    generalize i.castSucc = k at hle ⊢
    have hx : offset x j * offset x k ∈ A := by
      apply h₂
      rw [sq]
      exact Ideal.mul_mem_mul (offset_mem _ _) (offset_mem _ _)
    have h' : (r-C (eval x r))*MvPolynomial.X k -
        C (eval x (pderiv j r))*C (x k)*offset x j ∈ A := by
      have hh := Ideal.add_mem _ (Ideal.mul_mem_right (MvPolynomial.X k) _ hp)
        (Ideal.mul_mem_left _ (C (eval x (pderiv j r))) hx)
      convert hh using 1
      unfold offset
      ring
    rw [map_mul,eval_X,map_mul,pderiv_mul]
    by_cases hi : k = j
    · subst k
      simpa only [pderiv_X_self,mul_one,map_add,map_mul,eval_X,
        add_mul,sub_mul] using (show
        r*MvPolynomial.X j-C (eval x r)*C (x j)-
          (C (eval x (pderiv j r))*C (x j)+C (eval x r))*offset x j ∈ A by
          convert h' using 1;unfold offset;ring)
    · rw [pderiv_X_of_ne hi,mul_zero,add_zero,map_mul,eval_X,map_mul]
      convert Ideal.add_mem _ h' (Ideal.mul_mem_left _ (C (eval x r)) (h k hle hi)) using 1
      unfold offset
      ring

theorem regular_pair (hx : x ∈ zeroLocus E P)
    (hR : R ∈ P) (hr : eval x (pderiv 3 R) ≠ 0)
    (hf : F ∈ P) (ha : active F 2) (hs : eval x (pderiv 2 F) ≠ 0)
    (hp : P ≤ A) (h₂ : (thick x 1)^2 ≤ A)
    (ho : ∀ i : Fin 2,offset x i.castSucc.castSucc ∈ A) : thick x 1 ≤ A := by
  have hv : eval x F = 0 := by rw [←aeval_eq_eval];exact hx F hf
  have he (i : Coord) (hi : i ≤ 2) (hn : i ≠ 2) : offset x i ∈ A := ho ⟨i.val,by omega⟩
  apply regular_point hx hR hr hp h₂
  intro i
  by_cases hi : i.castSucc = 2
  · rw [hi]
    have hl := linear_below 2 he h₂ (Projection.sectionAt 0 F)
    rw [Projection.back ha,hv,map_zero,sub_zero] at hl
    have hh := Ideal.sub_mem _ (hp hf) hl
    rw [sub_sub_cancel] at hh
    have hd := Ideal.mul_mem_left _ (C ((eval x (pderiv 2 F))⁻¹)) hh
    rwa [←mul_assoc,←map_mul,inv_mul_cancel₀ hs,map_one,one_mul] at hd
  exact he i.castSucc (by fin_cases i <;> decide) hi

def lowShift (x : Fin 4 → E) : MvPolynomial (Fin 2) E →ₐ[E] MvPolynomial (Fin 4) E :=
  aeval (fun i : Fin 2 => offset x i.castSucc.castSucc)
theorem lowShift_X (x : Fin 4 → E) (i : Fin 2) :
    lowShift x (MvPolynomial.X i) = offset x i.castSucc.castSucc := by simp [lowShift]
theorem low_nonzero (_hp : P.IsPrime) (hd : dim P = 1) (hx : x ∈ zeroLocus E P) :
    ∃ p : MvPolynomial (Fin 2) E, p ≠ 0 ∧ p.coeff 0 = 0 ∧ lowShift x p ∈ P := by
  have he : dim (P.comap (lowShift x)) ≤ dim P :=
    natDegree_affineHilbertPolynomial_le_of_injective (Ideal.quotientMapₐ P (lowShift x) le_rfl)
      Ideal.quotientMap_injective
  have hn : ¬ P.comap (lowShift x) ≤ ⊥ := by
    intro h
    rw [bot_unique h,dim,natDegree_affineHilbertPolynomial_bot] at he
    simp [hd] at he
  have hb : ∃ p : MvPolynomial (Fin 2) E, p ≠ 0 ∧ lowShift x p ∈ P := by
    by_contra! h
    apply hn
    intro p hm
    rw [Ideal.mem_bot]
    exact by_contra fun hn' => h p hn' hm
  obtain ⟨p,hp',hm⟩ := hb
  refine ⟨p,hp',?_,hm⟩
  have hh : (aeval x).comp (lowShift x) = aeval (0 : Fin 2 → E) := by
    ext i
    simp [lowShift,offset]
  rw [←constantCoeff_eq,←eval_zero,←aeval_eq_eval,←hh]
  exact hx _ hm

theorem regular_curve [Infinite E] (hp : P.IsPrime) (hd : dim P = 1)
    (hx : x ∈ zeroLocus E P) (hH : R ∈ P)
    (hs : eval x (pderiv 3 R) ≠ 0)
    (hf : F ∈ P) (ha : active F 2) (ht : eval x (pderiv 2 F) ≠ 0) : ∃ e,ReducedBy P x 1 e := by
  obtain ⟨p,hp',h0,hm⟩ := low_nonzero hp hd hx
  obtain ⟨e,v,hv,hv',hl,hr⟩ := Aster71.initial_form hp' h0 1
  let D := thick x 1
  let z := offset x 1 * C ((v 1)⁻¹)
  have hz : z ∈ D := Ideal.mul_mem_right _ _ (offset_mem _ _)
  let w (i : Fin 2) := offset x i.castSucc.castSucc - z*C (v i)
  let L := [w 0]
  let B := cutList L
  have hw (i : Fin 2) : w i ∈ B := by
    fin_cases i
    · exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
    · have hh : w 1 = 0 := by
        change offset x 1-offset x 1*C ((v 1)⁻¹)*C (v 1) = 0
        rw [mul_assoc,←map_mul,inv_mul_cancel₀ hv,map_one,mul_one,sub_self]
      change w 1 ∈ B
      rw [hh];exact Ideal.zero_mem _
  have hd' (i : Fin 2) : w i ∈ D := Ideal.sub_mem _ (offset_mem _ _)
    (Ideal.mul_mem_right _ _ hz)
  refine ⟨e,L,rfl,?_,?_⟩
  · simp only [L,cutList,sup_le_iff,Ideal.span_singleton_le_iff_mem]
    exact ⟨hd' _,bot_le⟩
  refine Aster71.remove_direction hz ?_ (Aster71.direction_force (fun i => by
    rw [lowShift_X];exact offset_mem _ _) hm hz (fun i => by
    rw [lowShift_X];exact hw i) hv' hl hr)
  apply regular_pair hx hH hs hf ha ht (le_sup_left.trans (le_sup_left.trans le_sup_left)) le_sup_right
  intro i
  have hu : offset x i.castSucc.castSucc ∈ B ⊔ Ideal.span {z} := by
    exact Submodule.mem_sup.mpr ⟨_,hw i,_,
      Ideal.mul_mem_right (C (v i)) _ (Ideal.mem_span_singleton_self _),sub_add_cancel _ _⟩
  exact Ideal.mem_sup_left ((sup_le_sup (le_sup_right : B ≤ P ⊔ B) le_rfl) hu)
end Aster71.Trace
end
