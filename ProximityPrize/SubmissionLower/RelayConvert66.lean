import ProximityPrize.SubmissionLower.RelayBudget66
import ProximityPrize.SubmissionLower.RelayProjection66

/-! The seed derivative uses the actual overhead. Projecting the other three axes
costs 47729 units at every height of this interval. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Layer
noncomputable section
open scoped Classical Polynomial BigOperators
open K1 (K)
open K1_13 (Geom embed)
open K1_13_4
open Koala7000.IsolatedJet22J (jetPoint BaseField Poly4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7014.Bezout4Cap
open Koala7044.Five Koala7044.Seed Koala7049.Lift
open Rect Rect.Ladder
open Koala7000.Relay66
open RelayCap66Slots
open MvPolynomial
variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178798 M Γ} {γ : K} {y r : ℕ} {q : Poly4}

def coord66 : Fin 4 → SeedVar := ![some 0,some 1,some 2,none]
theorem coord66_inj : Function.Injective coord66 := by decide
theorem coord66_surj : Function.Surjective coord66 := by
  rintro (_ | i)
  · exact ⟨3,rfl⟩
  · fin_cases i
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

def row66 (q : Poly4) : GenericRow := rename coord66 q

theorem row66_caps (h : Hold M F 6820 2270 y r q) (hy : y ≤ 70000) :
    RelayCap66.Caps27 y shape66 (row66 q) := by
  have bounds (a : SeedVar →₀ ℕ) (ha : a ∈ (row66 q).support) :
      a none ≤ y ∧ a (some 2) ≤ 1135 ∧ a (some 1) + 2*a (some 2) ≤ 2270 ∧
      a (some 0) + a (some 1) + a (some 2) ≤ 6820 := by
    rw [row66,support_rename_of_injective coord66_inj] at ha
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp ha
    have h0 : m.mapDomain coord66 (some 0) = m 0 :=
      Finsupp.mapDomain_apply_of_injective coord66_inj m 0
    have h1 : m.mapDomain coord66 (some 1) = m 1 :=
      Finsupp.mapDomain_apply_of_injective coord66_inj m 1
    have h2 : m.mapDomain coord66 (some 2) = m 2 :=
      Finsupp.mapDomain_apply_of_injective coord66_inj m 2
    have h3 : m.mapDomain coord66 none = m 3 :=
      Finsupp.mapDomain_apply_of_injective coord66_inj m 3
    rw [h0,h1,h2,h3]
    obtain ⟨hz,he,_,hj,hd⟩ := h.cap m hm
    exact ⟨hz,he,hj,hd⟩
  have hz : seedDegree (row66 q) ≤ y :=
    degreeOf_le_iff.mpr fun a ha => (bounds a ha).1
  refine ⟨⟨?_,?_,degreeOf_le_iff.mpr fun a ha => (bounds a ha).2.1,hz.trans hy⟩,hz⟩
  · unfold jetTotal weightedTotalDegree
    apply Finset.sup_le
    intro a ha
    simpa [shape66,Finsupp.weight_apply,Finsupp.sum_fintype,Fintype.sum_option,
      Fin.sum_univ_succ,Nat.add_assoc,Nat.nsmul_eq_mul] using (bounds a ha).2.2.2
  · unfold jetIndex weightedTotalDegree
    apply Finset.sup_le
    intro a ha
    simpa [shape66,Finsupp.weight_apply,Finsupp.sum_fintype,Fintype.sum_option,
      Fin.sum_univ_succ,Nat.nsmul_eq_mul,Nat.mul_comm] using (bounds a ha).2.2.1

lemma Hold.diff_seed66 (h : Hold M F 6820 2270 y (r+3*M.overhead.toNat) q) :
    Hold M F 6820 2270 y r (pderiv 3 q) := by
  refine ⟨pderiv_size h.cap 3,fun γ hγ => ?_⟩
  rw [←deriv_base]
  intro i j d hd
  change high _ 1 (d+1) (mix i j (pderiv 3 (base q)))
  rw [←dmix,z_mix]
  apply h.deep γ hγ
  rw [Nat.add_right_comm i 1 j,Nat.mul_succ]
  omega

lemma Hold.value66 (h : Hold M F 6820 2270 y r q) (hγ : γ ∈ Γ) :
    MvPolynomial.eval (jetPoint M F γ) q = 0 := by
  have hm : base q ∈ liftIdeal (mark M F γ) :=
    (h.deep γ hγ 0 0 0 (by simp)).here (by decide)
  have hc : Polynomial.C q ∈ mark M F γ := mem_pack.mp hm
  change Polynomial.C q ∈ locus parameter (pointKer4 (jetPoint M F γ)) at hc
  rw [mem_locus,Polynomial.eval_C] at hc
  exact RingHom.mem_ker.mp hc

theorem point66 (M : P1.ModelAt 35619 u del) (F : P1.FamilyAt 178798 M Γ) (γ : K) :
    atPoint (inclConst (embed (M.label γ))) (trajectory (K1_13.extend (F.scalar γ))) ∘ coord66 =
      jetPoint M F γ := by
  funext i
  fin_cases i
  · change inclX (Polynomial.hasseDeriv 0 (K1_13.extend (F.scalar γ))) =
      inclX (K1_13.extend (F.scalar γ))
    simp [Polynomial.hasseDeriv_zero]
  · change inclX (Polynomial.hasseDeriv 1 (K1_13.extend (F.scalar γ))) =
      inclX (Polynomial.derivative (K1_13.extend (F.scalar γ)))
    rw [Polynomial.hasseDeriv_one]
  · rfl
  · exact IsScalarTower.algebraMap_apply Geom (Polynomial Geom) GenericX (embed (M.label γ))

private lemma shifted_diff66 (i : SeedVar) (P : GenericRow) (v : SeedVar → GenericX) :
    K1_13_4.translate v (pderiv i P) = pderiv i (K1_13_4.translate v P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [K1_13_4.translate]
  | add P Q hP hQ => simp [map_add,hP,hQ]
  | mul_X P j hP =>
    rw [pderiv_mul,map_add,map_mul,map_mul,hP,map_mul,pderiv_mul]
    by_cases hj : j = i
    · subst j
      simp [K1_13_4.translate,map_add]
    · simp [K1_13_4.translate,map_add,pderiv_X_of_ne hj]

private lemma mass66 (a : SeedVar →₀ ℕ) :
    weightAt80 446 a = 1338 * a none + 47729 * (a (some 0) + a (some 1) + a (some 2)) := by
  rw [weightAt80,Finsupp.degree_eq_sum,Fin.sum_univ_three]
  rfl

private lemma cost66 (i : Fin 4) :
    weightAt80 446 (Finsupp.single (coord66 i) 1) = if i=3 then 1338 else 47729 := by
  rw [mass66]
  simp only [Finsupp.single_apply]
  fin_cases i <;> simp [coord66] <;> decide

private lemma small66 (a : SeedVar →₀ ℕ) (i : SeedVar) (h : weightAt80 446 a < 901083706) :
    (↑(a i).succ : GenericX) ≠ 0 := by
  have hlt : (a i).succ < K1.p := by
    rw [mass66] at h
    have hp : 901083706 < K1.p := by decide
    obtain ⟨j,rfl⟩ := coord66_surj i
    fin_cases j
    · change (a (some 0)).succ < K1.p
      omega
    · change (a (some 1)).succ < K1.p
      omega
    · change (a (some 2)).succ < K1.p
      omega
    · change (a none).succ < K1.p
      omega
  let _ : CharP Geom K1.p := charP_of_injective_ringHom embed.injective K1.p
  let _ : CharP GenericX K1.p := charP_of_injective_ringHom inclConst.injective K1.p
  exact fun hz => (not_le_of_gt hlt)
    (Nat.le_of_dvd (Nat.succ_pos _) ((CharP.cast_eq_zero_iff GenericX K1.p _).mp hz))

theorem order66 (h : Hold M F 6820 2270 y r q) (hr : r ≤ 901083706)
    (hi : M.overhead ≤ 446) (hγ : γ ∈ Γ) :
    OrderAtHeight80 446 (row66 q) (inclConst (embed (M.label γ)))
      (trajectory (K1_13.extend (F.scalar γ))) r := by
  induction r using Nat.strong_induction_on generalizing q with
  | ind r ih =>
    apply orderAtHeight80_iff_coeff.mpr
    intro a ha
    by_cases h0 : a = 0
    · subst a
      rw [translated_const80,row66,MvPolynomial.eval_rename,point66]
      exact h.value66 hγ
    obtain ⟨k,hk⟩ := Finsupp.support_nonempty_iff.mpr h0
    obtain ⟨i,rfl⟩ := coord66_surj k
    let b := a - Finsupp.single (coord66 i) 1
    let cost := weightAt80 446 (Finsupp.single (coord66 i) 1)
    have sum : b + Finsupp.single (coord66 i) 1 = a :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero
        (Finsupp.mem_support_iff.mp hk)))
    have hs : weightAt80 446 b + cost = weightAt80 446 a := by
      exact (weightAt80_add 446 b _).symm.trans (congrArg (weightAt80 446) sum)
    have hc : cost = if i=3 then 1338 else 47729 := cost66 i
    have hh : Hold M F 6820 2270 y (r-cost) (pderiv i q) := by
      by_cases he : i = 3
      · rw [if_pos he] at hc
        subst i
        apply Hold.diff_seed66
        exact h.mono (by omega)
      · rw [if_neg he] at hc
        apply Hold.diff
        exact h.mono (by omega)
    have pos : 0 < cost := by split at hc <;> omega
    have ih' := ih (r-cost) (by omega) hh (by omega)
    have hz := orderAtHeight80_iff_coeff.mp ih' b (by omega)
    have hd : pderiv (coord66 i) (row66 q) = row66 (pderiv i q) :=
      pderiv_rename coord66_inj i q
    rw [←hd,shifted_diff66,coeff_pderiv,←Nat.cast_succ,sum] at hz
    exact (mul_eq_zero.mp hz).resolve_right (small66 b (coord66 i) (by omega))

theorem in_layer66 (h : Hold M F 6820 2270 y r q) (hr : r ≤ 901083706) (hy : y ≤ 70000)
    (hi : M.overhead ≤ 446) {P : K1_13.PoleData Γ F.scalar}
    (hz : P.z = fun γ => embed (M.label γ)) :
    row66 q ∈ layerSpan y P (901083706-r) := by
  refine ⟨mem_capSpace27.mpr (row66_caps h hy),fun γ hγ => ?_⟩
  rw [Nat.sub_sub_self hr,hz]
  exact order66 h hr hi hγ

end
end Koala7054.Layer
#print axioms Koala7054.Layer.in_layer66
