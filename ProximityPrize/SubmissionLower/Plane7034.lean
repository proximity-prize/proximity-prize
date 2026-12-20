import ProximityPrize.SubmissionLower.Curve7034
import ProximityPrize.SubmissionLower.FactorBase7024

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

namespace Koala7034

noncomputable section
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open K1 (K I)
open K1_14 (L liftPoly)
open scoped Classical BigOperators

open Koala7000.Bezout3Cap (pointKer4 DimLE4 dimLE4_after_section one_le_lengthAt4)
open Koala7014.Bezout4Cap
open Koala7014.CascadePair (sum_surfs_mixedDeg4_le_I4 minimalPrime_pair_dim2 minimalPrime_surfCut_dim1)
open Koala7000.StaticDiff (label_injective one_le_curveDeg4_J0_of_vertical one_le_curveDeg4_U_of_domZ)
open Koala7014.IsolatedJet22J (selectedJet selected_jet_7034 Kcost1 lamMode1)
open Koala7000.FloorBeforeFrob (isolatedCurve22J_of_minimalPrime)

open Koala7000.Cascade26A (exactClass4 chamber4_exactClass4 hasCap4_exactClass4
  leClass4_exactClass4_of_hasCap4 exactClass4_mul exactClass4_le_of_dvd)

lemma along_eval (q : ℕ) (v : Fin 4 → BaseField) (f : Poly4) :
    eval v (along q f) = eval ![v 3 ^ q,v 0,v 1,v 3] f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [along]
  | add p r hp hr => rw [map_add,map_add,map_add,hp,hr]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp]
    congr 1
    fin_cases i <;> simp [along]

lemma post_eval {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) (γ : K) (f : Poly4) :
    eval (selectedJet false M F γ) (post f) = eval (labelJet M F γ) f :=
  along_eval p7000 _ f

lemma vertical_zeros {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) {P : Poly4} (hP : P ≠ 0)
    (hz : P.degreeOf 0 = 0 ∧ P.degreeOf 1 = 0 ∧ P.degreeOf 2 = 0)
    {Δ : Finset K} (hvan : ∀ γ ∈ Δ, eval (selectedJet false M F γ) P = 0) :
    Δ.card ≤ P.degreeOf 3 := by
  let Q : Polynomial BaseField := ∑ m ∈ P.support, Polynomial.C (P.coeff m) * Polynomial.X ^ m 3
  have hQ : Polynomial.aeval (MvPolynomial.X (3 : Fin 4) : Poly4) Q = P := by
    dsimp only [Q]
    rw [map_sum]
    conv_rhs => rw [P.as_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have he (i : Fin 4) (hi : P.degreeOf i = 0) : m i = 0 := by
      rw [degreeOf_eq_sup] at hi
      exact Nat.eq_zero_of_le_zero ((Finset.le_sup (f := fun t : Fin 4 →₀ ℕ => t i) hm).trans hi.le)
    rw [monomial_eq,Finsupp.prod_fintype _ _ (by intro i; simp),Fin.prod_univ_four,
      he 0 hz.1,he 1 hz.2.1,he 2 hz.2.2]
    simp [algebraMap_eq]
  have hn : Q ≠ 0 := by intro h; apply hP; rw [← hQ,h,map_zero]
  have hdeg : Q.natDegree ≤ P.degreeOf 3 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    rw [degreeOf_eq_sup]
    exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow _).le.trans
      (Finset.le_sup (f := fun t : Fin 4 →₀ ℕ => t 3) hm))
  have hsub : Δ.image (fun γ => selectedJet false M F γ 3) ⊆ Q.roots.toFinset := by
    intro x hx
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hx
    rw [Multiset.mem_toFinset,Polynomial.mem_roots hn, Polynomial.IsRoot.def]
    have hv := hvan γ hγ
    rw [← hQ] at hv
    revert hv
    generalize Q = R
    suffices eval (selectedJet false M F γ) (Polynomial.aeval (MvPolynomial.X (3 : Fin 4) : Poly4) R)
        = R.eval (selectedJet false M F γ 3) by rw [this];exact id
    induction R using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add,map_add,Polynomial.eval_add,ha,hb]
    | monomial n c => simp [← Polynomial.C_mul_X_pow_eq_monomial,algebraMap_eq]
  have hc := Finset.card_le_card hsub
  rw [card_image_of_injective _ (selZ_inj M F)] at hc
  exact hc.trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' Q).trans hdeg))

lemma charge_mono {x x' y : Class4} {l : Cap4} (hy : Chamber4 y.1) (hl : Chamber4 l)
    (h : leClass4 x x') : charge x y l ≤ charge x' y l := by
  unfold charge
  have h0 := I4_mono_left hy chamber4_J0 chamber4_J0 h
  have h1 := I4_mono_left hy chamber4_J0 chamber4_U h
  have h2 := I4_mono_left (c3 := (l,0)) hy chamber4_J0 hl h
  omega

lemma charge_nonneg {x y : Class4} {l : Cap4} (hx : Chamber4 x.1)
    (hy : Chamber4 y.1) (hl : Chamber4 l) : 0 ≤ charge x y l := by
  unfold charge
  have h0 := I4_nonneg hx hy chamber4_J0 chamber4_J0
  have h1 := I4_nonneg hx hy chamber4_J0 chamber4_U
  have h2 := I4_nonneg (c3 := (l,0)) hx hy chamber4_J0 hl
  omega

lemma charge_add (x x' y : Class4) (l : Cap4) :
    charge (addClass4 x x') y l = charge x y l + charge x' y l := by
  simp only [charge,I4_add_left]
  ring

lemma plane_zero {f : Poly4} {x : Class4} (hf : HasCap4 f x) (hu : x.1.2.2.1 = 0) :
    f.degreeOf 2 = 0 := by
  rw [degreeOf_eq_sup]
  exact Nat.eq_zero_of_le_zero (Finset.sup_le fun _ hm => (hf _ hm).2.1.trans hu.le)


lemma count_factors {Γ : Finset K} (V : K → Fin 4 → BaseField)
    (R : K → Prop) (B : Class4 → ℤ)
    (hb : ∀ x, Chamber4 x.1 → 0 ≤ B x)
    (ha : ∀ x y, B (addClass4 x y) = B x + B y)
    {P : Poly4} (hn : P ≠ 0)
    (hp : ∀ f : Poly4, Irreducible f → f ∣ P →
      ∀ S ⊆ Γ, (∀ γ ∈ S, eval (V γ) f = 0) → (∀ γ ∈ S, R γ) →
      10 * (S.card : ℤ) ≤ B (exactClass4 f))
    {Δ : Finset K} (hs : Δ ⊆ Γ) (hv : ∀ γ ∈ Δ, eval (V γ) P = 0) (hr : ∀ γ ∈ Δ, R γ) :
    10 * (Δ.card : ℤ) ≤ B (exactClass4 P) := by
  induction P using UniqueFactorizationMonoid.induction_on_prime generalizing Δ with
  | h₁ => exact absurd rfl hn
  | h₂ u hu =>
    have h0 : Δ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun γ hγ =>
      (hu.map (eval (V γ))).ne_zero (hv γ hγ)
    simpa [h0] using hb (exactClass4 u) (chamber4_exactClass4 u)
  | h₃ a q ha0 hq ih =>
    let S := Δ.filter fun γ => eval (V γ) q = 0
    let T := Δ.filter fun γ => ¬ eval (V γ) q = 0
    have hS : S ⊆ Δ := filter_subset _ _
    have hT : T ⊆ Δ := filter_subset _ _
    have hpq := hp q hq.irreducible (dvd_mul_right _ _) S (Subset.trans hS hs)
      (fun _ h => (mem_filter.mp h).2) (fun γ h => hr γ (hS h))
    have hpa := ih ha0 (fun f hf hd => hp f hf (dvd_mul_of_dvd_right hd _))
      (Subset.trans hT hs) (by
        intro γ hγ
        have ht := hv γ (hT hγ)
        rw [map_mul] at ht
        exact (mul_eq_zero.mp ht).resolve_left (mem_filter.mp hγ).2)
      (fun γ h => hr γ (hT h))
    have hc : S.card + T.card = Δ.card := card_filter_add_card_filter_not _
    rw [exactClass4_mul hq.ne_zero ha0, ha]
    omega

theorem plane_count {u del} (M : P1.ModelAt 35289 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178963 M Γ) (hlo : 3510 ≤ M.overhead) (hhi : M.overhead ≤ 4143)
    {f g : Poly4} (hf : f ≠ 0)
    (hc : ∀ P : Poly4, P ∣ f → P ∣ g →
      P.degreeOf 0 = 0 ∧ P.degreeOf 1 = 0 ∧ P.degreeOf 2 = 0)
    {x y : Class4} (hy : Chamber4 y.1)
    (hfx : HasCap4 f x) (hgy : HasCap4 g y)
    {d r : ℕ} (hr : r ≤ d) (hd : d ≤ 280) (hr' : r ≤ 66) (hpos : 1 ≤ d)
    (h1 : x.1.1 + y.1.1 ≤ d + 2)
    (h2 : x.1.2.1 + y.1.2.1 ≤ r + 1)
    (h3 : x.1.2.2.1 + y.1.2.2.1 = 0)
    (h4 : x.1.2.2.2 + y.1.2.2.2 ≤ r + 1)
    (hU : I4 x y J0Class4 UClass4 < (p7000 : ℤ))
    {Δ : Finset K} (hs : Δ ⊆ Γ)
    (hvf : ∀ γ ∈ Δ, eval (selectedJet false M F γ) f = 0)
    (hvg : ∀ γ ∈ Δ, eval (selectedJet false M F γ) g = 0) :
    10 * (Δ.card : ℤ) ≤ charge x y (planeCap d r) + 10*x.2 := by
  let B (w : Class4) := charge w y (planeCap d r) + 10*w.2
  have hch := plane_ch hr
  have hle := leClass4_exactClass4_of_hasCap4 hfx
  refine le_trans (b := B (exactClass4 f)) ?_
    (add_le_add (charge_mono hy hch hle) (by exact_mod_cast Nat.mul_le_mul_left 10 hle.2))
  refine count_factors (selectedJet false M F) (fun γ => eval (selectedJet false M F γ) g = 0)
    B (fun x hx => add_nonneg (charge_nonneg hx hy hch) (by positivity)) (fun a b => ?_) hf ?_ hs hvf hvg
  · simp only [B,charge_add];simp only [addClass4,Nat.cast_add]; ring
  intro P hP hPf S hS hv hg
  have hcx := chamber4_exactClass4 P
  have hcap := hasCap4_exactClass4 P
  have hPx := leClass4_trans (exactClass4_le_of_dvd hf hPf) hle
  by_cases hPg : P ∣ g
  · have hz := vertical_zeros M F hP.ne_zero (hc P hPf hPg) hv
    refine le_add_of_nonneg_of_le (charge_nonneg hcx hy hch) ?_
    change 10 * (S.card : ℤ) ≤ 10 * (P.degreeOf 3 : ℤ)
    exact_mod_cast Nat.mul_le_mul_left 10 hz
  · have hu := (I4_mono_left hy chamber4_J0 chamber4_U hPx).trans_lt hU
    obtain ⟨⟨hxd,hxt,hxu,hxw⟩,_⟩ := hPx
    refine le_add_of_le_of_nonneg (curve_count M F (by omega) hhi hP
      (onPlane_fixed (plane_zero hcap (by omega))) (onPlane_fixed (plane_zero hgy (by omega)))
      hPg hcx hy hcap hgy hr hd hr' hpos (by omega) (by omega) (by omega) (by omega) hu hS hv hg)
      (by positivity)

end
end Koala7034
