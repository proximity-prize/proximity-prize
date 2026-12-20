import ProximityPrize.SubmissionLower.R6960ThirdPole
import ProximityPrize.SubmissionLower.IsolatedJet22JSpec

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

/-! The input coordinates are (v,Y,Z,z). Substitution v = z^p also
moves Y and Z to the first two entries of the curve coordinates. -/

def along (q : ℕ) : Poly4 →ₐ[BaseField] Poly4 :=
  aeval ![(MvPolynomial.X 3)^q, MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 3]

abbrev post := along p7000

def labelJet {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) (γ : K) : Fin 4 → BaseField :=
  let J := jetPoint M F γ
  ![J 3 ^ p7000, J 0, J 1, J 3]

private def collapse : Poly4 →ₐ[BaseField] Poly4 :=
  aeval ![MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 0, MvPolynomial.X 3]

lemma along_ne (p : ℕ) (hp : 0 < p) {f : Poly4} (hf : f ≠ 0) (ha : f.degreeOf 3 < p) :
    (along p) f ≠ 0 := by
  let R : Poly4 := MvPolynomial.X 3 ^ p - MvPolynomial.X 0
  have hd : R.degreeOf 3 = p := by
    unfold R
    rw [sub_eq_add_neg, degreeOf_add_eq_of_degreeOf_lt, degreeOf_pow_eq _ _ _ (X_ne_zero 3)]
    · simp
    · rw [degreeOf_neg, degreeOf_pow_eq _ _ _ (X_ne_zero 3)]
      simp [degreeOf_X, hp]
  have hv : ∀ P : Poly4, R ∣ collapse ((along p) P) - P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C x => simp [collapse, along]
    | add P Q i j =>
      rw [map_add, map_add, add_sub_add_comm]
      exact dvd_add i j
    | mul_X P k ih =>
      have hk : R ∣ collapse ((along p) (MvPolynomial.X k)) - MvPolynomial.X k := by
        fin_cases k
        ·
          simp [along, collapse, R]
        all_goals simp [along, collapse]
      rw [map_mul, map_mul]
      convert dvd_add (dvd_mul_of_dvd_right hk (collapse ((along p) P)))
        (dvd_mul_of_dvd_left ih (MvPolynomial.X k)) using 1
      ring
  intro h
  have hr := hv f
  rw [h, map_zero, zero_sub] at hr
  have hr : R ∣ f := by simpa only [neg_neg] using (dvd_neg.mpr hr : R ∣ - - f)
  obtain ⟨q, he⟩ := hr
  have hh := mul_ne_zero_iff.mp (he ▸ hf : R * q ≠ 0)
  rw [he, degreeOf_mul_eq hh.1 hh.2, hd] at ha
  omega

lemma post_ne {f : Poly4} (hf : f ≠ 0) (ha : f.degreeOf 3 < p7000) :
    post f ≠ 0 := along_ne _ (by decide) hf ha

def alongMon (q : ℕ) (m : Fin 4 →₀ ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![m 1,m 2,0,q * m 0 + m 3]

abbrev postMon := alongMon p7000

lemma along_monomial (p : ℕ) (m : Fin 4 →₀ ℕ) (c : BaseField) :
    along p (monomial m c) = monomial (alongMon p m) c := by
  rw [monomial_eq, monomial_eq, Finsupp.prod_fintype _ _ (by intro i; simp),
    Finsupp.prod_fintype _ _ (by intro i; simp), Fin.prod_univ_four, Fin.prod_univ_four]
  simp only [along, map_mul, map_pow, aeval_C, aeval_X, algebraMap_eq]
  change C c * ((MvPolynomial.X 3 ^ p) ^ m 0 * MvPolynomial.X 0 ^ m 1 *
    MvPolynomial.X 1 ^ m 2 * MvPolynomial.X 3 ^ m 3) =
    C c * (MvPolynomial.X 0 ^ m 1 * MvPolynomial.X 1 ^ m 2 *
    MvPolynomial.X 2 ^ 0 * MvPolynomial.X 3 ^ (p * m 0 + m 3) : Poly4)
  rw [pow_zero, mul_one, pow_add, pow_mul]
  ac_rfl

lemma post_monomial (m : Fin 4 →₀ ℕ) (c : BaseField) :
    post (monomial m c) = monomial (postMon m) c := along_monomial _ m c

lemma post_support {f : Poly4} {m : Fin 4 →₀ ℕ} (hm : m ∈ (post f).support) :
    ∃ n ∈ f.support, m = postMon n := by
  conv at hm => pattern post f; rw [f.as_sum]
  rw [map_sum] at hm
  obtain ⟨n, hn, h⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  rw [post_monomial] at h
  exact ⟨n,hn,by
    by_contra hx
    exact mem_support_iff.mp h (by rw [coeff_monomial, ite_eq_right (Ne.symm hx)])⟩

lemma post_deg_le (i : Fin 2) (f : Poly4) :
    (post f).degreeOf (i.castAdd 2) ≤ f.degreeOf i.castSucc.succ := by
  rw [degreeOf_eq_sup]; apply Finset.sup_le
  intro m hm
  obtain ⟨n, hn, rfl⟩ := post_support hm
  have h : n i.castSucc.succ ≤ f.degreeOf i.castSucc.succ := by
    rw [degreeOf_eq_sup]; exact Finset.le_sup (f:=fun t : Fin 4 →₀ ℕ => t _) hn
  fin_cases i <;> exact h

abbrev CF := MvPolynomial (Fin 3) BaseField

private lemma resBound {F : Type*} [Field F] (f g : Polynomial (MvPolynomial (Fin 3) F)) (m n a b : ℕ)
    (hf : ∀ j, (f.coeff j).degreeOf 2 ≤ a) (hg : ∀ j, (g.coeff j).degreeOf 2 ≤ b) :
    (f.resultant g m n).degreeOf 2 ≤ n*a+m*b := by
  let V := (MvPolynomial.optionEquivLeft F {i : Fin 3 // i ≠ 2}).toRingHom.comp
    (MvPolynomial.rename (R:=F) (Equiv.optionSubtypeNe (2 : Fin 3)).symm).toRingHom
  have deg (Q : MvPolynomial (Fin 3) F) : (V Q).natDegree = Q.degreeOf 2 :=
    (degreeOf_eq_natDegree 2 Q).symm
  rw [← deg, ← Polynomial.resultant_map_map]
  apply Polynomial.natDegree_resultant_le_of_coeff_natDegree_le
  · intro j; rw [Polynomial.coeff_map,deg]; exact hf j
  · intro j; rw [Polynomial.coeff_map,deg]; exact hg j

private lemma resNe (f g : Polynomial CF) (hf : Irreducible f) (hdeg : f.natDegree ≠ 0)
    (hnd : ¬ f ∣ g) : f.resultant g f.natDegree g.natDegree ≠ 0 := by
  let i := algebraMap CF (FractionRing CF)
  have hp := hf.isPrimitive hdeg
  have hm : Irreducible (f.map i) := hp.irreducible_iff_irreducible_map_fraction_map.mp hf
  have hc : IsCoprime (f.map i) (g.map i) :=
    hm.coprime_iff_not_dvd.mpr (fun h => hnd (hp.dvd_of_fraction_map_dvd_fraction_map h))
  have hz := Polynomial.resultant_ne_zero _ _ hc
  have hi : Function.Injective i := IsFractionRing.injective _ _
  rw [Polynomial.natDegree_map_eq_of_injective hi, Polynomial.natDegree_map_eq_of_injective hi,
    Polynomial.resultant_map_map] at hz
  exact fun h => hz (by rw [h,map_zero])

private def view (i : Fin 4) : Poly4 ≃ₐ[BaseField] Polynomial CF :=
  (renameEquiv BaseField (Equiv.swap i 0)).trans (MvPolynomial.finSuccEquiv BaseField 3)

private lemma view_degree (f : Poly4) (i : Fin 4) :
    (view i f).natDegree = f.degreeOf i := by
  have h := degreeOf_rename_of_injective (p:=f) (Equiv.swap i 0).injective i
  rw [Equiv.swap_apply_left] at h
  rw [view,AlgEquiv.trans_apply,natDegree_finSuccEquiv,renameEquiv_apply,h]

private lemma view_coeff (f : Poly4) {i : Fin 4} (hi : i ≠ 3) (j : ℕ) :
    ((view i f).coeff j).degreeOf 2 ≤ f.degreeOf 3 := by
  have h := degreeOf_rename_of_injective (p:=f) (Equiv.swap i 0).injective 3
  rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hi) (by decide)] at h
  rw [view,AlgEquiv.trans_apply,renameEquiv_apply,← h]
  exact degreeOf_coeff_finSuccEquiv _ 2 j

private lemma view_C (i : Fin 4) (c : CF) :
    (view i).symm (Polynomial.C c) = rename (fun j : Fin 3 => Equiv.swap i 0 j.succ) c := by
  apply (view i).injective
  rw [AlgEquiv.apply_symm_apply,view,AlgEquiv.trans_apply,renameEquiv_apply,rename_rename]
  simp only [Function.comp_def,Equiv.swap_apply_self]
  induction c using MvPolynomial.induction_on with
  | C r =>
    rw [rename_C]
    exact ((MvPolynomial.finSuccEquiv BaseField 3).commutes r).symm
  | add p q hp hq => rw [map_add, map_add, map_add,hp,hq]
  | mul_X p j hp => rw [map_mul, map_mul, map_mul,hp,rename_X,finSuccEquiv_X_succ]

private lemma view_C_deg {i : Fin 4} (hi : i ≠ 3) (c : CF) :
    ((view i).symm (Polynomial.C c)).degreeOf i = 0 ∧
    ((view i).symm (Polynomial.C c)).degreeOf 3 = c.degreeOf 2 := by
  rw [view_C]
  constructor
  · by_contra h
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr h))
    have h0 := (Equiv.swap i 0).injective (hj.trans (Equiv.swap_apply_right i 0).symm)
    exact (Fin.succ_ne_zero j) h0
  · have h := degreeOf_rename_of_injective (p:=c)
      (show Function.Injective (fun j : Fin 3 => Equiv.swap i 0 j.succ) from
        (Equiv.swap i 0).injective.comp (Fin.succ_injective 3)) 2
    rw [show (2 : Fin 3).succ = (3 : Fin 4) from rfl,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hi) (by decide)] at h
    exact h


lemma degree_le_div {f g : Poly4} (i : Fin 4) (hg : g ≠ 0) (hd : f ∣ g) :
    f.degreeOf i ≤ g.degreeOf i := by
  obtain ⟨q,rfl⟩ := hd
  obtain ⟨hf,hq⟩ := mul_ne_zero_iff.mp hg
  rw [degreeOf_mul_eq hf hq]
  omega

private lemma common_axis {f g h : Poly4} (hf : Irreducible f) (hnd : ¬f ∣ g)
    (hfa : f.degreeOf 3 < p7000) (i : Fin 2)
    (hs : g.degreeOf i.castSucc.succ * f.degreeOf 3 +
      f.degreeOf i.castSucc.succ * g.degreeOf 3 < p7000)
    (ha : h ∣ post f) (hb : h ∣ post g) : h.degreeOf (i.castAdd 2) = 0 := by
  let l : Fin 4 := i.castSucc.succ
  have hl : l ≠ 3 := by fin_cases i <;> decide
  have h0 := (degree_le_div (i.castAdd 2) (post_ne hf.ne_zero hfa) ha).trans (post_deg_le i f)
  by_cases hz : f.degreeOf l = 0
  · exact Nat.eq_zero_of_le_zero (h0.trans hz.le)
  let e := view l
  let u := e f
  let v := e g
  have hm : u.natDegree ≠ 0 := (view_degree f l).trans_ne hz
  have hirr : Irreducible u := hf.map e
  have hprime : ¬ u ∣ v := by
    rintro ⟨k,hk⟩
    apply hnd
    refine ⟨e.symm k,e.injective ?_⟩
    rw [map_mul,e.apply_symm_apply]
    exact hk
  let r := u.resultant v u.natDegree v.natDegree
  have hr : r ≠ 0 := resNe u v hirr hm hprime
  have hdeg : r.degreeOf 2 < p7000 := by
    have he := resBound u v u.natDegree v.natDegree (f.degreeOf 3) (g.degreeOf 3)
      (view_coeff f hl) (view_coeff g hl)
    have hu : u.natDegree = f.degreeOf l := view_degree _ _
    have hv : v.natDegree = g.degreeOf l := view_degree _ _
    rw [hu,hv] at he
    rw [show r = u.resultant v (f.degreeOf l) (g.degreeOf l) by unfold r; rw [hu,hv]]
    exact he.trans_lt hs
  let R := e.symm (Polynomial.C r)
  have hR : R ≠ 0 := fun h => hr (Polynomial.C_injective
    (e.symm.injective (h.trans (map_zero _).symm) |>.trans (map_zero _).symm))
  have hR0 : R.degreeOf l = 0 := (view_C_deg hl _).1
  have hR3 : R.degreeOf 3 < p7000 := ((view_C_deg hl _).2).trans_lt hdeg
  obtain ⟨p,q,_,_,hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant u v le_rfl le_rfl (Or.inl hm)
  have hrepr : R = f * e.symm p + g * e.symm q := by
    change e.symm (Polynomial.C (u.resultant v u.natDegree v.natDegree)) = _
    rw [← hpq,map_add,map_mul,map_mul]
    simp only [u,v,AlgEquiv.symm_apply_apply]
  have hdl : h ∣ post R := by
    rw [hrepr,map_add,map_mul,map_mul]
    exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _)
  exact Nat.eq_zero_of_le_zero <| (degree_le_div _ (post_ne hR hR3) hdl).trans
    ((post_deg_le i R).trans hR0.le)

theorem post_common {f g h : Poly4} (hf : Irreducible f) (hnd : ¬ f ∣ g)
    (hfa : f.degreeOf 3 < p7000) {d D : ℕ}
    (hfd : ∀ i : Fin 2, f.degreeOf i.castSucc.succ ≤ d)
    (hgd : ∀ i : Fin 2, g.degreeOf i.castSucc.succ ≤ D)
    (hs : D * f.degreeOf 3 + d * g.degreeOf 3 < p7000)
    (ha : h ∣ post f) (hb : h ∣ post g) :
    h.degreeOf 0 = 0 ∧ h.degreeOf 1 = 0 ∧ h.degreeOf 2 = 0 := by
  have hu (i : Fin 2) := common_axis hf hnd hfa i
    (lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right _ (hgd i)) (Nat.mul_le_mul_right _ (hfd i))) hs) ha hb
  refine ⟨hu 0,hu 1,Nat.eq_zero_of_le_zero ((degree_le_div _ (post_ne hf.ne_zero hfa) ha).trans ?_)⟩
  rw [degreeOf_eq_sup]
  apply Finset.sup_le; intro m hm
  obtain ⟨n, _, rfl⟩ := post_support hm
  exact le_rfl

end
end Koala7034
