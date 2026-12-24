import ProximityPrize.SubmissionLower.Curve7034
import ProximityPrize.SubmissionLower.IsolatedJet22J7014
import ProximityPrize.SubmissionLower.BookRectClearOpen7054

set_option autoImplicit false
set_option Elab.async false

section FullScalar7054

set_option maxHeartbeats 720000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Value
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

open Koala7034 (onPlane onPlane_fixed surface surface_mem surface_prime surface_min
  surface_proper surface_cut_degrees coordinate_free selZ_inj selY_inj)
open Koala7014.IsolatedJet22J (filteredJet filtered_jet_7054)

/-- The coordinate projection retaining the scalar value and the label. -/
def scalarMap : Poly4 →ₐ[BaseField] Poly4 := aeval ![MvPolynomial.X 0,0,0,MvPolynomial.X 3]

lemma sup_exp {P : Poly4} {m} (hm : m ∈ P.support) (i : Fin 4) :
    m i ≤ P.degreeOf i := by
  rw [degreeOf_eq_sup]
  exact Finset.le_sup (f := fun t : Fin 4 →₀ ℕ => t i) hm

lemma scalar_fixed {P : Poly4} (h : P.degreeOf 1 = 0) (h' : P.degreeOf 2 = 0) :
    scalarMap P = P := by
  conv_lhs => rw [P.as_sum,map_sum]
  conv_rhs => rw [P.as_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have ha : m 1 = 0 := Nat.eq_zero_of_le_zero ((sup_exp hm 1).trans h.le)
  have hb : m 2 = 0 := Nat.eq_zero_of_le_zero ((sup_exp hm 2).trans h'.le)
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by intro i; simp), Fin.prod_univ_four,ha,hb]
  simp [scalarMap,algebraMap_eq]

def scalarCurve (f : Poly4) : Ideal Poly4 := surface f ⊔ Ideal.span {MvPolynomial.X 1}

lemma scalarX (f : Poly4) (i : Fin 4) :
    MvPolynomial.X i - scalarMap (MvPolynomial.X i) ∈ scalarCurve f := by
  have ha : MvPolynomial.X 1 ∈ scalarCurve f :=
    le_sup_right (a := surface f) (Ideal.subset_span (Set.mem_singleton _))
  have hb : MvPolynomial.X 2 ∈ scalarCurve f :=
    le_sup_left (b := Ideal.span {MvPolynomial.X 1}) (a := surface f)
      (Ideal.subset_span (Set.mem_insert _ _))
  fin_cases i <;> simp [scalarMap, ha, hb]

lemma vanish_scalar (f P : Poly4) : P - scalarMap P ∈ scalarCurve f := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [scalarMap]
  | add p q hp hq => rw [map_add,add_sub_add_comm]; exact Ideal.add_mem _ hp hq
  | mul_X p k hp =>
    rw [map_mul]
    convert Ideal.add_mem (scalarCurve f) (Ideal.mul_mem_right (MvPolynomial.X k) _ hp)
      (Ideal.mul_mem_left _ (scalarMap p) (scalarX f k)) using 1
    ring

lemma scalar_mem {f : Poly4} (hfix : scalarMap f = f) (Q : Poly4) :
    Q ∈ scalarCurve f ↔ f ∣ scalarMap Q := by
  have he : scalarCurve f = Ideal.span {MvPolynomial.X 2,f,MvPolynomial.X 1} := by
    unfold scalarCurve surface
    rw [Ideal.span_insert,Ideal.span_insert,Ideal.span_insert]
    exact sup_assoc _ _ _
  constructor
  · intro h
    have hle : scalarCurve f ≤ Ideal.comap scalarMap.toRingHom (Ideal.span {f}) := by
      rw [he,Ideal.span_le]
      rintro q (rfl | rfl | rfl) <;> rw [SetLike.mem_coe,Ideal.mem_comap]
      · simp [scalarMap]
      · exact Ideal.mem_span_singleton.mpr (by rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hfix])
      · simp [scalarMap]
    exact Ideal.mem_span_singleton.mp (hle h)
  · rintro ⟨u,hu⟩
    have hf : f ∈ scalarCurve f := by
      rw [he]
      exact Ideal.subset_span (by simp)
    have hm : scalarMap Q ∈ scalarCurve f := by rw [hu]; exact Ideal.mul_mem_right u _ hf
    simpa using Ideal.add_mem _ (vanish_scalar f Q) hm

lemma scalar_prime {f : Poly4} (hf : Irreducible f) (hfix : scalarMap f = f) :
    (scalarCurve f).IsPrime := by
  have hp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf
  constructor
  · intro htop
    have hu := (scalar_mem hfix 1).mp (by rw [htop]; trivial)
    rw [map_one] at hu
    exact hf.not_isUnit (isUnit_of_dvd_one hu)
  · intro a b hab
    rw [scalar_mem hfix,map_mul] at hab
    rw [scalar_mem hfix,scalar_mem hfix]
    exact hp.dvd_or_dvd hab

lemma scalar_cut {f : Poly4} (hf : Irreducible f) (hp : onPlane f = f) (hfix : scalarMap f = f) :
    MvPolynomial.X 1 ∉ surface f := by
  rw [surface_mem hp,show onPlane (MvPolynomial.X 1) = MvPolynomial.X 1 by simp [onPlane]]
  intro hd
  have hir : Irreducible (MvPolynomial.X 1 : Poly4) := prime_X.irreducible
  obtain ⟨u,hu⟩ := hf.dvd_symm hir hd
  apply hf.ne_zero
  calc
    f = scalarMap f := hfix.symm
    _ = 0 := by rw [hu,map_mul];simp [scalarMap]

def plain (n : ℕ) : Cap4 := (n,0,0,0)

lemma plain_ch (n : ℕ) : Chamber4 (plain n) := by simp [Chamber4,plain]

lemma scalar_cap {f : Poly4} (h : f.degreeOf 1 = 0) (h' : f.degreeOf 2 = 0) :
    HasCap4 f (plain (f.degreeOf 0),f.degreeOf 3) := by
  intro m hm
  have ha : m 1 = 0 := Nat.eq_zero_of_le_zero ((sup_exp hm 1).trans h.le)
  have hb : m 2 = 0 := Nat.eq_zero_of_le_zero ((sup_exp hm 2).trans h'.le)
  simp [Support4Cap,plain,ha,hb,sup_exp hm 3,sup_exp hm 0]


end
end Koala7054.Value

end FullScalar7054

section FullBiRel7054

set_option maxHeartbeats 780000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Value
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

open Koala7034 (onPlane onPlane_fixed surface surface_mem surface_prime surface_min
  surface_proper surface_cut_degrees coordinate_free selZ_inj selY_inj)
open Koala7014.IsolatedJet22J (filteredJet filtered_jet_7054)

lemma prime_part {C : Ideal Poly4} (hC : C.IsPrime) (P : Poly4) (hP : P ≠ 0) (h : P ∈ C) :
    ∃ f : Poly4, Irreducible f ∧ f ∈ C ∧ f ∣ P := by
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hP
  | h₂ u hu => exact (hC.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)).elim
  | h₃ a q ha hq ih =>
    rcases hC.mem_or_mem h with h1|h2
    · exact ⟨q,hq.irreducible,h1,dvd_mul_right _ _⟩
    · obtain ⟨f,hf,hfC,hfd⟩ := ih ha h2
      exact ⟨f,hf,hfC,dvd_mul_of_dvd_right hfd _⟩

lemma degreeOf_part {P f : Poly4} (hP : P ≠ 0) (hf : f ∣ P) (v : Fin 4) :
    f.degreeOf v ≤ P.degreeOf v := by
  obtain ⟨g,rfl⟩ := hf
  rw [MvPolynomial.degreeOf_mul_eq (left_ne_zero_of_mul hP) (right_ne_zero_of_mul hP)]
  omega

/-- An elementary elimination bound for the two-coordinate image of a curve. -/
lemma bi_relation (v w : Fin 4) (hvw : v ≠ w) (hv1 : v ≠ 1) (hv2 : v ≠ 2)
    (hw1 : w ≠ 1) (hw2 : w ≠ 2) (Dv : Class4) (hDv : Chamber4 Dv.1)
    (hX : HasCap4 (MvPolynomial.X v) Dv)
    {C : Ideal Poly4} (hC : C.IsPrime) (hd : DimLE4 C 1)
    {a : ℕ} (ha_pos : 0 < a) (ha : curveDeg4 C Dv < (a : ℚ)) :
    ∃ f : Poly4, f ∈ C ∧ f ≠ 0 ∧ f.degreeOf 1 = 0 ∧ f.degreeOf 2 = 0 ∧ f.degreeOf w < a := by
    by_contra hbad
    apply (not_le.mpr ha)
    apply Koala7000.StaticDiff.finrank_le_curveDeg4_var v Dv hDv hX hC hd
      (fun j : Fin a => (MvPolynomial.X w : Poly4) ^ (j : ℕ))
    intro c hc_mem
    let f : Poly4 := ∑ j : Fin a, Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X v) (c j) * (MvPolynomial.X w) ^ (j : ℕ)
    have hf1 : f.degreeOf 1 = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup]; apply Nat.eq_zero_of_le_zero; apply Finset.sup_le; intro m hm
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
      obtain ⟨j, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul, MvPolynomial.coeff_sum] at hne
      obtain ⟨k, _, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
        mul_one, MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial] at hne2
      split_ifs at hne2 with heq
      · rw [← heq]; simp [hv1,hv2,hw1,hw2,Ne.symm hv1,Ne.symm hv2,Ne.symm hw1,Ne.symm hw2]
      · exact (hne2 rfl).elim
    have hf2 : f.degreeOf 2 = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup]; apply Nat.eq_zero_of_le_zero; apply Finset.sup_le; intro m hm
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
      obtain ⟨j, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul, MvPolynomial.coeff_sum] at hne
      obtain ⟨k, _, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
        mul_one, MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial] at hne2
      split_ifs at hne2 with heq
      · rw [← heq]; simp [hv1,hv2,hw1,hw2,Ne.symm hv1,Ne.symm hv2,Ne.symm hw1,Ne.symm hw2]
      · exact (hne2 rfl).elim
    have hf_deg3 : f.degreeOf w < a := by
      rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_lt_iff ha_pos]
      intro m hm
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
      obtain ⟨j, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul, MvPolynomial.coeff_sum] at hne
      obtain ⟨k, _, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
        mul_one, MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial] at hne2
      split_ifs at hne2 with heq
      · rw [← heq]; simp [hvw,hvw.symm,j.2]
      · exact (hne2 rfl).elim
    have hf0 : f = 0 := by
      by_contra hf_ne
      exact hbad ⟨f,hc_mem,hf_ne,hf1,hf2,hf_deg3⟩
    intro j
    apply AddMonoidAlgebra.ext; ext k; change (c j).coeff k = 0
    let m0 : Fin 4 →₀ ℕ := Finsupp.single v k + Finsupp.single w (j : ℕ)
    have hc0 : f.coeff m0 = 0 := by simp [hf0]
    dsimp only [f] at hc0
    rw [MvPolynomial.coeff_sum] at hc0
    have hterm : ∀ j' : Fin a,
        (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X v) (c j') * (MvPolynomial.X w : Poly4) ^ (j' : ℕ)).coeff m0 =
        if j' = j then (c j').coeff k else 0 := by
      intro j'
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul, MvPolynomial.coeff_sum]
      have hinner : ∀ k' ∈ (c j').support,
          (MvPolynomial.C ((c j').coeff k') * (MvPolynomial.X v : Poly4) ^ k' * (MvPolynomial.X w : Poly4) ^ (j' : ℕ)).coeff m0 =
          if k' = k ∧ j' = j then (c j').coeff k' else 0 := by
        intro k' _
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
          mul_one, MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
        have heq_iff : Finsupp.single v k' + Finsupp.single w (j' : ℕ) = m0 ↔ k' = k ∧ j' = j := by
          constructor
          · intro h
            have h0 := congrArg (fun s : Fin 4 →₀ ℕ => s v) h
            have h3 := congrArg (fun s : Fin 4 →₀ ℕ => s w) h
            simp [m0,hvw,hvw.symm] at h0 h3
            exact ⟨h0, Fin.ext h3⟩
          · rintro ⟨rfl, rfl⟩; rfl
        by_cases hkj : k' = k ∧ j' = j
        · rw [ite_eq_left (heq_iff.mpr hkj), ite_eq_left hkj]
        · rw [ite_eq_right (mt heq_iff.mp hkj), ite_eq_right hkj]
      rw [Finset.sum_congr rfl hinner]
      by_cases hjj : j' = j
      · subst hjj
        rw [ite_eq_left rfl]
        by_cases hk : k ∈ (c j').support
        · rw [Finset.sum_eq_single k (fun k' _ hkk => ite_eq_right (fun h : k' = k ∧ j' = j' => hkk h.1))
            (fun h => (h hk).elim), ite_eq_left ⟨rfl, rfl⟩]
        · rw [Finset.sum_eq_zero (fun k' hk' => ite_eq_right (fun h : k' = k ∧ j' = j' => hk (h.1 ▸ hk'))),
            Polynomial.notMem_support_iff.mp hk]
      · rw [ite_eq_right hjj]
        exact Finset.sum_eq_zero fun k' _ => ite_eq_right (fun h : k' = k ∧ j' = j => hjj h.2)
    rw [Finset.sum_congr rfl (fun j' _ => hterm j'),
      Finset.sum_eq_single j (fun j' _ hjj => ite_eq_right hjj) (fun h => (h (Finset.mem_univ j)).elim),
      ite_eq_left rfl] at hc0
    exact hc0


end
end Koala7054.Value

end FullBiRel7054

section FullValueCount7054

set_option maxHeartbeats 890000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Value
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

open Koala7034 (onPlane onPlane_fixed surface surface_mem surface_prime surface_min
  surface_proper surface_cut_degrees coordinate_free selZ_inj selY_inj)
open Koala7014.IsolatedJet22J (filteredJet filtered_jet_7054)

lemma scalar_min {f : Poly4} (hf : Irreducible f) (hfix : scalarMap f = f) :
    (surface f ⊔ Ideal.span {MvPolynomial.X 1}).IsMinimalPrime (scalarCurve f) :=
  ⟨⟨scalar_prime hf hfix,le_rfl⟩,fun _ h _ => h.2⟩

lemma scalar_dim {f : Poly4} (hf : Irreducible f) (hp : onPlane f = f) (hfix : scalarMap f = f) :
    DimLE4 (scalarCurve f) 1 := by
  have hir : Irreducible (MvPolynomial.X 2 : Poly4) := prime_X.irreducible
  obtain ⟨hd,hnd⟩ := minimalPrime_pair_dim2 hir (surface_proper hf.ne_zero hp) (surface_min hf hp)
  exact (minimalPrime_surfCut_dim1 (surface_prime hf hp) hd hnd (scalar_cut hf hp hfix)
    (scalar_min hf hfix)).1

lemma scalar_degs {f : Poly4} (hf : Irreducible f) (h1 : f.degreeOf 1 = 0)
    (h2 : f.degreeOf 2 = 0) (n : ℕ) :
    curveDeg4 (scalarCurve f) UClass4 ≤ (f.degreeOf 0 : ℚ) ∧
    curveDeg4 (scalarCurve f) (plain n,0) ≤ (n : ℚ) * (f.degreeOf 3 : ℚ) := by
  have hp := onPlane_fixed h2
  have hfix := scalar_fixed h1 h2
  have h (v : Class4) (hv : Chamber4 v.1) := surface_cut_degrees hf hp (scalar_cut hf hp hfix)
    (x := (plain (f.degreeOf 0),f.degreeOf 3)) (y := (ray2,0)) (plain_ch _) chamber4_ray2
    (scalar_cap h1 h2) hasCap4_X_1 {scalarCurve f}
    (fun S hS => by rw [Finset.mem_singleton.mp hS];exact scalar_min hf hfix) v hv
  have hu := h UClass4 chamber4_U
  have hl := h (plain n,0) (plain_ch n)
  rw [Finset.sum_singleton] at hu hl
  constructor
  · refine hu.trans_eq ?_
    simp [I4,UClass4,J0Class4,plain,ray2,M4,M4Z,cap4Z]
  · refine hl.trans_eq ?_
    simp [I4,UClass4,J0Class4,plain,ray2,M4,M4Z,cap4Z,mul_comm]

lemma scalar_vanish {u del} (M : P1.ModelAt 35619 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178798 M Γ) (γ : K) (P : Poly4) :
    MvPolynomial.eval (filteredJet false false M F γ) P =
      MvPolynomial.eval (jetPoint M F γ) (scalarMap P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [scalarMap]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p k hp =>
    rw [map_mul,map_mul,map_mul,hp]
    congr 1
    fin_cases k <;> simp [scalarMap] <;> rfl

/-- A plane equation with two marked values allows a pure Y window. -/
theorem bound_scalar {u del} (M : P1.ModelAt 35619 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178798 M Γ) (hlo : 216 ≤ M.overhead) (hhi : M.overhead ≤ 4351)
    {f : Poly4} (hf : Irreducible f) (h1 : f.degreeOf 1 = 0) (h2 : f.degreeOf 2 = 0)
    {n : ℕ} (hn : 1 ≤ n) (hfn : f.degreeOf 0 ≤ n) (hsmall : n < p7000)
    (heps : 1000 * lamMode1 178798 (131071 + M.overhead.toNat) (plain n) < 129 * p7000)
    {Δ : Finset K} (hs : Δ ⊆ Γ) (ht : 1 < Δ.card)
    (hv : ∀ γ ∈ Δ, MvPolynomial.eval (jetPoint M F γ) f = 0) :
    10000 * (Δ.card : ℚ) ≤ (Kcost1 178798 (131071 + M.overhead.toNat) (plain n) : ℚ) *
      (n * (f.degreeOf 3 : ℚ)) := by
  have hfix := scalar_fixed h1 h2
  have hp := onPlane_fixed h2
  let C := scalarCurve f
  have hc : C.IsPrime := scalar_prime hf hfix
  have hd := scalar_dim hf hp hfix
  let Q := filteredJet false false M F
  have hall : ∀ γ ∈ Δ, C ≤ pointKer4 (Q γ) := by
    intro γ hγ P hP
    apply RingHom.mem_ker.mpr
    obtain ⟨w,hw⟩ := (scalar_mem hfix P).mp hP
    rw [scalar_vanish,hw,map_mul,hv γ hγ,zero_mul]
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp ht
  have hz := coordinate_free hc (hall a ha) (hall b hb)
    (show Q a 3 ≠ Q b 3 from fun h => hab (selZ_inj M F h))
  have hy := coordinate_free hc (hall a ha) (hall b hb)
    (show Q a 0 ≠ Q b 0 from fun h => hab (selY_inj M F (hs ha) (hs hb) h))
  obtain ⟨hu,hl⟩ := scalar_degs hf h1 h2 n
  have hdeg : curveDeg4 C UClass4 < (p7000 : ℚ) := hu.trans_lt (by exact_mod_cast hfn.trans_lt hsmall)
  have hm := scalar_min hf hfix
  have he : surface f ⊔ Ideal.span {MvPolynomial.X 1} =
      Ideal.span {MvPolynomial.X 2,f,MvPolynomial.X 1} := by
    unfold surface
    rw [Ideal.span_insert,Ideal.span_insert,Ideal.span_insert,sup_assoc]
  rw [he] at hm
  have hi := isolatedCurve22J_of_minimalPrime (plain_ch n) hn heps hc hd hz hy hdeg
    (s1 := (plain (f.degreeOf 0),f.degreeOf 3)) (s2 := (ray2,0))
    chamber4_J0 (plain_ch _) chamber4_ray2
    (by change 1 + f.degreeOf 0 + 1 ≤ n + 3;omega) (by change 1 + 0 + 1 ≤ 0 + 2;decide) (by change 1 + 0 + 0 ≤ 0 + 1;decide) (by change 2 + 0 + 1 ≤ 0 + 3;decide)
    hasCap4_X_2 (scalar_cap h1 h2) hasCap4_X_1 hm
  have hcount := filtered_jet_7054 false false M F hlo (hhi.trans (by decide)) (plain n) C (Or.inr rfl) (Or.inr rfl)
    hi Δ hs (fun γ hγ P hP => RingHom.mem_ker.mp (hall γ hγ hP))
  rw [deg4Cap_eq_curveDeg4 hd (plain_ch n)] at hcount
  push_cast at hcount
  exact hcount.trans (mul_le_mul_of_nonneg_left hl (by positivity))


end
end Koala7054.Value

end FullValueCount7054

section FullProjected7054

set_option maxHeartbeats 970000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Value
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

open Koala7034 (onPlane onPlane_fixed surface surface_mem surface_prime surface_min
  surface_proper surface_cut_degrees coordinate_free selZ_inj selY_inj)
open Koala7014.IsolatedJet22J (filteredJet filtered_jet_7054)

open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)

set_option backward.isDefEq.respectTransparency true in
private lemma finite_of_natDegree_hilbert_zero {σ : Type*} [Finite σ] {I : Ideal (MvPolynomial σ BaseField)}
    (hI : I ≠ ⊤) (h0 : (MvPolynomial.affineHilbertPolynomial I).natDegree = 0) :
    Module.Finite BaseField (MvPolynomial σ BaseField ⧸ I) := by
  have := Ideal.Quotient.nontrivial_iff.mpr hI
  obtain ⟨s, g, hg_inj, hg_fin⟩ := exists_finite_inj_algHom_of_fg BaseField (MvPolynomial σ BaseField ⧸ I)
  have hs := MvPolynomial.natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective g hg_fin hg_inj
  rw [Nat.card_fin] at hs
  have hs0 : s = 0 := by omega
  subst hs0
  letI alg : Algebra (MvPolynomial (Fin 0) BaseField) (MvPolynomial σ BaseField ⧸ I) := g.toRingHom.toAlgebra
  have : Module.Finite (MvPolynomial (Fin 0) BaseField) (MvPolynomial σ BaseField ⧸ I) := hg_fin
  have : IsScalarTower BaseField (MvPolynomial (Fin 0) BaseField) (MvPolynomial σ BaseField ⧸ I) :=
    IsScalarTower.of_algebraMap_eq' g.comp_algebraMap.symm
  have hfin0 : Module.Finite BaseField (MvPolynomial (Fin 0) BaseField) :=
    Module.Finite.equiv (MvPolynomial.isEmptyAlgEquiv BaseField (Fin 0)).toLinearEquiv.symm
  exact Module.Finite.trans (MvPolynomial (Fin 0) BaseField) (MvPolynomial σ BaseField ⧸ I)


lemma pos_dim {C : Ideal Poly4} (hC : C.IsPrime)
    (hz : ∀ f : Polynomial BaseField, f ≠ 0 → Polynomial.aeval (MvPolynomial.X 3) f ∉ C) :
    ¬ DimLE4 C 0 := by
  intro hd
  have hdeg : (MvPolynomial.affineHilbertPolynomial C).natDegree = 0 := by
    have := (dimLE4_iff_hilbert_le hC.ne_top 0).mp hd
    rw [natDegree_affineHilbertPolynomial_ext5_eq] at this
    omega
  have hfinC : Module.Finite BaseField (Poly4 ⧸ C) :=
    finite_of_natDegree_hilbert_zero hC.ne_top hdeg
  obtain ⟨p,hp,he⟩ :=
    (Algebra.IsIntegral.of_finite BaseField (Poly4 ⧸ C)).isIntegral (Ideal.Quotient.mk C (MvPolynomial.X 3))
  apply hz p hp.ne_zero
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hev : ∀ q : Polynomial BaseField,
      Polynomial.aeval (Ideal.Quotient.mk C (MvPolynomial.X 3)) q =
        Ideal.Quotient.mk C (Polynomial.aeval (MvPolynomial.X 3) q) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
    | monomial n c => rw [Polynomial.aeval_monomial,Polynomial.aeval_monomial,map_mul,map_pow];rfl
  rw [← hev]
  exact he

/-- The inverse image under the retraction is exactly the scalar curve.
An extra equation would force the label to be algebraic. -/
lemma scalar_ker {C : Ideal Poly4} (hC : C.IsPrime)
    (hz : ∀ f : Polynomial BaseField, f ≠ 0 → Polynomial.aeval (MvPolynomial.X 3) f ∉ C)
    {f : Poly4} (hf : Irreducible f) (h1 : f.degreeOf 1 = 0) (h2 : f.degreeOf 2 = 0)
    (hfc : f ∈ C) :
    Ideal.comap scalarMap.toRingHom C = scalarCurve f := by
  let J := Ideal.comap scalarMap.toRingHom C
  have hp : J.IsPrime := hC.comap _
  have hn : ¬ DimLE4 J 0 := by
    apply pos_dim hp
    intro q hq he
    apply hz q hq
    change scalarMap (Polynomial.aeval (MvPolynomial.X 3) q) ∈ C at he
    have h : scalarMap (Polynomial.aeval (MvPolynomial.X 3) q) =
        Polynomial.aeval (MvPolynomial.X 3) q := by
      clear hq he
      induction q using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add,map_add,ha,hb]
      | monomial n c => simp [Polynomial.aeval_monomial,scalarMap,algebraMap_eq]
    rwa [h] at he
  have hfix := scalar_fixed h1 h2
  have hle : scalarCurve f ≤ J := by
    intro q hq
    change scalarMap q ∈ C
    obtain ⟨v,hv⟩ := (scalar_mem hfix q).mp hq
    rw [hv]
    exact Ideal.mul_mem_right v _ hfc
  apply le_antisymm _ hle
  intro q hq
  by_contra bad
  haveI : (scalarCurve f).IsPrime := scalar_prime hf hfix
  have hreg : IsLeftRegular (Ideal.Quotient.mk (scalarCurve f) q) :=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp bad)
  apply hn
  exact Koala7000.Bezout3Cap.dimLE4_of_le (sup_le hle (by rw [Ideal.span_singleton_le_iff_mem];exact hq))
    (dimLE4_after_section hreg (scalar_dim hf (onPlane_fixed h2) hfix))


end
end Koala7054.Value

end FullProjected7054

section FullPlaneBound7054

set_option maxHeartbeats 560000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Value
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

open Koala7034 (onPlane onPlane_fixed surface surface_mem surface_prime surface_min
  surface_proper surface_cut_degrees coordinate_free selZ_inj selY_inj)
open Koala7014.IsolatedJet22J (filteredJet filtered_jet_7054)

/-- One plane equation with both numerical degree bounds. -/
theorem projection {C : Ideal Poly4} (hC : C.IsPrime) (hd : DimLE4 C 1)
    (hz : ∀ f : Polynomial BaseField, f ≠ 0 → Polynomial.aeval (MvPolynomial.X 3) f ∉ C)
    {n : ℕ} (hU : curveDeg4 C UClass4 ≤ (n : ℚ)) :
    ∃ f : Poly4, Irreducible f ∧ f ∈ C ∧ f.degreeOf 1 = 0 ∧ f.degreeOf 2 = 0 ∧
      f.degreeOf 0 ≤ n ∧ (f.degreeOf 3 : ℚ) ≤ curveDeg4 C Y0Class4 := by
  obtain ⟨P,hPc,hP,h1,h2,h0⟩ := bi_relation 3 0 (by decide) (by decide) (by decide)
    (by decide) (by decide) UClass4 chamber4_U hasCap4_X_3 hC hd
    (Nat.succ_pos n) (by push_cast; linarith)
  obtain ⟨f,hf,hfc,hfp⟩ := prime_part hC P hP hPc
  have h1f := Nat.eq_zero_of_le_zero ((degreeOf_part hP hfp 1).trans h1.le)
  have h2f := Nat.eq_zero_of_le_zero ((degreeOf_part hP hfp 2).trans h2.le)
  refine ⟨f,hf,hfc,h1f,h2f,(degreeOf_part hP hfp 0).trans (Nat.le_of_lt_succ h0),?_⟩
  by_contra! hbad
  have hpos : 0 < f.degreeOf 3 := by
    have hnn : 0 ≤ curveDeg4 C Y0Class4 := mixedDeg4_nonneg _ C {0} (by simpa using hd)
    exact_mod_cast hnn.trans_lt hbad
  obtain ⟨Q,hQc,hQ,h1q,h2q,h3q⟩ := bi_relation 0 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) Y0Class4 chamber4_Y0 hasCap4_X_0 hC hd hpos hbad
  have hmem : Q ∈ scalarCurve f := by
    rw [← scalar_ker hC hz hf h1f h2f hfc]
    change scalarMap Q ∈ C
    rwa [scalar_fixed h1q h2q]
  have hdiv := (scalar_mem (scalar_fixed h1f h2f) Q).mp hmem
  rw [scalar_fixed h1q h2q] at hdiv
  exact h3q.not_ge (degreeOf_part hQ hdiv 3)

/-- The branch count on any irreducible curve with two or more marked points.
There are no hypotheses on the degrees of equations isolating the curve. -/
theorem curve_count {u del} (M : P1.ModelAt 35619 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178798 M Γ) (hlo : 216 ≤ M.overhead) (hhi : M.overhead ≤ 4351)
    {C : Ideal Poly4} (hC : C.IsPrime) (hd : DimLE4 C 1)
    {n : ℕ} (hn : 1 ≤ n) (hU : curveDeg4 C UClass4 ≤ (n : ℚ)) (hsmall : n < p7000)
    (heps : 1000 * lamMode1 178798 (131071 + M.overhead.toNat) (plain n) < 129 * p7000)
    {Δ : Finset K} (hs : Δ ⊆ Γ) (ht : 1 < Δ.card)
    (hv : ∀ γ ∈ Δ, C ≤ pointKer4 (jetPoint M F γ)) :
    10000 * (Δ.card : ℚ) ≤ (Kcost1 178798 (131071 + M.overhead.toNat) (plain n) : ℚ) *
      (n * curveDeg4 C Y0Class4) := by
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp ht
  have hz := coordinate_free hC (hv a ha) (hv b hb)
    (show jetPoint M F a 3 ≠ jetPoint M F b 3 from fun h => hab (selZ_inj M F h))
  obtain ⟨f,hf,hfc,h1,h2,hfn,h3⟩ := projection hC hd hz hU
  refine (bound_scalar M F hlo hhi hf h1 h2 hn hfn hsmall heps hs ht
    (fun γ hγ => RingHom.mem_ker.mp (hv γ hγ hfc))).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity)


end
end Koala7054.Value

end FullPlaneBound7054

section RectValueRate7054

set_option maxHeartbeats 672000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section



open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K} {F : P1.FamilyAt 178798 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open MvPolynomial Koala7049.Lift
namespace Ladder


open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (exists_clear_denom_toPoly3Z toPoly3Z_aeval_X3 isPrime_map_toPoly3Z)
open Koala7000.StaticDiff (finrank_le_curveDeg4_var)
open Koala7014.IsolatedJet22J (lamMode1)
variable {C : Ideal Poly4} {n : ℕ}


open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
variable {c : Cap4} {l : List Poly5} {I : Ideal Poly3Z} {Q : Ideal Poly4}


variable {D' : Bounds} {w : ℕ}
local instance rtValueRate : CommRing Poly5 := inferInstance



/-- Count on the plane image, billing the Y degree in slot four. -/
structure ValueRate (D : Bounds) (M : P1.ModelAt 35619 u del) (κ : ℚ) (n : ℕ) : Prop where
  pos : 1 ≤ n
  small : n < p7000
  eps : 1000 * lamMode1 178798 (131071 + M.overhead.toNat) (Value.plain n) < 129 * p7000
  rate : (Kcost1 178798 (131071 + M.overhead.toNat) (Value.plain n) : ℚ) * n ≤
    10000 * κ * (D.c 4).1.1

lemma ValueRate.use (h : ValueRate D M κ n) (ho : RateOK D κ) (hm : RangeOK M)
    (hp : C.IsPrime) (hd : d4 C = 1)
    (hU : curveDeg4 C UClass4 ≤ (n:ℚ))
    (hs : Δ ⊆ Γ) (hon : ∀ γ ∈ Δ, C ≤ pointKer4 (jetPoint M F γ)) :
    (Δ.card:ℚ) ≤ κ * curveDeg4 C (D.c 4) := by
  have hc := (small_curve hp hd).1
  have h0 := zero_le_one.trans ho.rate
  by_cases hΔ : 1 < Δ.card
  · have ht := Value.curve_count M F hm.lo hm.hi hp hc h.pos hU h.small h.eps hs hΔ hon
    let r := (D.c 4).1.1
    have hv : leClass4 (scaleClass4 r Y0Class4) (D.c 4) := by
      simp [leClass4,leCap4,scaleClass4,Y0Class4,scaleCap4,r]
    have hl := curveDeg4_mono hc (chamber4_scale chamber4_Y0 r) (D.valid _) hv
    rw [curveDeg4_scale hc chamber4_Y0 r] at hl
    have hY : 0 ≤ curveDeg4 C Y0Class4 := mixedDeg4_nonneg _ C {0} (by simpa using hc)
    have hr := mul_le_mul_of_nonneg_right h.rate hY
    have hs' := mul_le_mul_of_nonneg_left hl h0
    unfold r at hs'
    linarith only [ht,hr,hs']
  by_cases he : Δ.Nonempty
  · obtain ⟨γ,hγ⟩ := he
    exact le_trans (by exact_mod_cast le_of_not_gt hΔ : (Δ.card:ℚ) ≤ 1) (ho.pay hp hd (hon γ hγ))
  rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.card_empty,Nat.cast_zero]
  exact mul_nonneg h0 (mixedDeg4_nonneg _ C {0} (by simpa using hc))

lemma value_price (ho : RateOK D κ) (hp : W.IsPrime) (hw : Bound W 2)
    (ha : graph parameter ∉ W) (hd : d5 W = 2)
    (hg : Size (graph parameter) (D.c 3) (D.b 3))
    (hm : RangeOK M) (hc : ValueRate D M κ n)
    (hh : ∀ V, trait W (graph parameter) V → curveDeg4 (ordinary V) UClass4 ≤ (n:ℚ))
    (hs : Δ ⊆ Γ)
    (hon : ∀ γ ∈ Δ, W ≤ mark M F γ) :
    (Δ.card:ℚ) ≤ κ * mass D.shape W {3,4} := by
  let P := trait W (graph parameter)
  let Q := fun V γ => V ≤ mark M F γ
  have hall (γ) (hγ : γ ∈ Δ) : ∃ V, P V ∧ Q V γ := by
    have := point_prime parameter (jetPoint M F γ)
    exact Ideal.exists_minimalPrimes_le (show W ⊔ Ideal.span {graph parameter} ≤ mark M F γ from
      sup_le (hon γ hγ) ((Ideal.span_singleton_le_iff_mem _).mpr (graph_mem _ _)))
  have h0 := zero_le_one.trans ho.rate
  rw [←one_mul (Δ.card : ℚ)]
  apply fiber_charge Δ P Q 1 (fun V => κ * mass D.shape V {4}) _ hall
  · intro V hv E he hq
    change trait W (graph parameter) V at hv
    obtain ⟨ee,dv,_⟩ := on_parameter hv hp hd ha
    have bv := after_prime hp (d:=1) hw ha hv.le
    have pp : (ordinary V).IsPrime := hv.isPrime.comap _
    have hx := mass_curve D ho.lead parameter (small_curve pp dv).1
      (show Bound (locus parameter (ordinary V)) 1 by rwa [←ee])
    rw [←ee] at hx
    rw [one_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hx h0)
    exact hc.use ho hm pp dv (hh V hv) (he.trans hs) (fun γ hγ => at_ordinary (hq γ hγ))
  · intro T ht
    rw [←mul_sum]
    apply mul_le_mul_of_nonneg_left _ h0
    have hv := divisor D.shape W {4} 3 hp (by decide) hw _ (D.fits _ hg) ha T id
      (fun _ => 1) (Set.injOn_id _) (fun V hV => ⟨ht V hV,by simpa using one_le_localLength (ht V hV)⟩)
    simpa using hv



end Ladder
end Rect

end
end Koala7054

end RectValueRate7054

section RectValuePort7054

set_option maxHeartbeats 570000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section



open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K} {F : P1.FamilyAt 178798 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open MvPolynomial Koala7049.Lift
namespace Ladder


open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (exists_clear_denom_toPoly3Z toPoly3Z_aeval_X3 isPrime_map_toPoly3Z)
open Koala7000.StaticDiff (finrank_le_curveDeg4_var)
open Koala7014.IsolatedJet22J (lamMode1)
variable {C : Ideal Poly4} {n : ℕ}


open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
variable {c : Cap4} {l : List Poly5} {I : Ideal Poly3Z} {Q : Ideal Poly4}


variable {D' : Bounds} {w : ℕ}
local instance rtValuePort : CommRing Poly5 := inferInstance



variable {R₀ : Ramp} {π : Pilot R₀ n} {R : Ledger}

structure ValuePort (R₀ : Ramp) (M : P1.ModelAt 35619 u del) (R : Ledger) where
  limit : Bounds
  barrier : Bounds
  j : ℕ
  b : ℕ
  rows : threeRows R₀ R.D
  rate : RateOK R.D R.rate
  value : ValueRate R.D M R.rate j
  ceil : Crown R₀ limit R.w j
  guard : threeRows R₀ barrier
  pair : PairCap barrier b
  short : area barrier < (R.w:ℚ) * (p7000 * (2*b:ℚ))
  pay : Size (graph parameter) (R.D.c 3) (R.D.b 3)
  cut : Size (graph parameter) (limit.c 3) (limit.b 3)

lemma ValuePort.proper (h : ValuePort R₀ M R)
    (hp : Port π m W) (ht : R.w ≤ times3 π W)
    (hc : 1 < Δ.card) (hon : ∀ γ ∈ Δ, W ≤ mark M F γ) :
    graph parameter ∉ W := by
  have hs := (hp.scaled h.guard ht).trans_lt h.short
  have hg := lt_of_mul_lt_mul_left hs (Nat.cast_nonneg _)
  intro he
  exact hc.not_ge (long_gate hp.prime hp.bound hp.dim h.pair hg hon he)

lemma ValuePort.count (h : ValuePort R₀ M R) (hm : RangeOK M)
    (hp : Port π m W) (ht : R.w ≤ times3 π W)
    (hg : graph parameter ∉ W)
    (hs : Δ ⊆ Γ) (hon : ∀ γ ∈ Δ, W ≤ mark M F γ) :
    (Δ.card:ℚ) ≤ R.rate * mass R.D.shape W {3,4} :=
  value_price h.rate hp.prime hp.bound hg hp.dim h.pay hm h.value
    (fun _ hv => h.ceil.fiber hp ht hg h.cut hv) hs hon

def largePort (π : Pilot R₀ n) (m w : ℕ) (A : Finset K) (M : P1.ModelAt 35619 u del)
    {Γ : Finset K} (F : P1.FamilyAt 178798 M Γ) (γ : K) :=
  ∃ W, Port π m W ∧ W ≤ mark M F γ ∧ w ≤ times3 π W ∧
    1 < (A.filter (fun z => W ≤ mark M F z)).card

theorem ValuePort.all (h : ValuePort R₀ M R) (hm : RangeOK M) (hs : A ⊆ Γ)
    (π : Pilot R₀ n) (m : ℕ) : Costs A (largePort π m R.w A M F) R.total := by
  intro E he hh
  let η (W : Ideal Poly5) (z : K) := W ≤ mark M F z
  apply (show Costs A (ticket (walk3 π) {3,4} R A η) R.total from
    (h.rows.fund π).ticket_cost) E he
  intro γ hγ
  obtain ⟨W,hp,hl,ht,hc⟩ := hh γ hγ
  have hg := h.proper hp ht hc (fun _ hu => (Finset.mem_filter.mp hu).2)
  apply ticket.get (S:={3,4}) (η:=η) (R:=R) hp.pass hl hp.bound ht
  exact fun _ hE hon => h.count hm hp ht hg (hE.trans hs) hon


end Ladder
end Rect

end
end Koala7054

end RectValuePort7054
