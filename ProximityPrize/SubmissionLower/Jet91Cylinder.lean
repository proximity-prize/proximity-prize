import ProximityPrize.SubmissionLower.Jet91Valid
import ProximityPrize.SubmissionLower.Jet91Diagonal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
namespace Jet91
open K1_13 (Shape)
open K1_13_6_2_4 (Exponent)
open scoped Pointwise

open MvPolynomial Finset PolyCycle91
open K1_13_6 K1_13_6_2
open K1_13_6_2_4 (oldEmbedding cylinder)
open K1_13_6_2_4_1 (Grade)
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra

def high (i : Fin 5) : ℕ := if i=4 then 1 else 0

def Flat (P : GeoJets5) := IsWeightedHomogeneous high P 0

private theorem high_apply (m : Exponent) : Finsupp.weight high m = m 4 := by
  simp [Finsupp.weight_eq_sum,high]

private theorem flat_iff (P : GeoJets5) : Flat P ↔ ∀ m ∈ P.support, m 4 = 0 := by
  unfold Flat IsWeightedHomogeneous
  simp only [mem_support_iff,high_apply]

private theorem flat_old (P : GeoJets) : Flat (oldEmbedding P) := by
  intro m hm
  have hw := le_weightedTotalDegree high (MvPolynomial.mem_support_iff.mpr hm)
  change _ ≤ weightedTotalDegree high ((rename Fin.castSucc) P) at hw
  rw [weightedTotalDegree_rename_of_injective (Fin.castSucc_injective 4)] at hw
  refine Nat.eq_zero_of_le_zero (hw.trans ?_)
  apply Finset.sup_le
  intro x _
  have hh : high ∘ Fin.castSucc = (fun _ : Fin 4 => 0) := by
    funext i; fin_cases i <;> rfl
  simp [hh,Finsupp.weight_eq_sum]

private theorem cyl_iff (ZP : Ideal GeoJets) (P : GeoJets5) :
    P ∈ cylinder ZP ↔ ∀ h : ℕ, weightedHomogeneousComponent high h P ∈ cylinder ZP := by
  apply mem_iff_weightedHomogeneousComponent_mem GeoField high
  apply Ideal.homogeneous_span
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨0,(mem_weightedHomogeneousSubmodule _ _ _ _).mpr (flat_old p)⟩

private theorem proj_hom {P : GeoJets5} {k : ℕ} (h : IsWeightedHomogeneous high P k)
    (n : ℕ) : weightedHomogeneousComponent high n P = if k=n then P else 0 := by
  ext m
  rw [coeff_weightedHomogeneousComponent]
  by_cases hm : P.coeff m ≠ 0
  · rw [h hm]
    split <;> simp
  · push Not at hm
    split <;> split <;> simp [hm]

private theorem proj_twist {a u : GeoJets5} (ha : Flat a) (hu : Flat u) (W : Wide)
    (m : Exponent) (n : ℕ) :
    weightedHomogeneousComponent high n (u * twist a W m) =
      weightedHomogeneousComponent high n (u * twist 1 W m) * a^(2*(n-W.u)) := by
  have hm := isWeightedHomogeneous_monomial high m (1:GeoField) (high_apply m)
  have hz : IsWeightedHomogeneous high (u * twist a W m) (m 4) := by
    unfold Flat at hu ha
    simpa [twist] using hu.mul (hm.mul (ha.pow (2*(m 4-W.u))))
  have h1 : IsWeightedHomogeneous high (u * twist 1 W m) (m 4) := by
    unfold Flat at hu
    simpa [twist] using hu.mul hm
  rw [proj_hom hz,proj_hom h1]
  split
  · rename_i h
    simp [twist,h,mul_assoc]
  · simp

private theorem twist_rank {a : GeoJets5} (ha : Flat a) (ZP : Ideal GeoJets)
    (hz : (cylinder ZP).IsPrime) (hn : a ∉ cylinder ZP) (W : Wide)
    {ι : Type} (u : ι → GeoJets5) (m : ι → Exponent) (hu : ∀ i, Flat (u i)) :
    let π := (Ideal.Quotient.mkₐ GeoField (cylinder ZP)).toLinearMap
    Module.finrank GeoField ((Submodule.span GeoField (Set.range
      (fun i => u i * twist a W (m i)))).map π) =
    Module.finrank GeoField ((Submodule.span GeoField (Set.range
      (fun i => u i * twist 1 W (m i)))).map π) := by
  let π := (Ideal.Quotient.mkₐ GeoField (cylinder ZP)).toLinearMap
  let f (z : GeoJets5) := Finsupp.linearCombination GeoField (fun i => u i * twist z W (m i))
  have proj (x : ι →₀ GeoField) (h : ℕ) :
      weightedHomogeneousComponent high h (f a x) =
      weightedHomogeneousComponent high h (f 1 x) * a^(2*(h-W.u)) := by
    simp only [f,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [proj_twist ha (hu i),smul_mul_assoc]
  have hk : (π.comp (f a)).ker = (π.comp (f 1)).ker := by
    ext x
    change Ideal.Quotient.mk (cylinder ZP) (f a x) = 0 ↔
      Ideal.Quotient.mk (cylinder ZP) (f 1 x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.Quotient.eq_zero_iff_mem,cyl_iff,cyl_iff]
    refine forall_congr' ?_
    intro h
    rw [proj]
    exact ⟨fun hx => (hz.mem_or_mem hx).resolve_right (fun hs =>
      hn (hz.mem_of_pow_mem _ hs)), fun hx => Ideal.mul_mem_right _ _ hx⟩
  have he := (LinearMap.quotKerEquivRange (π.comp (f a))).symm.trans
    ((Submodule.quotEquivOfEq _ _ hk).trans (LinearMap.quotKerEquivRange (π.comp (f 1))))
  have er (z : GeoJets5) : (π.comp (f z)).range = Submodule.map π
      (Submodule.span GeoField (Set.range (fun i => u i * twist z W (m i)))) := by
    have e : (π.comp (f z)).range = Submodule.map π (f z).range := LinearMap.range_comp _ _
    rw [e]
    simp only [f,Finsupp.range_linearCombination]
  have hr := he.finrank_eq
  rw [er,er] at hr
  exact hr

theorem base_one (A : Shape) : Base A (1 : GeoJets5) := by
  intro m hm
  have he : m = 0 := by simpa using hm
  simp [he]

private theorem flat_product {P Q : Set GeoJets5} (hp : ∀ p ∈ P, Flat p) (hq : ∀ q ∈ Q, Flat q) :
    ∀ x ∈ P * Q, Flat x := by
  rintro _ ⟨p,hp',q,hq',rfl⟩
  exact IsWeightedHomogeneous.mul (hp p hp') (hq q hq')

private theorem flat_power {P : Set GeoJets5} (hp : ∀ p ∈ P, Flat p) (n : ℕ) :
    ∀ x ∈ P^n, Flat x := by
  induction n with
  | zero =>
    intro x hx
    rw [pow_zero,Set.mem_one] at hx
    subst x
    exact (flat_iff _).mpr (fun m hm => (base_one ⟨0,0,0⟩ m hm).2.2.2)
  | succ n ih =>
    rw [pow_succ]
    exact flat_product ih hp

private theorem slot_constant (A : Shape) (a : GeoJets5) (q : Shape) :
    band A a (Scale 2 ⟨q,0,0⟩) = band A 1 (Scale 2 ⟨q,0,0⟩) := by
  apply Set.image_congr
  intro m hm
  change Allowed A _ m at hm
  have e := hm.2.2.2
  simp [Scale,Wide.H] at e
  simp [twist,e]

private theorem flat_slot (A q : Shape) :
    ∀ x ∈ band A (1 : GeoJets5) (Scale 2 ⟨q,0,0⟩), Flat x := by
  rintro _ ⟨m,hm,rfl⟩
  have e : m 4=0 := by
    change Allowed A _ m at hm
    simpa [Scale,Wide.H] using hm.2.2.2
  simp only [twist,one_pow,mul_one]
  exact isWeightedHomogeneous_monomial _ _ _ ((high_apply m).trans e)

private def sides (A q r : Shape) (t : Grade) : Set GeoJets5 :=
  band A 1 (Scale 2 ⟨q,0,0⟩) ^ (t 0) * band A 1 (Scale 2 ⟨r,0,0⟩) ^ (t 1)

private def rest (p : Shape) (t : Grade) : Wide :=
  Plus (Scale (t 2) (gamma p)) (Plus (Scale (t 3) (lam p (K1_13.taylorLength-4)))
    (Scale (t 4) (lam p (K1_13.taylorLength-3))))

private theorem rest_span {p : Shape} (hb : p.j ≤ p.b) (hj : 3*p.t+3 ≤ p.j)
    (ht : 2 ≤ p.t) (q r : Shape) {a : GeoJets5} (ha : Base (delta p) a)
    (t : Grade) :
    Submodule.span GeoField (diagonalProducts (forms (delta p) a (caps p q r)) t) =
       Submodule.span GeoField (sides (delta p) q r t * band (delta p) a (Scale 2 (rest p t))) := by
  let A := delta p
  let D := fun P => band A a (Scale 2 P)
  let g := gamma p
  let u := lam p (K1_13.taylorLength - 4)
  let v := lam p (K1_13.taylorLength - 3)
  have hg : Valid A g := valid_gamma hb hj ht
  have hu : Valid A u := valid_lam hb hj ht (by decide)
  have hv : Valid A v := valid_lam hb hj ht (by decide)
  rw [diagonal_eq _ (form_unit _ _ _),Fin.prod_univ_five]
  change Submodule.span GeoField (D ⟨q,0,0⟩ ^ t 0 * D ⟨r,0,0⟩ ^ t 1 * D g ^ t 2 *
    D u ^ t 3 * D v ^ t 4) = _
  rw [mul_assoc (_ * _ * _),mul_assoc (_ * _)]
  unfold D A
  rw [slot_constant _ a q,slot_constant _ a r]
  simp only [← Submodule.span_mul_span,← Submodule.span_pow,rest,sides]
  rw [pow_eq ha hg,pow_eq ha hu,pow_eq ha hv,
    mult_eq ha (valid_scale hu _) (valid_scale hv _),
    mult_eq ha (valid_scale hg _) (valid_plus (valid_scale hu _) (valid_scale hv _))]

private theorem rest_rank (A : Shape) {a : GeoJets5} (ha : Base A a)
    (ZP : Ideal GeoJets) (hz : (cylinder ZP).IsPrime) (hn : a ∉ cylinder ZP)
    (W : Wide) (q r : Shape) (t : Grade) :
    let π := (Ideal.Quotient.mkₐ GeoField (cylinder ZP)).toLinearMap
    Module.finrank GeoField ((Submodule.span GeoField (sides A q r t * band A a W)).map π) =
    Module.finrank GeoField ((Submodule.span GeoField (sides A q r t * band A 1 W)).map π) := by
  let ι := (sides A q r t) × {m : Exponent // Allowed A W m}
  let u := fun (i : ι) => i.1.val
  let m := fun (i : ι) => i.2.val
  have he (z : GeoJets5) :
      sides A q r t * band A z W = Set.range (fun i => u i * twist z W (m i)) := by
    ext x
    constructor
    · rintro ⟨p,hp,_,⟨n,hn,rfl⟩,rfl⟩
      exact ⟨(⟨p,hp⟩,⟨n,hn⟩),rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨u i,i.1.property,_,⟨m i,i.2.property,rfl⟩,rfl⟩
  have hflat : Flat a := (flat_iff _).mpr (fun m hm => (ha m hm).2.2.2)
  have hu : ∀ i, Flat (u i) :=
    fun i => flat_product (flat_power (flat_slot A q) _) (flat_power (flat_slot A r) _) _ i.1.property
  rw [he,he 1]
  exact twist_rank hflat ZP hz hn W u m hu

open K1_13_6_2_4_1_2 (quotient_image_finrank)

private theorem cyl_hilbert (A : Shape) (a : GeoJets5) (C : Fin 5 → Wide)
    (P : Ideal GeoJets5) (t : Grade) (n : ℕ) :
    affineHilbertFunction (Ideal.comap (diagonalMap (diagonalProducts (forms A a C) t)) P) n =
      Module.finrank GeoField
        ((Submodule.span GeoField (diagonalProducts (forms A a C) (n • t))).map
          (Ideal.Quotient.mkₐ GeoField P).toLinearMap) := by
  let B := forms A a C
  let S := diagonalProducts B t
  have h0 : 1 ∈ S := ⟨fun _ _ => 1, fun i _ => form_unit A a C i, by simp⟩
  have hh := quotient_image_finrank (restrictTotalDegree S GeoField n) (diagonalIdeal B P t) P
    (diagonalMap S) le_rfl (fun _ _ h => h)
  rw [affine_image S h0 n] at hh
  rw [diagonal_nsmul]
  exact hh

theorem cylinder_mix {p : Shape} (hb : p.j ≤ p.b) (hj : 3*p.t+3 ≤ p.j) (ht : 2 ≤ p.t)
    (q r : Shape) (ZP : Ideal GeoJets) (hz : (cylinder ZP).IsPrime)
    {a : GeoJets5} (ha : Base (delta p) a) (hn : a ∉ cylinder ZP) (I : Finset (Fin 5)) :
    mixedDegree (forms (delta p) a (caps p q r)) (cylinder ZP) I =
    mixedDegree (forms (delta p) 1 (caps p q r)) (cylinder ZP) I := by
  have eq (t : Grade) :
      affineHilbertPolynomial (Ideal.comap (diagonalMap (diagonalProducts
        (forms (delta p) a (caps p q r)) t)) (cylinder ZP)) =
      affineHilbertPolynomial (Ideal.comap (diagonalMap (diagonalProducts
        (forms (delta p) 1 (caps p q r)) t)) (cylinder ZP)) := by
    apply Polynomial.eq_of_eventually_atTop_eval_natCast_eq
    filter_upwards [eventually_eval_affineHilbertPolynomial (Ideal.comap (diagonalMap
        (diagonalProducts (forms (delta p) a (caps p q r)) t)) (cylinder ZP)),
      eventually_eval_affineHilbertPolynomial (Ideal.comap (diagonalMap
        (diagonalProducts (forms (delta p) 1 (caps p q r)) t)) (cylinder ZP))] with n he he'
    rw [he,he',cyl_hilbert,cyl_hilbert,rest_span hb hj ht q r ha,
      rest_span hb hj ht q r (base_one _),rest_rank _ ha ZP hz hn]
  simp only [mixedDegree,eq]

end

end Jet91
