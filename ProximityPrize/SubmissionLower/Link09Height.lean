import ProximityPrize.SubmissionLower.Link09Pole

-- Layer6971HeightContact
set_option Elab.async false
section
set_option Elab.async false
set_option autoImplicit true
set_option Elab.async false
section
namespace Koala6971.HeightContact
noncomputable section
open K1 K1_13 K1_13_4_3 Low6969Fat
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight MixedOrder PairOrders CommonPair
open scoped Polynomial BigOperators
open K1_13_4_3_1 (coeff_scalar support_seed weight_shift)
open K1_13_4_3 (coeff_eq_zero_of_lowerOrder)
def weightAt (h : ℕ) (a : SeedVar →₀ ℕ) : ℕ :=
  (3*h) * a none + 48651 * a.some.degree
theorem weightAt_add (h : ℕ) (a b : SeedVar →₀ ℕ) :
    weightAt h (a+b) = weightAt h a + weightAt h b := by
  simp only [weightAt, Finsupp.add_apply, Finsupp.some_add, map_add, Nat.mul_add]
  ac_rfl
def OrderAtHeight (h : ℕ) (F : GenericRow) (z : GenericX) (y : Fin 3 → GenericX) (d : ℕ) : Prop :=
  ∀ a ∈ (K1_13_4.translate (atPoint z y) F).support, d ≤ weightAt h a
def filteredRows {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P) (h cut : ℕ) :
    Submodule Geom PhysicalRow := Submodule.span Geom
      {Q | ∃ t F a, Low6969Fat.Source27 w P L secondBox t F ∧
        t + weightAt h a ≤ cut ∧ Q = mixedHasse a F}
theorem trueCut_seed {cap : ℕ} (H : (Polynomial Geom)) (i t : ℕ) (F : PhysicalRow)
    (hH : H.natDegree ≤ cap) (hF : TrueCut H.natDegree t F) :
    TrueCut H.natDegree (t + (3*cap) * i) (clearedSeed H i F) := by
  intro b hb
  obtain ⟨u, hu⟩ := coeff_scalar F i b
  have hbefore := hF _ (support_seed hb)
  let w : SeedVar → ℕ := fun j => j.elim 0 (fun k => 131071 + H.natDegree - k.val)
  have hw (a : SeedVar →₀ ℕ) :
      a.sum (fun j e => j.elim 0 (fun k => (131071 + H.natDegree - k.val) * e)) =
        Finsupp.weight w a := by
    rw [Finsupp.weight_apply]
    congr 1
    funext j e
    cases j <;> simp [w, Nat.mul_comm]
  rw [hw, weight_shift w rfl] at hbefore
  rw [hw]
  have hcoeff : ((clearedSeed H i F).coeff b).natDegree ≤
      (H ^ (3 * i)).natDegree + (F.coeff (Finsupp.single none i + b)).natDegree := by
    simp only [clearedSeed, ← partial_eq_mixedHasse, MvPolynomial.coeff_C_mul, hu]
    exact Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add_left (Polynomial.natDegree_mul_C_le _ _) _)
  have hp' : (H ^ (3 * i)).natDegree ≤ (3*cap) * i := by
    calc
      _ ≤ (3 * i) * H.natDegree := Polynomial.natDegree_pow_le
      _ ≤ (3 * i) * cap := Nat.mul_le_mul_left _ hH
      _ = (3*cap) * i := by ring
  omega
theorem seed_motion {cap : ℕ} (w : I → K) {Γ s} (P : PoleData Γ s) (L : ResidueChart P)
    (hh : P.H.natDegree ≤ cap) (box : Shape) (t : ℕ) (F : PhysicalRow)
    (hF : Source w P L box t F) (i : ℕ) :
    Source w P L box (t + (3*cap) * i) (clearedSeed P.H i F) := by
  obtain ⟨hcap, hcut, hcontact, hpole⟩ := hF
  refine ⟨K1_13_4_3_1.caps_seed P.H i F box hcap, ?_, K1_13_4_3_1.contact_seed P.H i w F hcontact,
    K1_13_4_3_1.pole_seed P L _ i F hpole⟩
  simpa only [Nat.add_right_comm] using trueCut_seed P.H i _ F hh hcut
theorem mixedOrder_iff_coeff {cap : ℕ} {F : GenericRow} {z : GenericX}
    {y : Fin 3 → GenericX} {d : ℕ} :
    OrderAtHeight cap F z y d ↔
      ∀ a, weightAt cap a < d → (K1_13_4.translate (atPoint z y) F).coeff a = 0 := by
  constructor
  · intro h a ha
    by_contra hz
    exact (not_le_of_gt ha) (h a (MvPolynomial.mem_support_iff.mpr hz))
  · intro h a ha
    by_contra! hlt
    exact (MvPolynomial.mem_support_iff.mp ha) (h a hlt)
theorem mixedHasse_order {cap : ℕ} (F : PhysicalRow) (a : SeedVar →₀ ℕ)
    (z : GenericX) (y : Fin 3 → GenericX) (d : ℕ)
    (hF : OrderAtHeight cap (toGeneric F) z y (d + weightAt cap a)) :
    OrderAtHeight cap (toGeneric (mixedHasse a F)) z y d := by
  apply mixedOrder_iff_coeff.mpr
  intro b hb
  have hlt : weightAt cap (a + b) < d + weightAt cap a := by rw [weightAt_add]; omega
  have hz := mixedOrder_iff_coeff.mp hF _ hlt
  rw [← partial_eq_mixedHasse, toGeneric, map_partial, translate_partial]
  exact coeff_partial_eq_zero _ _ _ hz
end
end Koala6971.HeightContact
end
end
-- Layer6971HeightFactors
section
set_option Elab.async false
set_option autoImplicit true
namespace Koala6971.HeightFactors
noncomputable section
open Koala6971.HeightContact
open K1 K1_13
open K1_13_4 hiding firstCut secondCut mixedWeight CommonPair
open scoped Polynomial BigOperators
structure Profile where
  height : ℕ
  cut : ℕ
  rank : ℕ
  positive : 0 < 3*height
  top : (3*height)*101333532101424025 < rank
  fixB : 48651*(35201*21445461275685) < rank*53
  fixJ : 48651*(35201*6053692758425) < rank*15
  moveB : (3*height)*(35201*21445461275685) < rank*8
  moveJ : (3*height)*(35201*6053692758425) < rank*3
  moveS : (3*height)*4654552825571809600 < rank*46
variable (cfg : Profile)
open K1_13_4_4_1 (Exponent polePower weight bank mem_bank boundary below_boundary independent_generic)
open Low6969FatFactors (seedSpace mem_seedSpace factor_pair27)
open Low6969FatSlots (topSlots layerSpan layerSpan_caps count_layer capSpace27 mem_capSpace27 toGeneric_caps27)
open K1_13_4_4 (FactorsFor factorProduct mixedHasse_zero toGeneric_caps cutoff_sum_le multiples mem_multiples weighted_pow rowMap toGeneric_ne_zero mixedHasse_caps)
open K1_13_4_4_2 (line line_zero line_toGeneric transverse pow_dvd_of_coeff positive_jet_degree)
open Low6969Fat (Caps27 HasRank27)
open Low6969FatQuotient (axisBox axisWeight axis_rank)
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
private def bank27 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P) (t : ℕ) :
    Submodule Geom PhysicalRow := bank w P L t ⊓ seedSpace
private theorem mem_bank27 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (t : ℕ) (F : PhysicalRow) : F ∈ bank27 w P L t ↔ Low6969Fat.Source27 w P L secondBox t F := by
  rw [bank27, Submodule.mem_inf, mem_bank, mem_seedSpace]
  rfl
private instance finite27 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P) (t : ℕ) :
    Module.Finite Geom (bank27 w P L t) :=
  Submodule.finiteDimensional_of_le (inf_le_left : bank27 w P L t ≤ bank w P L t)
private def bankEval27 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P) (t : ℕ) :
    bank27 w P L t →ₗ[Geom] (K1_13_4_4_1.Exponent → Geom) :=
  (boundary P.H.natDegree t).comp (bank27 w P L t).subtype
private theorem kernel_le27 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P) (t : ℕ) :
    Module.finrank Geom (bankEval27 w P L (t + 1)).ker ≤
      Module.finrank Geom (bank27 w P L t) := by
  let f := (bank27 w P L (t + 1)).subtype.comp (bankEval27 w P L (t + 1)).ker.subtype
  have hm (F : (bankEval27 w P L (t + 1)).ker) : f F ∈ bank27 w P L t := by
    obtain ⟨⟨hc, hcut, hphys, hpole⟩, hseed⟩ := (mem_bank27 w P L _ _).mp F.val.property
    have hz : boundary P.H.natDegree (t + 1) F.val.val = 0 := LinearMap.mem_ker.mp F.property
    apply (mem_bank27 w P L _ _).mpr
    refine ⟨⟨hc, fun m hm => ?_, hphys, hpole⟩, hseed⟩
    have h := below_boundary hcut hz m hm
    change ((F.val.val).coeff m).natDegree + weight P.H.natDegree m ≤ t + polePower * P.H.natDegree
    omega
  apply LinearMap.finrank_le_finrank_of_injective (f := f.codRestrict _ hm)
  intro F G he
  have heq := congrArg (fun Q : bank27 w P L t => Q.val) he
  exact Subtype.ext (Subtype.ext heq)
theorem telescope (w : I → K) (Γ : Finset K) (s : K → (Polynomial K)) (P : PoleData Γ s)
    (L : ResidueChart P) (hr : Low6969Fat.HasRank27 w P L secondBox cfg.cut cfg.rank) :
    ∃ r : ℕ → ℕ, cfg.rank ≤ ∑ t ∈ Finset.range (cfg.cut + 1), r t ∧
      ∀ t ≤ cfg.cut, ∃ e : Fin (r t) → GenericRow,
        LinearIndependent GenericX e ∧ ∀ i, e i ∈ Low6969FatSlots.layerSpan w P L t := by
  classical
  let r (t : ℕ) := Module.finrank Geom (bankEval27 w P L t).range
  refine ⟨r, ?_, fun t _ => ?_⟩
  · have hzero : (bankEval27 w P L 0).ker = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro F hz
      have hsrc := ((mem_bank27 w P L _ _).mp F.property).1
      refine Subtype.ext (K1_13_4_4_1.endpoint Γ s P L F.val (fun m hm => ?_) hsrc.2.2.2)
      simpa only [Nat.zero_add] using below_boundary hsrc.2.1 hz m hm
    have hsum (t : ℕ) : Module.finrank Geom (bank27 w P L t) ≤
        ∑ v ∈ Finset.range (t + 1), r v := by
      induction t with
      | zero =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bank27 w P L 0) (V₂ := Exponent → Geom) (bankEval27 w P L 0)
        rw [hzero, finrank_bot, Nat.add_zero] at h
        simpa only [Nat.zero_add, Finset.sum_range_one] using h.ge
      | succ t ih =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bank27 w P L (t + 1)) (V₂ := Exponent → Geom) (bankEval27 w P L (t + 1))
        rw [Finset.sum_range_succ, ← h, add_comm]
        exact Nat.add_le_add (le_trans (kernel_le27 w P L t) ih) le_rfl
    obtain ⟨e, he, hmem⟩ := hr
    have hi : LinearIndependent Geom
        (fun i => (⟨e i, (mem_bank27 w P L _ _).mpr (hmem i)⟩ : bank27 w P L cfg.cut)) :=
      LinearIndependent.of_comp (bank27 w P L cfg.cut).subtype he
    exact (by simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank :
      cfg.rank ≤ Module.finrank Geom (bank27 w P L cfg.cut)).trans (hsum cfg.cut)
  · let b := Module.finBasis Geom (bankEval27 w P L t).range
    choose e he using fun i : Fin (r t) => LinearMap.mem_range.mp (b i).property
    have hsrc (i : Fin (r t)) : Low6969Fat.Source27 w P L secondBox t (e i).val :=
      (mem_bank27 w P L _ _).mp (e i).property
    refine ⟨fun i => toGeneric (e i).val,
      independent_generic (fun i => (e i).val) (fun i => (hsrc i).1.2.1) ?_,
      fun i => Submodule.subset_span ⟨(e i).val, hsrc i, rfl⟩⟩
    have h : LinearIndependent Geom (fun i => (b i).val) :=
      b.linearIndependent.map' (bankEval27 w P L t).range.subtype
        (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have heq : (fun i => boundary P.H.natDegree t (e i).val) = fun i => (b i).val := funext he
    rwa [heq]
def reserveCost (moving : Bool) : ℕ := if moving then (3*cfg.height) else 48651
def layerPower (e t : ℕ) : ℕ := 1 + (cfg.cut - t) / e
private theorem choose_coordinate {moving : Bool} {A : Finset GenericRow}
    (hA : FactorsFor moving A) {F f : GenericRow} (hF : F ≠ 0) (hcap : Caps secondBox F)
    (hf : f ∈ A) (hd : f ∣ F) :
    ∃ i : SeedVar, (∀ n, weightAt cfg.height (Finsupp.single i n) = n * reserveCost cfg moving) ∧
      ¬ f ∣ (line i f).coeff 1 := by
  classical
  cases moving with
  | false =>
    obtain ⟨j, hj⟩ := positive_jet_degree (hA.jets f hf)
    have hjet : jetTotal f ≤ 6820 :=
      (MvPolynomial.weightedTotalDegree_le_of_dvd _ hd hF).trans hcap.1
    have hdeg : f.degreeOf (some j) ≤ jetTotal f :=
      MvPolynomial.degreeOf_le_weightedTotalDegree
        (fun i : SeedVar => i.elim 0 (fun _ => 1)) (some j) Nat.one_pos f
    refine ⟨some j, ?_, transverse hj (hdeg.trans_lt (hjet.trans_lt (by decide)))⟩
    intro n
    simp [weightAt, reserveCost, mul_comm]
  | true =>
    have hs : 0 < seedDegree f := hA.seed f hf
    have hdeg : seedDegree f ≤ 70000 := by
      simpa only [seedDegree, MvPolynomial.weightedTotalDegree_piSingle] using
        (MvPolynomial.weightedTotalDegree_le_of_dvd (Pi.single (none : SeedVar) 1) hd hF).trans
          (by simpa only [seedDegree, MvPolynomial.weightedTotalDegree_piSingle] using hcap.2.2.2)
    refine ⟨none, ?_, transverse hs (hdeg.trans_lt (by decide))⟩
    intro n
    simp [weightAt, reserveCost, mul_comm]
theorem factor_power (moving : Bool) (A : Finset GenericRow) (F : PhysicalRow) (t : ℕ)
    (hA : FactorsFor moving A) (hcap : Caps secondBox F) (ht : t ≤ cfg.cut)
    (htest : ∀ f ∈ A, ∀ a, t + weightAt cfg.height a ≤ cfg.cut → f ∣ toGeneric (mixedHasse a F)) :
    factorProduct A ^ layerPower cfg (reserveCost cfg moving) t ∣ toGeneric F := by
  classical
  by_cases hF : toGeneric F = 0
  · rw [hF]
    exact dvd_zero _
  unfold factorProduct
  rw [← Finset.prod_pow]
  apply Finset.prod_dvd_of_isRelPrime
  · intro f hf g hg hfg
    refine IsRelPrime.pow ((hA.irreducible f hf).isRelPrime_iff_not_dvd.mpr ?_)
    intro hd
    exact hA.different hf hg hfg ((hA.irreducible f hf).associated_of_dvd (hA.irreducible g hg) hd)
  · intro f hf
    have hdiv : f ∣ toGeneric F := by
      simpa [weightAt, mixedHasse_zero] using htest f hf 0 (by simpa [weightAt] using ht)
    obtain ⟨i, hi, hsep⟩ := choose_coordinate cfg hA hF (toGeneric_caps hcap) hf hdiv
    apply pow_dvd_of_coeff (line i) (line_zero i)
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp (hA.irreducible f hf)) hsep
    intro a ha
    rw [line_toGeneric]
    apply htest f hf
    rw [hi]
    have ha' : a ≤ (cfg.cut - t) / reserveCost cfg moving := by
      unfold layerPower at ha
      omega
    have hm := (Nat.mul_le_mul_right (reserveCost cfg moving) ha').trans
      (Nat.div_mul_le_self (cfg.cut - t) (reserveCost cfg moving))
    omega
set_option maxRecDepth 1024
theorem top_exclusion (r : ℕ → ℕ)
    (hr : cfg.rank ≤ ∑ t ∈ Finset.range (cfg.cut + 1), r t)
    (h : ∀ t ≤ cfg.cut, r t ≤ topSlots (layerPower cfg (3*cfg.height) t)) : False := by
  have hb := cutoff_sum_le (W := cfg.cut) (n := 1150) (cfg.positive : 0 < (3*cfg.height))
    r (fun k => topSlots (1 + k)) h (fun k hk => by
      have hk' : 1151 - (1 + k) = 0 := by omega
      simp [topSlots, hk'])
  rw [Low6969FatSlots.slot_sum] at hb
  exact (not_le_of_gt (cfg.top : (3*cfg.height) * 101333532101424025 < cfg.rank)) (hr.trans hb)
private theorem filter_tail {ι : Type*} (sites : Finset ι) (w : ι → ℕ)
    {cap d k : ℕ} (hd : 0 < d) (hk : cap/d ≤ k) :
    (sites.filter (fun x => (k+1)*d + w x ≤ cap)).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have fit := (Finset.mem_filter.mp hx).2
  have hlt : cap/d < k+1 := by omega
  have above : cap < (k+1)*d := (Nat.div_lt_iff_lt_mul hd).mp hlt
  omega
theorem axis_resource {Γ s} {w : I → K} {P : PoleData Γ s} {L : ResidueChart P}
    {e : ℕ} (he : 0 < e) {r : ℕ → ℕ} {D : GenericRow} (hD : D ≠ 0)
    (hr : cfg.rank ≤ ∑ t ∈ Finset.range (cfg.cut + 1), r t)
    (hb : ∀ t ≤ cfg.cut, ∃ u : Fin (r t) → GenericRow, LinearIndependent GenericX u ∧
      ∀ i, u i ∈ layerSpan w P L t)
    (hdvd : ∀ t ≤ cfg.cut, layerSpan w P L t ≤ multiples (D ^ layerPower cfg e t))
    (v : SeedVar → ℕ) (V : ℕ)
    (hcap : ∀ R : GenericRow, Caps27 secondBox R → R.weightedTotalDegree v ≤ V) :
    cfg.rank * D.weightedTotalDegree v ≤ e * ∑ x ∈ axisBox, (V - axisWeight v x) := by
  classical
  let d := D.weightedTotalDegree v
  change cfg.rank * d ≤ _
  by_cases hdZero : d = 0
  · simp [hdZero]
  have positive : 0 < d := Nat.pos_of_ne_zero hdZero
  let q (k : ℕ) := (axisBox.filter (fun x => (k+1)*d + axisWeight v x ≤ V)).card
  have qtail (k : ℕ) (hk : V/d ≤ k) : q k = 0 :=
    filter_tail axisBox (axisWeight v) positive hk
  have fits : cfg.rank ≤ e * ∑ k ∈ Finset.range (V/d), q k := by
    apply hr.trans
    apply cutoff_sum_le (W := cfg.cut) (n := V/d) he r q _ qtail
    intro t ht
    simpa only [q, d, layerPower, Nat.add_comm 1] using
      axis_rank hD (hb t ht) (hdvd t ht) v V hcap
  exact R6970LayerMass.degree_budget axisBox (axisWeight v) V d (V/d) e cfg.rank fits
private theorem mixedHasse_seed27 (a : SeedVar →₀ ℕ) (F : PhysicalRow)
    (hs : seedDegree F ≤ 35200) : seedDegree (mixedHasse a F) ≤ 35200 := by
  classical
  simpa only [seedDegree, MvPolynomial.weightedTotalDegree_piSingle] using
    (K1_13_4_4.mixedHasse_weightedDegree_le (Pi.single (none : SeedVar) 1) a F).trans
      (by simpa only [seedDegree, MvPolynomial.weightedTotalDegree_piSingle] using hs)
private theorem has_nonzero_necessary {Γ s} {w : I → K} {P : PoleData Γ s}
    {L : ResidueChart P} (hr : HasRank27 w P L secondBox cfg.cut cfg.rank) :
    ∃ G : filteredRows w P L cfg.height cfg.cut, G ≠ 0 := by
  obtain ⟨e, he, hs⟩ := hr
  let i : Fin cfg.rank := ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) cfg.top⟩
  have hmem : e i ∈ filteredRows w P L cfg.height cfg.cut := by
    apply Submodule.subset_span
    exact ⟨cfg.cut, e i, 0, hs i, by simp [weightAt], (mixedHasse_zero _).symm⟩
  refine ⟨⟨e i, hmem⟩, fun h => he.ne_zero i ?_⟩
  exact congrArg (fun Q : filteredRows w P L cfg.height cfg.cut => Q.val) h
private theorem necessary_caps {Γ s} {w : I → K} {P : PoleData Γ s}
    {L : ResidueChart P} {Q : PhysicalRow} (hQ : Q ∈ filteredRows w P L cfg.height cfg.cut) :
    Caps27 secondBox (toGeneric Q) := by
  have hle : filteredRows w P L cfg.height cfg.cut ≤ ((capSpace27 secondBox).restrictScalars Geom).comap rowMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, F, a, hF, _, rfl⟩
    exact mem_capSpace27.mpr (toGeneric_caps27 ⟨mixedHasse_caps a F hF.1.1, mixedHasse_seed27 a F hF.2⟩)
  exact mem_capSpace27.mp (hle hQ)
private theorem select_row {Γ s} {w : I → K} {P : PoleData Γ s} {L : ResidueChart P}
    {F : PhysicalRow} (hF : F ≠ 0) (hr : HasRank27 w P L secondBox cfg.cut cfg.rank) :
    ∃ G, G ∈ filteredRows w P L cfg.height cfg.cut ∧ G ≠ 0 ∧
      ∀ f : GenericRow, Irreducible f → f ∣ toGeneric F → f ∣ toGeneric G →
        ∀ Q ∈ filteredRows w P L cfg.height cfg.cut, f ∣ toGeneric Q := by
  classical
  let N := filteredRows w P L cfg.height cfg.cut
  let _ : StrongNormalizationMonoid GenericRow :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let bad := (UniqueFactorizationMonoid.normalizedFactors (toGeneric F)).toFinset.filter
    (fun f => ∃ Q ∈ N, ¬ f ∣ toGeneric Q)
  let sub : Option ↥bad → Submodule Geom N
    | none => ⊥
    | some f => ((multiples f.val).restrictScalars Geom).comap (rowMap.comp N.subtype)
  have hproper (i : Option ↥bad) : sub i ≠ ⊤ := by
    cases i with
    | none =>
      obtain ⟨Q, hQ⟩ := has_nonzero_necessary cfg hr
      intro h
      have hm : Q ∈ sub none := h ▸ Submodule.mem_top
      exact hQ ((Submodule.mem_bot Geom).mp hm)
    | some f =>
      obtain ⟨Q, hQ, hnd⟩ := (Finset.mem_filter.mp f.property).2
      intro h
      have hm : (⟨Q, hQ⟩ : N) ∈ sub (some f) := h ▸ Submodule.mem_top
      exact hnd (mem_multiples.mp hm)
  obtain ⟨G, hG⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (ι := Option ↥bad) (K := Geom) (M := N) sub hproper
  refine ⟨G.val, G.property, ?_, fun f hf hdf hdg Q hQ => ?_⟩
  · intro h
    exact hG none ((Submodule.mem_bot Geom).mpr (Subtype.ext h))
  · by_contra hn
    obtain ⟨p, hp, hassoc⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd (toGeneric_ne_zero hF) hf hdf
    have hp' : p ∈ bad := Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr hp, Q, hQ, fun h => hn (hassoc.dvd_iff_dvd_left.mpr h)⟩
    exact hG (some ⟨p, hp'⟩) (mem_multiples.mpr (hassoc.dvd_iff_dvd_left.mp hdg))
private theorem layer_divides {Γ s} {w : I → K} {P : PoleData Γ s}
    {L : ResidueChart P} {moving : Bool} {A : Finset GenericRow} (hA : FactorsFor moving A)
    (hcommon : ∀ f ∈ A, ∀ Q ∈ filteredRows w P L cfg.height cfg.cut, f ∣ toGeneric Q)
    {t : ℕ} (ht : t ≤ cfg.cut) :
    layerSpan w P L t ≤ multiples (factorProduct A ^ layerPower cfg (reserveCost cfg moving) t) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨F, hF, rfl⟩
  apply mem_multiples.mpr (factor_power cfg moving A F t hA hF.1.1 ht ?_)
  intro f hf a ha
  exact hcommon f hf _ (Submodule.subset_span ⟨t, F, a, hF, ha, rfl⟩)
private theorem product_ne_zero {moving : Bool} {A : Finset GenericRow} (hA : FactorsFor moving A) :
    factorProduct A ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun f hf => (hA.irreducible f hf).ne_zero
private theorem excludes_top {Γ s} {w : I → K} {P : PoleData Γ s}
    {L : ResidueChart P} {r : ℕ → ℕ} {A : Finset GenericRow} (hA : FactorsFor true A)
    (hr : cfg.rank ≤ ∑ t ∈ Finset.range (cfg.cut + 1), r t)
    (hb : ∀ t ≤ cfg.cut, ∃ u : Fin (r t) → GenericRow,
      LinearIndependent GenericX u ∧ ∀ i, u i ∈ layerSpan w P L t)
    (hdvd : ∀ t ≤ cfg.cut,
      layerSpan w P L t ≤ multiples (factorProduct A ^ layerPower cfg (3*cfg.height) t)) :
    ∀ f ∈ A, f.degreeOf (some 2) = 0 := by
  classical
  let v : SeedVar → ℕ := Pi.single (some 2) 1
  have hzero : (factorProduct A).weightedTotalDegree v = 0 := by
    by_contra hn
    apply top_exclusion cfg r hr
    intro t ht
    apply count_layer (hb t ht)
    intro R hR hRne
    have h := MvPolynomial.weightedTotalDegree_le_of_dvd v
      (mem_multiples.mp (hdvd t ht hR)) hRne
    rw [weighted_pow _ _ (product_ne_zero hA)] at h
    have hle := Nat.mul_le_mul_left (layerPower cfg (3*cfg.height) t) (Nat.pos_of_ne_zero hn)
    rw [Nat.mul_one] at hle
    simpa only [v, MvPolynomial.weightedTotalDegree_piSingle] using hle.trans h
  intro f hf
  have hfd : f ∣ factorProduct A := Finset.dvd_prod_of_mem id hf
  have h := (MvPolynomial.weightedTotalDegree_le_of_dvd v hfd (product_ne_zero hA)).trans_eq hzero
  simpa only [v, MvPolynomial.weightedTotalDegree_piSingle, Nat.le_zero] using h
private theorem total_room :
    (∑ x ∈ Low6969FatQuotient.axisBox,
      (6820 - Low6969FatQuotient.axisWeight Low6969FatQuotient.totalAxis x)) =
      35201 * 21445461275685 := by
  rw [Low6969FatQuotient.sum_axisBox]
  simp only [Low6969FatQuotient.total_axisWeight, R6970FatMoments2297.with_seed,
    R6970FatMoments2297.total_room]
private theorem index_room :
    (∑ x ∈ Low6969FatQuotient.axisBox,
      (2300 - Low6969FatQuotient.axisWeight Low6969FatQuotient.indexAxis x)) =
      35201 * 6053692758425 := by
  rw [Low6969FatQuotient.sum_axisBox]
  simp only [Low6969FatQuotient.index_axisWeight, R6970FatMoments2297.with_seed,
    R6970FatMoments2297.index_room]
private theorem seed_room :
    (∑ x ∈ Low6969FatQuotient.axisBox,
      (35200 - Low6969FatQuotient.axisWeight Low6969FatQuotient.seedAxis x)) =
      4654552825571809600 := by
  rw [Low6969FatQuotient.sum_axisBox]
  simpa only [Low6969FatQuotient.seed_axisWeight, R6970FatMoments.sumJets]
    using R6970FatMoments2297.seed_room
theorem select (w : I → K) (Γ : Finset K) (s : K → Polynomial K)
    (P : PoleData Γ s) (L : ResidueChart P) (F : PhysicalRow) (hF : F ≠ 0)
    (hFCaps : Caps27 firstBox F) (hRank : HasRank27 w P L secondBox cfg.cut cfg.rank) :
    ∃ G, G ∈ filteredRows w P L cfg.height cfg.cut ∧ Nonempty (Low6969Fat.CommonPair (toGeneric F) (toGeneric G)) := by
  classical
  obtain ⟨r, hr, hb⟩ := telescope cfg w Γ s P L hRank
  obtain ⟨G, hG, hGne, hchoose⟩ := select_row cfg hF hRank
  have hdiv (moving : Bool) (A : Finset GenericRow) (hA : FactorsFor moving A)
      (hcomm : ∀ f ∈ A, f ∣ toGeneric F ∧ f ∣ toGeneric G) :
      ∀ t ≤ cfg.cut, layerSpan w P L t ≤
        multiples (factorProduct A ^ layerPower cfg (reserveCost cfg moving) t) :=
    fun _ ht => layer_divides cfg hA
      (fun f hf => hchoose f (hA.irreducible f hf) (hcomm f hf).1 (hcomm f hf).2) ht
  have hbound (moving : Bool) (A : Finset GenericRow) (hA : FactorsFor moving A)
      (hcomm : ∀ f ∈ A, f ∣ toGeneric F ∧ f ∣ toGeneric G)
      (v : SeedVar → ℕ) (V : ℕ)
      (hc : ∀ R : GenericRow, Caps27 secondBox R → R.weightedTotalDegree v ≤ V) :
      cfg.rank * (factorProduct A).weightedTotalDegree v ≤
        reserveCost cfg moving * ∑ x ∈ Low6969FatQuotient.axisBox,
          (V - Low6969FatQuotient.axisWeight v x) :=
    axis_resource cfg (by cases moving; exact (by decide : 0 < 48651); exact cfg.positive) (product_ne_zero hA) hr hb
      (hdiv moving A hA hcomm) v V hc
  have hbcap (R : GenericRow) (h : Caps27 secondBox R) :
      R.weightedTotalDegree Low6969FatQuotient.totalAxis ≤ 6820 := h.1.1
  have hjcap (R : GenericRow) (h : Caps27 secondBox R) :
      R.weightedTotalDegree Low6969FatQuotient.indexAxis ≤ 2300 := h.1.2.1
  have hscap (R : GenericRow) (h : Caps27 secondBox R) :
      R.weightedTotalDegree Low6969FatQuotient.seedAxis ≤ 35200 := by
    rw [Low6969FatQuotient.seedAxis, MvPolynomial.weightedTotalDegree_piSingle]
    exact h.2
  refine ⟨G, hG, factor_pair27 _ _ (toGeneric_ne_zero hF) (toGeneric_ne_zero hGne)
    (toGeneric_caps27 hFCaps) (necessary_caps cfg hG) ?_ ?_⟩
  · intro A hA hcomm
    have hbt := hbound false A hA hcomm _ _ hbcap
    have hji := hbound false A hA hcomm _ _ hjcap
    rw [total_room] at hbt
    rw [index_room] at hji
    change cfg.rank * jetTotal (factorProduct A) ≤ 48651 * (35201 * 21445461275685) at hbt
    change cfg.rank * jetIndex (factorProduct A) ≤ 48651 * (35201 * 6053692758425) at hji
    have ht := Nat.lt_of_mul_lt_mul_left (hbt.trans_lt cfg.fixB)
    have hj := Nat.lt_of_mul_lt_mul_left (hji.trans_lt cfg.fixJ)
    exact ⟨by omega, by omega⟩
  · intro A hA hcomm
    have hbt := hbound true A hA hcomm _ _ hbcap
    have hji := hbound true A hA hcomm _ _ hjcap
    have hse := hbound true A hA hcomm _ _ hscap
    rw [total_room] at hbt
    rw [index_room] at hji
    rw [seed_room, Low6969FatQuotient.seedAxis, MvPolynomial.weightedTotalDegree_piSingle] at hse
    change cfg.rank * jetTotal (factorProduct A) ≤ (3*cfg.height) * (35201 * 21445461275685) at hbt
    change cfg.rank * jetIndex (factorProduct A) ≤ (3*cfg.height) * (35201 * 6053692758425) at hji
    change cfg.rank * seedDegree (factorProduct A) ≤ (3*cfg.height) * 4654552825571809600 at hse
    have ht := Nat.lt_of_mul_lt_mul_left (hbt.trans_lt cfg.moveB)
    have hj := Nat.lt_of_mul_lt_mul_left (hji.trans_lt cfg.moveJ)
    have hs := Nat.lt_of_mul_lt_mul_left (hse.trans_lt cfg.moveS)
    exact ⟨by omega, by omega, by omega, excludes_top cfg hA hr hb (hdiv true A hA hcomm)⟩
end
end Koala6971.HeightFactors
end
-- Layer6971PoleDebit
section
set_option Elab.async false
namespace Koala6971.PolePower
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_3
open scoped Polynomial BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
def shorter (a : Shape) (u : ℕ) : Shape := ⟨a.b+a.j-u,0,0⟩
def Clearing (a : Shape) (C : ℕ) (V : Submodule Geom PhysicalRow) : Prop :=
  ∀ (α : Geom) (N D : Polynomial Geom), D ≠ 0 →
    N.natDegree ≤ 1 → D.natDegree ≤ 1 →
    let z₀ : GenericSeed := algebraMap (Polynomial Geom) GenericSeed N /
      algebraMap (Polynomial Geom) GenericSeed D
    ∃ p : ∀ q : Fin (a.b+1), PhysicalRow →ₗ[Geom] (JetCoeff a q.val → Polynomial Geom),
      ∀ F ∈ V,
      (∀ e ∈ (centered z₀ F).support, admissible a e) ∧
      ∀ (q : Fin (a.b+1)) (c : JetCoeff a q.val),
        (p q F c).natDegree ≤ C+(a.b-q.val) ∧
        algebraMap (Polynomial Geom) GenericSeed (p q F c) =
        (algebraMap (Polynomial Geom) GenericSeed D)^(a.b-q.val) * localCoeff a α q.val c (centered z₀ F)
end
end Koala6971.PolePower
end
-- Layer6971PoleLayerTests
section
section Merged_Layer6971PoleLayer
set_option Elab.async false
namespace Koala6971.PoleLayer
open K1_13 K1_13_4_2 K1_13_4_2_3 K1_13_4_2_3_1
open scoped Polynomial Pointwise
noncomputable section
set_option maxHeartbeats 2000000
private def scale {R : Type*} [CommRing R] (t : R) (n : ℕ) : K1_13_4_2_3_1.Jets R →+* K1_13_4_2_3_1.Jets R :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => MvPolynomial.C (t ^ (n - i.val)) * MvPolynomial.X i)
private theorem scale_coeff {R : Type*} [CommRing R] (t : R) (n : ℕ) (G : K1_13_4_2_3_1.Jets R)
    (e : Exp) :
    (scale t n G).coeff e = t ^ ((n - 0) * e 0 + (n - 1) * e 1 + (n - 2) * e 2) * G.coeff e := by
  classical
  let k (d : Exp) := (n - 0) * d 0 + (n - 1) * d 1 + (n - 2) * d 2
  change (scale t n G).coeff e = t ^ k e * G.coeff e
  induction G using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp [hP, hQ, mul_add]
  | monomial d r =>
      have hmono : (∏ i : Fin 3, MvPolynomial.X i ^ d i) = (MvPolynomial.monomial d 1 : K1_13_4_2_3_1.Jets R) := by
        rw [← Finsupp.prod_fintype d _ (by simp)]
        exact (MvPolynomial.monic_monomial_eq d).symm
      rw [scale, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype d _ (by simp)]
      simp_rw [mul_pow, ← map_pow, ← pow_mul]
      rw [Finset.prod_mul_distrib, hmono, ← map_prod, Finset.prod_pow_eq_pow_sum,
        Fin.sum_univ_three, ← mul_assoc, ← map_mul, MvPolynomial.coeff_C_mul]
      simp only [MvPolynomial.coeff_monomial]
      split
      · rename_i hd
        subst d
        simp [k, mul_comm]
      · simp
private theorem scale_canonical {R : Type*} [CommRing R] (t : R) (G : K1_13_4_2_3_1.Jets R) :
    scale t 2 (canonical t G) = canonical 1 (scale t 3 G) := by
  have h : (scale t 2).comp (canonical t) = (canonical 1).comp (scale t 3) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [scale]
    · intro i
      fin_cases i <;> simp [canonicalJet, scale, pow_succ] <;> ring
  exact DFunLike.congr_fun h G
private theorem scaled_div {R : Type*} [CommRing R] (n q K : ℕ)
    (P : Jets (Polynomial R)) (hg : ∀ e ∈ P.support, grade e = q) (hn : 2 ≤ n) :
    MvPolynomial.C ((Polynomial.X : Polynomial R)^K) ∣ scale Polynomial.X n P ↔
      ∀ e i, i < K+weight e-n*q → (P.coeff e).coeff i = 0 := by
  simp only [MvPolynomial.C_dvd_iff_dvd_coeff, Polynomial.X_pow_dvd_iff, scale_coeff,
    Polynomial.coeff_X_pow_mul']
  have hshift (e : Exp) (he : e ∈ P.support) :
      (n - 0) * e 0 + (n - 1) * e 1 + (n - 2) * e 2 + weight e = n * q := by
    rw [← hg e he]
    simp only [grade, weight, Nat.sub_zero]
    have h₁ : n - 1 + 1 = n := by omega
    have h₂ : n - 2 + 2 = n := by omega
    have hm₁ := congrArg (fun x => x * e 1) h₁
    have hm₂ := congrArg (fun x => x * e 2) h₂
    simp only [Nat.add_mul, Nat.one_mul] at hm₁ hm₂
    simp only [Nat.mul_add]
    omega
  constructor
  · intro h e i hi
    by_cases he : e ∈ P.support
    · let s := (n - 0) * e 0 + (n - 1) * e 1 + (n - 2) * e 2
      have hs : s + weight e = n * q := hshift e he
      have hz := h e (s + i) (by omega)
      change (if s ≤ s + i then (P.coeff e).coeff (s + i - s) else 0) = 0 at hz
      simpa only [ite_eq_left (by omega : s ≤ s + i), show s + i - s = i by omega] using hz
    · simp [MvPolynomial.notMem_support_iff.mp he]
  · intro h e i hi
    by_cases he : e ∈ P.support
    · split
      · exact h e _ (by have := hshift e he; omega)
      · rfl
    · simp [MvPolynomial.notMem_support_iff.mp he]
theorem split_at {R : Type*} [CommRing R] (q T c : ℕ) (hc : c ≤ q) (G : Jets (Polynomial R))
    (hg : ∀ e ∈ G.support, grade e = q)
    (raw : ∀ e i, i < weight e-c → (G.coeff e).coeff i = 0)
    (transformed : ∀ e i, q+weight e-c ≤ i → i < T →
      ((canonical Polynomial.X G).coeff e).coeff i = 0) :
    MvPolynomial.C ((Polynomial.X : Polynomial R)^T) ∣ canonical Polynomial.X G := by
  let A := canonical (Polynomial.X : Polynomial R) G
  have ha : ∀ e ∈ A.support, grade e = q := by
    intro e he
    obtain ⟨d,hd,hgd,_⟩ := canonical_support _ _ he
    exact hgd.trans (hg d hd)
  have hi := (scaled_div 3 q (3*q-c) G hg (by decide)).2 (by
    intro e i h
    exact raw e i (by omega))
  have hm := map_dvd (canonical (1 : Polynomial R)) hi
  rw [canonical_C, ← scale_canonical] at hm
  have ht := (scaled_div 2 q (3*q-c) A ha (by decide)).1 hm
  rw [MvPolynomial.C_dvd_iff_dvd_coeff]
  simp only [Polynomial.X_pow_dvd_iff]
  intro e i h
  by_cases hh : i < q+weight e-c
  · exact ht e i (by omega)
  · exact transformed e i (by omega) h
end
end Koala6971.PoleLayer
end Merged_Layer6971PoleLayer
set_option Elab.async false
set_option autoImplicit true
section
namespace K1_13_4_2_3_1
open K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_3
open scoped Polynomial
set_option backward.isDefEq.respectTransparency false
noncomputable section
private theorem slot_grade (a : Shape) (q : ℕ) (s : Slot a q) :
    grade (exponent a q s) = q := by
  have h₂ := s.1.isLt
  have h₁ := s.2.isLt
  simp only [Nat.lt_succ_iff, le_min_iff] at h₂ h₁
  simp [grade, exponent]
  omega
private theorem slot_of_exp (a : Shape) (q : ℕ) (e : Exp) (h : grade e = q)
    (hw : weight e ≤ a.j) (ht : e 2 ≤ a.t) : ∃ s : Slot a q, exponent a q s = e := by
  unfold grade at h
  unfold weight at hw
  let e₂ : Fin (min q (min a.t (a.j / 2)) + 1) := ⟨e 2, by
    apply Nat.lt_succ_of_le
    simp only [le_min_iff]
    omega⟩
  let e₁ : Fin (min (q - e₂.val) (a.j - 2 * e₂.val) + 1) := ⟨e 1, by
    apply Nat.lt_succ_of_le
    simp only [le_min_iff, e₂]
    omega⟩
  refine ⟨⟨e₂, e₁⟩, ?_⟩
  ext i
  fin_cases i <;> simp [exponent, e₂, e₁]
  omega
private theorem exponent_injective (a : Shape) (q : ℕ) :
    Function.Injective (exponent a q) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  have hi := DFunLike.congr_fun h 2
  have hj := DFunLike.congr_fun h 1
  simp [exponent] at hi hj
  have he : i = i' := Fin.ext hi
  subst i'
  exact congrArg (Sigma.mk i) (Fin.ext hj)
private abbrev part {R : Type*} [CommRing R] (q : ℕ) :
    K1_13_4_2_3_1.Jets R →ₗ[R] K1_13_4_2_3_1.Jets R :=
  MvPolynomial.homogeneousComponent q
private theorem coeff_part {R : Type*} [CommRing R] (q : ℕ) (G : K1_13_4_2_3_1.Jets R) (e : Exp) :
    (part q G).coeff e = if grade e = q then G.coeff e else 0 := by
  rw [MvPolynomial.coeff_homogeneousComponent, Finsupp.degree_eq_sum, Fin.sum_univ_three]
  simp [grade, Nat.add_assoc]
private theorem part_canonical {R : Type*} [CommRing R] (t : R) (q : ℕ) (G : K1_13_4_2_3_1.Jets R) :
    part q (canonical t G) = canonical t (part q G) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp [hP, hQ]
  | monomial d r =>
      have hmono (P : K1_13_4_2_3_1.Jets R) (hP : ∀ e ∈ P.support, grade e = grade d) :
          part q P = if grade d = q then P else 0 := by
        apply MvPolynomial.ext
        intro e
        rw [coeff_part]
        by_cases he : e ∈ P.support
        · rw [hP e he]
          split <;> simp_all
        · split_ifs <;> simp [MvPolynomial.notMem_support_iff.mp he]
      have hd (e : Exp) (he : e ∈ (MvPolynomial.monomial d r).support) : grade e = grade d :=
        congrArg grade (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he))
      rw [hmono _ hd, hmono]
      · split <;> simp
      · intro e he
        obtain ⟨f, hf, h, _⟩ := canonical_support _ _ he
        exact h.trans (hd _ hf)
private theorem part_cap {a : Shape} {R : Type*} [CommRing R] {q : ℕ} {G : K1_13_4_2_3_1.Jets R}
    (hG : ∀ e ∈ G.support, admissible a e) {e : Exp} (he : e ∈ (part q G).support) :
    grade e = q ∧ weight e ≤ a.j ∧ e 2 ≤ a.t := by
  rw [MvPolynomial.mem_support_iff, coeff_part] at he
  split at he
  next h => exact ⟨h, (hG _ (MvPolynomial.mem_support_iff.mpr he)).2⟩
  next => contradiction
private def term {R : Type*} [CommRing R] (a : Shape) (q : ℕ) (c : JetCoeff a q) : K1_13_4_2_3_1.Jets (Polynomial R) :=
  MvPolynomial.monomial (exponent a q c.2) (Polynomial.X ^ c.1.val)
private def trunc {R : Type*} [CommRing R] (a : Shape) (q : ℕ) (G : K1_13_4_2_3_1.Jets (Polynomial R)) : K1_13_4_2_3_1.Jets (Polynomial R) :=
  ∑ c : JetCoeff a q, MvPolynomial.C (Polynomial.C ((G.coeff (exponent a q c.2)).coeff c.1.val)) *
    term a q c
private theorem coeff_trunc {R : Type*} [CommRing R] {a : Shape} {q : ℕ} (G : K1_13_4_2_3_1.Jets (Polynomial R))
    (e : Exp) (n : ℕ) (hn : n < a.b + a.j)
    (hG : G.coeff e ≠ 0 → ∃ s : Slot a q, exponent a q s = e) :
    ((trunc a q G).coeff e).coeff n = (G.coeff e).coeff n := by
  classical
  simp only [trunc, term, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
  by_cases he : ∃ s : Slot a q, exponent a q s = e
  · obtain ⟨s, rfl⟩ := he
    rw [Finset.sum_eq_single (⟨⟨n, hn⟩, s⟩ : JetCoeff a q)]
    · simp
    · rintro ⟨k, f⟩ _ hne
      by_cases hf : f = s
      · subst f
        have hk : n ≠ k.val := by
          intro h
          exact hne (Prod.ext (Fin.ext h.symm) rfl)
        simp [Polynomial.coeff_X_pow, hk]
      · have hne' := (exponent_injective a q).ne hf
        simp [hne']
    · simp
  · have hz : G.coeff e = 0 := by
      by_contra h
      exact he (hG h)
    rw [hz, Polynomial.coeff_zero]
    apply Finset.sum_eq_zero
    intro c _
    have hne : exponent a q c.2 ≠ e := fun h => he ⟨c.2, h⟩
    simp [hne]
private def pick {R : Type*} [CommRing R] (side : Bool) (e : Exp) (i : ℕ)
    (G : Jets (Polynomial R)) : R :=
  if side then (G.coeff e).coeff i else ((canonical Polynomial.X G).coeff e).coeff i
private theorem pick_trunc {R : Type*} [CommRing R] {a : Shape} {q : ℕ}
    (G : Jets (Polynomial R))
    (hG : ∀ e ∈ G.support, grade e = q ∧ weight e ≤ a.j ∧ e 2 ≤ a.t)
    (side : Bool) (e : Exp) (i : ℕ) (hi : i < a.b+a.j) :
    pick side e i G = pick side e i (trunc a q G) := by
  have hcoeff (f : Exp) (n : ℕ) (hn : n < a.b + a.j) :
      ((trunc a q G).coeff f).coeff n = (G.coeff f).coeff n := by
    apply coeff_trunc _ _ _ hn
    intro hf
    obtain ⟨hg, hw, ht⟩ := hG f (MvPolynomial.mem_support_iff.mpr hf)
    exact slot_of_exp a q f hg hw ht
  have hdiv : MvPolynomial.C ((Polynomial.X : (Polynomial R)) ^ (a.b + a.j)) ∣ G - trunc a q G := by
    rw [MvPolynomial.C_dvd_iff_dvd_coeff]
    intro f
    rw [Polynomial.X_pow_dvd_iff]
    intro n hn
    simp [hcoeff f n hn]
  have himg := map_dvd (canonical (Polynomial.X : (Polynomial R))) hdiv
  rw [canonical_C, map_sub, MvPolynomial.C_dvd_iff_dvd_coeff] at himg
  cases side with
  | false =>
    have h := Polynomial.X_pow_dvd_iff.mp (himg e) i hi
    simpa [pick,sub_eq_zero] using h
  | true => exact (hcoeff e i hi).symm
private theorem pick_sum {R : Type*} [CommRing R] {a : Shape} {q : ℕ}
    (G : Jets (Polynomial R)) (side : Bool) (e : Exp) (i : ℕ) :
    pick side e i (trunc a q G) = ∑ c : JetCoeff a q,
      ((G.coeff (exponent a q c.2)).coeff c.1.val) * pick side e i (term a q c) := by
  cases side <;> simp [pick,trunc,map_sum,map_mul,MvPolynomial.coeff_C_mul,
    Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul]
private theorem pick_term_map (a : Shape) (q : ℕ) (c : JetCoeff a q)
    (side : Bool) (e : Exp) (i : ℕ) :
    pick (R := GenericSeed) side e i (term a q c) =
      algebraMap Geom GenericSeed (pick side e i (term a q c)) := by
  let f := Polynomial.mapRingHom (algebraMap Geom GenericSeed)
  have hterm : MvPolynomial.map f (term a q c) = term a q c := by simp [term, f]
  have himg : MvPolynomial.map f (canonical Polynomial.X (term a q c)) =
      canonical Polynomial.X (term a q c) := by
    rw [map_canonical, hterm]
    simp [f]
  cases side with
  | true =>
    simp only [pick,if_true]
    rw [← hterm,MvPolynomial.coeff_map]
    simp [f,Polynomial.coeff_map]
  | false =>
    simp only [pick,Bool.false_eq_true,if_false]
    rw [← himg,MvPolynomial.coeff_map]
    simp [f,Polynomial.coeff_map]
private theorem slot_weight_le (a : Shape) (q : ℕ) (s : Slot a q) :
    weight (exponent a q s) ≤ a.j := by
  have hj := s.1.isLt
  have hi := s.2.isLt
  simp only [Nat.lt_succ_iff, le_min_iff] at hi hj
  simp [weight,exponent]
  omega
abbrev LayerTests (a : Shape) (T q c : ℕ) :=
  (Σ s : Slot a q, Fin (weight (exponent a q s)-c)) ⊕
  (Σ s : Slot a q, Fin (T-(q+weight (exponent a q s)-c)))
private def sample {R : Type*} [CommRing R] {a : Shape} {T q c : ℕ}
    (i : LayerTests a T q c) (G : Jets (Polynomial R)) : R :=
  match i with
  | .inl z => pick true (exponent a q z.1) z.2.val G
  | .inr z => pick false (exponent a q z.1) (q+weight (exponent a q z.1)-c+z.2.val) G
theorem layer_tests (a : Shape) (α : Geom) (T : ℕ) (ht : T≤a.b+a.j)
    (cut : ℕ → ℕ) (hcut : ∀ q, cut q ≤ q) :
    ∃ w : ∀ q : Fin (a.b+1), LayerTests a T q.val (cut q.val) → JetCoeff a q.val → Geom,
      ∀ G : RawRow, (∀ e ∈ G.support, admissible a e) →
      (∀ (q : Fin (a.b+1)) (i : LayerTests a T q.val (cut q.val)), dot a α q.val (w q i) G = 0) →
       (MvPolynomial.C (localPole α) : RawRow)^T ∣ canonical (localPole α) G := by
  classical
  let L := a.b + a.j
  let F := MvPolynomial.mapEquiv (Fin 3)
    (Polynomial.taylorEquiv (algebraMap Geom GenericSeed α)).toRingEquiv
  have hF (G : RawRow) (e : Exp) :
      (F G).coeff e = (G.coeff e).taylor (algebraMap Geom GenericSeed α) := by
    exact MvPolynomial.coeff_map
      (Polynomial.taylorEquiv (algebraMap Geom GenericSeed α)).toRingEquiv.toRingHom G e
  have hX : (Polynomial.taylorEquiv (algebraMap Geom GenericSeed α)) (localPole α) =
      Polynomial.X := by
    change Polynomial.taylor (algebraMap Geom GenericSeed α) (localPole α) = _
    simp [localPole]
  refine ⟨fun q i c => sample i (term a q.val c), ?_⟩
  intro G hG hall
  have hcap (e : Exp) (he : e ∈ (F G).support) : admissible a e := by
    apply hG e
    rw [MvPolynomial.mem_support_iff, hF] at he
    exact MvPolynomial.mem_support_iff.mpr (fun h => he (by simp [h]))
  have htranslated (H : RawRow) : F (canonical (localPole α) H) =
      canonical Polynomial.X (F H) := by
    simpa [F, hX] using map_canonical
      (Polynomial.taylorEquiv (algebraMap Geom GenericSeed α)).toRingEquiv.toRingHom
      (localPole α) H
  rw [← map_dvd_iff F, map_pow, htranslated]
  have hpow : F (MvPolynomial.C (localPole α)) = MvPolynomial.C (Polynomial.X : (Polynomial GenericSeed)) := by
    simpa [F] using congrArg (MvPolynomial.C (σ := Fin 3)) hX
  rw [hpow, ← map_pow]
  have tested (q : Fin (a.b+1)) (side : Bool) (s : Slot a q.val) (i : ℕ)
      (hi : i<a.b+a.j)
      (hz : dot a α q.val (fun c => pick side (exponent a q.val s) i (term a q.val c)) G = 0) :
      pick side (exponent a q.val s) i (part q.val (F G)) = 0 := by
    rw [pick_trunc _ (fun _ he => part_cap hcap he) _ _ _ hi, pick_sum]
    rw [← hz,dot]
    apply Finset.sum_congr rfl
    intro c _
    rw [pick_term_map,coeff_part,slot_grade a q.val c.2,ite_eq_left rfl,hF,localCoeff,mul_comm]
  have each (q : Fin (a.b+1)) : MvPolynomial.C ((Polynomial.X : Polynomial GenericSeed)^T) ∣
      part q.val (canonical Polynomial.X (F G)) := by
    rw [part_canonical]
    apply Koala6971.PoleLayer.split_at q.val T (cut q.val) (hcut _) _
      (fun _ he => (part_cap hcap he).1)
    · intro e i hi
      by_cases he : ∃ s : Slot a q.val, exponent a q.val s = e
      · obtain ⟨s,rfl⟩ := he
        exact tested q true s i (by have hs := slot_weight_le a q.val s; omega)
          (hall q (.inl ⟨s,⟨i,hi⟩⟩))
      · have hn : (part q.val (F G)).coeff e = 0 := by
          apply MvPolynomial.notMem_support_iff.mp
          intro he'
          obtain ⟨g,j,t⟩ := part_cap hcap he'
          exact he (slot_of_exp a q.val e g j t)
        simp [hn]
    · intro e i hlo hi
      by_cases he : ∃ s : Slot a q.val, exponent a q.val s = e
      · obtain ⟨s,rfl⟩ := he
        let v := q.val+weight (exponent a q.val s)-cut q.val
        have hvi : v ≤ i := hlo
        have hv : v+(i-v)=i := by omega
        have h := hall q (.inr ⟨s,⟨i-v,by change i - v < T - v; omega⟩⟩)
        change dot a α q.val (fun c => pick false (exponent a q.val s)
          (v+(i-v)) (term a q.val c)) G = 0 at h
        rw [hv] at h
        exact tested q false s i (by omega) h
      · have hn : (canonical Polynomial.X (part q.val (F G))).coeff e = 0 := by
          apply MvPolynomial.notMem_support_iff.mp
          intro he'
          obtain ⟨d,hd,g,j,t⟩ := canonical_support _ _ he'
          obtain ⟨g',j',t'⟩ := part_cap hcap hd
          exact he (slot_of_exp a q.val e (g.trans g') (j.trans j') (t.trans t'))
        simp [hn]
  rw [MvPolynomial.C_dvd_iff_dvd_coeff]
  intro e
  by_cases he : e ∈ (canonical Polynomial.X (F G)).support
  · obtain ⟨d,hd,hg,_⟩ := canonical_support _ _ he
    have hb : grade e ≤ a.b := hg.le.trans (hcap d hd).1
    have h := ((MvPolynomial.C_dvd_iff_dvd_coeff _ _).mp (each ⟨grade e,Nat.lt_succ_of_le hb⟩)) e
    simpa [coeff_part] using h
  · rw [MvPolynomial.notMem_support_iff.mp he]
    exact dvd_zero _
end
end K1_13_4_2_3_1
end
end
-- Layer6971PoleIndexDebit
section
set_option Elab.async false
namespace Koala6971.PoleRanks
open Koala6971.PolePower
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_3
open scoped Polynomial BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
def Good (a : Shape) (u : ℕ) (tests : ∀ q : Fin (a.b+1), Type) : Prop :=
  ∀ α : Geom, ∃ w : ∀ q : Fin (a.b+1), tests q → JetCoeff a q.val → Geom,
    ∀ G : RawRow, (∀ e ∈ G.support, admissible a e) →
      (∀ (q : Fin (a.b+1)) (i : tests q), dot a α q.val (w q i) G = 0) →
      (MvPolynomial.C (localPole α) : RawRow)^(a.b+a.j-u) ∣ canonical (localPole α) G
def testDebit (a : Shape) (C : ℕ) (tests : ∀ q : Fin (a.b+1), Type)
    [∀ q, Fintype (tests q)] : ℕ := ∑ q, Fintype.card (tests q) * (C+1+(a.b-q.val))
private theorem coeff_test_zero_iff27 {a : Shape} {q C : ℕ} {α : Geom}
    {F : PhysicalRow} {G : RawRow} {D : (Polynomial Geom)} (hD : D ≠ 0)
    (w : JetCoeff a q → Geom) (p : PhysicalRow →ₗ[Geom] (JetCoeff a q → (Polynomial Geom)))
    (hp : ∀ c, (p F c).natDegree ≤ C + (a.b - q) ∧
      algebraMap (Polynomial Geom) GenericSeed (p F c) =
        (algebraMap (Polynomial Geom) GenericSeed D) ^ (a.b - q) * localCoeff a α q c G) :
    (∀ k : Fin (C+1+(a.b-q)), (clearedTest w p F).coeff k.val = 0) ↔ dot a α q w G = 0 := by
  have hdeg : (clearedTest w p F).natDegree ≤ C + (a.b - q) := by
    rw [clearedTest_apply]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun c _ =>
      (Polynomial.natDegree_smul_le _ _).trans (hp c).1
  have hz : (∀ k : Fin (C+1+(a.b-q)), (clearedTest w p F).coeff k.val = 0) ↔
      clearedTest w p F = 0 := by
    refine ⟨fun h => Polynomial.ext fun n => ?_, by intro h k; rw [h, Polynomial.coeff_zero]⟩
    rw [Polynomial.coeff_zero]
    by_cases hn : n < (C+1) + (a.b - q)
    · exact h ⟨n, hn⟩
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hmap : algebraMap (Polynomial Geom) GenericSeed (clearedTest w p F) =
      (algebraMap (Polynomial Geom) GenericSeed D) ^ (a.b - q) * dot a α q w G := by
    rw [clearedTest_apply, dot, Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [Algebra.smul_def, map_mul, (hp c).2, IsScalarTower.algebraMap_apply Geom (Polynomial Geom) GenericSeed]
    ring
  rw [hz, ← (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericSeed)), hmap]
  have hne : algebraMap (Polynomial Geom) GenericSeed D ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericSeed)).2 hD
  simp [pow_ne_zero _ hne]
private theorem simple_bound {Γ s} (P : PoleData Γ s) (L : ResidueChart P) (a : Shape)
    (u C : ℕ) (V : Submodule Geom PhysicalRow) [Module.Finite Geom V]
    (tests : ∀ q : Fin (a.b+1), Type) [∀ q, Fintype (tests q)]
    (test : Good a u tests) (clear : Clearing a C V) (α : Geom) (hr : P.H.IsRoot α)
    (hs : P.H.derivative.eval α ≠ 0) :
    codimIn V (poleCondition P L (shorter a u) (localPole α)) ≤ testDebit a C tests := by
  classical
  obtain ⟨N,D,hD,hn,hd,hnorm⟩ := normalization P L α hr hs
  obtain ⟨w,hw⟩ := test α
  obtain ⟨p,hp⟩ := clear α N D hD hn hd
  let W := poleCondition P L (shorter a u) (localPole α)
  let E := ∀ q : Fin (a.b+1), (tests q × Fin (C+1+(a.b-q.val))) → Geom
  let f : V →ₗ[Geom] E := LinearMap.pi fun q => LinearMap.pi fun ix =>
    (Polynomial.lcoeff Geom ix.2.val).comp ((clearedTest (w q ix.1) (p q)).comp V.subtype)
  have hker : LinearMap.ker f ≤ W.comap V.subtype := by
    intro F hf
    obtain ⟨hc, hrow⟩ := hp F.val F.property
    change F.val ∈ poleCondition P L (shorter a u) (localPole α)
    apply (hnorm _ _).2
    change (MvPolynomial.C (localPole α) : RawRow)^(a.b+a.j-u) ∣ _
    apply hw _ hc
    intro q ix
    apply (coeff_test_zero_iff27 hD (w q ix) (p q) (hrow q)).mp
    intro k
    exact congrFun (congrFun (LinearMap.mem_ker.mp hf) q) (ix,k)
  have he := (V.equivSubtypeMap (W.comap V.subtype)).finrank_eq
  rw [Submodule.map_comap_subtype] at he
  have ht : Module.finrank Geom (LinearMap.ker f) ≤ Module.finrank Geom (W.comap V.subtype) :=
    Cardinal.toNat_le_toNat (Submodule.rank_mono hker)
      ((Submodule.rank_le (W.comap V.subtype)).trans_lt (Module.rank_lt_aleph0 Geom ↥V))
  have h := LinearMap.finrank_range_add_finrank_ker (K := Geom) (V := ↥V) (V₂ := E) f
  have hrange := Submodule.finrank_le (LinearMap.range f)
  have hdim : Module.finrank Geom E = testDebit a C tests := by
    unfold E testDebit
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin]
  change codimIn V W ≤ _
  unfold codimIn
  omega
theorem separable_bound {Γ s} (P : PoleData Γ s) (L : ResidueChart P) (a : Shape)
    (u C : ℕ) (V : Submodule Geom PhysicalRow) [hV : Module.Finite Geom V]
    (tests : ∀ q : Fin (a.b+1), Type) [∀ q, Fintype (tests q)]
    (test : Good a u tests) (clear : Clearing a C V) (hsep : P.H.Separable) :
    codimIn V (poleCondition P L (shorter a u) (liftX P.H)) ≤ P.H.natDegree * testDebit a C tests := by
  classical
  let T : Finset Geom := ⟨P.H.roots, Polynomial.nodup_roots hsep⟩
  have hcard : T.card = P.H.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hroot (α : Geom) (hα : α ∈ T) : P.H.IsRoot α :=
    (Polynomial.mem_roots P.monic.ne_zero).mp hα
  have hprod : (∏ α ∈ T, localPole α) = liftX P.H := by
    have he : (∏ α ∈ T, (Polynomial.X - Polynomial.C α)) = P.H :=
      ((IsAlgClosed.splits P.H).eq_prod_roots_of_monic P.monic).symm
    change _ = Polynomial.mapRingHom (algebraMap Geom GenericSeed) P.H
    rw [← he, map_prod]
    simp [localPole]
  let W : Geom → Submodule Geom PhysicalRow := fun α => poleCondition P L (shorter a u) (localPole α)
  have hlocal (α : Geom) (hα : α ∈ T) : codimIn V (W α) ≤ testDebit a C tests := by
    apply simple_bound P L a u C V tests test clear α (hroot α hα)
    exact hsep.eval₂_derivative_ne_zero (RingHom.id Geom) (hroot α hα)
  have hsub : T.inf W ≤ poleCondition P L (shorter a u) (liftX P.H) := by
    intro F hF
    have hd (α : Geom) (hα : α ∈ T) :
        (MvPolynomial.C (localPole α) : RawRow) ^ (((shorter a u).b + (shorter a u).j)) ∣ restore P L F := by
      have hle : T.inf W ≤ W α := Finset.inf_le hα
      exact (mem_poleCondition P L (shorter a u) _ _).mp (hle hF)
    have hcop (α β : Geom) (hne : α ≠ β) :
        IsCoprime ((MvPolynomial.C (localPole α) : RawRow) ^ (((shorter a u).b + (shorter a u).j)))
          ((MvPolynomial.C (localPole β) : RawRow) ^ (((shorter a u).b + (shorter a u).j))) := by
      apply IsCoprime.pow
      apply IsCoprime.map (f := MvPolynomial.C)
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero.mpr ((FaithfulSMul.algebraMap_injective Geom GenericSeed).ne hne)).isUnit
    have h := Finset.prod_dvd_of_coprime (t := T) (fun α _ β _ hne => hcop α β hne) hd
    rw [Finset.prod_pow, ← map_prod (MvPolynomial.C : Polynomial GenericSeed →+* RawRow), hprod] at h
    exact (mem_poleCondition P L (shorter a u) _ _).mpr h
  have hdim := codim_finset_inf_le V T W (testDebit a C tests) hlocal
  rw [hcard] at hdim
  exact (codim_antitone V hsub).trans hdim
end
end Koala6971.PoleRanks
end
-- Layer6971PoleSource
section
set_option Elab.async false
namespace Koala6971.PoleSource
noncomputable section
open K1 K1_13 K1_13_4
open scoped Polynomial BigOperators
def timesPole (H : Polynomial Geom) (u : ℕ) : PhysicalRow →ₗ[Geom] PhysicalRow :=
  LinearMap.mulLeft Geom (MvPolynomial.C (H^u))
theorem timesPole_apply (H : Polynomial Geom) (u : ℕ) (F : PhysicalRow) :
    timesPole H u F = MvPolynomial.C (H^u)*F := rfl
private theorem support_eq {H : Polynomial Geom} (hH : H ≠ 0) (u : ℕ) (F : PhysicalRow) :
    (timesPole H u F).support = F.support := by
  ext e
  simp only [MvPolynomial.mem_support_iff,timesPole_apply,MvPolynomial.coeff_C_mul]
  simp [pow_ne_zero _ hH]
theorem independent {ι : Type*} {H : Polynomial Geom} (hH : H ≠ 0) (u : ℕ)
    {f : ι → PhysicalRow} (hf : LinearIndependent Geom f) :
    LinearIndependent Geom (fun i => timesPole H u (f i)) := by
  apply hf.map_injOn (timesPole H u)
  apply Function.Injective.injOn
  intro x y h
  apply mul_left_cancel₀ (a := MvPolynomial.C (H^u))
    (MvPolynomial.C_ne_zero.mpr (pow_ne_zero _ hH))
  exact h
theorem seed_eq {H : Polynomial Geom} (hH : H ≠ 0) (u : ℕ) (F : PhysicalRow) :
    seedDegree (timesPole H u F) = seedDegree F := by
  simp only [seedDegree,MvPolynomial.degreeOf_eq_sup,support_eq hH]
theorem caps {a : Shape} {H : Polynomial Geom} (hH : H ≠ 0) (u : ℕ) {F : PhysicalRow}
    (hF : Caps a F) : Caps a (timesPole H u F) := by
  simpa only [Caps,jetTotal,jetIndex,seedDegree,MvPolynomial.weightedTotalDegree,
    MvPolynomial.degreeOf_eq_sup,support_eq hH] using hF
theorem trueCut {H : Polynomial Geom} (hH : H ≠ 0) (u h t : ℕ) {F : PhysicalRow}
    (hf : TrueCut h t F) : TrueCut h (t+u*H.natDegree) (timesPole H u F) := by
  intro e he
  rw [support_eq hH] at he
  have h₁ := hf e he
  rw [timesPole_apply,MvPolynomial.coeff_C_mul]
  have h₂ := Polynomial.natDegree_mul_le (p := H^u) (q := F.coeff e)
  have h₃ : (H^u).natDegree ≤ u*H.natDegree := Polynomial.natDegree_pow_le
  omega
theorem contact (H : Polynomial Geom) (u : ℕ) {w : I → K} {F : PhysicalRow}
    (hf : PhysicalContact w F) : PhysicalContact w (timesPole H u F) := by
  intro i e
  simpa only [timesPole_apply,backwardShift,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_C,
    MvPolynomial.coeff_C_mul] using dvd_mul_of_dvd_right (hf i e) (H^u)
theorem restore_mul {Γ s} (P : PoleData Γ s) (L : ResidueChart P) (u : ℕ) (F : PhysicalRow) :
    restore P L (timesPole P.H u F) = (MvPolynomial.C (K1_13_4.liftX P.H))^u * restore P L F := by
  simp only [timesPole_apply,restore,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_pow,MvPolynomial.eval₂_C,
    RingHom.comp_apply,map_pow,K1_13_4.liftX,Polynomial.coe_mapRingHom]
theorem source {Γ s} (P : PoleData Γ s) (L : ResidueChart P) {a : Shape} {u t : ℕ}
    (hu : u ≤ a.b+a.j) {w : I → K} {F : PhysicalRow}
    (hc : Caps a F)
    (ht : TrueCut P.H.natDegree (t+(a.b+a.j-u)*P.H.natDegree) F)
    (hn : PhysicalContact w F)
    (hd : (MvPolynomial.C (K1_13_4.liftX P.H))^(a.b+a.j-u) ∣ restore P L F) :
    Source w P L a t (timesPole P.H u F) := by
  have hsum : u+(a.b+a.j-u)=a.b+a.j := by omega
  refine ⟨caps P.monic.ne_zero u hc,?_,contact P.H u hn,?_⟩
  · have h := trueCut P.monic.ne_zero u P.H.natDegree _ ht
    have he : t+(a.b+a.j-u)*P.H.natDegree+u*P.H.natDegree = t+(a.b+a.j)*P.H.natDegree := by
      rw [Nat.add_assoc, ← Nat.add_mul, show a.b+a.j-u+u=a.b+a.j by omega]
    simpa only [he] using h
  · rw [restore_mul, ← hsum, pow_add]
    exact mul_dvd_mul_left _ hd
end
end Koala6971.PoleSource
end
-- Layer6971PoleBankRank
section
set_option Elab.async false
namespace Koala6971.PoleRanks
open K1 K1_13 K1_13_4 K1_13_4_2
open Koala6971.PolePower (shorter Clearing)
open scoped Polynomial BigOperators
noncomputable section
theorem all_poles {Γ s} (P : PoleData Γ s) (L : ResidueChart P) (a : Shape)
    (u C : ℕ) (V : Submodule Geom PhysicalRow) [hV : Module.Finite Geom V]
    (tests : ∀ q : Fin (a.b+1), Type) [∀ q, Fintype (tests q)]
    (test : Good a u tests) (clear : Clearing a C V) :
    codimIn V (poleCondition P L (shorter a u) (liftX P.H)) ≤ P.H.natDegree * testDebit a C tests := by
  have deform : K1_13_4_2.c4 :=
    K1_13_4_2_4.of_children K1_13_4_2_4_1.proof K1_13_4_2_4_2.proof
  apply deform Γ s P L (shorter a u) V _ hV
  intro P' L' _ hdeg hsep
  rw [← hdeg]
  exact separable_bound P' L' a u C V tests test clear hsep
theorem rank {Γ s} (P : PoleData Γ s) (L : ResidueChart P) (a : Shape)
    (w : I → K) (u C t n nodeDebit : ℕ) (hu : u ≤ a.b+a.j)
    (V : Submodule Geom PhysicalRow) [Module.Finite Geom V]
    (tests : ∀ q : Fin (a.b+1), Type) [∀ q, Fintype (tests q)]
    (test : Good a u tests) (clear : Clearing a C V)
    (fit : ∀ F ∈ V, Caps a F ∧ seedDegree F ≤ C ∧
      TrueCut P.H.natDegree (t+(a.b+a.j-u)*P.H.natDegree) F)
    (each : ∀ i : I, codimIn V (contactAt (embed (node i)) (embed (w i))) ≤ nodeDebit)
    (enough : n + 262144*nodeDebit + P.H.natDegree*testDebit a C tests ≤ Module.finrank Geom V) :
    ∃ f : Fin n → PhysicalRow, LinearIndependent Geom f ∧
      ∀ i, Source w P L a t (f i) ∧ seedDegree (f i) ≤ C := by
  classical
  let A : I → Submodule Geom PhysicalRow := fun i => contactAt (embed (node i)) (embed (w i))
  let U : Submodule Geom PhysicalRow := ⨅ i, A i
  let W := poleCondition P L (shorter a u) (liftX P.H)
  have hU : codimIn V U ≤ 262144*nodeDebit := by
    have h := codim_finset_inf_le V (Finset.univ : Finset I) A nodeDebit (fun i _ => each i)
    have hc : (Finset.univ : Finset I).card = 262144 := Fintype.card_fin (2^18)
    rwa [hc, Finset.inf_univ_eq_iInf] at h
  have hW := all_poles P L a u C V tests test clear
  let S : Submodule Geom PhysicalRow := V ⊓ (U ⊓ W)
  have hd : n ≤ Module.finrank Geom S :=
    dimension_of_debits enough ((codim_inf_le V U W).trans (Nat.add_le_add hU hW))
  obtain ⟨b, hb⟩ := exists_linearIndependent_of_le_finrank (R := Geom) (M := ↥S) hd
  let g : Fin n → PhysicalRow := fun i => (b i).val
  have hg : LinearIndependent Geom g := hb.map_injOn S.subtype Subtype.val_injective.injOn
  refine ⟨fun i => PoleSource.timesPole P.H u (g i), PoleSource.independent P.monic.ne_zero u hg, ?_⟩
  intro i
  have hm := Submodule.mem_inf.mp (b i).property
  have hw' : g i ∈ U ⊓ W := hm.2
  obtain ⟨hc, hs, ht⟩ := fit (g i) hm.1
  refine ⟨PoleSource.source P L hu hc ht ?_ ((mem_poleCondition P L (shorter a u) _ _).mp
    (Submodule.mem_inf.mp hw').2), (PoleSource.seed_eq P.monic.ne_zero u _).le.trans hs⟩
  intro j
  exact (mem_contactAt _ _ _).mp ((Submodule.mem_iInf A).mp (Submodule.mem_inf.mp hw').1 j)
end
end Koala6971.PoleRanks
end
-- Layer6971PoleAmbient
section
set_option Elab.async false
namespace Koala6971.TrimBank
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1
open P0_9_4_1 (Column colExp colX column column_li coordinate coordinate_column column_bounds space space_bounds exponent_none)
open scoped Polynomial BigOperators
open Function
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 15000
def width (b : Bank) (h loss q k l : ℕ) : ℕ := P0_9_4_1.width b h q k l - loss
abbrev Columns (b : Bank) (h loss C : ℕ) :=
  Σ q : Fin (b.box.b+1), Σ k : Fin (min q.val 1150+1),
    Σ l : Fin (min (q.val-k.val) (2300-2*k.val)+1),
      Fin (width b h loss q k l) × Fin (C+1)
structure Window (b : Bank) (h : ℕ) where
  loss : ℕ
  seed : ℕ
  seedCap : seed ≤ 70000
  room : loss ≤ P0_9_4_1.rawBase b + 2300*h
variable {b : Bank} {h : ℕ} (W : Window b h)
private theorem width_restore (q k l : ℕ) :
    width b h W.loss q k l+W.loss = P0_9_4_1.width b h q k l := by
  apply Nat.sub_add_cancel
  have := W.room
  unfold P0_9_4_1.width
  rw [Nat.add_mul]
  omega
private def shiftColumn (d : ℕ) (hd : d≤W.loss) : Columns b h W.loss W.seed ↪ Column b h :=
  (Embedding.refl _).sigmaMap fun q =>
    (Embedding.refl _).sigmaMap fun k =>
      (Embedding.refl _).sigmaMap fun l =>
        ((Fin.addNatEmb d).trans (Fin.castLEEmb
          ((Nat.add_le_add_left hd _).trans_eq (width_restore W q.val k.val l.val)))).prodMap
          (Fin.castLEEmb (by have := W.seedCap; omega))
private abbrev base := shiftColumn W 0 (Nat.zero_le _)
private def trimmed : Submodule Geom PhysicalRow := Submodule.span Geom (Set.range (column ∘ base W))
private theorem occurs {F : PhysicalRow}
    (hF : F ∈ trimmed W) {e : SeedVar →₀ ℕ} {x : ℕ} (hne : (F.coeff e).coeff x ≠ 0) :
    ∃ c : Columns b h W.loss W.seed, colExp (base W c) = e ∧ colX (base W c) = x := by
  classical
  by_contra! hn
  have hle : trimmed W ≤ LinearMap.ker (coordinate e x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨c, rfl⟩
    change coordinate e x (column (base W c)) = 0
    rw [coordinate_column, ite_eq_right]
    exact fun hc => (hn c hc.1 hc.2).elim
  exact hne (LinearMap.mem_ker.mp (hle hF))
private theorem seed_fits (F : PhysicalRow) (hF : F ∈ trimmed W) :
    seedDegree F ≤ W.seed := by
  unfold seedDegree
  apply MvPolynomial.degreeOf_le_iff.mpr
  intro m hm
  obtain ⟨c, hc, _⟩ := occurs W hF (x := (F.coeff m).natDegree) (by
    rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_ne_zero]
    exact MvPolynomial.mem_support_iff.mp hm)
  rcases c with ⟨q,k,l,x,u⟩
  have hu := u.isLt
  have h0 : colExp (base W ⟨q,k,l,x,u⟩) none = u.val := by
    simp only [colExp, exponent_none]
    rfl
  rw [← hc, h0]
  omega
private theorem fits (F : PhysicalRow) (hF : F ∈ trimmed W) :
    (Caps b.box F ∧ seedDegree F≤W.seed) ∧ TrueCut h (P0_9_4_1.cut b + (b.box.b + b.box.j) * h-W.loss) F := by
  have hle : trimmed W ≤ space b h := Submodule.span_mono (by
    rintro _ ⟨c, rfl⟩
    exact ⟨base W c, rfl⟩)
  refine ⟨⟨(space_bounds b h F (hle hF)).1, seed_fits W F hF⟩, ?_⟩
  intro e he
  obtain ⟨c, hc, hx⟩ := occurs W hF (by
    rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_ne_zero]
    exact MvPolynomial.mem_support_iff.mp he)
  rcases c with ⟨q,k,l,x,u⟩
  let shifted := shiftColumn W W.loss le_rfl ⟨q,k,l,x,u⟩
  have hw := (column_bounds shifted).2.2.2.2
  have he' : colExp shifted = e := hc
  have hx' : colX shifted = (F.coeff e).natDegree + W.loss :=
    congrArg (· + W.loss) hx
  rw [he', hx'] at hw
  omega
theorem ambient :
    ∃ V : Submodule Geom PhysicalRow, Module.Finite Geom V ∧
      (∀ F ∈ V, (Caps b.box F ∧ seedDegree F≤W.seed) ∧ TrueCut h (P0_9_4_1.cut b + (b.box.b + b.box.j) * h-W.loss) F) ∧
      Module.finrank Geom V = (W.seed+1) * jetSum b.box.b (width b h W.loss) := by
  refine ⟨trimmed W, Module.Finite.span_of_finite _ (Set.finite_range _), fits W, ?_⟩
  rw [trimmed, finrank_span_eq_card ((column_li b h).comp _ (base W).injective)]
  simp only [Columns, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
    Nat.mul_comm _ (W.seed+1)]
  unfold jetSum
  simp only [Finset.mul_sum]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro q _
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Fin.sum_univ_eq_sum_range]
end
end Koala6971.TrimBank
end
-- Layer6971PoleCounts
section
set_option Elab.async false
namespace Koala6971.TrimBank
open Finset K1_13 K1_13_4_2 K1_13_4_2_3 K1_13_4_2_3_1
open scoped BigOperators
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
def tri (n : ℕ) := n*(n-1)/2
def affine (n a d : ℕ) := n*a - d*tri n
private theorem affine_eq (n a d : ℕ) (h : ∀ i<n, d*i≤a) :
    ∑ i ∈ range n, (a-d*i) = affine n a d := by
  have eq : (∑ i ∈ range n, (a-d*i)) + d*(∑ i ∈ range n, i) = n*a := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    calc
      _ = ∑ _i ∈ range n, a := Finset.sum_congr rfl fun i hi => Nat.sub_add_cancel (h i (mem_range.mp hi))
      _ = n*a := by simp
  rw [Finset.sum_range_id] at eq
  unfold affine tri
  omega
def count (J T q : ℕ) : ℕ :=
  let n := min q (min T (J/2))+1
  let l := min n (J+1-q)
  affine l (q+1) 1 + affine (n-l) (J+1-2*l) 2
theorem grade_count (a : Shape) (q : ℕ) : gradeCount a q=count a.j a.t q := by
  let n := min q (min a.t (a.j/2))+1
  let l := min n (a.j+1-q)
  have hl : l≤n := min_le_left ..
  have hq : ∀ i<n, i≤q ∧ 2*i≤a.j := by
    intro i hi; dsimp [n] at hi; omega
  change (∑ k ∈ range n, (min (q-k) (a.j-2*k)+1))=_
  rw [show n=l+(n-l) by omega,Finset.sum_range_add]
  change _=affine l (q+1) 1 + affine (n-l) (a.j+1-2*l) 2
  congr 1
  · rw [←affine_eq _ _ _ (by intro i hi; have := hq i (hi.trans_le hl); omega)]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have h := hq i (hi'.trans_le hl)
    dsimp [l] at hi'
    omega
  · rw [←affine_eq _ _ _ (by intro i hi; have := hq (l+i) (by omega); omega)]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have hh := hq (l+i) (by omega)
    have hm : l=n ∨ l=a.j+1-q := by dsimp [l]; omega
    omega
def sumN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumN f n + f n
theorem sumN_eq (f : ℕ → ℕ) (n : ℕ) : sumN f n=∑ i∈range n, f i := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sumN,Finset.sum_range_succ,ih]
theorem sumN_add (f : ℕ → ℕ) (m n : ℕ) :
    sumN f (m+n)=sumN f m+sumN (fun i=>f (m+i)) n := by
  simp only [sumN_eq,Finset.sum_range_add]
end Koala6971.TrimBank
end
-- Layer6971LayerCard
section
section Merged_Layer6971IndexPrefix
section Merged_Layer6971IndexCard
set_option Elab.async false
namespace Koala6971.IndexCard
open Finset K1_13 K1_13_4_2 K1_13_4_2_3 K1_13_4_2_3_1
open Koala6971.TrimBank
open scoped BigOperators
theorem excess_prefix (n s : ℕ) : (∑ i ∈ range n, (i-s)) = tri (n-s) := by
  by_cases h : n≤s
  · rw [Nat.sub_eq_zero_of_le h]
    exact sum_eq_zero fun i hi => Nat.sub_eq_zero_of_le ((mem_range.mp hi).le.trans h)
  · have eq : n=s+(n-s) := by omega
    conv_lhs => rw [eq,sum_range_add]
    have hz : (∑ i∈range s,(i-s))=0 := sum_eq_zero fun i hi => Nat.sub_eq_zero_of_le (mem_range.mp hi).le
    rw [hz,zero_add]
    simp only [Nat.add_sub_cancel_left,tri,Finset.sum_range_id]
theorem excess_slice (a n s : ℕ) :
    (∑ i ∈ range n, (a+i-s)) + tri (a-s) = tri (a+n-s) := by
  rw [←excess_prefix,←excess_prefix,Finset.sum_range_add,add_comm]
theorem slice (a n s : ℕ) :
    (∑ i ∈ range n, max s (a+i)) = n*s+(tri (a+n-s)-tri (a-s)) := by
  have h : (∑ i∈range n, (a+i-s)) = tri (a+n-s)-tri (a-s) := by
    have := excess_slice a n s
    omega
  calc
    _ = ∑ i ∈ range n, (s+(a+i-s)) := sum_congr rfl fun i _ => by omega
    _ = _ := by rw [sum_add_distrib,h]; simp
def row (a : Shape) (q s : ℕ) := ∑ k ∈ range (min q (min a.t (a.j/2))+1),
  ∑ l ∈ range (min (q-k) (a.j-2*k)+1), max s (2*k+l)
def fast (a : Shape) (q s : ℕ) : ℕ :=
  let n := min q (min a.t (a.j/2))+1
  if a.j ≤ s then count a.j a.t q*s else
    count a.j a.t q*s + (n*tri (a.j+1-s) - sumN (fun k => tri (2*k-s)) n)
theorem row_eq (a : Shape) (q s : ℕ) (full : s<a.j → a.j ≤ q) : row a q s=fast a q s := by
  let n := min q (min a.t (a.j/2))+1
  let len (k : ℕ) := min (q-k) (a.j-2*k)+1
  have kfit (k : ℕ) (hk : k∈range n) : 2*k≤a.j := by
    have := mem_range.mp hk
    dsimp [n] at this
    omega
  have hcount : (∑ k∈range n,len k)=count a.j a.t q := grade_count a q
  change (∑ k∈range n, ∑ l∈range (len k),max s (2*k+l))=_
  by_cases lt : a.j≤s
  · rw [fast,if_pos lt,←hcount,Finset.sum_mul]
    apply sum_congr rfl
    intro k hk
    have h := kfit k hk
    calc
      _ = ∑ _l∈range (len k),s := by
        apply sum_congr rfl
        intro l hl
        have hh := mem_range.mp hl
        dsimp [len] at hh
        exact max_eq_left (by omega)
      _ = _ := by simp
  · have fq := full (by omega)
    have cap (k : ℕ) (hk : k∈range n) : 2*k+len k=a.j+1 := by
      have h := kfit k hk
      dsimp [len]
      omega
    let base := tri (a.j+1-s)
    have one (k : ℕ) (hk : k∈range n) :
        (∑ l∈range (len k),max s (2*k+l)) + tri (2*k-s) = len k*s + base := by
      rw [slice,cap k hk]
      have hb := excess_slice (2*k) (len k) s
      rw [cap k hk] at hb
      dsimp [base]
      omega
    have total := Finset.sum_congr rfl one
    simp only [Finset.sum_add_distrib,←Finset.sum_mul,hcount,Finset.sum_const,card_range,nsmul_eq_mul,Nat.cast_id] at total
    rw [fast,if_neg lt,sumN_eq]
    change _=count a.j a.t q*s+(n*base-∑ k∈range n,tri (2*k-s))
    have costs : (∑ k∈range n,tri (2*k-s)) ≤ n*base := by
      have h := sum_le_sum (s:=range n) (f:=fun k => tri (2*k-s)) (g:=fun _=>base) fun k hk => by
        have hb:=excess_slice (2*k) (len k) s
        rw [cap k hk] at hb
        dsimp [base]
        omega
      simpa using h
    omega
end Koala6971.IndexCard
end Merged_Layer6971IndexCard
set_option Elab.async false
namespace Koala6971.IndexCard
open K1_13 Koala6971.TrimBank
private theorem tri_choose (n : ℕ) : tri n = n.choose 2 := (Nat.choose_two_right n).symm
private theorem tri_succ (n : ℕ) : tri (n+1) = tri n+n := by
  rw [tri_choose,tri_choose,Nat.choose_succ_succ',Nat.choose_one_right,add_comm]
private theorem twice (n : ℕ) : tri (2*n) = 4*tri n+n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.mul_succ,show 2*n+2=(2*n+1)+1 by omega,tri_succ,tri_succ,ih,tri_succ]
    omega
def choose3 (n : ℕ) := n.descFactorial 3 / 6
theorem choose3_eq (n : ℕ) : choose3 n=n.choose 3 := (Nat.choose_eq_descFactorial_div_factorial n 3).symm
def pref (d n : ℕ) := 4*choose3 n+(1+2*d)*tri n
theorem pref_succ (d n : ℕ) (hd : d≤1) : pref d (n+1) = pref d n + tri (2*n+d) := by
  rcases (by omega : d=0 ∨ d=1) with rfl|rfl
  · simp only [pref,choose3_eq,Nat.choose_succ_succ',←tri_choose,tri_succ,Nat.mul_zero,Nat.add_zero,one_mul,twice]
    rw [show (2 : ℕ) + 1 = 3 by rfl]
    omega
  · simp only [pref,choose3_eq,Nat.choose_succ_succ',←tri_choose,tri_succ,Nat.mul_one,twice]
    rw [show (2 : ℕ) + 1 = 3 by rfl]
    omega
def correction (s n : ℕ) : ℕ :=
  let k := (s+1)/2
  pref (2*k-s) (n-k)
theorem correction_eq (s n : ℕ) : sumN (fun i => tri (2*i-s)) n=correction s n := by
  let k := (s+1)/2
  have hd : 2*k-s≤1 := by dsimp [k]; omega
  induction n with
  | zero => simp [sumN, correction, pref, choose3, tri]
  | succ n ih =>
    rw [sumN,ih]
    change pref (2*k-s) (n-k)+tri (2*n-s) = pref (2*k-s) ((n+1)-k)
    by_cases small : n<k
    · have z1 : (n+1)-k=0 := by omega
      have z2 : 2*n-s=0 := by dsimp [k] at small; omega
      rw [z1,z2,show n-k=0 by omega]; rfl
    · rw [show n+1-k=(n-k)+1 by omega,pref_succ _ _ hd]
      congr 2
      dsimp [k] at *
      omega
def feeRow (a : Shape) (q s : ℕ) : ℕ :=
  let k := min q (min a.t (a.j/2))+1
  if a.j ≤ s then count a.j a.t q*s else
    count a.j a.t q*s + (k*tri (a.j+1-s) - correction s k)
theorem feeRow_eq (a : Shape) (q s : ℕ) : fast a q s=feeRow a q s := by
  simp only [fast,feeRow,correction_eq]
end Koala6971.IndexCard
end Merged_Layer6971IndexPrefix
set_option Elab.async false
namespace Koala6971.LayerCard
open K1_13 K1_13_4_2 K1_13_4_2_3 K1_13_4_2_3_1 Finset
open Koala6971.TrimBank Koala6971.IndexCard
open scoped BigOperators
private noncomputable def w (a : Shape) (q : ℕ) (s : Slot a q) : ℕ := weight (exponent a q s)
private theorem bound (a : Shape) (q : ℕ) (s : Slot a q) : w a q s ≤ a.j := by
  have h := s.2.isLt
  have k := s.1.isLt
  simp only [Nat.lt_succ_iff,le_min_iff] at h k
  simp [w,weight,exponent]
  omega
private theorem slots (a : Shape) (q : ℕ) : Fintype.card (Slot a q)=count a.j a.t q := by
  rw [←grade_count]
  simp only [Slot,Fintype.card_sigma,Fintype.card_fin,gradeCount]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ => min (q-k) (a.j-2*k)+1) _
private theorem max_sum (a : Shape) (q s : ℕ) :
    (∑ x : Slot a q, max s (w a q x)) = row a q s := by
  unfold row
  rw [Fintype.sum_sigma]
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro k _
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro l _
  simp [w,weight,exponent,Nat.add_comm]
def charge (a : Shape) (T q c : ℕ) : ℕ :=
  if q<a.j then count a.j a.t q*(T-q) else
    feeRow a q c + feeRow a q (T+c-q) - (count a.j a.t q*c + feeRow a q 0)
theorem card (a : Shape) (T q c : ℕ) (hc : c≤q)
    (small : q<a.j → c=0 ∧ a.j≤T-q) :
    Fintype.card (LayerTests a T q c) = charge a T q c := by
  classical
  change Fintype.card ((Σ x : Slot a q, Fin (w a q x-c)) ⊕
    (Σ x : Slot a q, Fin (T-(q+w a q x-c)))) = _
  simp only [Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,charge]
  split
  · rename_i h
    obtain ⟨rfl,hq⟩ := small h
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _x : Slot a q, (T - q) := by
        apply sum_congr rfl
        intro x _
        have := bound a q x
        omega
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, slots]
  · rename_i h
    have full : ∀ s, row a q s=feeRow a q s := fun s =>
      (row_eq a q s (by omega)).trans (feeRow_eq ..)
    have eq : ∀ x : Slot a q,
        ((w a q x-c)+(T-(q+w a q x-c)))+(c+w a q x) =
          max c (w a q x)+max (T+c-q) (w a q x) := by
      intro x
      omega
    have tot := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => eq x)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      slots, max_sum, full] at tot
    have wsum : (∑ x : Slot a q, w a q x) = feeRow a q 0 := by
      simpa using (max_sum a q 0).trans (full 0)
    rw [wsum] at tot
    omega
def cdf (J n : ℕ) := ((min (J+1) n +1)^2)/4
def locate (J T q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, l, _ => l
  | n+1, l, r =>
    if l≥r then l else
    let m := (l+r)/2
    if cdf J (J+1) - cdf J (m+1) ≤ cdf J (T+m+1-q) then locate J T q n l m
    else locate J T q n (m+1) r
def center (a : Shape) (T q : ℕ) :=
  if q<a.j then 0 else min q (locate a.j T q 12 0 a.j)
theorem center_le (a : Shape) (T q : ℕ) : center a T q≤q := by
  unfold center; split
  · omega
  · exact min_le_left ..
def cost (a : Shape) (u C : ℕ) := sumN (fun q =>
    charge a (a.b+a.j-u) q (center a (a.b+a.j-u) q)*(C+1+(a.b-q))) (a.b+1)
theorem debit (a : Shape) (u C : ℕ) (hu : u+a.j≤a.b) :
    Koala6971.PoleRanks.testDebit a C (fun q => LayerTests a (a.b+a.j-u) q.val (center a (a.b+a.j-u) q.val)) =
      cost a u C := by
  unfold Koala6971.PoleRanks.testDebit cost
  rw [sumN_eq,←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro q _
  rw [card _ _ _ _ (center_le ..) (fun h => ⟨by simp [center,h],by omega⟩)]
end Koala6971.LayerCard
end
-- Layer6971PolePhysical
section
set_option Elab.async false
namespace Koala6971.TrimBank
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1 K1_13_4_2_3_1
open Koala6971.PolePower (Clearing)
open scoped Polynomial BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
theorem volume {b h} (W : Window b h) :
    jetSum b.box.b (width b h W.loss) =
      moment b.box.b (P0_9_4_1.rawBase b+2300*h-W.loss) 1 (131071+h) 0 := by
  unfold moment
  congr 1
  funext q k l
  have hw := W.room
  unfold width P0_9_4_1.width
  simp only [Nat.add_mul,Nat.zero_mul,Nat.one_mul,Nat.add_zero]
  rw [Nat.mul_comm h (b.box.b-q)]
  omega
end
end Koala6971.TrimBank
end
-- Layer6971LayerPhysical
section
set_option Elab.async false
namespace Koala6971.TrimBank
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1 K1_13_4_2_3_1
open Koala6971.PolePower (Clearing)
open scoped Polynomial BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
theorem layer_physical {Γ s} (b : Bank) (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (W : Window b P.H.natDegree) (u t n : ℕ) (hu : u≤b.box.b+b.box.j)
    (huFull : u+b.box.j ≤ b.box.b)
    (hC : W.seed=24400 ∨ W.seed=35200)
    (cut : P0_9_4_1.cut b+(b.box.b+b.box.j)*P.H.natDegree-W.loss ≤
      t+(b.box.b+b.box.j-u)*P.H.natDegree)
    (enough : n + 262144*((W.seed+1)*b.nodeRank) + P.H.natDegree*LayerCard.cost b.box u W.seed ≤
       (W.seed+1)*moment b.box.b (P0_9_4_1.rawBase b+2300*P.H.natDegree-W.loss) 1 (131071+P.H.natDegree) 0) :
    ∃ f : Fin n → PhysicalRow, LinearIndependent Geom f ∧
      ∀ i, Source w P L b.box t (f i) ∧ seedDegree (f i)≤W.seed := by
  classical
  obtain ⟨V,hV,fit,dimV⟩ := ambient W
  letI : Module.Finite Geom V := hV
  have clear : Clearing b.box W.seed V := by
    intro α N D hd hn he
    rcases hC with hc|hc
    · rw [hc]
      obtain ⟨v,hv⟩ := Low6969FatBank24000Seed.proof27 b.box α N D hd hn he
      exact ⟨v,fun F m => hv F (by simpa only [Low6969FatBank24000.Caps27,Low6969FatBank24000.seedCap, hc] using (fit F m).1)⟩
    · rw [hc]
      obtain ⟨v,hv⟩ := Low6969FatBank32000Seed.proof27 b.box α N D hd hn he
      exact ⟨v,fun F m => hv F (by simpa only [Low6969FatBank32000.Caps27,Low6969FatBank32000.seedCap, hc] using (fit F m).1)⟩
  have nodeBound (i : I) : codimIn V (contactAt (embed (node i)) (embed (w i))) ≤ (W.seed+1)*b.nodeRank := by
    rcases hC with hc|hc
    · rw [hc]
      exact Low6969FatBank24000Seed.contact_bound27 b _ _ _ hV (fun F m => by simpa only [Low6969FatBank24000.Caps27, Low6969FatBank24000.seedCap,hc] using (fit F m).1)
    · rw [hc]
      exact Low6969FatBank32000Seed.contact_bound27 b _ _ _ hV (fun F m => by simpa only [Low6969FatBank32000.Caps27, Low6969FatBank32000.seedCap,hc] using (fit F m).1)
  refine PoleRanks.rank P L b.box w u W.seed t n _ hu V (fun q => LayerTests b.box (b.box.b+b.box.j-u) q.val (LayerCard.center b.box (b.box.b+b.box.j-u) q.val))
    (fun α => layer_tests b.box α (b.box.b+b.box.j-u) (Nat.sub_le ..) (LayerCard.center b.box _) (LayerCard.center_le b.box _)) clear ?_ nodeBound ?_
  · intro F m
    have h := fit F m
    exact ⟨h.1.1,h.1.2,fun e he => (h.2 e he).trans cut⟩
  · rw [dimV,volume W,LayerCard.debit _ _ _ huFull]
    exact enough
end
end Koala6971.TrimBank
end
-- Layer6971MomentLinear
section
set_option Elab.async false
namespace Koala6971.TrimBank
open K1_13_4_2 K1_13_4_2_1
open scoped BigOperators
set_option maxRecDepth 40000
theorem moment_linear (B c d : ℕ) :
    moment B c 1 d 0 = c*moment B 1 0 0 0 + moment B 0 1 0 0 + d*moment B 0 0 1 0 := by
  unfold moment jetSum
  simp only [zero_mul,one_mul,zero_add,add_zero,Finset.mul_sum,Finset.sum_add_distrib,mul_one]
theorem affine6789 (c d : ℕ) : moment 6789 c 1 d 0 = c*7471877640+11163118756200+d*21213217036380 := by
  rw [moment_linear,
    moment_eq 6789 1 0 0 0 7471877640 (by decide) (by decide +kernel),
    moment_eq 6789 0 1 0 0 11163118756200 (by decide) (by decide +kernel),
    moment_eq 6789 0 0 1 0 21213217036380 (by decide) (by decide +kernel)]
theorem affine6820 (c d : ℕ) : moment 6820 c 1 d 0 = c*7512946471+11226084124875+d*21445461275685 := by
  rw [moment_linear,
    moment_eq 6820 1 0 0 0 7512946471 (by decide) (by decide +kernel),
    moment_eq 6820 0 1 0 0 11226084124875 (by decide) (by decide +kernel),
    moment_eq 6820 0 0 1 0 21445461275685 (by decide) (by decide +kernel)]
end Koala6971.TrimBank
end
-- Layer6971LayerBanks
section
set_option Elab.async false
namespace Koala6971.TrimBank
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
private def body6789 (q : ℕ) := LayerCard.charge (Bank.first).box (6789+2300-2639) q (LayerCard.center (Bank.first).box (6789+2300-2639) q)*(24401+(6789-q))
private theorem lay6789block0 : sumN (fun q => body6789 (0+q)) 56=6159618917802 := by decide +kernel
private theorem lay6789block1 : sumN (fun q => body6789 (56+q)) 56=41464127014170 := by decide +kernel
private theorem lay6789block2 : sumN (fun q => body6789 (112+q)) 56=110430894475146 := by decide +kernel
private theorem lay6789block3 : sumN (fun q => body6789 (168+q)) 56=211962657078522 := by decide +kernel
private theorem lay6789block4 : sumN (fun q => body6789 (224+q)) 56=344968759383402 := by decide +kernel
private theorem lay6789block5 : sumN (fun q => body6789 (280+q)) 56=508365154730202 := by decide +kernel
private theorem lay6789block6 : sumN (fun q => body6789 (336+q)) 56=701074405240650 := by decide +kernel
private theorem lay6789block7 : sumN (fun q => body6789 (392+q)) 56=922025681817786 := by decide +kernel
private theorem lay6789block8 : sumN (fun q => body6789 (448+q)) 56=1170154764145962 := by decide +kernel
private theorem lay6789block9 : sumN (fun q => body6789 (504+q)) 56=1444404040690842 := by decide +kernel
private theorem lay6789block10 : sumN (fun q => body6789 (560+q)) 56=1743722508699402 := by decide +kernel
private theorem lay6789block11 : sumN (fun q => body6789 (616+q)) 56=2067065774199930 := by decide +kernel
private theorem lay6789block12 : sumN (fun q => body6789 (672+q)) 56=2413396052002026 := by decide +kernel
private theorem lay6789block13 : sumN (fun q => body6789 (728+q)) 56=2781682165696602 := by decide +kernel
private theorem lay6789block14 : sumN (fun q => body6789 (784+q)) 56=3170899547655882 := by decide +kernel
private theorem lay6789block15 : sumN (fun q => body6789 (840+q)) 56=3580030239033402 := by decide +kernel
private theorem lay6789block16 : sumN (fun q => body6789 (896+q)) 56=4008062889764010 := by decide +kernel
private theorem lay6789block17 : sumN (fun q => body6789 (952+q)) 56=4453992758563866 := by decide +kernel
private theorem lay6789block18 : sumN (fun q => body6789 (1008+q)) 56=4916821712930442 := by decide +kernel
private theorem lay6789block19 : sumN (fun q => body6789 (1064+q)) 56=5395558229142522 := by decide +kernel
private theorem lay6789block20 : sumN (fun q => body6789 (1120+q)) 56=5888289927841932 := by decide +kernel
private theorem lay6789block21 : sumN (fun q => body6789 (1176+q)) 56=6368886658006614 := by decide +kernel
private theorem lay6789block22 : sumN (fun q => body6789 (1232+q)) 56=6809971195300518 := by decide +kernel
private theorem lay6789block23 : sumN (fun q => body6789 (1288+q)) 56=7211205834188790 := by decide +kernel
private theorem lay6789block24 : sumN (fun q => body6789 (1344+q)) 56=7573684888544838 := by decide +kernel
private theorem lay6789block25 : sumN (fun q => body6789 (1400+q)) 56=7898496063460758 := by decide +kernel
private theorem lay6789block26 : sumN (fun q => body6789 (1456+q)) 56=8186720455247334 := by decide +kernel
private theorem lay6789block27 : sumN (fun q => body6789 (1512+q)) 56=8439432551434038 := by decide +kernel
private theorem lay6789block28 : sumN (fun q => body6789 (1568+q)) 56=8657700230769030 := by decide +kernel
private theorem lay6789block29 : sumN (fun q => body6789 (1624+q)) 56=8842584763219158 := by decide +kernel
private theorem lay6789block30 : sumN (fun q => body6789 (1680+q)) 56=8995140809969958 := by decide +kernel
private theorem lay6789block31 : sumN (fun q => body6789 (1736+q)) 56=9116416423425654 := by decide +kernel
private theorem lay6789block32 : sumN (fun q => body6789 (1792+q)) 56=9207453047209158 := by decide +kernel
private theorem lay6789block33 : sumN (fun q => body6789 (1848+q)) 56=9269285516162070 := by decide +kernel
private theorem lay6789block34 : sumN (fun q => body6789 (1904+q)) 56=9302942056344678 := by decide +kernel
private theorem lay6789block35 : sumN (fun q => body6789 (1960+q)) 56=9309444285035958 := by decide +kernel
private theorem lay6789block36 : sumN (fun q => body6789 (2016+q)) 56=9289807210733574 := by decide +kernel
private theorem lay6789block37 : sumN (fun q => body6789 (2072+q)) 56=9245039233153878 := by decide +kernel
private theorem lay6789block38 : sumN (fun q => body6789 (2128+q)) 56=9176142143231910 := by decide +kernel
private theorem lay6789block39 : sumN (fun q => body6789 (2184+q)) 56=9084111123121398 := by decide +kernel
private theorem lay6789block40 : sumN (fun q => body6789 (2240+q)) 56=8969934746194758 := by decide +kernel
private theorem lay6789block41 : sumN (fun q => body6789 (2296+q)) 56=8837216364099889 := by decide +kernel
private theorem lay6789block42 : sumN (fun q => body6789 (2352+q)) 56=8700379496513684 := by decide +kernel
private theorem lay6789block43 : sumN (fun q => body6789 (2408+q)) 56=8564005541414484 := by decide +kernel
private theorem lay6789block44 : sumN (fun q => body6789 (2464+q)) 56=8428096898820116 := by decide +kernel
private theorem lay6789block45 : sumN (fun q => body6789 (2520+q)) 56=8292653568730580 := by decide +kernel
private theorem lay6789block46 : sumN (fun q => body6789 (2576+q)) 56=8157675551145876 := by decide +kernel
private theorem lay6789block47 : sumN (fun q => body6789 (2632+q)) 56=8023162846066004 := by decide +kernel
private theorem lay6789block48 : sumN (fun q => body6789 (2688+q)) 56=7889115453490964 := by decide +kernel
private theorem lay6789block49 : sumN (fun q => body6789 (2744+q)) 56=7755533373420756 := by decide +kernel
private theorem lay6789block50 : sumN (fun q => body6789 (2800+q)) 56=7622416605855380 := by decide +kernel
private theorem lay6789block51 : sumN (fun q => body6789 (2856+q)) 56=7489765150794836 := by decide +kernel
private theorem lay6789block52 : sumN (fun q => body6789 (2912+q)) 56=7357579008239124 := by decide +kernel
private theorem lay6789block53 : sumN (fun q => body6789 (2968+q)) 56=7225858178188244 := by decide +kernel
private theorem lay6789block54 : sumN (fun q => body6789 (3024+q)) 56=7094602660642196 := by decide +kernel
private theorem lay6789block55 : sumN (fun q => body6789 (3080+q)) 56=6963812455600980 := by decide +kernel
private theorem lay6789block56 : sumN (fun q => body6789 (3136+q)) 56=6833487563064596 := by decide +kernel
private theorem lay6789block57 : sumN (fun q => body6789 (3192+q)) 56=6703627983033044 := by decide +kernel
private theorem lay6789block58 : sumN (fun q => body6789 (3248+q)) 56=6574233715506324 := by decide +kernel
private theorem lay6789block59 : sumN (fun q => body6789 (3304+q)) 56=6445304760484436 := by decide +kernel
private theorem lay6789block60 : sumN (fun q => body6789 (3360+q)) 56=6316841117967380 := by decide +kernel
private theorem lay6789block61 : sumN (fun q => body6789 (3416+q)) 56=6188842787955156 := by decide +kernel
private theorem lay6789block62 : sumN (fun q => body6789 (3472+q)) 56=6061309770447764 := by decide +kernel
private theorem lay6789block63 : sumN (fun q => body6789 (3528+q)) 56=5934242065445204 := by decide +kernel
private theorem lay6789block64 : sumN (fun q => body6789 (3584+q)) 56=5807639672947476 := by decide +kernel
private theorem lay6789block65 : sumN (fun q => body6789 (3640+q)) 56=5681502592954580 := by decide +kernel
private theorem lay6789block66 : sumN (fun q => body6789 (3696+q)) 56=5555830825466516 := by decide +kernel
private theorem lay6789block67 : sumN (fun q => body6789 (3752+q)) 56=5430624370483284 := by decide +kernel
private theorem lay6789block68 : sumN (fun q => body6789 (3808+q)) 56=5305883228004884 := by decide +kernel
private theorem lay6789block69 : sumN (fun q => body6789 (3864+q)) 56=5181607398031316 := by decide +kernel
private theorem lay6789block70 : sumN (fun q => body6789 (3920+q)) 56=5057796880562580 := by decide +kernel
private theorem lay6789block71 : sumN (fun q => body6789 (3976+q)) 56=4934451675598676 := by decide +kernel
private theorem lay6789block72 : sumN (fun q => body6789 (4032+q)) 56=4811571783139604 := by decide +kernel
private theorem lay6789block73 : sumN (fun q => body6789 (4088+q)) 56=4689157203185364 := by decide +kernel
private theorem lay6789block74 : sumN (fun q => body6789 (4144+q)) 56=4567211735408911 := by decide +kernel
private theorem lay6789block75 : sumN (fun q => body6789 (4200+q)) 56=4445792894212169 := by decide +kernel
private theorem lay6789block76 : sumN (fun q => body6789 (4256+q)) 56=4325016702578725 := by decide +kernel
private theorem lay6789block77 : sumN (fun q => body6789 (4312+q)) 56=4204997618304857 := by decide +kernel
private theorem lay6789block78 : sumN (fun q => body6789 (4368+q)) 56=4085841793237426 := by decide +kernel
private theorem lay6789block79 : sumN (fun q => body6789 (4424+q)) 56=3967647830959227 := by decide +kernel
private theorem lay6789block80 : sumN (fun q => body6789 (4480+q)) 56=3850507431862779 := by decide +kernel
private theorem lay6789block81 : sumN (fun q => body6789 (4536+q)) 56=3734505993500769 := by decide +kernel
private theorem lay6789block82 : sumN (fun q => body6789 (4592+q)) 56=3619723084022166 := by decide +kernel
private theorem lay6789block83 : sumN (fun q => body6789 (4648+q)) 56=3506232863613790 := by decide +kernel
private theorem lay6789block84 : sumN (fun q => body6789 (4704+q)) 56=3394104489376751 := by decide +kernel
private theorem lay6789block85 : sumN (fun q => body6789 (4760+q)) 56=3283402434162023 := by decide +kernel
private theorem lay6789block86 : sumN (fun q => body6789 (4816+q)) 56=3174186780125660 := by decide +kernel
private theorem lay6789block87 : sumN (fun q => body6789 (4872+q)) 56=3066513492494630 := by decide +kernel
private theorem lay6789block88 : sumN (fun q => body6789 (4928+q)) 56=2960434667142760 := by decide +kernel
private theorem lay6789block89 : sumN (fun q => body6789 (4984+q)) 56=2855998709550231 := by decide +kernel
private theorem lay6789block90 : sumN (fun q => body6789 (5040+q)) 56=2753250573486058 := by decide +kernel
private theorem lay6789block91 : sumN (fun q => body6789 (5096+q)) 56=2652231890392057 := by decide +kernel
private theorem lay6789block92 : sumN (fun q => body6789 (5152+q)) 56=2552981154093192 := by decide +kernel
private theorem lay6789block93 : sumN (fun q => body6789 (5208+q)) 56=2455533866757446 := by decide +kernel
private theorem lay6789block94 : sumN (fun q => body6789 (5264+q)) 56=2359922663160683 := by decide +kernel
private theorem lay6789block95 : sumN (fun q => body6789 (5320+q)) 56=2266177414663416 := by decide +kernel
private theorem lay6789block96 : sumN (fun q => body6789 (5376+q)) 56=2174325371392506 := by decide +kernel
private theorem lay6789block97 : sumN (fun q => body6789 (5432+q)) 56=2084391255035842 := by decide +kernel
private theorem lay6789block98 : sumN (fun q => body6789 (5488+q)) 56=1996397327805447 := by decide +kernel
private theorem lay6789block99 : sumN (fun q => body6789 (5544+q)) 56=1910363498586146 := by decide +kernel
private theorem lay6789block100 : sumN (fun q => body6789 (5600+q)) 56=1826307417376607 := by decide +kernel
private theorem lay6789block101 : sumN (fun q => body6789 (5656+q)) 56=1744244512690558 := by decide +kernel
private theorem lay6789block102 : sumN (fun q => body6789 (5712+q)) 56=1664188099671518 := by decide +kernel
private theorem lay6789block103 : sumN (fun q => body6789 (5768+q)) 56=1586149397828930 := by decide +kernel
private theorem lay6789block104 : sumN (fun q => body6789 (5824+q)) 56=1510137634390407 := by decide +kernel
private theorem lay6789block105 : sumN (fun q => body6789 (5880+q)) 56=1436160064991034 := by decide +kernel
private theorem lay6789block106 : sumN (fun q => body6789 (5936+q)) 56=1364222051255489 := by decide +kernel
private theorem lay6789block107 : sumN (fun q => body6789 (5992+q)) 56=1294327068719086 := by decide +kernel
private theorem lay6789block108 : sumN (fun q => body6789 (6048+q)) 56=1226476801786223 := by decide +kernel
private theorem lay6789block109 : sumN (fun q => body6789 (6104+q)) 56=1160671125123349 := by decide +kernel
private theorem lay6789block110 : sumN (fun q => body6789 (6160+q)) 56=1096908198873310 := by decide +kernel
private theorem lay6789block111 : sumN (fun q => body6789 (6216+q)) 56=1035184443302490 := by decide +kernel
private theorem lay6789block112 : sumN (fun q => body6789 (6272+q)) 56=975494631869819 := by decide +kernel
private theorem lay6789block113 : sumN (fun q => body6789 (6328+q)) 56=917831843245700 := by decide +kernel
private theorem lay6789block114 : sumN (fun q => body6789 (6384+q)) 56=862187581058332 := by decide +kernel
private theorem lay6789block115 : sumN (fun q => body6789 (6440+q)) 56=808551689445458 := by decide +kernel
private theorem lay6789block116 : sumN (fun q => body6789 (6496+q)) 56=756912518354242 := by decide +kernel
private theorem lay6789block117 : sumN (fun q => body6789 (6552+q)) 56=707256726978796 := by decide +kernel
private theorem lay6789block118 : sumN (fun q => body6789 (6608+q)) 56=659569524045559 := by decide +kernel
private theorem lay6789block119 : sumN (fun q => body6789 (6664+q)) 56=613834551736080 := by decide +kernel
private theorem lay6789block120 : sumN (fun q => body6789 (6720+q)) 56=570033931592830 := by decide +kernel
private theorem lay6789block121 : sumN (fun q => body6789 (6776+q)) 14=135889491613345 := by decide +kernel
theorem layerFee6789 : LayerCard.cost (Bank.first).box 2639 24400 = 544950992532954698 := by
  change sumN body6789 6790 = _
  rw [show (6790:ℕ)=6776+14 by decide,sumN_add,lay6789block121]
  rw [show (6776:ℕ)=6720+56 by decide,sumN_add,lay6789block120]
  rw [show (6720:ℕ)=6664+56 by decide,sumN_add,lay6789block119]
  rw [show (6664:ℕ)=6608+56 by decide,sumN_add,lay6789block118]
  rw [show (6608:ℕ)=6552+56 by decide,sumN_add,lay6789block117]
  rw [show (6552:ℕ)=6496+56 by decide,sumN_add,lay6789block116]
  rw [show (6496:ℕ)=6440+56 by decide,sumN_add,lay6789block115]
  rw [show (6440:ℕ)=6384+56 by decide,sumN_add,lay6789block114]
  rw [show (6384:ℕ)=6328+56 by decide,sumN_add,lay6789block113]
  rw [show (6328:ℕ)=6272+56 by decide,sumN_add,lay6789block112]
  rw [show (6272:ℕ)=6216+56 by decide,sumN_add,lay6789block111]
  rw [show (6216:ℕ)=6160+56 by decide,sumN_add,lay6789block110]
  rw [show (6160:ℕ)=6104+56 by decide,sumN_add,lay6789block109]
  rw [show (6104:ℕ)=6048+56 by decide,sumN_add,lay6789block108]
  rw [show (6048:ℕ)=5992+56 by decide,sumN_add,lay6789block107]
  rw [show (5992:ℕ)=5936+56 by decide,sumN_add,lay6789block106]
  rw [show (5936:ℕ)=5880+56 by decide,sumN_add,lay6789block105]
  rw [show (5880:ℕ)=5824+56 by decide,sumN_add,lay6789block104]
  rw [show (5824:ℕ)=5768+56 by decide,sumN_add,lay6789block103]
  rw [show (5768:ℕ)=5712+56 by decide,sumN_add,lay6789block102]
  rw [show (5712:ℕ)=5656+56 by decide,sumN_add,lay6789block101]
  rw [show (5656:ℕ)=5600+56 by decide,sumN_add,lay6789block100]
  rw [show (5600:ℕ)=5544+56 by decide,sumN_add,lay6789block99]
  rw [show (5544:ℕ)=5488+56 by decide,sumN_add,lay6789block98]
  rw [show (5488:ℕ)=5432+56 by decide,sumN_add,lay6789block97]
  rw [show (5432:ℕ)=5376+56 by decide,sumN_add,lay6789block96]
  rw [show (5376:ℕ)=5320+56 by decide,sumN_add,lay6789block95]
  rw [show (5320:ℕ)=5264+56 by decide,sumN_add,lay6789block94]
  rw [show (5264:ℕ)=5208+56 by decide,sumN_add,lay6789block93]
  rw [show (5208:ℕ)=5152+56 by decide,sumN_add,lay6789block92]
  rw [show (5152:ℕ)=5096+56 by decide,sumN_add,lay6789block91]
  rw [show (5096:ℕ)=5040+56 by decide,sumN_add,lay6789block90]
  rw [show (5040:ℕ)=4984+56 by decide,sumN_add,lay6789block89]
  rw [show (4984:ℕ)=4928+56 by decide,sumN_add,lay6789block88]
  rw [show (4928:ℕ)=4872+56 by decide,sumN_add,lay6789block87]
  rw [show (4872:ℕ)=4816+56 by decide,sumN_add,lay6789block86]
  rw [show (4816:ℕ)=4760+56 by decide,sumN_add,lay6789block85]
  rw [show (4760:ℕ)=4704+56 by decide,sumN_add,lay6789block84]
  rw [show (4704:ℕ)=4648+56 by decide,sumN_add,lay6789block83]
  rw [show (4648:ℕ)=4592+56 by decide,sumN_add,lay6789block82]
  rw [show (4592:ℕ)=4536+56 by decide,sumN_add,lay6789block81]
  rw [show (4536:ℕ)=4480+56 by decide,sumN_add,lay6789block80]
  rw [show (4480:ℕ)=4424+56 by decide,sumN_add,lay6789block79]
  rw [show (4424:ℕ)=4368+56 by decide,sumN_add,lay6789block78]
  rw [show (4368:ℕ)=4312+56 by decide,sumN_add,lay6789block77]
  rw [show (4312:ℕ)=4256+56 by decide,sumN_add,lay6789block76]
  rw [show (4256:ℕ)=4200+56 by decide,sumN_add,lay6789block75]
  rw [show (4200:ℕ)=4144+56 by decide,sumN_add,lay6789block74]
  rw [show (4144:ℕ)=4088+56 by decide,sumN_add,lay6789block73]
  rw [show (4088:ℕ)=4032+56 by decide,sumN_add,lay6789block72]
  rw [show (4032:ℕ)=3976+56 by decide,sumN_add,lay6789block71]
  rw [show (3976:ℕ)=3920+56 by decide,sumN_add,lay6789block70]
  rw [show (3920:ℕ)=3864+56 by decide,sumN_add,lay6789block69]
  rw [show (3864:ℕ)=3808+56 by decide,sumN_add,lay6789block68]
  rw [show (3808:ℕ)=3752+56 by decide,sumN_add,lay6789block67]
  rw [show (3752:ℕ)=3696+56 by decide,sumN_add,lay6789block66]
  rw [show (3696:ℕ)=3640+56 by decide,sumN_add,lay6789block65]
  rw [show (3640:ℕ)=3584+56 by decide,sumN_add,lay6789block64]
  rw [show (3584:ℕ)=3528+56 by decide,sumN_add,lay6789block63]
  rw [show (3528:ℕ)=3472+56 by decide,sumN_add,lay6789block62]
  rw [show (3472:ℕ)=3416+56 by decide,sumN_add,lay6789block61]
  rw [show (3416:ℕ)=3360+56 by decide,sumN_add,lay6789block60]
  rw [show (3360:ℕ)=3304+56 by decide,sumN_add,lay6789block59]
  rw [show (3304:ℕ)=3248+56 by decide,sumN_add,lay6789block58]
  rw [show (3248:ℕ)=3192+56 by decide,sumN_add,lay6789block57]
  rw [show (3192:ℕ)=3136+56 by decide,sumN_add,lay6789block56]
  rw [show (3136:ℕ)=3080+56 by decide,sumN_add,lay6789block55]
  rw [show (3080:ℕ)=3024+56 by decide,sumN_add,lay6789block54]
  rw [show (3024:ℕ)=2968+56 by decide,sumN_add,lay6789block53]
  rw [show (2968:ℕ)=2912+56 by decide,sumN_add,lay6789block52]
  rw [show (2912:ℕ)=2856+56 by decide,sumN_add,lay6789block51]
  rw [show (2856:ℕ)=2800+56 by decide,sumN_add,lay6789block50]
  rw [show (2800:ℕ)=2744+56 by decide,sumN_add,lay6789block49]
  rw [show (2744:ℕ)=2688+56 by decide,sumN_add,lay6789block48]
  rw [show (2688:ℕ)=2632+56 by decide,sumN_add,lay6789block47]
  rw [show (2632:ℕ)=2576+56 by decide,sumN_add,lay6789block46]
  rw [show (2576:ℕ)=2520+56 by decide,sumN_add,lay6789block45]
  rw [show (2520:ℕ)=2464+56 by decide,sumN_add,lay6789block44]
  rw [show (2464:ℕ)=2408+56 by decide,sumN_add,lay6789block43]
  rw [show (2408:ℕ)=2352+56 by decide,sumN_add,lay6789block42]
  rw [show (2352:ℕ)=2296+56 by decide,sumN_add,lay6789block41]
  rw [show (2296:ℕ)=2240+56 by decide,sumN_add,lay6789block40]
  rw [show (2240:ℕ)=2184+56 by decide,sumN_add,lay6789block39]
  rw [show (2184:ℕ)=2128+56 by decide,sumN_add,lay6789block38]
  rw [show (2128:ℕ)=2072+56 by decide,sumN_add,lay6789block37]
  rw [show (2072:ℕ)=2016+56 by decide,sumN_add,lay6789block36]
  rw [show (2016:ℕ)=1960+56 by decide,sumN_add,lay6789block35]
  rw [show (1960:ℕ)=1904+56 by decide,sumN_add,lay6789block34]
  rw [show (1904:ℕ)=1848+56 by decide,sumN_add,lay6789block33]
  rw [show (1848:ℕ)=1792+56 by decide,sumN_add,lay6789block32]
  rw [show (1792:ℕ)=1736+56 by decide,sumN_add,lay6789block31]
  rw [show (1736:ℕ)=1680+56 by decide,sumN_add,lay6789block30]
  rw [show (1680:ℕ)=1624+56 by decide,sumN_add,lay6789block29]
  rw [show (1624:ℕ)=1568+56 by decide,sumN_add,lay6789block28]
  rw [show (1568:ℕ)=1512+56 by decide,sumN_add,lay6789block27]
  rw [show (1512:ℕ)=1456+56 by decide,sumN_add,lay6789block26]
  rw [show (1456:ℕ)=1400+56 by decide,sumN_add,lay6789block25]
  rw [show (1400:ℕ)=1344+56 by decide,sumN_add,lay6789block24]
  rw [show (1344:ℕ)=1288+56 by decide,sumN_add,lay6789block23]
  rw [show (1288:ℕ)=1232+56 by decide,sumN_add,lay6789block22]
  rw [show (1232:ℕ)=1176+56 by decide,sumN_add,lay6789block21]
  rw [show (1176:ℕ)=1120+56 by decide,sumN_add,lay6789block20]
  rw [show (1120:ℕ)=1064+56 by decide,sumN_add,lay6789block19]
  rw [show (1064:ℕ)=1008+56 by decide,sumN_add,lay6789block18]
  rw [show (1008:ℕ)=952+56 by decide,sumN_add,lay6789block17]
  rw [show (952:ℕ)=896+56 by decide,sumN_add,lay6789block16]
  rw [show (896:ℕ)=840+56 by decide,sumN_add,lay6789block15]
  rw [show (840:ℕ)=784+56 by decide,sumN_add,lay6789block14]
  rw [show (784:ℕ)=728+56 by decide,sumN_add,lay6789block13]
  rw [show (728:ℕ)=672+56 by decide,sumN_add,lay6789block12]
  rw [show (672:ℕ)=616+56 by decide,sumN_add,lay6789block11]
  rw [show (616:ℕ)=560+56 by decide,sumN_add,lay6789block10]
  rw [show (560:ℕ)=504+56 by decide,sumN_add,lay6789block9]
  rw [show (504:ℕ)=448+56 by decide,sumN_add,lay6789block8]
  rw [show (448:ℕ)=392+56 by decide,sumN_add,lay6789block7]
  rw [show (392:ℕ)=336+56 by decide,sumN_add,lay6789block6]
  rw [show (336:ℕ)=280+56 by decide,sumN_add,lay6789block5]
  rw [show (280:ℕ)=224+56 by decide,sumN_add,lay6789block4]
  rw [show (224:ℕ)=168+56 by decide,sumN_add,lay6789block3]
  rw [show (168:ℕ)=112+56 by decide,sumN_add,lay6789block2]
  rw [show (112:ℕ)=56+56 by decide,sumN_add,lay6789block1]
  rw [show (56:ℕ)=0+56 by decide,sumN_add,lay6789block0]
  rfl
private def body6820 (q : ℕ) := LayerCard.charge (Bank.second).box (6820+2300-2304) q (LayerCard.center (Bank.second).box (6820+2300-2304) q)*(35201+(6820-q))
private theorem lay6820block0 : sumN (fun q => body6820 (0+q)) 56=8775521472648 := by decide +kernel
private theorem lay6820block1 : sumN (fun q => body6820 (56+q)) 56=59121139712712 := by decide +kernel
private theorem lay6820block2 : sumN (fun q => body6820 (112+q)) 56=157599985841928 := by decide +kernel
private theorem lay6820block3 : sumN (fun q => body6820 (168+q)) 56=302784445082952 := by decide +kernel
private theorem lay6820block4 : sumN (fun q => body6820 (224+q)) 56=493253511439752 := by decide +kernel
private theorem lay6820block5 : sumN (fun q => body6820 (280+q)) 56=727592787697608 := by decide +kernel
private theorem lay6820block6 : sumN (fun q => body6820 (336+q)) 56=1004394485423112 := by decide +kernel
private theorem lay6820block7 : sumN (fun q => body6820 (392+q)) 56=1322257424964168 := by decide +kernel
private theorem lay6820block8 : sumN (fun q => body6820 (448+q)) 56=1679787035449992 := by decide +kernel
private theorem lay6820block9 : sumN (fun q => body6820 (504+q)) 56=2075595354791112 := by decide +kernel
private theorem lay6820block10 : sumN (fun q => body6820 (560+q)) 56=2508301029679368 := by decide +kernel
private theorem lay6820block11 : sumN (fun q => body6820 (616+q)) 56=2976529315587912 := by decide +kernel
private theorem lay6820block12 : sumN (fun q => body6820 (672+q)) 56=3478912076771208 := by decide +kernel
private theorem lay6820block13 : sumN (fun q => body6820 (728+q)) 56=4014087786265032 := by decide +kernel
private theorem lay6820block14 : sumN (fun q => body6820 (784+q)) 56=4580701525886472 := by decide +kernel
private theorem lay6820block15 : sumN (fun q => body6820 (840+q)) 56=5177404986233928 := by decide +kernel
private theorem lay6820block16 : sumN (fun q => body6820 (896+q)) 56=5802856466687112 := by decide +kernel
private theorem lay6820block17 : sumN (fun q => body6820 (952+q)) 56=6455720875407048 := by decide +kernel
private theorem lay6820block18 : sumN (fun q => body6820 (1008+q)) 56=7134669729336072 := by decide +kernel
private theorem lay6820block19 : sumN (fun q => body6820 (1064+q)) 56=7838381154197832 := by decide +kernel
private theorem lay6820block20 : sumN (fun q => body6820 (1120+q)) 56=8564190340572468 := by decide +kernel
private theorem lay6820block21 : sumN (fun q => body6820 (1176+q)) 56=9274153032069408 := by decide +kernel
private theorem lay6820block22 : sumN (fun q => body6820 (1232+q)) 56=9928339254311968 := by decide +kernel
private theorem lay6820block23 : sumN (fun q => body6820 (1288+q)) 56=10526088792973600 := by decide +kernel
private theorem lay6820block24 : sumN (fun q => body6820 (1344+q)) 56=11068826312482848 := by decide +kernel
private theorem lay6820block25 : sumN (fun q => body6820 (1400+q)) 56=11557969868486944 := by decide +kernel
private theorem lay6820block26 : sumN (fun q => body6820 (1456+q)) 56=11994930907851808 := by decide +kernel
private theorem lay6820block27 : sumN (fun q => body6820 (1512+q)) 56=12381114268662048 := by decide +kernel
private theorem lay6820block28 : sumN (fun q => body6820 (1568+q)) 56=12717918180220960 := by decide +kernel
private theorem lay6820block29 : sumN (fun q => body6820 (1624+q)) 56=13006734263050528 := by decide +kernel
private theorem lay6820block30 : sumN (fun q => body6820 (1680+q)) 56=13248947528891424 := by decide +kernel
private theorem lay6820block31 : sumN (fun q => body6820 (1736+q)) 56=13445936380703008 := by decide +kernel
private theorem lay6820block32 : sumN (fun q => body6820 (1792+q)) 56=13599072612663328 := by decide +kernel
private theorem lay6820block33 : sumN (fun q => body6820 (1848+q)) 56=13709721410169120 := by decide +kernel
private theorem lay6820block34 : sumN (fun q => body6820 (1904+q)) 56=13779241349835808 := by decide +kernel
private theorem lay6820block35 : sumN (fun q => body6820 (1960+q)) 56=13808984399497504 := by decide +kernel
private theorem lay6820block36 : sumN (fun q => body6820 (2016+q)) 56=13800295918207008 := by decide +kernel
private theorem lay6820block37 : sumN (fun q => body6820 (2072+q)) 56=13754514656235808 := by decide +kernel
private theorem lay6820block38 : sumN (fun q => body6820 (2128+q)) 56=13672972755074080 := by decide +kernel
private theorem lay6820block39 : sumN (fun q => body6820 (2184+q)) 56=13556995747430688 := by decide +kernel
private theorem lay6820block40 : sumN (fun q => body6820 (2240+q)) 56=13407902557233184 := by decide +kernel
private theorem lay6820block41 : sumN (fun q => body6820 (2296+q)) 56=13230931950299328 := by decide +kernel
private theorem lay6820block42 : sumN (fun q => body6820 (2352+q)) 56=13047577486416256 := by decide +kernel
private theorem lay6820block43 : sumN (fun q => body6820 (2408+q)) 56=12864684744561664 := by decide +kernel
private theorem lay6820block44 : sumN (fun q => body6820 (2464+q)) 56=12682257315211904 := by decide +kernel
private theorem lay6820block45 : sumN (fun q => body6820 (2520+q)) 56=12500295198366976 := by decide +kernel
private theorem lay6820block46 : sumN (fun q => body6820 (2576+q)) 56=12318798394026880 := by decide +kernel
private theorem lay6820block47 : sumN (fun q => body6820 (2632+q)) 56=12137766902191616 := by decide +kernel
private theorem lay6820block48 : sumN (fun q => body6820 (2688+q)) 56=11957200722861184 := by decide +kernel
private theorem lay6820block49 : sumN (fun q => body6820 (2744+q)) 56=11777099856035584 := by decide +kernel
private theorem lay6820block50 : sumN (fun q => body6820 (2800+q)) 56=11597464301714816 := by decide +kernel
private theorem lay6820block51 : sumN (fun q => body6820 (2856+q)) 56=11418294059898880 := by decide +kernel
private theorem lay6820block52 : sumN (fun q => body6820 (2912+q)) 56=11239589130587776 := by decide +kernel
private theorem lay6820block53 : sumN (fun q => body6820 (2968+q)) 56=11061349513781504 := by decide +kernel
private theorem lay6820block54 : sumN (fun q => body6820 (3024+q)) 56=10883575209480064 := by decide +kernel
private theorem lay6820block55 : sumN (fun q => body6820 (3080+q)) 56=10706266217683456 := by decide +kernel
private theorem lay6820block56 : sumN (fun q => body6820 (3136+q)) 56=10529422538391680 := by decide +kernel
private theorem lay6820block57 : sumN (fun q => body6820 (3192+q)) 56=10353044171604736 := by decide +kernel
private theorem lay6820block58 : sumN (fun q => body6820 (3248+q)) 56=10177131117322624 := by decide +kernel
private theorem lay6820block59 : sumN (fun q => body6820 (3304+q)) 56=10001683375545344 := by decide +kernel
private theorem lay6820block60 : sumN (fun q => body6820 (3360+q)) 56=9826700946272896 := by decide +kernel
private theorem lay6820block61 : sumN (fun q => body6820 (3416+q)) 56=9652183829505280 := by decide +kernel
private theorem lay6820block62 : sumN (fun q => body6820 (3472+q)) 56=9478132025242496 := by decide +kernel
private theorem lay6820block63 : sumN (fun q => body6820 (3528+q)) 56=9304545533484544 := by decide +kernel
private theorem lay6820block64 : sumN (fun q => body6820 (3584+q)) 56=9131424354231424 := by decide +kernel
private theorem lay6820block65 : sumN (fun q => body6820 (3640+q)) 56=8958768487483136 := by decide +kernel
private theorem lay6820block66 : sumN (fun q => body6820 (3696+q)) 56=8786577933239680 := by decide +kernel
private theorem lay6820block67 : sumN (fun q => body6820 (3752+q)) 56=8614852691501056 := by decide +kernel
private theorem lay6820block68 : sumN (fun q => body6820 (3808+q)) 56=8443592762267264 := by decide +kernel
private theorem lay6820block69 : sumN (fun q => body6820 (3864+q)) 56=8272798145538304 := by decide +kernel
private theorem lay6820block70 : sumN (fun q => body6820 (3920+q)) 56=8102468841314176 := by decide +kernel
private theorem lay6820block71 : sumN (fun q => body6820 (3976+q)) 56=7932604849594880 := by decide +kernel
private theorem lay6820block72 : sumN (fun q => body6820 (4032+q)) 56=7763206170380416 := by decide +kernel
private theorem lay6820block73 : sumN (fun q => body6820 (4088+q)) 56=7594272803670784 := by decide +kernel
private theorem lay6820block74 : sumN (fun q => body6820 (4144+q)) 56=7425804749465984 := by decide +kernel
private theorem lay6820block75 : sumN (fun q => body6820 (4200+q)) 56=7257802007766016 := by decide +kernel
private theorem lay6820block76 : sumN (fun q => body6820 (4256+q)) 56=7090264578570880 := by decide +kernel
private theorem lay6820block77 : sumN (fun q => body6820 (4312+q)) 56=6923192461880576 := by decide +kernel
private theorem lay6820block78 : sumN (fun q => body6820 (4368+q)) 56=6756585657695104 := by decide +kernel
private theorem lay6820block79 : sumN (fun q => body6820 (4424+q)) 56=6590444166014464 := by decide +kernel
private theorem lay6820block80 : sumN (fun q => body6820 (4480+q)) 56=6424768137359763 := by decide +kernel
private theorem lay6820block81 : sumN (fun q => body6820 (4536+q)) 56=6259584324733344 := by decide +kernel
private theorem lay6820block82 : sumN (fun q => body6820 (4592+q)) 56=6095022999422729 := by decide +kernel
private theorem lay6820block83 : sumN (fun q => body6820 (4648+q)) 56=5931248941728569 := by decide +kernel
private theorem lay6820block84 : sumN (fun q => body6820 (4704+q)) 56=5768416260553665 := by decide +kernel
private theorem lay6820block85 : sumN (fun q => body6820 (4760+q)) 56=5606668525377764 := by decide +kernel
private theorem lay6820block86 : sumN (fun q => body6820 (4816+q)) 56=5446139470781418 := by decide +kernel
private theorem lay6820block87 : sumN (fun q => body6820 (4872+q)) 56=5286953976283699 := by decide +kernel
private theorem lay6820block88 : sumN (fun q => body6820 (4928+q)) 56=5129228783094930 := by decide +kernel
private theorem lay6820block89 : sumN (fun q => body6820 (4984+q)) 56=4973073017436540 := by decide +kernel
private theorem lay6820block90 : sumN (fun q => body6820 (5040+q)) 56=4818588871400262 := by decide +kernel
private theorem lay6820block91 : sumN (fun q => body6820 (5096+q)) 56=4665871970799630 := by decide +kernel
private theorem lay6820block92 : sumN (fun q => body6820 (5152+q)) 56=4515011870839190 := by decide +kernel
private theorem lay6820block93 : sumN (fun q => body6820 (5208+q)) 56=4366092388007085 := by decide +kernel
private theorem lay6820block94 : sumN (fun q => body6820 (5264+q)) 56=4219191975665717 := by decide +kernel
private theorem lay6820block95 : sumN (fun q => body6820 (5320+q)) 56=4074383984901354 := by decide +kernel
private theorem lay6820block96 : sumN (fun q => body6820 (5376+q)) 56=3931736986068589 := by decide +kernel
private theorem lay6820block97 : sumN (fun q => body6820 (5432+q)) 56=3791314949164688 := by decide +kernel
private theorem lay6820block98 : sumN (fun q => body6820 (5488+q)) 56=3653177516632517 := by decide +kernel
private theorem lay6820block99 : sumN (fun q => body6820 (5544+q)) 56=3517380180694856 := by decide +kernel
private theorem lay6820block100 : sumN (fun q => body6820 (5600+q)) 56=3383974479662320 := by decide +kernel
private theorem lay6820block101 : sumN (fun q => body6820 (5656+q)) 56=3253008143522977 := by decide +kernel
private theorem lay6820block102 : sumN (fun q => body6820 (5712+q)) 56=3124525264431488 := by decide +kernel
private theorem lay6820block103 : sumN (fun q => body6820 (5768+q)) 56=2998566417851968 := by decide +kernel
private theorem lay6820block104 : sumN (fun q => body6820 (5824+q)) 56=2875168834698799 := by decide +kernel
private theorem lay6820block105 : sumN (fun q => body6820 (5880+q)) 56=2754366445009573 := by decide +kernel
private theorem lay6820block106 : sumN (fun q => body6820 (5936+q)) 56=2636190041975875 := by decide +kernel
private theorem lay6820block107 : sumN (fun q => body6820 (5992+q)) 56=2520667366228498 := by decide +kernel
private theorem lay6820block108 : sumN (fun q => body6820 (6048+q)) 56=2407823198650933 := by decide +kernel
private theorem lay6820block109 : sumN (fun q => body6820 (6104+q)) 56=2297679431865227 := by decide +kernel
private theorem lay6820block110 : sumN (fun q => body6820 (6160+q)) 56=2190255166040312 := by decide +kernel
private theorem lay6820block111 : sumN (fun q => body6820 (6216+q)) 56=2085566756082756 := by decide +kernel
private theorem lay6820block112 : sumN (fun q => body6820 (6272+q)) 56=1983627909853819 := by decide +kernel
private theorem lay6820block113 : sumN (fun q => body6820 (6328+q)) 56=1884449718221270 := by decide +kernel
private theorem lay6820block114 : sumN (fun q => body6820 (6384+q)) 56=1788040718817786 := by decide +kernel
private theorem lay6820block115 : sumN (fun q => body6820 (6440+q)) 56=1694406967050523 := by decide +kernel
private theorem lay6820block116 : sumN (fun q => body6820 (6496+q)) 56=1603552045639463 := by decide +kernel
private theorem lay6820block117 : sumN (fun q => body6820 (6552+q)) 56=1515477131630175 := by decide +kernel
private theorem lay6820block118 : sumN (fun q => body6820 (6608+q)) 56=1430181033807850 := by decide +kernel
private theorem lay6820block119 : sumN (fun q => body6820 (6664+q)) 56=1347660226608600 := by decide +kernel
private theorem lay6820block120 : sumN (fun q => body6820 (6720+q)) 56=1267908855399125 := by decide +kernel
private theorem lay6820block121 : sumN (fun q => body6820 (6776+q)) 45=962933823249606 := by decide +kernel
theorem layerFee6820 : LayerCard.cost (Bank.second).box 2304 35200 = 849474117482898392 := by
  change sumN body6820 6821 = _
  rw [show (6821:ℕ)=6776+45 by decide,sumN_add,lay6820block121]
  rw [show (6776:ℕ)=6720+56 by decide,sumN_add,lay6820block120]
  rw [show (6720:ℕ)=6664+56 by decide,sumN_add,lay6820block119]
  rw [show (6664:ℕ)=6608+56 by decide,sumN_add,lay6820block118]
  rw [show (6608:ℕ)=6552+56 by decide,sumN_add,lay6820block117]
  rw [show (6552:ℕ)=6496+56 by decide,sumN_add,lay6820block116]
  rw [show (6496:ℕ)=6440+56 by decide,sumN_add,lay6820block115]
  rw [show (6440:ℕ)=6384+56 by decide,sumN_add,lay6820block114]
  rw [show (6384:ℕ)=6328+56 by decide,sumN_add,lay6820block113]
  rw [show (6328:ℕ)=6272+56 by decide,sumN_add,lay6820block112]
  rw [show (6272:ℕ)=6216+56 by decide,sumN_add,lay6820block111]
  rw [show (6216:ℕ)=6160+56 by decide,sumN_add,lay6820block110]
  rw [show (6160:ℕ)=6104+56 by decide,sumN_add,lay6820block109]
  rw [show (6104:ℕ)=6048+56 by decide,sumN_add,lay6820block108]
  rw [show (6048:ℕ)=5992+56 by decide,sumN_add,lay6820block107]
  rw [show (5992:ℕ)=5936+56 by decide,sumN_add,lay6820block106]
  rw [show (5936:ℕ)=5880+56 by decide,sumN_add,lay6820block105]
  rw [show (5880:ℕ)=5824+56 by decide,sumN_add,lay6820block104]
  rw [show (5824:ℕ)=5768+56 by decide,sumN_add,lay6820block103]
  rw [show (5768:ℕ)=5712+56 by decide,sumN_add,lay6820block102]
  rw [show (5712:ℕ)=5656+56 by decide,sumN_add,lay6820block101]
  rw [show (5656:ℕ)=5600+56 by decide,sumN_add,lay6820block100]
  rw [show (5600:ℕ)=5544+56 by decide,sumN_add,lay6820block99]
  rw [show (5544:ℕ)=5488+56 by decide,sumN_add,lay6820block98]
  rw [show (5488:ℕ)=5432+56 by decide,sumN_add,lay6820block97]
  rw [show (5432:ℕ)=5376+56 by decide,sumN_add,lay6820block96]
  rw [show (5376:ℕ)=5320+56 by decide,sumN_add,lay6820block95]
  rw [show (5320:ℕ)=5264+56 by decide,sumN_add,lay6820block94]
  rw [show (5264:ℕ)=5208+56 by decide,sumN_add,lay6820block93]
  rw [show (5208:ℕ)=5152+56 by decide,sumN_add,lay6820block92]
  rw [show (5152:ℕ)=5096+56 by decide,sumN_add,lay6820block91]
  rw [show (5096:ℕ)=5040+56 by decide,sumN_add,lay6820block90]
  rw [show (5040:ℕ)=4984+56 by decide,sumN_add,lay6820block89]
  rw [show (4984:ℕ)=4928+56 by decide,sumN_add,lay6820block88]
  rw [show (4928:ℕ)=4872+56 by decide,sumN_add,lay6820block87]
  rw [show (4872:ℕ)=4816+56 by decide,sumN_add,lay6820block86]
  rw [show (4816:ℕ)=4760+56 by decide,sumN_add,lay6820block85]
  rw [show (4760:ℕ)=4704+56 by decide,sumN_add,lay6820block84]
  rw [show (4704:ℕ)=4648+56 by decide,sumN_add,lay6820block83]
  rw [show (4648:ℕ)=4592+56 by decide,sumN_add,lay6820block82]
  rw [show (4592:ℕ)=4536+56 by decide,sumN_add,lay6820block81]
  rw [show (4536:ℕ)=4480+56 by decide,sumN_add,lay6820block80]
  rw [show (4480:ℕ)=4424+56 by decide,sumN_add,lay6820block79]
  rw [show (4424:ℕ)=4368+56 by decide,sumN_add,lay6820block78]
  rw [show (4368:ℕ)=4312+56 by decide,sumN_add,lay6820block77]
  rw [show (4312:ℕ)=4256+56 by decide,sumN_add,lay6820block76]
  rw [show (4256:ℕ)=4200+56 by decide,sumN_add,lay6820block75]
  rw [show (4200:ℕ)=4144+56 by decide,sumN_add,lay6820block74]
  rw [show (4144:ℕ)=4088+56 by decide,sumN_add,lay6820block73]
  rw [show (4088:ℕ)=4032+56 by decide,sumN_add,lay6820block72]
  rw [show (4032:ℕ)=3976+56 by decide,sumN_add,lay6820block71]
  rw [show (3976:ℕ)=3920+56 by decide,sumN_add,lay6820block70]
  rw [show (3920:ℕ)=3864+56 by decide,sumN_add,lay6820block69]
  rw [show (3864:ℕ)=3808+56 by decide,sumN_add,lay6820block68]
  rw [show (3808:ℕ)=3752+56 by decide,sumN_add,lay6820block67]
  rw [show (3752:ℕ)=3696+56 by decide,sumN_add,lay6820block66]
  rw [show (3696:ℕ)=3640+56 by decide,sumN_add,lay6820block65]
  rw [show (3640:ℕ)=3584+56 by decide,sumN_add,lay6820block64]
  rw [show (3584:ℕ)=3528+56 by decide,sumN_add,lay6820block63]
  rw [show (3528:ℕ)=3472+56 by decide,sumN_add,lay6820block62]
  rw [show (3472:ℕ)=3416+56 by decide,sumN_add,lay6820block61]
  rw [show (3416:ℕ)=3360+56 by decide,sumN_add,lay6820block60]
  rw [show (3360:ℕ)=3304+56 by decide,sumN_add,lay6820block59]
  rw [show (3304:ℕ)=3248+56 by decide,sumN_add,lay6820block58]
  rw [show (3248:ℕ)=3192+56 by decide,sumN_add,lay6820block57]
  rw [show (3192:ℕ)=3136+56 by decide,sumN_add,lay6820block56]
  rw [show (3136:ℕ)=3080+56 by decide,sumN_add,lay6820block55]
  rw [show (3080:ℕ)=3024+56 by decide,sumN_add,lay6820block54]
  rw [show (3024:ℕ)=2968+56 by decide,sumN_add,lay6820block53]
  rw [show (2968:ℕ)=2912+56 by decide,sumN_add,lay6820block52]
  rw [show (2912:ℕ)=2856+56 by decide,sumN_add,lay6820block51]
  rw [show (2856:ℕ)=2800+56 by decide,sumN_add,lay6820block50]
  rw [show (2800:ℕ)=2744+56 by decide,sumN_add,lay6820block49]
  rw [show (2744:ℕ)=2688+56 by decide,sumN_add,lay6820block48]
  rw [show (2688:ℕ)=2632+56 by decide,sumN_add,lay6820block47]
  rw [show (2632:ℕ)=2576+56 by decide,sumN_add,lay6820block46]
  rw [show (2576:ℕ)=2520+56 by decide,sumN_add,lay6820block45]
  rw [show (2520:ℕ)=2464+56 by decide,sumN_add,lay6820block44]
  rw [show (2464:ℕ)=2408+56 by decide,sumN_add,lay6820block43]
  rw [show (2408:ℕ)=2352+56 by decide,sumN_add,lay6820block42]
  rw [show (2352:ℕ)=2296+56 by decide,sumN_add,lay6820block41]
  rw [show (2296:ℕ)=2240+56 by decide,sumN_add,lay6820block40]
  rw [show (2240:ℕ)=2184+56 by decide,sumN_add,lay6820block39]
  rw [show (2184:ℕ)=2128+56 by decide,sumN_add,lay6820block38]
  rw [show (2128:ℕ)=2072+56 by decide,sumN_add,lay6820block37]
  rw [show (2072:ℕ)=2016+56 by decide,sumN_add,lay6820block36]
  rw [show (2016:ℕ)=1960+56 by decide,sumN_add,lay6820block35]
  rw [show (1960:ℕ)=1904+56 by decide,sumN_add,lay6820block34]
  rw [show (1904:ℕ)=1848+56 by decide,sumN_add,lay6820block33]
  rw [show (1848:ℕ)=1792+56 by decide,sumN_add,lay6820block32]
  rw [show (1792:ℕ)=1736+56 by decide,sumN_add,lay6820block31]
  rw [show (1736:ℕ)=1680+56 by decide,sumN_add,lay6820block30]
  rw [show (1680:ℕ)=1624+56 by decide,sumN_add,lay6820block29]
  rw [show (1624:ℕ)=1568+56 by decide,sumN_add,lay6820block28]
  rw [show (1568:ℕ)=1512+56 by decide,sumN_add,lay6820block27]
  rw [show (1512:ℕ)=1456+56 by decide,sumN_add,lay6820block26]
  rw [show (1456:ℕ)=1400+56 by decide,sumN_add,lay6820block25]
  rw [show (1400:ℕ)=1344+56 by decide,sumN_add,lay6820block24]
  rw [show (1344:ℕ)=1288+56 by decide,sumN_add,lay6820block23]
  rw [show (1288:ℕ)=1232+56 by decide,sumN_add,lay6820block22]
  rw [show (1232:ℕ)=1176+56 by decide,sumN_add,lay6820block21]
  rw [show (1176:ℕ)=1120+56 by decide,sumN_add,lay6820block20]
  rw [show (1120:ℕ)=1064+56 by decide,sumN_add,lay6820block19]
  rw [show (1064:ℕ)=1008+56 by decide,sumN_add,lay6820block18]
  rw [show (1008:ℕ)=952+56 by decide,sumN_add,lay6820block17]
  rw [show (952:ℕ)=896+56 by decide,sumN_add,lay6820block16]
  rw [show (896:ℕ)=840+56 by decide,sumN_add,lay6820block15]
  rw [show (840:ℕ)=784+56 by decide,sumN_add,lay6820block14]
  rw [show (784:ℕ)=728+56 by decide,sumN_add,lay6820block13]
  rw [show (728:ℕ)=672+56 by decide,sumN_add,lay6820block12]
  rw [show (672:ℕ)=616+56 by decide,sumN_add,lay6820block11]
  rw [show (616:ℕ)=560+56 by decide,sumN_add,lay6820block10]
  rw [show (560:ℕ)=504+56 by decide,sumN_add,lay6820block9]
  rw [show (504:ℕ)=448+56 by decide,sumN_add,lay6820block8]
  rw [show (448:ℕ)=392+56 by decide,sumN_add,lay6820block7]
  rw [show (392:ℕ)=336+56 by decide,sumN_add,lay6820block6]
  rw [show (336:ℕ)=280+56 by decide,sumN_add,lay6820block5]
  rw [show (280:ℕ)=224+56 by decide,sumN_add,lay6820block4]
  rw [show (224:ℕ)=168+56 by decide,sumN_add,lay6820block3]
  rw [show (168:ℕ)=112+56 by decide,sumN_add,lay6820block2]
  rw [show (112:ℕ)=56+56 by decide,sumN_add,lay6820block1]
  rw [show (56:ℕ)=0+56 by decide,sumN_add,lay6820block0]
  rfl
end
end Koala6971.TrimBank
end
-- Layer6971LayerPairs
section
set_option Elab.async false
namespace Koala6971.LayerPairs
noncomputable section
open K1 K1_13
open K1_13_4 hiding firstCut secondCut mixedWeight CommonPair
open HeightContact
open scoped Polynomial BigOperators
def HasPair {Γ s} (P : PoleData Γ s) (h a b : ℕ) : Prop :=
  ∃ F G : GenericRow, Nonempty (Low6969Fat.CommonPair F G) ∧
    ∀ γ ∈ Γ, OrderAtHeight h F (inclConst (P.z γ)) (trajectory (extend (s γ))) a ∧
      OrderAtHeight h G (inclConst (P.z γ)) (trajectory (extend (s γ))) b
end
end Koala6971.LayerPairs
end
-- Layer6971HeightRay
section
section Merged_Layer6971HeightElim
set_option Elab.async false
set_option autoImplicit true
set_option Elab.async false
set_option Elab.async false
section
namespace Koala6971.HeightElim
open Low6969Fat (CommonPair)
open Koala6971.HeightContact
noncomputable section
open K1 K1_13 K1_13_4_5
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight MixedOrder PairOrders CommonPair
open scoped Polynomial BigOperators
def PairAt (h f g : ℕ) (F G : GenericRow) (z : GenericX) (y : Fin 3 → GenericX) : Prop :=
  OrderAtHeight h F z y f ∧ OrderAtHeight h G z y g
variable {cap first second : ℕ}
private theorem mixedWeight_posAt71 (positive : 0 < 3*cap) {a : SeedVar →₀ ℕ} (ha : a ≠ 0) : 0 < weightAt cap a := by
  by_contra! h
  change (3*cap) * a none + 48651 * a.some.degree ≤ 0 at h
  have hn : a none = 0 := by
    by_contra hn
    have := Nat.mul_pos positive (Nat.pos_of_ne_zero hn)
    omega
  have hd : a.some.degree = 0 := by omega
  have hs := (Finsupp.degree_eq_zero_iff _).mp hd
  apply ha
  ext i
  cases i with
  | none => simpa using hn
  | some i => simpa using DFunLike.congr_fun hs i
private theorem order_cancel_coeffAt71 (positive : 0 < 3*cap) (A B : GenericRow) (d : ℕ) (hA : A.coeff 0 ≠ 0)
    (hAB : ∀ a, weightAt cap a < d → (A * B).coeff a = 0) :
    ∀ a, weightAt cap a < d → B.coeff a = 0 := by
  classical
  suffices h : ∀ n a, weightAt cap a = n → n < d → B.coeff a = 0 by
    exact fun a ha => h _ a rfl ha
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a ha hd
    have hab := hAB a (ha.symm ▸ hd)
    rw [MvPolynomial.coeff_mul, Finset.sum_eq_single_of_mem (0, a) (by simp)] at hab
    · exact (mul_eq_zero.mp hab).resolve_left hA
    · intro b hb hbne
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hb
      have hb₁ : b.1 ≠ 0 := by
        intro hz
        apply hbne
        exact Prod.ext hz (by simpa [hz] using hs)
      have hw := weightAt_add cap b.1 b.2
      rw [hs, ha] at hw
      have hpos := mixedWeight_posAt71 positive hb₁
      rw [ih (weightAt cap b.2) (by omega) b.2 rfl (by omega), mul_zero]
private theorem translated_constAt71 (F : GenericRow) (z : GenericX) (y : Fin 3 → GenericX) :
    (translate (atPoint z y) F).coeff 0 = MvPolynomial.eval (atPoint z y) F := by
  let e : GenericRow →+* GenericX := MvPolynomial.eval (fun _ => 0)
  have he : e.comp (K1_13_4.translate (atPoint z y)) = MvPolynomial.eval (atPoint z y) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [e, K1_13_4.translate]
    · intro i
      simp [e, K1_13_4.translate]
  rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero']
  exact DFunLike.congr_fun he F
private theorem mixedOrder_cancelAt71 (positive : 0 < 3*cap) (A B : GenericRow) (z : GenericX) (y : Fin 3 → GenericX) (d : ℕ)
    (hA : MvPolynomial.eval (atPoint z y) A ≠ 0) (h : OrderAtHeight cap (A * B) z y d) :
    OrderAtHeight cap B z y d := by
  intro a ha
  by_contra! hlt
  refine (MvPolynomial.mem_support_iff.mp ha) (order_cancel_coeffAt71 positive
    (translate (atPoint z y) A) (translate (atPoint z y) B) d ?_ ?_ a hlt)
  · rwa [translated_constAt71]
  · intro b hb
    rw [← map_mul]
    by_contra hne
    exact (Nat.not_lt_of_ge (h b (MvPolynomial.mem_support_iff.mpr hne))) hb
open P3_6_4 (moving_lower total_prod index_prod eval_prod_factor_ne_zero)
theorem eliminate_commonAt71 (positive : 0 < 3*cap) (Γ : Finset K) (z : K → Geom) (S : K → (Polynomial Geom))
    (hzinj : Function.Injective z) {F G : GenericRow} (D : CommonPair F G)
    (hOrders : ∀ γ ∈ Γ, PairAt cap first second F G (inclConst (z γ)) (trajectory (S γ))) :
      ∃ (book : Finset K) (Q : Lower), book.card ≤ 59600 ∧ Q ≠ 0 ∧
        Q.totalDegree ≤ 682 ∧ lowerIndex Q ≤ 239 ∧
        ∀ γ ∈ Γ, γ ∉ book → MvPolynomial.eval (trajectory (S γ)) Q = 0 ∨
          PairAt cap first second D.left D.right (inclConst (z γ)) (trajectory (S γ)) := by
  classical
  have fix_ne (f : GenericRow) (hf : f ∈ D.fixed) : f ≠ 0 :=
    (D.fixed_kind f hf).1.ne_zero
  have mov_ne (f : GenericRow) (hf : f ∈ D.moving) : f ≠ 0 :=
    (D.moving_kind f hf).1.ne_zero
  have mov_total : (∑ f ∈ D.moving, jetTotal f) ≤ 7 := by
    simpa only [jetTotal, MvPolynomial.weightedTotalDegree_prod _ _ _ mov_ne]
      using D.moving_total
  have mov_index : (∑ f ∈ D.moving, jetIndex f) ≤ 2 := by
    simpa only [jetIndex, MvPolynomial.weightedTotalDegree_prod _ _ _ mov_ne]
      using D.moving_index
  have mov_seed : (∑ f ∈ D.moving, seedDegree f) ≤ 45 := by
    simpa only [seedDegree, MvPolynomial.degreeOf_prod_eq _ _ mov_ne] using D.moving_seed
  have seed_le (f : GenericRow) (hf : f ∈ D.moving) : seedDegree f ≤ 45 :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hf).trans mov_seed
  choose! q qn qt qi qe using
    (fun f hf => fixed_lower f (fix_ne f hf) (D.fixed_kind f hf).2.2)
  have exists_moving (f : GenericRow) (hf : f ∈ D.moving) :=
    moving_lower f (D.moving_kind f hf).1 (D.moving_kind f hf).2.1
      ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hf).trans (mov_total.trans (by decide)))
      (D.moving_kind f hf).2.2.1 (D.moving_kind f hf).2.2.2
  choose! r rn rt ri re using exists_moving
  let P : Lower := ∏ f ∈ D.fixed, q f
  let R : Lower := ∏ f ∈ D.moving, r f
  have Pn : P ≠ 0 := Finset.prod_ne_zero_iff.mpr qn
  have Rn : R ≠ 0 := Finset.prod_ne_zero_iff.mpr rn
  have Pt : P.totalDegree ≤ 52 := by
    change (∏ f ∈ D.fixed, q f).totalDegree ≤ 52
    rw [total_prod _ _ qn]
    calc
      _ = ∑ f ∈ D.fixed, jetTotal f := Finset.sum_congr rfl qt
      _ ≤ _ := by
        simpa only [jetTotal, MvPolynomial.weightedTotalDegree_prod _ _ _ fix_ne]
          using D.fixed_total
  have Pi : lowerIndex P ≤ 14 := by
    change lowerIndex (∏ f ∈ D.fixed, q f) ≤ 14
    rw [index_prod _ _ qn]
    calc
      _ = ∑ f ∈ D.fixed, jetIndex f := Finset.sum_congr rfl qi
      _ ≤ _ := by
        simpa only [jetIndex, MvPolynomial.weightedTotalDegree_prod _ _ _ fix_ne]
          using D.fixed_index
  have Rt : R.totalDegree ≤ 2 * 45 * 7 := by
    change (∏ f ∈ D.moving, r f).totalDegree ≤ 2 * 45 * 7
    rw [total_prod _ _ rn]
    calc
      _ ≤ ∑ f ∈ D.moving, (2 * 45) * jetTotal f :=
        Finset.sum_le_sum fun f hf => (rt f hf).trans
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (seed_le f hf)))
      _ ≤ _ := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ mov_total
  have Ri : lowerIndex R ≤ (2 * 2 + 1) * 45 := by
    change lowerIndex (∏ f ∈ D.moving, r f) ≤ (2 * 2 + 1) * 45
    rw [index_prod _ _ rn]
    calc
      _ ≤ ∑ f ∈ D.moving, ((2 * 45) * jetIndex f + seedDegree f) := by
        apply Finset.sum_le_sum
        intro f hf
        refine (ri f hf).trans ?_
        rw [Nat.add_mul, one_mul, Nat.mul_right_comm 2]
        exact Nat.add_le_add_right
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (seed_le f hf))) _
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have hh := Nat.mul_le_mul_left (2 * 45) mov_index
        omega
  let book := seedBook Γ z D.pure
  have hbook : book.card ≤ 59600 :=
    (count_seed_roots Γ z hzinj D.pure D.pure_ne).trans D.pure_degree
  refine ⟨book, P * R, hbook, mul_ne_zero Pn Rn, ?_, ?_, ?_⟩
  · simp only [← MvPolynomial.weightedTotalDegree_one] at Pt Rt ⊢
    rw [MvPolynomial.weightedTotalDegree_mul _ _ _ Pn Rn]
    exact (Nat.add_le_add Pt Rt).trans (show 52 + 2 * 45 * 7 ≤ 682 by decide)
  · simp only [lowerIndex_eq_weighted] at Pi Ri ⊢
    rw [MvPolynomial.weightedTotalDegree_mul _ _ _ Pn Rn]
    exact (Nat.add_le_add Pi Ri).trans (show 14 + (2 * 2 + 1) * 45 ≤ 239 by decide)
  · intro γ hγ hnot
    let a := inclConst (z γ)
    let y := trajectory (S γ)
    change MvPolynomial.eval y (P * R) = 0 ∨ PairAt cap first second D.left D.right a y
    by_cases hn : MvPolynomial.eval y (P * R) = 0
    · exact Or.inl hn
    rw [map_mul] at hn
    have hfixed (f : GenericRow) (hf : f ∈ D.fixed) :
        MvPolynomial.eval (atPoint a y) f ≠ 0 := by
      rw [qe f hf]
      exact eval_prod_factor_ne_zero (left_ne_zero_of_mul hn) hf
    have hmoving (f : GenericRow) (hf : f ∈ D.moving) :
        MvPolynomial.eval (atPoint a y) f ≠ 0 := by
      intro h0
      exact (eval_prod_factor_ne_zero (right_ne_zero_of_mul hn) hf) (re f hf _ _ h0)
    have hp : D.pure.eval a ≠ 0 := fun he => hnot (mem_seedBook.mpr ⟨hγ, he⟩)
    let A := pureSeed D.pure * (∏ f ∈ D.fixed, f ^ D.exponent f) *
      (∏ f ∈ D.moving, f ^ D.exponent f)
    have hA : MvPolynomial.eval (atPoint a y) A ≠ 0 := by
      simp only [A, map_mul, map_prod, map_pow, pure_eval]
      exact mul_ne_zero (mul_ne_zero hp (Finset.prod_ne_zero_iff.mpr
        fun f hf => pow_ne_zero _ (hfixed f hf))) (Finset.prod_ne_zero_iff.mpr
        fun f hf => pow_ne_zero _ (hmoving f hf))
    refine Or.inr ⟨mixedOrder_cancelAt71 positive A D.left a y _ hA ?_,
      mixedOrder_cancelAt71 positive A D.right a y _ hA ?_⟩
    · simpa only [A, ← D.left_eq] using (hOrders γ hγ).1
    · simpa only [A, ← D.right_eq] using (hOrders γ hγ).2
end
end Koala6971.HeightElim
end
end Merged_Layer6971HeightElim
set_option Elab.async false
section
namespace Koala6971.HeightRay
open Koala6971.HeightContact
open Koala6971.HeightElim
open Low6969Fat (seedResultant27)
noncomputable section
open K1_13 Polynomial
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight MixedOrder PairOrders CommonPair
open scoped BigOperators
set_option maxRecDepth 4000
private def rayAt20598 (v : Fin 3 → GenericX) : Lower →+* (Polynomial GenericX) :=
  MvPolynomial.eval₂Hom C (fun i => C (v i) * Polynomial.X)
private theorem ray_monomialAt20598 (v : Fin 3 → GenericX) (a : Fin 3 →₀ ℕ) (c : GenericX) :
    rayAt20598 v (MvPolynomial.monomial a c) =
      monomial a.degree (MvPolynomial.eval v (MvPolynomial.monomial a c)) := by
  rw [← C_mul_X_pow_eq_monomial]
  simp only [rayAt20598, MvPolynomial.eval₂Hom_monomial, MvPolynomial.eval_monomial, mul_pow,
    Finsupp.prod]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply, ← mul_assoc]
  simp only [map_mul, map_prod, map_pow]
private theorem ray_coeffAt20598 (v : Fin 3 → GenericX) (Q : Lower) (j : ℕ) :
    (rayAt20598 v Q).coeff j = MvPolynomial.eval v (MvPolynomial.homogeneousComponent j Q) := by
  classical
  induction Q using MvPolynomial.induction_on' with
  | monomial a c =>
    rw [ray_monomialAt20598, coeff_monomial,
      MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_monomial c rfl)]
    by_cases h : a.degree = j
    · simp [h]
    · simp [h, Ne.symm h]
  | add Q R hQ hR =>
    rw [map_add, coeff_add, hQ, hR, map_add, map_add]
private theorem line_translationAt20598 (F : GenericRow) (z : GenericX) (y v : Fin 3 → GenericX) :
    ((asSeedPoly F).map ((rayAt20598 v).comp (K1_13_4.translate y))).comp (Polynomial.X + C (C z)) =
      (asSeedPoly (K1_13_4.translate (atPoint z y) F)).map (rayAt20598 v) := by
  let e := (MvPolynomial.optionEquivLeft GenericX (Fin 3)).toRingHom
  let left := (compRingHom (Polynomial.X + C (C z))).comp ((mapRingHom ((rayAt20598 v).comp (K1_13_4.translate y))).comp e)
  let right := (mapRingHom (rayAt20598 v)).comp (e.comp (K1_13_4.translate (atPoint z y)))
  have he : left = right := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [left, right, e, K1_13_4.translate, rayAt20598]
    · intro i
      cases i <;>
        simp [left, right, e, K1_13_4.translate, rayAt20598, atPoint]
  exact DFunLike.congr_fun he F
private theorem line_orderAt20598 (cap : ℕ) (F : GenericRow) (z : GenericX) (y v : Fin 3 → GenericX)
    (d : ℕ) (hF : OrderAtHeight cap F z y d) :
    ∀ i j, (3*cap) * i + 48651 * j < d →
      ((((asSeedPoly F).map ((rayAt20598 v).comp (K1_13_4.translate y))).taylor (C z)).coeff i).coeff j = 0 := by
  intro i j h
  change ((((asSeedPoly F).map ((rayAt20598 v).comp (K1_13_4.translate y))).comp
    (Polynomial.X + C (C z))).coeff i).coeff j = 0
  rw [line_translationAt20598, coeff_map, ray_coeffAt20598]
  suffices hc : MvPolynomial.homogeneousComponent j
      ((asSeedPoly (K1_13_4.translate (atPoint z y) F)).coeff i) = 0 by
    rw [hc, map_zero]
  apply MvPolynomial.homogeneousComponent_eq_zero'
  intro a ha hj
  have hmem : a.optionElim i ∈ (K1_13_4.translate (atPoint z y) F).support := by
    rw [← MvPolynomial.mem_support_coeff_optionEquivLeft]
    exact ha
  have hb := hF _ hmem
  have hweight : weightAt cap (a.optionElim i) = (3*cap) * i + 48651 * j := by
    change (3*cap) * a.optionElim i none + 48651 * (a.optionElim i).some.degree = _
    rw [Finsupp.optionElim_apply_none, Finsupp.some_optionElim, hj]
  rw [hweight] at hb
  exact (Nat.not_lt_of_ge hb) h
private theorem order_of_raysAt20598 (Q : Lower) (y : Fin 3 → GenericX) (d : ℕ)
    (h : ∀ v, Polynomial.X ^ d ∣ rayAt20598 v (K1_13_4.translate y Q)) :
    LowerOrder Q y d := by
  let _ : Infinite GenericX := Infinite.of_injective inclConst inclConst.injective
  intro a ha
  change d ≤ a.degree
  by_contra! ha'
  have hm : MvPolynomial.homogeneousComponent a.degree (K1_13_4.translate y Q) = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [map_zero, ← ray_coeffAt20598]
    exact (X_pow_dvd_iff (n := d) (f := rayAt20598 v (K1_13_4.translate y Q))).mp (h v) a.degree ha'
  have hc := congrArg (fun P : Lower => P.coeff a) hm
  simp [MvPolynomial.coeff_homogeneousComponent] at hc
  exact (MvPolynomial.mem_support_iff.mp ha) hc
private theorem line_resultantAt20598 (F G : GenericRow) (y v : Fin 3 → GenericX) :
    resultant ((asSeedPoly F).map ((rayAt20598 v).comp (K1_13_4.translate y)))
      ((asSeedPoly G).map ((rayAt20598 v).comp (K1_13_4.translate y))) 24400 35200 =
        rayAt20598 v (K1_13_4.translate y (seedResultant27 F G)) := by
  unfold seedResultant27
  rw [resultant_map_map, RingHom.comp_apply]
def DeterminantBound (h a b D : ℕ) : Prop :=
  ∀ F G : Polynomial (Polynomial GenericX),
    (∀ i l : ℕ, (3*h)*i+48651*l<a → (F.coeff i).coeff l=0) →
    (∀ i l : ℕ, (3*h)*i+48651*l<b → (G.coeff i).coeff l=0) →
    (Polynomial.X : Polynomial GenericX)^D ∣ resultant F G 24400 35200
theorem resultant_orderAt20598 {cap a b D : ℕ} (bound : DeterminantBound cap a b D) (F G : GenericRow) (z : GenericX)
    (y : Fin 3 → GenericX) (hF : (asSeedPoly F).natDegree ≤ 24400)
    (hG : (asSeedPoly G).natDegree ≤ 35200) (h : PairAt cap a b F G z y) :
    LowerOrder (seedResultant27 F G) y D := by
  apply order_of_raysAt20598
  intro v
  rw [← line_resultantAt20598 F G y v]
  rw [← P3_6_4.resultant_taylor_formal _ _ (C z) (natDegree_map_le.trans hF) (natDegree_map_le.trans hG)]
  exact bound _ _ (line_orderAt20598 cap F z y v _ h.1) (line_orderAt20598 cap G z y v _ h.2)
end
end Koala6971.HeightRay
end
end
-- Layer6971Tropical
section
set_option Elab.async false
namespace Koala6971.DiscreteResultant
open Polynomial
open scoped BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
def slopeValue (u v c i : ℕ) := (c + v - 1 - u*i)/v
def volumePrefix (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => volumePrefix v n + v n
theorem prefix_fin (v : ℕ → ℕ) (n : ℕ) :
    volumePrefix v n = ∑ i ∈ Finset.range n, v i := by
  induction n with
  | zero => simp [volumePrefix]
  | succ n ih => rw [volumePrefix, ih, Finset.sum_range_succ]
theorem sum_trim (v : ℕ → ℕ) (n k cap : ℕ) (hk : k≤n)
    (hv : ∀ (i : ℕ), k ≤ i → v i = 0) (value : volumePrefix v k = cap) :
    (∑ i : Fin n, v i.val) = cap := by
  rw [Fin.sum_univ_eq_sum_range, ← value, prefix_fin]
  symm
  apply Finset.sum_subset (Finset.range_mono hk)
  intro i _ hi
  exact hv i (by simpa using hi)
theorem determinant {R : Type*} [CommRing R] {N D : ℕ}
    (M : Matrix (Fin N) (Fin N) (Polynomial R)) (r c : Fin N → ℕ)
    (hm : ∀ i j, (Polynomial.X : Polynomial R)^(r i-c j) ∣ M i j)
    (hb : (∑ i, c i) + D ≤ ∑ i, r i) :
    (Polynomial.X : Polynomial R)^D ∣ M.det := by
  classical
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  let a (j : Fin N) := r (σ j)-c j
  have hp : (Polynomial.X : Polynomial R)^(∑ j, a j) ∣ ∏ j, M (σ j) j := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun j _ => hm (σ j) j)
  have hs : (∑ i, r i) ≤ (∑ j, c j) + ∑ j, a j := by
    rw [← Equiv.sum_comp σ r, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    dsimp [a]
    omega
  exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (show D ≤ ∑ j, a j by omega)).trans hp) _
end Koala6971.DiscreteResultant
end
-- Layer6971LayerFamilies
section
set_option Elab.async false
namespace Koala6971.LayerFamilies
noncomputable section
open K1 K1_13
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight MixedOrder PairOrders CommonPair
open Low6969Fat (FatEquations seedResultant27 padded27)
open HeightContact
open P0_9_4 (clear_denominators)
open P3_6_4 (eval_cleared order_cleared)
open scoped Polynomial BigOperators
private theorem order_pad {cap d : ℕ} {F : GenericRow} {z : GenericX} {y : Fin 3 → GenericX}
    (a : Polynomial Geom) (h : OrderAtHeight cap F z y d) : OrderAtHeight cap (pad F a) z y d := by
  classical
  intro m hm
  rw [pad, map_mul] at hm
  obtain ⟨u, hu, v, _, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
  exact (h u hu).trans (by rw [weightAt_add]; exact Nat.le_add_right _ _)
def Equations {Γ s} (P : PoleData Γ s) (order : ℕ) : Prop :=
  ∃ (book : Finset K) (E : Low6969Fat.FatEquations), book.card ≤ 59600 ∧ ∀ γ ∈ Γ, γ ∉ book →
    atJet E.common (extend (s γ)) = 0 ∨ OrderAt E.residual (extend (s γ)) order
theorem from_pair {Γ s} (P : PoleData Γ s) {cap f g order : ℕ} (positive : 0 < 3 * cap)
    (pair : LayerPairs.HasPair P cap f g) (bound : HeightRay.DeterminantBound cap f g order) :
    Equations P order := by
  obtain ⟨F, G, ⟨D⟩, hOrders⟩ := pair
  obtain ⟨book, Q, hcard, hQ, htQ, hiQ, hcover⟩ :=
    HeightElim.eliminate_commonAt71 positive Γ P.z (fun γ => extend (s γ)) P.injective D hOrders
  obtain ⟨J⟩ := padded27 D.left_ne D.right_ne D.proper D.left_caps D.right_caps
  let R := seedResultant27 (pad D.left J.a) (pad D.right J.b)
  obtain ⟨_, Q', _, suppQ, mapQ⟩ := clear_denominators Q
  obtain ⟨_, R', _, suppR, mapR⟩ := clear_denominators R
  have neQ : Q' ≠ 0 := by
    intro h
    rw [h, MvPolynomial.support_zero, eq_comm, MvPolynomial.support_eq_empty] at suppQ
    exact hQ suppQ
  have neR : R' ≠ 0 := by
    intro h
    rw [h, MvPolynomial.support_zero, eq_comm, MvPolynomial.support_eq_empty] at suppR
    exact J.nonzero suppR
  have totalQ : Q'.totalDegree ≤ 682 := by
    simpa only [MvPolynomial.totalDegree, suppQ] using htQ
  have indexQ : indexDegree Q' ≤ 239 := by
    simpa only [K1_13.indexDegree, lowerIndex, suppQ] using hiQ
  have totalR : R'.totalDegree ≤ 405380800 := by
    have htR : R.totalDegree ≤ 405380800 := J.total
    simpa only [MvPolynomial.totalDegree, suppR] using htR
  have indexR : indexDegree R' ≤ 137080000 := by
    have hiR : lowerIndex R ≤ 137080000 := J.index
    simpa only [K1_13.indexDegree, lowerIndex, suppR] using hiR
  refine ⟨book, ⟨Q', R', neQ, neR, totalQ, indexQ, totalR, indexR⟩, hcard, ?_⟩
  intro γ hγ hb
  rcases hcover γ hγ hb with he | ho
  · exact Or.inl (eval_cleared mapQ _ he)
  · refine Or.inr (order_cleared mapR _ ?_)
    have hres : LowerOrder R (trajectory (extend (s γ))) order :=
      HeightRay.resultant_orderAt20598 bound (pad D.left J.a) (pad D.right J.b) (inclConst (P.z γ)) _
        J.degree_left.le J.degree_right.le ⟨order_pad J.a ho.1, order_pad J.b ho.2⟩
    exact hres
end
end Koala6971.LayerFamilies
end
