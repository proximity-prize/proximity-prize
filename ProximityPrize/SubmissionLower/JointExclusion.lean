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
def cutMode (i:ℕ) : ℕ := if i=4 then 36733439024907025 else if i=1 then 35755207017692305 else if i=2 then 34642300514428945 else 34245151153711825
private theorem floorMode (i:ℕ) : 34231022932944145 ≤ cutMode i := by
  unfold cutMode; split_ifs <;> decide
structure Profile where
  height : ℕ
  cut : ℕ
  rank : ℕ
  allow : ℕ
  tight : allow = 0 → (3*height)*40051156186500625 < rank
  positive : 0 < 3*height
  top : (3*height)*cutMode allow < rank
  fixB : 48651*(14201*21445461275685) < rank*61
  fixJ : 48651*(14201*6053692758425) < rank*18
  moveB : (3*height)*(14201*21445461275685) < rank*9
  moveJ : (3*height)*(14201*6053692758425) < rank*3
  moveS : (3*height)*757508605126164100 < rank*46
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
    (hs : seedDegree F ≤ 14200) : seedDegree (mixedHasse a F) ≤ 14200 := by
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
open Low6969FatQuotient (jointSlots joint_rank top_axes)

def mixedCost (b j u n : ℕ) :=
  jointSlots (n*j/2) (min 4520 (n*b)) (n*u)

private theorem mixed_bound {Γ s} {w : I → K} {P : PoleData Γ s}
    {L : ResidueChart P} {r : ℕ → ℕ} {D : GenericRow} (hD : D ≠ 0)
    (hr : cfg.rank ≤ ∑ t ∈ Finset.range (cfg.cut + 1), r t)
    (hb : ∀ t ≤ cfg.cut, ∃ v : Fin (r t) → GenericRow,
      LinearIndependent GenericX v ∧ ∀ i, v i ∈ layerSpan w P L t)
    (hdvd : ∀ t ≤ cfg.cut, layerSpan w P L t ≤ multiples (D ^ layerPower cfg (3*cfg.height) t))
    (b j u : ℕ) (hp : 0 < u)
    (hB : 2*b+j ≤ 2*jetTotal D) (hJ : j ≤ jetIndex D) (hU : u ≤ seedDegree D) :
    cutMode cfg.allow < ∑ k ∈ Finset.range ((if j = 2 then 1150 else 14200/u)), mixedCost b j u (1+k) := by
  have cmp (t : ℕ) (ht : t ≤ cfg.cut) :
      r t ≤ mixedCost b j u (1 + (cfg.cut-t)/(3*cfg.height)) := by
    let n := layerPower cfg (3*cfg.height) t
    change r t ≤ jointSlots (n*j/2) (min 4520 (n*b)) (n*u)
    refine joint_rank (n := n) hD (hb t ht) (hdvd t ht) ?_ ?_ (Nat.mul_le_mul_left n hU) (min_le_left _ _)
    · have hbn := Nat.mul_le_mul_left n hB
      have hh : 2*(n*b) + n*j ≤ 2*(n*jetTotal D) := by
        simpa only [Nat.mul_add, Nat.mul_left_comm n 2] using hbn
      dsimp only [n] at *
      omega
    · have hh := Nat.mul_le_mul_left n hJ
      dsimp only [n] at *
      omega
  have ht (k : ℕ) (hk : (if j = 2 then 1150 else 14200/u) ≤ k) : mixedCost b j u (1+k) = 0 := by
    by_cases hj : j = 2
    · simp [hj] at hk
      simp [mixedCost,jointSlots,hj,show 1151-(1+k) = 0 by omega]
    simp [hj] at hk
    have H := (Nat.div_lt_iff_lt_mul hp).mp (show 14200/u < 1+k by omega)
    simp [mixedCost, jointSlots, show 14201-(1+k)*u = 0 by omega]
  have fit := cutoff_sum_le (W := cfg.cut) (n := (if j = 2 then 1150 else 14200/u)) cfg.positive
    r (fun k => mixedCost b j u (1+k)) cmp ht
  exact Nat.lt_of_mul_lt_mul_left (cfg.top.trans_le (hr.trans fit))


set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem topSum :
    (∑ k ∈ Finset.range 1150, mixedCost 0 2 1 (1+k)) ≤ 40051156186500625 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem test_4_0 :
    (∑ k ∈ Finset.range (14200/35), mixedCost 4 0 35 (1+k)) ≤ 34231022932944145 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem test_5_0 :
    (∑ k ∈ Finset.range (14200/28), mixedCost 5 0 28 (1+k)) ≤ 34231022932944145 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem test_6_0 :
    (∑ k ∈ Finset.range (14200/23), mixedCost 6 0 23 (1+k)) ≤ 34231022932944145 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem test_7_0 :
    (∑ k ∈ Finset.range (14200/20), mixedCost 7 0 20 (1+k)) ≤ 34231022932944145 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem test_8_0 :
    (∑ k ∈ Finset.range (14200/18), mixedCost 8 0 18 (1+k)) ≤ 34231022932944145 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem test_0_1 :
    (∑ k ∈ Finset.range (14200/30), mixedCost 0 1 30 (1+k)) ≤ 34231022932944145 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem test_0_2 :
    (∑ k ∈ Finset.range 1150, mixedCost 0 2 18 (1+k)) ≤ 34231022932944145 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel


set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem top_0_5 :
    (∑ k ∈ Finset.range 1150, mixedCost 0 2 5 (1+k)) ≤ 36733439024907025 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem top_0_7 :
    (∑ k ∈ Finset.range 1150, mixedCost 0 2 7 (1+k)) ≤ 35074580444110225 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem top_0_8 :
    (∑ k ∈ Finset.range 1150, mixedCost 0 2 8 (1+k)) ≤ 34245151153711825 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem top_0_9 :
    (∑ k ∈ Finset.range 1150, mixedCost 0 2 9 (1+k)) ≤ 33415721863313425 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem top_1_3 :
    (∑ k ∈ Finset.range 1150, mixedCost 1 2 3 (1+k)) ≤ 36517299060066385 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem top_1_4 :
    (∑ k ∈ Finset.range 1150, mixedCost 1 2 4 (1+k)) ≤ 35755207017692305 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem top_1_5 :
    (∑ k ∈ Finset.range 1150, mixedCost 1 2 5 (1+k)) ≤ 34993114975318225 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem top_1_6 :
    (∑ k ∈ Finset.range 1150, mixedCost 1 2 6 (1+k)) ≤ 34231022932944145 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem top_2_2 :
    (∑ k ∈ Finset.range 1150, mixedCost 2 2 2 (1+k)) ≤ 35337055308778705 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem top_2_3 :
    (∑ k ∈ Finset.range 1150, mixedCost 2 2 3 (1+k)) ≤ 34642300514428945 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem top_2_4 :
    (∑ k ∈ Finset.range 1150, mixedCost 2 2 4 (1+k)) ≤ 33947545720079185 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem top_3_1 :
    (∑ k ∈ Finset.range 1150, mixedCost 3 2 1 (1+k)) ≤ 34022137061442385 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

private theorem mixed_exclusion (strict : cfg.allow = 0) {Γ s} {w : I → K} {P : PoleData Γ s}
    {L : ResidueChart P} {r : ℕ → ℕ} {A : Finset GenericRow} (hA : FactorsFor true A)
    (hr : cfg.rank ≤ ∑ t ∈ Finset.range (cfg.cut + 1), r t)
    (hb : ∀ t ≤ cfg.cut, ∃ v : Fin (r t) → GenericRow,
      LinearIndependent GenericX v ∧ ∀ i, v i ∈ layerSpan w P L t)
    (hdvd : ∀ t ≤ cfg.cut,
      layerSpan w P L t ≤ multiples (factorProduct A ^ layerPower cfg (3*cfg.height) t)) :
    ∀ f ∈ A, f.degreeOf (some 2) = 0 := by
  classical
  let v : SeedVar → ℕ := Pi.single (some 2) 1
  have hzero : (factorProduct A).weightedTotalDegree v = 0 := by
    by_contra hn
    have hp : 0 < seedDegree (factorProduct A) := by
      obtain ⟨f,hf⟩ : A.Nonempty := by
        by_contra hem
        rw [Finset.not_nonempty_iff_eq_empty.mp hem] at hn
        simp [factorProduct, MvPolynomial.weightedTotalDegree] at hn
      have hfd : f ∣ factorProduct A := Finset.dvd_prod_of_mem id hf
      have hh : 0 < seedDegree f := hA.seed f hf
      exact hh.trans_le (by simpa only [seedDegree, MvPolynomial.weightedTotalDegree_piSingle]
        using MvPolynomial.weightedTotalDegree_le_of_dvd (Pi.single (none : SeedVar) 1) hfd (product_ne_zero hA))
    obtain ⟨ht,hj⟩ := top_axes (product_ne_zero hA)
      (by simpa only [v, MvPolynomial.weightedTotalDegree_piSingle] using Nat.pos_of_ne_zero hn)
    have cmp (t : ℕ) (he : t ≤ cfg.cut) :
        r t ≤ mixedCost 0 2 1 (1 + (cfg.cut-t)/(3*cfg.height)) := by
      let n := layerPower cfg (3*cfg.height) t
      change r t ≤ jointSlots (n * 2 / 2) (min 4520 (n * 0)) (n * 1)
      refine joint_rank (n := n) (product_ne_zero hA) (hb t he) (hdvd t he) ?_ ?_
        (Nat.mul_le_mul_left n hp) (min_le_left _ _)
      · have := Nat.mul_le_mul_left n ht
        dsimp only [n] at *
        omega
      · have := Nat.mul_le_mul_left n hj
        dsimp only [n] at *
        omega
    have fit := cutoff_sum_le (W := cfg.cut) (n := 1150) cfg.positive
      r (fun k => mixedCost 0 2 1 (1+k)) cmp (fun k hk => by
        simp [mixedCost,jointSlots,show 1151 - (1+k) = 0 by omega])
    exact (not_le_of_gt (cfg.tight strict)) (hr.trans (fit.trans (Nat.mul_le_mul_left _ topSum)))
  intro f hf
  have hfd : f ∣ factorProduct A := Finset.dvd_prod_of_mem id hf
  have h := (MvPolynomial.weightedTotalDegree_le_of_dvd v hfd (product_ne_zero hA)).trans_eq hzero
  simpa only [v, MvPolynomial.weightedTotalDegree_piSingle, Nat.le_zero] using h

private theorem product_bounds {Γ s} {w : I → K} {P : PoleData Γ s}
    {L : ResidueChart P} {r : ℕ → ℕ} {A : Finset GenericRow} (hA : FactorsFor true A)
    (hr : cfg.rank ≤ ∑ t ∈ Finset.range (cfg.cut + 1), r t)
    (hb : ∀ t ≤ cfg.cut, ∃ v : Fin (r t) → GenericRow,
      LinearIndependent GenericX v ∧ ∀ i, v i ∈ layerSpan w P L t)
    (hdvd : ∀ t ≤ cfg.cut,
      layerSpan w P L t ≤ multiples (factorProduct A ^ layerPower cfg (3*cfg.height) t))
    (ht : jetTotal (factorProduct A) < 9) (hj : jetIndex (factorProduct A) < 3)
    (hs : seedDegree (factorProduct A) < 46) :
    jetTotal (factorProduct A) * seedDegree (factorProduct A) ≤ 136 ∧
    (2 * jetIndex (factorProduct A) + 1) * seedDegree (factorProduct A) ≤ 87 := by
  classical
  let D := factorProduct A
  have hm := mixed_bound cfg (product_ne_zero hA) hr hb hdvd
  have pos (hu : 0 < seedDegree D) : 1 ≤ jetTotal D := by
    obtain ⟨f,hf⟩ : A.Nonempty := by
      by_contra hem
      rw [show D = (1:GenericRow) by simp [D,factorProduct,Finset.not_nonempty_iff_eq_empty.mp hem]] at hu
      simp [seedDegree] at hu
    have hfd : f ∣ D := Finset.dvd_prod_of_mem id hf
    exact (hA.jets f hf).trans_le (MvPolynomial.weightedTotalDegree_le_of_dvd _ hfd (product_ne_zero hA))
  change jetTotal D * seedDegree D ≤ 136 ∧ (2 * jetIndex D + 1) * seedDegree D ≤ 87
  change jetTotal D < 9 at ht
  change jetIndex D < 3 at hj
  change seedDegree D < 46 at hs
  constructor
  · interval_cases h : jetTotal D
    all_goals first | omega | by_contra! hbad
    · exact (not_lt_of_ge (test_4_0.trans (floorMode _))) (hm 4 0 35 (by decide)
        (by decide) (by omega)
        (by change 35 ≤ seedDegree D; omega))
    · exact (not_lt_of_ge (test_5_0.trans (floorMode _))) (hm 5 0 28 (by decide)
        (by decide) (by omega)
        (by change 28 ≤ seedDegree D; omega))
    · exact (not_lt_of_ge (test_6_0.trans (floorMode _))) (hm 6 0 23 (by decide)
        (by decide) (by omega)
        (by change 23 ≤ seedDegree D; omega))
    · exact (not_lt_of_ge (test_7_0.trans (floorMode _))) (hm 7 0 20 (by decide)
        (by decide) (by omega)
        (by change 20 ≤ seedDegree D; omega))
    · exact (not_lt_of_ge (test_8_0.trans (floorMode _))) (hm 8 0 18 (by decide)
        (by decide) (by omega)
        (by change 18 ≤ seedDegree D; omega))
  · interval_cases h : jetIndex D
    all_goals first | omega | by_contra! hbad
    · have hpos := pos (by omega)
      exact (not_lt_of_ge (test_0_1.trans (floorMode _))) (hm 0 1 30 (by decide)
        (by change 2*0+1 ≤ 2*jetTotal D; omega)
        (by decide)
        (by change 30 ≤ seedDegree D; omega))
    · have hpos := pos (by omega)
      exact (not_lt_of_ge (test_0_2.trans (floorMode _))) (hm 0 2 18 (by decide)
        (by change 2*0+2 ≤ 2*jetTotal D; omega)
        (by decide)
        (by change 18 ≤ seedDegree D; omega))
private theorem total_room :
    (∑ x ∈ Low6969FatQuotient.axisBox,
      (6820 - Low6969FatQuotient.axisWeight Low6969FatQuotient.totalAxis x)) =
      14201 * 21445461275685 := by
  rw [Low6969FatQuotient.sum_axisBox]
  simp only [Low6969FatQuotient.total_axisWeight, R6970FatMoments2297.with_seed,
    R6970FatMoments2297.total_room]
private theorem index_room :
    (∑ x ∈ Low6969FatQuotient.axisBox,
      (2300 - Low6969FatQuotient.axisWeight Low6969FatQuotient.indexAxis x)) =
      14201 * 6053692758425 := by
  rw [Low6969FatQuotient.sum_axisBox]
  simp only [Low6969FatQuotient.index_axisWeight, R6970FatMoments2297.with_seed,
    R6970FatMoments2297.index_room]
private theorem seed_room :
    (∑ x ∈ Low6969FatQuotient.axisBox,
      (14200 - Low6969FatQuotient.axisWeight Low6969FatQuotient.seedAxis x)) =
      757508605126164100 := by
  rw [Low6969FatQuotient.sum_axisBox]
  simpa only [Low6969FatQuotient.seed_axisWeight, R6970FatMoments.sumJets]
    using R6970FatMoments2297.seed_room
theorem select (w : I → K) (Γ : Finset K) (s : K → Polynomial K)
    (P : PoleData Γ s) (L : ResidueChart P) (F : PhysicalRow) (hF : F ≠ 0)
    (hFCaps : Caps27 firstBox F) (hRank : HasRank27 w P L secondBox cfg.cut cfg.rank) :
    ∃ G, G ∈ filteredRows w P L cfg.height cfg.cut ∧ Nonempty (Low6969Fat.CommonPair (toGeneric F) (toGeneric G) cfg.allow) := by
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
      R.weightedTotalDegree Low6969FatQuotient.seedAxis ≤ 14200 := by
    rw [Low6969FatQuotient.seedAxis, MvPolynomial.weightedTotalDegree_piSingle]
    exact h.2
  refine ⟨G, hG, factor_pair27 cfg.allow _ _ (toGeneric_ne_zero hF) (toGeneric_ne_zero hGne)
    (toGeneric_caps27 hFCaps) (necessary_caps cfg hG) ?_ ?_⟩
  · intro A hA hcomm
    have hbt := hbound false A hA hcomm _ _ hbcap
    have hji := hbound false A hA hcomm _ _ hjcap
    rw [total_room] at hbt
    rw [index_room] at hji
    change cfg.rank * jetTotal (factorProduct A) ≤ 48651 * (14201 * 21445461275685) at hbt
    change cfg.rank * jetIndex (factorProduct A) ≤ 48651 * (14201 * 6053692758425) at hji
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
    change cfg.rank * jetTotal (factorProduct A) ≤ (3*cfg.height) * (14201 * 21445461275685) at hbt
    change cfg.rank * jetIndex (factorProduct A) ≤ (3*cfg.height) * (14201 * 6053692758425) at hji
    change cfg.rank * seedDegree (factorProduct A) ≤ (3*cfg.height) * 757508605126164100 at hse
    have ht := Nat.lt_of_mul_lt_mul_left (hbt.trans_lt cfg.moveB)
    have hj := Nat.lt_of_mul_lt_mul_left (hji.trans_lt cfg.moveJ)
    have hs := Nat.lt_of_mul_lt_mul_left (hse.trans_lt cfg.moveS)
    obtain ⟨hbt',hji'⟩ := product_bounds cfg hA hr hb (hdiv true A hA hcomm) ht hj hs
    refine ⟨by omega,by omega,by omega,hbt',hji',?_⟩
    by_cases hmode : cfg.allow = 0
    · exact Or.inl (mixed_exclusion cfg hmode hA hr hb (hdiv true A hA hcomm))
    by_cases hlow : ∀ f ∈ A, f.degreeOf (some 2) = 0
    · exact Or.inl hlow
    push Not at hlow
    obtain ⟨f,hf,hpos⟩ := hlow
    let prodD := factorProduct A
    have hZ : prodD ≠ 0 := product_ne_zero hA
    have hfd : f ∣ prodD := Finset.dvd_prod_of_mem id hf
    have ddeg (i:SeedVar) : f.degreeOf i ≤ prodD.degreeOf i := by
      simpa only [MvPolynomial.weightedTotalDegree_piSingle] using
        (MvPolynomial.weightedTotalDegree_le_of_dvd (Pi.single i 1) hfd hZ)
    have hx : 0 < prodD.degreeOf (some 2) := (Nat.pos_of_ne_zero hpos).trans_le (ddeg _)
    obtain ⟨zt,zj⟩ := top_axes hZ hx
    have zp : 0 < seedDegree prodD := (show 0 < seedDegree f from hA.seed f hf).trans_le (ddeg _)
    have cmp := mixed_bound cfg hZ hr hb (hdiv true A hA hcomm)
    have stop (b u : ℕ) (hp:0<u)
        (ch : (∑ k ∈ Finset.range 1150,mixedCost b 2 u (1+k)) ≤ cutMode cfg.allow)
        (h: b+1 ≤ jetTotal prodD) : seedDegree prodD < u := by
      by_contra! hbad
      exact (not_lt_of_ge ch) (cmp b 2 u hp (by omega) zj hbad)
    refine Or.inr ⟨by omega,?_⟩
    change jetTotal prodD ≤ 3 ∧ seedDegree prodD ≤ Low6969Fat.topSeed cfg.allow ∧
      (jetTotal prodD * seedDegree prodD ≤ Low6969Fat.topPay cfg.allow ∨
      (cfg.allow=2 ∧ jetTotal prodD=2 ∧ seedDegree prodD=5))
    have le : jetTotal prodD ≤ 3 := by
      by_contra! h
      exact (not_lt_of_ge zp) (stop 3 1 (by decide)
        (top_3_1.trans ((by decide : _ ≤ 34231022932944145).trans (floorMode _))) h)
    refine ⟨le,?_⟩
    unfold Low6969Fat.topPay Low6969Fat.topSeed
    split_ifs
    · have eq : cutMode cfg.allow = 36733439024907025 := by simp only [cutMode];split_ifs <;> first | rfl | omega
      have h0 := stop 0 5 (by decide) (by rw [eq]; exact top_0_5.trans (by decide))
      have h1 := stop 1 3 (by decide) (by rw [eq]; exact top_1_3.trans (by decide))
      have h2 := stop 2 2 (by decide) (by rw [eq]; exact top_2_2.trans (by decide))
      interval_cases h : jetTotal prodD <;> simp only [h,Nat.zero_mul,one_mul] at * <;> omega
    · have eq : cutMode cfg.allow = 35755207017692305 := by simp only [cutMode];split_ifs <;> first | rfl | omega
      have h0 := stop 0 7 (by decide) (by rw [eq]; exact top_0_7.trans (by decide))
      have h1 := stop 1 4 (by decide) (by rw [eq]; exact top_1_4.trans (by decide))
      have h2 := stop 2 2 (by decide) (by rw [eq]; exact top_2_2.trans (by decide))
      interval_cases h : jetTotal prodD <;> simp only [h,Nat.zero_mul,one_mul] at * <;> omega
    · have eq : cutMode cfg.allow = 34642300514428945 := by simp only [cutMode];split_ifs <;> first | rfl | omega
      have h0 := stop 0 8 (by decide) (by rw [eq]; exact top_0_8.trans (by decide))
      have h1 := stop 1 6 (by decide) (by rw [eq]; exact top_1_6.trans (by decide))
      have h2 := stop 2 3 (by decide) (by rw [eq]; exact top_2_3.trans (by decide))
      have hmode2 : cfg.allow = 2 := by omega
      refine ⟨by omega,?_⟩
      by_cases hjt : jetTotal prodD ≤ 1
      · exact Or.inl ((Nat.mul_le_mul hjt (show seedDegree prodD ≤ 8 by omega)).trans (by decide))
      by_cases hjt' : jetTotal prodD = 2
      · have hb := h1 (by omega)
        by_cases hd' : seedDegree prodD = 5
        · exact Or.inr ⟨hmode2,hjt',hd'⟩
        · exact Or.inl ((Nat.mul_le_mul (Nat.le_of_eq hjt') (show seedDegree prodD ≤ 4 by omega)).trans (by decide))
      have hb := h2 (by omega)
      exact Or.inl ((Nat.mul_le_mul le (show seedDegree prodD ≤ 2 by omega)).trans (by decide))
    · have eq : cutMode cfg.allow = 34245151153711825 := by simp only [cutMode];split_ifs <;> first | rfl | omega
      have h0 := stop 0 8 (by decide) (by rw [eq]; exact top_0_8.trans (by decide))
      have h1 := stop 1 6 (by decide) (by rw [eq]; exact top_1_6.trans (by decide))
      have h2 := stop 2 4 (by decide) (by rw [eq]; exact top_2_4.trans (by decide))
      interval_cases h : jetTotal prodD <;> simp only [h,Nat.zero_mul,one_mul] at * <;> omega
end
end Koala6971.HeightFactors
end
