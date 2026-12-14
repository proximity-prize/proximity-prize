import ProximityPrize.SubmissionLower.Transfer
import ProximityPrize.SubmissionLower.Seed6981Factors
import ProximityPrize.SubmissionLower.Seed6981Contact
import ProximityPrize.SubmissionLower.Z6969Pack0836

set_option Elab.async false
set_option autoImplicit true
namespace Koala6971.TightFactors
noncomputable section
open Koala6971.HeightContact
open K1 K1_13
open K1_13_4 hiding firstCut secondCut mixedWeight Necessary CommonPair
open scoped Polynomial BigOperators

structure Profile where
  height : ℕ
  cut : ℕ
  rank : ℕ
  positive : 0 < 3*height
  top : (3*height)*81631662976875000 < rank
  fixB : 48651*(28801*21445461275685) < rank*53
  fixJ : 48651*(28801*6053692758425) < rank*15
  moveB : (3*height)*(28801*21445461275685) < rank*8
  moveJ : (3*height)*(28801*6053692758425) < rank*3
  moveS : (3*height)*3115877346882302400 < rank*46

variable (cfg : Profile)
open K1_13_4_4_1 (Exponent polePower weight bank bankEval mem_bank kernel_le boundary below_boundary independent_generic)
open Seed6981FatFactors (seedSpace mem_seedSpace factor_pair27)
open Seed6981FatSlots (topSlots layerSpan layerSpan_caps count_layer capSpace27 mem_capSpace27 toGeneric_caps27)
open K1_13_4_4 (FactorsFor factorProduct mixedHasse_zero toGeneric_caps cutoff_sum_le multiples mem_multiples weighted_pow rowMap toGeneric_ne_zero mixedHasse_caps)
open K1_13_4_4_2 (line line_zero line_toGeneric transverse pow_dvd_of_coeff positive_jet_degree)
open Seed6981Fat (Caps27 HasRank27)
open Seed6981FatQuotient (axisBox axisWeight axis_rank)
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

open K1_13_4_4 (capSpace mem_capSpace)
def Tight {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P) (t n : ℕ) :=
  ∃ e : Fin n → PhysicalRow, LinearIndependent Geom e ∧
    ∀ i, Seed6981Fat.Source27 w P L secondBox t (e i) ∧ jetTotal (e i) ≤ 6789
def narrowSpan {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P) (t : ℕ) :=
  layerSpan w P L t ⊓ capSpace firstBox
private theorem small_caps {Γ s} {w : I → K} {P : PoleData Γ s} {L : ResidueChart P}
    {t : ℕ} {R : GenericRow} (h : R ∈ narrowSpan w P L t) :
    Gap82.Short.Caps27 Gap82.Short.secondBox R := by
  have hc : Caps firstBox R := mem_capSpace.mp h.2
  have hx : Caps27 secondBox R := layerSpan_caps h.1
  exact ⟨hc, hx.2⟩
private theorem caps_generic (F : PhysicalRow) :
    Caps firstBox (toGeneric F) ↔ Caps firstBox F := by
  have hs : (toGeneric F).support = F.support :=
    MvPolynomial.support_map_of_injective F (IsFractionRing.injective (Polynomial Geom) GenericX)
  simp only [Caps, jetTotal, jetIndex, seedDegree, MvPolynomial.weightedTotalDegree,
    MvPolynomial.degreeOf_eq_sup, hs]
private def bank27 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P) (t : ℕ) :
    Submodule Geom PhysicalRow := (bank w P L t ⊓ seedSpace) ⊓ ((capSpace firstBox).restrictScalars Geom).comap rowMap
private theorem mem_bank27 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (t : ℕ) (F : PhysicalRow) : F ∈ bank27 w P L t ↔ Seed6981Fat.Source27 w P L secondBox t F ∧ jetTotal F ≤ 6789 := by
  simp only [bank27, Submodule.mem_inf, mem_bank, mem_seedSpace, Submodule.mem_comap,
    Submodule.restrictScalars_mem, K1_13_4_4.rowMap_apply, mem_capSpace, caps_generic]
  constructor
  · rintro ⟨⟨hs,hd⟩,hc⟩
    exact ⟨⟨hs,hd⟩,hc.1⟩
  · rintro ⟨⟨hs,hd⟩,hc⟩
    exact ⟨⟨hs,hd⟩,hc,hs.1.2⟩
private instance finite27 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P) (t : ℕ) :
    Module.Finite Geom (bank27 w P L t) :=
  Submodule.finiteDimensional_of_le (le_trans inf_le_left inf_le_left : bank27 w P L t ≤ bank w P L t)
private def bankEval27 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P) (t : ℕ) :
    bank27 w P L t →ₗ[Geom] (K1_13_4_4_1.Exponent → Geom) :=
  (boundary P.H.natDegree t).comp (bank27 w P L t).subtype
private theorem kernel_le27 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P) (t : ℕ) :
    Module.finrank Geom (bankEval27 w P L (t + 1)).ker ≤
      Module.finrank Geom (bank27 w P L t) := by
  let f := (bank27 w P L (t + 1)).subtype.comp (bankEval27 w P L (t + 1)).ker.subtype
  have hm (F : (bankEval27 w P L (t + 1)).ker) : f F ∈ bank27 w P L t := by
    obtain ⟨⟨⟨hc, hcut, hphys, hpole⟩, hseed⟩, hsmall⟩ := (mem_bank27 w P L _ _).mp F.val.property
    have hz : boundary P.H.natDegree (t + 1) F.val.val = 0 := LinearMap.mem_ker.mp F.property
    apply (mem_bank27 w P L _ _).mpr
    refine ⟨⟨⟨hc, fun m hm => ?_, hphys, hpole⟩, hseed⟩, hsmall⟩
    have h := below_boundary hcut hz m hm
    change ((F.val.val).coeff m).natDegree + weight P.H.natDegree m ≤ t + polePower * P.H.natDegree
    omega
  apply LinearMap.finrank_le_finrank_of_injective (f := f.codRestrict _ hm)
  intro F G he
  have heq := congrArg (fun Q : bank27 w P L t => Q.val) he
  exact Subtype.ext (Subtype.ext heq)
theorem telescope (w : I → K) (Γ : Finset K) (s : K → (Polynomial K)) (P : PoleData Γ s)
    (L : ResidueChart P) (hr : Tight w P L cfg.cut cfg.rank) :
    ∃ r : ℕ → ℕ, cfg.rank ≤ ∑ t ∈ Finset.range (cfg.cut + 1), r t ∧
      ∀ t ≤ cfg.cut, ∃ e : Fin (r t) → GenericRow,
        LinearIndependent GenericX e ∧ ∀ i, e i ∈ narrowSpan w P L t := by
  classical
  let r (t : ℕ) := Module.finrank Geom (bankEval27 w P L t).range
  refine ⟨r, ?_, fun t _ => ?_⟩
  · have hzero : (bankEval27 w P L 0).ker = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro F hz
      have hsrc := ((mem_bank27 w P L _ _).mp F.property).1.1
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
    have hsrc (i : Fin (r t)) : Seed6981Fat.Source27 w P L secondBox t (e i).val :=
      ((mem_bank27 w P L _ _).mp (e i).property).1
    refine ⟨fun i => toGeneric (e i).val,
      independent_generic (fun i => (e i).val) (fun i => (hsrc i).1.2.1) ?_,
      fun i => ⟨Submodule.subset_span ⟨(e i).val, hsrc i, rfl⟩, ?_⟩⟩
    swap
    · apply mem_capSpace.mpr
      exact toGeneric_caps ⟨((mem_bank27 w P L _ _).mp (e i).property).2, (hsrc i).1.1.2⟩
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
    (hs : seedDegree F ≤ 28800) : seedDegree (mixedHasse a F) ≤ 28800 := by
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
      LinearIndependent GenericX u ∧ ∀ i, u i ∈ narrowSpan w P L t)
    (hdvd : ∀ t ≤ cfg.cut,
      layerSpan w P L t ≤ multiples (factorProduct A ^ layerPower cfg (3*cfg.height) t)) :
    ∀ f ∈ A, f.degreeOf (some 2) = 0 := by
  classical
  exact Gap82.Short.exclude_moving_top (W := cfg.cut) cfg.positive A
    (product_ne_zero hA) hA.seed r (narrowSpan w P L) (cfg.top.trans_le hr)
    (fun _ _ _ hR => small_caps hR) hb (fun t ht => le_trans inf_le_left (hdvd t ht))
private theorem total_room :
    (∑ x ∈ Seed6981FatQuotient.axisBox,
      (6820 - Seed6981FatQuotient.axisWeight Seed6981FatQuotient.totalAxis x)) =
      28801 * 21445461275685 := by
  rw [Seed6981FatQuotient.sum_axisBox]
  simp only [Seed6981FatQuotient.total_axisWeight, Seed6981Moments.with_seed,
    Seed6981Moments.total_room]
private theorem index_room :
    (∑ x ∈ Seed6981FatQuotient.axisBox,
      (2300 - Seed6981FatQuotient.axisWeight Seed6981FatQuotient.indexAxis x)) =
      28801 * 6053692758425 := by
  rw [Seed6981FatQuotient.sum_axisBox]
  simp only [Seed6981FatQuotient.index_axisWeight, Seed6981Moments.with_seed,
    Seed6981Moments.index_room]
private theorem seed_room :
    (∑ x ∈ Seed6981FatQuotient.axisBox,
      (28800 - Seed6981FatQuotient.axisWeight Seed6981FatQuotient.seedAxis x)) =
      3115877346882302400 := by
  rw [Seed6981FatQuotient.sum_axisBox]
  simpa only [Seed6981FatQuotient.seed_axisWeight, R6970FatMoments.sumJets]
    using Seed6981Moments.seed_room
theorem select (w : I → K) (Γ : Finset K) (s : K → Polynomial K)
    (P : PoleData Γ s) (L : ResidueChart P) (F : PhysicalRow) (hF : F ≠ 0)
    (hFCaps : Caps27 firstBox F) (hRank : Tight w P L cfg.cut cfg.rank) :
    ∃ G, G ∈ filteredRows w P L cfg.height cfg.cut ∧ Nonempty (Seed6981Fat.CommonPair (toGeneric F) (toGeneric G)) := by
  classical
  obtain ⟨r, hr, hbsmall⟩ := telescope cfg w Γ s P L hRank
  have hb : ∀ t ≤ cfg.cut, ∃ u : Fin (r t) → GenericRow,
      LinearIndependent GenericX u ∧ ∀ i, u i ∈ layerSpan w P L t := by
    intro t ht
    obtain ⟨u,hi,hu⟩ := hbsmall t ht
    exact ⟨u,hi,fun i => (hu i).1⟩
  have wide : HasRank27 w P L secondBox cfg.cut cfg.rank := by
    obtain ⟨u,hi,hu⟩ := hRank
    exact ⟨u,hi,fun i => (hu i).1⟩
  obtain ⟨G, hG, hGne, hchoose⟩ := select_row cfg hF wide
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
        reserveCost cfg moving * ∑ x ∈ Seed6981FatQuotient.axisBox,
          (V - Seed6981FatQuotient.axisWeight v x) :=
    axis_resource cfg (by cases moving; exact (by decide : 0 < 48651); exact cfg.positive) (product_ne_zero hA) hr hb
      (hdiv moving A hA hcomm) v V hc
  have hbcap (R : GenericRow) (h : Caps27 secondBox R) :
      R.weightedTotalDegree Seed6981FatQuotient.totalAxis ≤ 6820 := h.1.1
  have hjcap (R : GenericRow) (h : Caps27 secondBox R) :
      R.weightedTotalDegree Seed6981FatQuotient.indexAxis ≤ 2300 := h.1.2.1
  have hscap (R : GenericRow) (h : Caps27 secondBox R) :
      R.weightedTotalDegree Seed6981FatQuotient.seedAxis ≤ 28800 := by
    rw [Seed6981FatQuotient.seedAxis, MvPolynomial.weightedTotalDegree_piSingle]
    exact h.2
  refine ⟨G, hG, factor_pair27 _ _ (toGeneric_ne_zero hF) (toGeneric_ne_zero hGne)
    (toGeneric_caps27 hFCaps) (necessary_caps cfg hG) ?_ ?_⟩
  · intro A hA hcomm
    have hbt := hbound false A hA hcomm _ _ hbcap
    have hji := hbound false A hA hcomm _ _ hjcap
    rw [total_room] at hbt
    rw [index_room] at hji
    change cfg.rank * jetTotal (factorProduct A) ≤ 48651 * (28801 * 21445461275685) at hbt
    change cfg.rank * jetIndex (factorProduct A) ≤ 48651 * (28801 * 6053692758425) at hji
    have ht := Nat.lt_of_mul_lt_mul_left (hbt.trans_lt cfg.fixB)
    have hj := Nat.lt_of_mul_lt_mul_left (hji.trans_lt cfg.fixJ)
    exact ⟨by omega, by omega⟩
  · intro A hA hcomm
    have hbt := hbound true A hA hcomm _ _ hbcap
    have hji := hbound true A hA hcomm _ _ hjcap
    have hse := hbound true A hA hcomm _ _ hscap
    rw [total_room] at hbt
    rw [index_room] at hji
    rw [seed_room, Seed6981FatQuotient.seedAxis, MvPolynomial.weightedTotalDegree_piSingle] at hse
    change cfg.rank * jetTotal (factorProduct A) ≤ (3*cfg.height) * (28801 * 21445461275685) at hbt
    change cfg.rank * jetIndex (factorProduct A) ≤ (3*cfg.height) * (28801 * 6053692758425) at hji
    change cfg.rank * seedDegree (factorProduct A) ≤ (3*cfg.height) * 3115877346882302400 at hse
    have ht := Nat.lt_of_mul_lt_mul_left (hbt.trans_lt cfg.moveB)
    have hj := Nat.lt_of_mul_lt_mul_left (hji.trans_lt cfg.moveJ)
    have hs := Nat.lt_of_mul_lt_mul_left (hse.trans_lt cfg.moveS)
    exact ⟨by omega, by omega, by omega, excludes_top cfg hA hr hbsmall (hdiv true A hA hcomm)⟩
end
end Koala6971.TightFactors
#print axioms Koala6971.TightFactors.select
