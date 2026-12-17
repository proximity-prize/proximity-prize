import ProximityPrize.SubmissionLower.Factor99

/-!
Adapted from `gunjoh001`'s Apache-2.0 submission `c11d6c77-7fbc-45c1-8195-5d4181863d49`
(commit `bddd19ea54ab6e7bc3d43ce37fd911525cefce78`, GPT-6) for 69.93 (`A = 179,506`,
`H = 34,203`, `h ≤ 2411`, `g = 48428`).
-/


-- Layer6971HeightContact
set_option Elab.async false
section
set_option Elab.async false
set_option autoImplicit true
set_option Elab.async false
section
namespace Koala6993.HeightContact
noncomputable section
open K1 K1_13 K1_13_4_3 Low6993Fat
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight MixedOrder PairOrders CommonPair
open scoped Polynomial BigOperators
open K1_13_4_3_1 (coeff_scalar support_seed weight_shift)
open K1_13_4_3 (coeff_eq_zero_of_lowerOrder)
def weightAt (h : ℕ) (a : SeedVar →₀ ℕ) : ℕ :=
  (3*h) * a none + 48428 * a.some.degree
theorem weightAt_add (h : ℕ) (a b : SeedVar →₀ ℕ) :
    weightAt h (a+b) = weightAt h a + weightAt h b := by
  simp only [weightAt, Finsupp.add_apply, Finsupp.some_add, map_add, Nat.mul_add]
  ac_rfl
def OrderAtHeight (h : ℕ) (F : GenericRow) (z : GenericX) (y : Fin 3 → GenericX) (d : ℕ) : Prop :=
  ∀ a ∈ (K1_13_4.translate (atPoint z y) F).support, d ≤ weightAt h a
def filteredRows {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P) (h cut : ℕ) :
    Submodule Geom PhysicalRow := Submodule.span Geom
      {Q | ∃ t F a, Low6993Fat.Source27 w P L Low93Node5032.box2 t F ∧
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
    (hF : Low93Node5032.Source5032 w P L box t F) (i : ℕ) :
    Low93Node5032.Source5032 w P L box (t + (3*cap) * i) (clearedSeed P.H i F) := by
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
end Koala6993.HeightContact
end
end
-- Layer6971HeightFactors
section
set_option Elab.async false
set_option autoImplicit true
namespace Koala6993.HeightFactors
noncomputable section
open Koala6993.HeightContact
open K1 K1_13
open K1_13_4 hiding firstCut secondCut mixedWeight CommonPair
open scoped Polynomial BigOperators
structure Profile where
  height : ℕ
  cut : ℕ
  rank : ℕ
  need : ℕ
  positive : 0 < 3*height
  top : (3*height)*need < rank
variable (cfg : Profile)
open K1_13_4_4_1 (Exponent weight)
open Low6994PolePower2 (polePower2 boundary2 below_boundary2 independent_generic2 endpoint2)
open Low6993FatFactors (seedSpace mem_seedSpace factor_pair27)
open Low6993FatSlots (topSlots layerSpan layerSpan_caps count_layer capSpace27 mem_capSpace27 toGeneric_caps27)
open K1_13_4_4 (FactorsFor factorProduct mixedHasse_zero toGeneric_caps cutoff_sum_le multiples mem_multiples weighted_pow rowMap toGeneric_ne_zero mixedHasse_weightedDegree_le)
open K1_13_4_4_2 (line line_zero line_toGeneric transverse pow_dvd_of_coeff positive_jet_degree)
open Low6993Fat (Caps27 HasRank27)
open Low6993FatQuotient (axisBox axisWeight axis_rank)
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
private theorem caps_generic5032 (F : PhysicalRow) :
    Caps Low93Node5032.box2 (toGeneric F) ↔ Caps Low93Node5032.box2 F := by
  have hs : (toGeneric F).support = F.support :=
    MvPolynomial.support_map_of_injective F (IsFractionRing.injective (Polynomial Geom) GenericX)
  simp only [Caps, jetTotal, jetIndex, seedDegree, MvPolynomial.weightedTotalDegree,
    MvPolynomial.degreeOf_eq_sup, hs]
private def cutoff5032 (h T : ℕ) : Submodule Geom PhysicalRow where
  carrier := {F | TrueCut h T F}
  zero_mem' := by simp [TrueCut]
  add_mem' {F G} hF hG := by
    change TrueCut h T F at hF
    change TrueCut h T G at hG
    intro m hm
    have hor := Finset.mem_union.mp (MvPolynomial.support_add hm)
    have hbound : weight h m ≤ T := by
      rcases hor with hf | hg
      · exact (Nat.le_add_left ..).trans (hF m hf)
      · exact (Nat.le_add_left ..).trans (hG m hg)
    have hd (Q : PhysicalRow) (hQ : TrueCut h T Q) :
        (Q.coeff m).natDegree ≤ T - weight h m := by
      by_cases hmem : m ∈ Q.support
      · have hh : (Q.coeff m).natDegree + weight h m ≤ T := hQ m hmem
        omega
      · simp [MvPolynomial.notMem_support_iff.mp hmem]
    change ((F + G).coeff m).natDegree + weight h m ≤ T
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    have hh := (Polynomial.natDegree_add_le (F.coeff m) (G.coeff m)).trans (max_le (hd F hF) (hd G hG))
    omega
  smul_mem' c F hF := by
    intro m hm
    have hh : (F.coeff m).natDegree + weight h m ≤ T :=
      hF m (MvPolynomial.support_smul hm)
    rw [MvPolynomial.coeff_smul]
    exact (Nat.add_le_add_right (Polynomial.natDegree_smul_le c (F.coeff m)) _).trans hh
private def bank27 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P) (t : ℕ) :
    Submodule Geom PhysicalRow :=
  (((K1_13_4_4.capSpace Low93Node5032.box2).restrictScalars Geom).comap rowMap ⊓
    cutoff5032 P.H.natDegree (t + polePower2 * P.H.natDegree) ⊓
    (⨅ i : I, K1_13_4_2.contactAt (embed (node i)) (embed (w i)) 5160) ⊓
    K1_13_4_2.poleCondition P L Low93Node5032.box2 (liftX P.H)) ⊓ seedSpace
private theorem mem_bank27 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (t : ℕ) (F : PhysicalRow) : F ∈ bank27 w P L t ↔ Low6993Fat.Source27 w P L Low93Node5032.box2 t F := by
  simp only [bank27, Submodule.mem_inf, Submodule.mem_comap, Submodule.restrictScalars_mem,
    K1_13_4_4.rowMap_apply, K1_13_4_4.mem_capSpace, caps_generic5032, Submodule.mem_iInf,
    K1_13_4_2.mem_contactAt, K1_13_4_2.mem_poleCondition, mem_seedSpace,
    Low6993Fat.Source27, Low6993Fat.seedCap, Low93Node5032.Source5032, K1_13_4.PhysicalContact]
  change ((((Caps Low93Node5032.box2 F ∧ TrueCut P.H.natDegree (t + polePower2 * P.H.natDegree) F) ∧ _) ∧ _) ∧ _) ↔ _
  have hcap : (if Low93Node5032.box2.b = 7003 then 10690 else 15205) = 15205 := by decide
  rw [hcap]
  tauto
private instance finite27 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P) (t : ℕ) :
    Module.Finite Geom (bank27 w P L t) := by
  classical
  let T := t + polePower2 * P.H.natDegree
  let E := SeedVar → Fin 70001
  let f : bank27 w P L t →ₗ[Geom] ((E × Fin (T + 1)) → Geom) := LinearMap.pi fun u =>
    (Polynomial.lcoeff Geom u.2.val).comp
      (((MvPolynomial.lcoeff (Polynomial Geom) (Finsupp.equivFunOnFinite.symm (fun i => (u.1 i).val))
        : PhysicalRow →ₗ[(Polynomial Geom)] (Polynomial Geom)).restrictScalars Geom).comp (bank27 w P L t).subtype)
  have hzero (Q : bank27 w P L t) (hQ : f Q = 0) : Q = 0 := by
    obtain ⟨F, hF⟩ := Q
    have hsrc := ((mem_bank27 w P L t F).mp hF).1
    apply Subtype.ext
    change F = 0
    apply MvPolynomial.ext
    intro m
    change F.coeff m = 0
    by_contra hnz
    have hm := MvPolynomial.mem_support_iff.mpr hnz
    have hd : (F.coeff m).natDegree ≤ T := (Nat.le_add_right ..).trans (hsrc.2.1 m hm)
    have he (i : SeedVar) : m i < 70001 := by
      cases i with
      | none =>
        exact Nat.lt_succ_of_le ((MvPolynomial.le_degreeOf_of_mem_support none hm).trans hsrc.1.2.2.2)
      | some i =>
        by_cases hz : m (some i) = 0
        · simp [hz]
        let v : SeedVar → ℕ := fun j => j.elim 0 (fun _ => 1)
        have hi := (MvPolynomial.le_weightedTotalDegree v hm).trans hsrc.1.1
        have hs := Finset.single_le_sum (f := fun j => m j * v j)
          (fun j _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hz)
        have hsum : Finsupp.weight v m = ∑ j ∈ m.support, m j * v j := by
          simp [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
        rw [hsum] at hi
        change _ ≤ 7025 at hi
        change m (some i) * 1 ≤ _ at hs
        omega
    let u : E := fun i => ⟨m i, he i⟩
    apply hnz
    ext k
    rw [Polynomial.coeff_zero]
    by_cases hk : k < T + 1
    · have hval := congrFun hQ (u, ⟨k, hk⟩)
      change (F.coeff (Finsupp.equivFunOnFinite.symm (fun i => (u i).val))).coeff k = 0 at hval
      have heq : Finsupp.equivFunOnFinite.symm (fun i => (u i).val) = m :=
        Finsupp.equivFunOnFinite.symm_apply_apply m
      rwa [heq] at hval
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  apply Module.Finite.of_injective f
  intro Q R h
  apply sub_eq_zero.mp
  apply hzero
  rw [map_sub, h, sub_self]
private def bankEval27 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P) (t : ℕ) :
    bank27 w P L t →ₗ[Geom] (K1_13_4_4_1.Exponent → Geom) :=
  (boundary2 P.H.natDegree t).comp (bank27 w P L t).subtype
private theorem kernel_le27 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P) (t : ℕ) :
    Module.finrank Geom (bankEval27 w P L (t + 1)).ker ≤
      Module.finrank Geom (bank27 w P L t) := by
  let f := (bank27 w P L (t + 1)).subtype.comp (bankEval27 w P L (t + 1)).ker.subtype
  have hm (F : (bankEval27 w P L (t + 1)).ker) : f F ∈ bank27 w P L t := by
    obtain ⟨⟨hc, hcut, hphys, hpole⟩, hseed⟩ := (mem_bank27 w P L _ _).mp F.val.property
    have hz : boundary2 P.H.natDegree (t + 1) F.val.val = 0 := LinearMap.mem_ker.mp F.property
    apply (mem_bank27 w P L _ _).mpr
    refine ⟨⟨hc, fun m hm => ?_, hphys, hpole⟩, hseed⟩
    have h := below_boundary2 hcut hz m hm
    change ((F.val.val).coeff m).natDegree + weight P.H.natDegree m ≤ t + polePower2 * P.H.natDegree
    omega
  apply LinearMap.finrank_le_finrank_of_injective (f := f.codRestrict _ hm)
  intro F G he
  have heq := congrArg (fun Q : bank27 w P L t => Q.val) he
  exact Subtype.ext (Subtype.ext heq)
theorem telescope (w : I → K) (Γ : Finset K) (s : K → (Polynomial K)) (P : PoleData Γ s)
    (L : ResidueChart P) (hr : Low6993Fat.HasRank27 w P L Low93Node5032.box2 cfg.cut cfg.rank) :
    ∃ r : ℕ → ℕ, cfg.rank ≤ ∑ t ∈ Finset.range (cfg.cut + 1), r t ∧
      ∀ t ≤ cfg.cut, ∃ e : Fin (r t) → GenericRow,
        LinearIndependent GenericX e ∧ ∀ i, e i ∈ Low6993FatSlots.layerSpan w P L t := by
  classical
  let r (t : ℕ) := Module.finrank Geom (bankEval27 w P L t).range
  refine ⟨r, ?_, fun t _ => ?_⟩
  · have hzero : (bankEval27 w P L 0).ker = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro F hz
      have hsrc := ((mem_bank27 w P L _ _).mp F.property).1
      refine Subtype.ext (endpoint2 Γ s P L F.val (fun m hm => ?_) hsrc.2.2.2)
      simpa only [Nat.zero_add] using below_boundary2 hsrc.2.1 hz m hm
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
    have hsrc (i : Fin (r t)) : Low6993Fat.Source27 w P L Low93Node5032.box2 t (e i).val :=
      (mem_bank27 w P L _ _).mp (e i).property
    refine ⟨fun i => toGeneric (e i).val,
      independent_generic2 (fun i => (e i).val) (fun i => (hsrc i).1.2.1) ?_,
      fun i => Submodule.subset_span ⟨(e i).val, hsrc i, rfl⟩⟩
    have h : LinearIndependent Geom (fun i => (b i).val) :=
      b.linearIndependent.map' (bankEval27 w P L t).range.subtype
        (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have heq : (fun i => boundary2 P.H.natDegree t (e i).val) = fun i => (b i).val := funext he
    rwa [heq]
def reserveCost (moving : Bool) : ℕ := if moving then (3*cfg.height) else 48428
def layerPower (e t : ℕ) : ℕ := 1 + (cfg.cut - t) / e
private theorem choose_coordinate {moving : Bool} {A : Finset GenericRow}
    (hA : FactorsFor moving A) {F f : GenericRow} (hF : F ≠ 0) (hcap : Caps Low93Node5032.box2 F)
    (hf : f ∈ A) (hd : f ∣ F) :
    ∃ i : SeedVar, (∀ n, weightAt cfg.height (Finsupp.single i n) = n * reserveCost cfg moving) ∧
      ¬ f ∣ (line i f).coeff 1 := by
  classical
  cases moving with
  | false =>
    obtain ⟨j, hj⟩ := positive_jet_degree (hA.jets f hf)
    have hjet : jetTotal f ≤ 7025 :=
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
    (hA : FactorsFor moving A) (hcap : Caps Low93Node5032.box2 F) (ht : t ≤ cfg.cut)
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
    (hcap : ∀ R : GenericRow, Caps27 Low93Node5032.box2 R → R.weightedTotalDegree v ≤ V) :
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
    (hs : seedDegree F ≤ 15205) : seedDegree (mixedHasse a F) ≤ 15205 := by
  classical
  simpa only [seedDegree, MvPolynomial.weightedTotalDegree_piSingle] using
    (K1_13_4_4.mixedHasse_weightedDegree_le (Pi.single (none : SeedVar) 1) a F).trans
      (by simpa only [seedDegree, MvPolynomial.weightedTotalDegree_piSingle] using hs)
private theorem has_nonzero_necessary {Γ s} {w : I → K} {P : PoleData Γ s}
    {L : ResidueChart P} (hr : HasRank27 w P L Low93Node5032.box2 cfg.cut cfg.rank) :
    ∃ G : filteredRows w P L cfg.height cfg.cut, G ≠ 0 := by
  obtain ⟨e, he, hs⟩ := hr
  let i : Fin cfg.rank := ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) cfg.top⟩
  have hmem : e i ∈ filteredRows w P L cfg.height cfg.cut := by
    apply Submodule.subset_span
    exact ⟨cfg.cut, e i, 0, hs i, by simp [weightAt], (mixedHasse_zero _).symm⟩
  refine ⟨⟨e i, hmem⟩, fun h => he.ne_zero i ?_⟩
  exact congrArg (fun Q : filteredRows w P L cfg.height cfg.cut => Q.val) h
-- Specialization of the Fast050 proof to the enlarged bank.
private theorem mixedHasse_caps94 (a : SeedVar →₀ ℕ) (F : PhysicalRow) (hF : Caps Low93Node5032.box2 F) :
    Caps Low93Node5032.box2 (mixedHasse a F) := by
  classical
  obtain ⟨hb, hj, ht, hs⟩ := hF
  refine ⟨(mixedHasse_weightedDegree_le _ a F).trans hb,
    (mixedHasse_weightedDegree_le _ a F).trans hj, ?_, ?_⟩
  · simpa only [MvPolynomial.weightedTotalDegree_piSingle] using
      (mixedHasse_weightedDegree_le (Pi.single (some 2 : SeedVar) 1) a F).trans
        (by simpa only [MvPolynomial.weightedTotalDegree_piSingle] using ht)
  · simpa only [seedDegree, MvPolynomial.weightedTotalDegree_piSingle] using
      (mixedHasse_weightedDegree_le (Pi.single (none : SeedVar) 1) a F).trans
        (by simpa only [seedDegree, MvPolynomial.weightedTotalDegree_piSingle] using hs)
theorem necessary_caps {Γ s} {w : I → K} {P : PoleData Γ s}
    {L : ResidueChart P} {Q : PhysicalRow} (hQ : Q ∈ filteredRows w P L cfg.height cfg.cut) :
    Caps27 Low93Node5032.box2 (toGeneric Q) := by
  have hle : filteredRows w P L cfg.height cfg.cut ≤ ((capSpace27 Low93Node5032.box2).restrictScalars Geom).comap rowMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, F, a, hF, _, rfl⟩
    exact mem_capSpace27.mpr (toGeneric_caps27 ⟨mixedHasse_caps94 a F hF.1.1, mixedHasse_seed27 a F hF.2⟩)
  exact mem_capSpace27.mp (hle hQ)
private theorem select_row {Γ s} {w : I → K} {P : PoleData Γ s} {L : ResidueChart P}
    {F : PhysicalRow} (hF : F ≠ 0) (hr : HasRank27 w P L Low93Node5032.box2 cfg.cut cfg.rank) :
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
open Low6993FatQuotient (jointSlots joint_rank top_axes)

def mixedCost (b j u n : ℕ) :=
  jointSlots (n*j/2) (min 4725 (n*b)) (n*u)

private theorem mixed_bound {Γ s} {w : I → K} {P : PoleData Γ s}
    {L : ResidueChart P} {r : ℕ → ℕ} {D : GenericRow} (hD : D ≠ 0)
    (hr : cfg.rank ≤ ∑ t ∈ Finset.range (cfg.cut + 1), r t)
    (hb : ∀ t ≤ cfg.cut, ∃ v : Fin (r t) → GenericRow,
      LinearIndependent GenericX v ∧ ∀ i, v i ∈ layerSpan w P L t)
    (hdvd : ∀ t ≤ cfg.cut, layerSpan w P L t ≤ multiples (D ^ layerPower cfg (3*cfg.height) t))
    (b j u : ℕ) (hp : 0 < u) (hj : 2 ≤ j)
    (hB : 2*b+j ≤ 2*jetTotal D) (hJ : j ≤ jetIndex D) (hU : u ≤ seedDegree D) :
    cfg.need < ∑ k ∈ Finset.range 1150, mixedCost b j u (1+k) := by
  have cmp (t : ℕ) (ht : t ≤ cfg.cut) :
      r t ≤ mixedCost b j u (1 + (cfg.cut-t)/(3*cfg.height)) := by
    let n := layerPower cfg (3*cfg.height) t
    change r t ≤ jointSlots (n*j/2) (min 4725 (n*b)) (n*u)
    refine joint_rank (n := n) hD (hb t ht) (hdvd t ht) ?_ ?_ (Nat.mul_le_mul_left n hU) (min_le_left _ _)
    · have hbn := Nat.mul_le_mul_left n hB
      have hh : 2*(n*b) + n*j ≤ 2*(n*jetTotal D) := by
        simpa only [Nat.mul_add, Nat.mul_left_comm n 2] using hbn
      dsimp only [n] at *
      omega
    · have hh := Nat.mul_le_mul_left n hJ
      dsimp only [n] at *
      omega
  have ht (k : ℕ) (hk : 1150 ≤ k) : mixedCost b j u (1+k) = 0 := by
    have hh:=Nat.mul_le_mul_left (1+k) hj
    simp [mixedCost,jointSlots,show 1151-(1+k)*j/2=0 by omega]
  have fit := cutoff_sum_le (W := cfg.cut) (n := 1150) cfg.positive
    r (fun k => mixedCost b j u (1+k)) cmp ht
  exact Nat.lt_of_mul_lt_mul_left (cfg.top.trans_le (hr.trans fit))


private theorem total_room :
    (∑ x ∈ Low6993FatQuotient.axisBox,
      (7025 - Low6993FatQuotient.axisWeight Low6993FatQuotient.totalAxis x)) =
      15206 * 23013316891150 := by
  rw [Low6993FatQuotient.sum_axisBox]
  simp only [Low6993FatQuotient.total_axisWeight, R6993FatMoments2297.with_seed,
    R6993FatMoments2297.total_room2]
private theorem index_room :
    (∑ x ∈ Low6993FatQuotient.axisBox,
      (2300 - Low6993FatQuotient.axisWeight Low6993FatQuotient.indexAxis x)) =
      15206 * 6261952540300 := by
  rw [Low6993FatQuotient.sum_axisBox]
  simp only [Low6993FatQuotient.index_axisWeight, R6993FatMoments2297.with_seed,
    R6993FatMoments2297.index_room2]
private theorem seed_room :
    (∑ x ∈ Low6993FatQuotient.axisBox,
      (15205 - Low6993FatQuotient.axisWeight Low6993FatQuotient.seedAxis x)) =
      899919887223993740 := by
  rw [Low6993FatQuotient.sum_axisBox]
  simpa only [Low6993FatQuotient.seed_axisWeight, R6993FatMoments2297.sumJets2]
    using R6993FatMoments2297.seed_room

def payment99 (b j u : ℕ) : ℕ := ∑ k ∈ Finset.range 1150, mixedCost b j u (1+k)

structure Sized99 (mode : Bool) (R:GenericRow) : Prop where
  b : cfg.rank * jetTotal R ≤ reserveCost cfg mode * (15206 * 23013316891150)
  j : cfg.rank * jetIndex R ≤ reserveCost cfg mode * (15206 * 6261952540300)
  u : cfg.rank * seedDegree R ≤ reserveCost cfg mode * 899919887223993740
  mix : mode = true → ∀ b j u:ℕ, 0<u → 2≤j → 2*b+j ≤ 2*jetTotal R →
    j≤jetIndex R → u≤seedDegree R → cfg.need < payment99 b j u

def Forced99 {Γ s} {w:I→K} {P:PoleData Γ s} {L:ResidueChart P}
    (R:GenericRow) : Prop := ∀ Q∈filteredRows w P L cfg.height cfg.cut,R ∣ toGeneric Q

theorem measure99 {Γ s} {w:I→K} {P:PoleData Γ s} {L:ResidueChart P}
    (hrank : HasRank27 w P L Low93Node5032.box2 cfg.cut cfg.rank)
    (mode : Bool) (A:Finset GenericRow) (hA:FactorsFor mode A)
    (hf : ∀ f∈A,Forced99 cfg (w:=w) (L:=L) f) : Sized99 cfg mode (factorProduct A) := by
  obtain ⟨r, hr, hb⟩ := telescope cfg w Γ s P L hrank
  have bnd (v:SeedVar→ℕ) (V:ℕ)
      (hc:∀ R:GenericRow,Caps27 Low93Node5032.box2 R → R.weightedTotalDegree v ≤ V) :=
    axis_resource cfg (by cases mode; exact (by decide : 0 < 48428); exact cfg.positive :
      0 < reserveCost cfg mode) (product_ne_zero hA) hr hb (fun _ ht => layer_divides cfg hA hf ht) v V hc
  have hbcap (R : GenericRow) (h : Caps27 Low93Node5032.box2 R) :
      R.weightedTotalDegree Low6993FatQuotient.totalAxis ≤ 7025 := h.1.1
  have hjcap (R : GenericRow) (h : Caps27 Low93Node5032.box2 R) :
      R.weightedTotalDegree Low6993FatQuotient.indexAxis ≤ 2300 := h.1.2.1
  have hscap (R : GenericRow) (h : Caps27 Low93Node5032.box2 R) :
      R.weightedTotalDegree Low6993FatQuotient.seedAxis ≤ 15205 := by
    rw [Low6993FatQuotient.seedAxis, MvPolynomial.weightedTotalDegree_piSingle]
    exact h.2

  have hbt:=bnd _ _ hbcap
  have hji:=bnd _ _ hjcap
  have hse:=bnd _ _ hscap
  rw [total_room] at hbt
  rw [index_room] at hji
  rw [seed_room, Low6993FatQuotient.seedAxis, MvPolynomial.weightedTotalDegree_piSingle] at hse
  refine ⟨hbt,hji,hse,?_⟩
  rintro rfl b j u hu hj hB hJ hU
  exact mixed_bound cfg (product_ne_zero hA) hr hb (fun _ ht => layer_divides cfg hA hf ht)
    b j u hu hj hB hJ hU

theorem select99 (w : I → K) (Γ : Finset K) (s : K → Polynomial K)
    (P : PoleData Γ s) (L : ResidueChart P) (F : PhysicalRow) (hF : F ≠ 0)
    (hFCaps : Caps27 Low93Node5032.box1 F) (hRank : HasRank27 w P L Low93Node5032.box2 cfg.cut cfg.rank) :
    ∃ G, G ∈ filteredRows w P L cfg.height cfg.cut ∧
       (∀ f:GenericRow, Irreducible f → f∣toGeneric F → f∣toGeneric G → Forced99 cfg (w:=w) (L:=L) f) ∧
       Nonempty (Packet (toGeneric F) (toGeneric G)) := by
  obtain ⟨G, hG, hGne, hchoose⟩ := select_row cfg hF hRank
  exact ⟨G,hG,hchoose,factor99 _ _ (toGeneric_ne_zero hF) (toGeneric_ne_zero hGne)
    (toGeneric_caps27 hFCaps) (necessary_caps cfg hG)⟩

theorem single99 {Γ s} {w:I→K} {P:PoleData Γ s} {L:ResidueChart P}
    (hrank:HasRank27 w P L Low93Node5032.box2 cfg.cut cfg.rank)
    {f:GenericRow} (hi:Irreducible f) (hb:0<jetTotal f) (hu:0<seedDegree f)
    (hf:Forced99 cfg (w:=w) (L:=L) f) : Sized99 cfg true f := by
  have ha:FactorsFor true {f}:=by
    constructor
    · simp
    · simpa using hi
    · simpa using hb
    · simpa using hu
  simpa only [factorProduct,Finset.prod_singleton] using
    measure99 cfg hrank true {f} ha (by simpa using hf)

end
end Koala6993.HeightFactors
end
