import ProximityPrize.SubmissionLower.Pack_K1_14_3_2_7Proof

/-!
The one-block input for heights 1 through 2368 at 179526 agreements.
The labels stay indexed by their original slopes. Their seed coordinates
are the embedded differences from the shift of the model.
-/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

namespace Koala6979.Part19
noncomputable section

open Polynomial Finset
open P1 (K I node)
open K1_13 (Geom embed extend PoleData)
open K1_13_6 (CurveSections SurfaceSections Pieces)
open ProximityPrize.Benchmark
open scoped Polynomial BigOperators Classical

abbrev messageDegreeCap : ℕ := 133460

/-- Incidence hypotheses for the low window. Each witness can have extra hits. -/
structure Messages6979 (w : I → K) (Γ : Finset K) (s : K → Polynomial K) : Prop where
  distinct : Set.InjOn s (Γ : Set K)
  degree : ∀ γ ∈ Γ, (s γ).natDegree ≤ messageDegreeCap
  hits : ∀ γ ∈ Γ, ∃ B : Finset I, 179526 ≤ B.card ∧
    ∀ i ∈ B, (s γ).eval (node i) = w i

theorem Messages6979.mono {w Γ s} (h : Messages6979 w Γ s)
    {Δ : Finset K} (sub : Δ ⊆ Γ) : Messages6979 w Δ s :=
  ⟨h.distinct.mono sub, fun γ hγ => h.degree γ (sub hγ), fun γ hγ => h.hits γ (sub hγ)⟩

theorem Messages6979.extend_injective {w Γ s} (h : Messages6979 w Γ s) :
    Set.InjOn (fun γ => extend (s γ)) (Γ : Set K) := by
  intro γ hγ ξ hξ eq
  exact h.distinct hγ hξ (Polynomial.map_injective embed embed.injective eq)

section Family
variable {u : P1.Words} {del : Finset I} {Γ : Finset K}
variable (M : P1.ModelAt 34163 u del) (F : P1.FamilyAt 179526 M Γ)

/-- The bound is valid even if a marked scalar is zero. -/
theorem scalar_degree (γ : K) (hγ : γ ∈ Γ) :
    (F.scalar γ).natDegree ≤ 131071 + M.overhead.toNat := by
  rcases (F.mark γ hγ).scalar_degree with hz | hd
  · simp [hz]
  · change ((F.scalar γ).natDegree : ℤ) ≤ 131071 + M.overhead at hd
    omega

theorem messages_of_family2389 (hi : M.overhead ≤ 2389) :
    Messages6979 M.word Γ F.scalar := by
  refine ⟨F.distinct, ?_, ?_⟩
  · intro γ hγ
    have := scalar_degree M F γ hγ
    unfold messageDegreeCap
    omega
  · intro γ hγ
    exact ⟨(F.mark γ hγ).bad.support, (F.mark γ hγ).bad.agreement, (F.mark γ hγ).scalar_hits⟩

theorem messages_of_family (hi : M.overhead ≤ 2368) :
    Messages6979 M.word Γ F.scalar :=
  messages_of_family2389 M F (hi.trans (by decide))

/-- The same pole works for every mark. Only divisibility of the pole is
used, so repeated roots of the original denominator are allowed. -/
theorem pole_of_family (lo : 1 ≤ M.overhead) (hi : M.overhead ≤ 2368) :
    ∃ P : PoleData Γ F.scalar, P.H.natDegree = M.overhead.toNat ∧
      P.H ∣ extend M.E ∧ P.z = (fun γ => embed (M.label γ)) ∧
      P.c = extend M.factor ∧ P.q = extend M.Q ∧
      P.a₀ = extend M.A₀ ∧ P.a₁ = extend M.A₁ := by
  have room : M.overhead.toNat ≤ (extend M.E).natDegree := by
    rw [extend, natDegree_map]
    unfold P1.ModelAt.overhead
    omega
  obtain ⟨H, mon, deg, div⟩ := K1_13.trim_divisor _ (M.E_monic.map embed) _ room
  have unit {B : Polynomial K} (h : IsCoprime B M.E) : IsCoprime (extend B) H :=
    (h.map (Polynomial.mapRingHom embed)).of_isCoprime_of_dvd_right div
  have amp (γ : K) :
      extend (M.amplitude γ) = extend M.A₀ + C (embed (M.label γ)) * extend M.A₁ := by
    simp only [P1.ModelAt.amplitude, extend, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C]
  have regular (i : I) : H.eval (embed (node i)) ≠ 0 := by
    intro hz
    have hn : (extend M.E).eval (embed (node i)) ≠ 0 := by
      rw [extend, Polynomial.eval_map_apply]
      exact (map_ne_zero embed).mpr (M.E_nodes i)
    obtain ⟨U, hu⟩ := div
    apply hn
    change (M.E.map embed).eval (embed (node i)) = 0
    rw [hu, eval_mul, hz, zero_mul]
  have inj : Function.Injective (fun γ => embed (M.label γ)) := by
    intro a b hab
    exact sub_left_inj.mp (embed.injective hab)
  refine ⟨⟨H, mon, ⟨by omega, by omega⟩, regular, ?_, fun γ => embed (M.label γ), inj,
    extend M.factor, extend M.Q, extend M.A₀, extend M.A₁,
    unit M.coprime_factor.symm, unit M.offset_reduced, unit M.first_amplitude_unit,
    ?_, ?_⟩, deg, div, rfl, rfl, rfl, rfl, rfl⟩
  · intro γ hγ
    rw [deg]
    exact scalar_degree M F γ hγ
  · intro γ hγ
    rw [← amp]
    exact unit (F.mark γ hγ).pole_unit
  · intro γ hγ
    rw [← amp]
    have hd : M.E ∣ M.factor * M.amplitude γ * F.scalar γ + C (M.label γ) * M.Q := by
      refine ⟨M.decoder (F.mark γ hγ).bad, ?_⟩
      rw [← (F.mark γ hγ).identity, sub_add_cancel]
    simpa only [extend, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
      using div.trans (Polynomial.map_dvd embed hd)

end Family

section Incidence

/-- On an arbitrary subset, count *actual* equalities. Membership in a
chosen support is sufficient for a hit but is not required. -/
theorem Messages6979.equal_sites {w Γ s} (h : Messages6979 w Γ s)
    {a b : K} (ha : a ∈ Γ) (hb : b ∈ Γ) (ne : a ≠ b) (T : Finset I)
    (agree : ∀ i ∈ T, (s a).eval (node i) = (s b).eval (node i)) :
    T.card ≤ messageDegreeCap := by
  have nz : s a - s b ≠ 0 := sub_ne_zero.mpr fun e => ne (h.distinct ha hb e)
  refine (FrobeniusLocator.Strata.root_nodes_card_le node IRSProfile.domain.injective
    (s a - s b) nz T ?_).trans ((natDegree_sub_le _ _).trans
      (max_le (h.degree a ha) (h.degree b hb)))
  intro i hi
  rw [eval_sub, agree i hi, sub_self]

/-- Common hits are recomputed for the current set of marks. -/
abbrev commonHits (w : I → K) (Γ : Finset K) (s : K → Polynomial K) : Finset I :=
  univ.filter fun i => ∀ γ ∈ Γ, (s γ).eval (node i) = w i

theorem Messages6979.common_le {w Γ s} (h : Messages6979 w Γ s) (many : 1 < Γ.card) :
    (commonHits w Γ s).card ≤ messageDegreeCap := by
  obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.mp many
  apply h.equal_sites ha hb ne
  intro i hi
  have hx : ∀ γ ∈ Γ, (s γ).eval (node i) = w i := (mem_filter.mp hi).2
  exact (hx a ha).trans (hx b hb).symm

theorem Messages6979.common_lt {w Γ s} (h : Messages6979 w Γ s) (many : 1 < Γ.card) :
    (commonHits w Γ s).card < 133473 :=
  (h.common_le many).trans_lt (by decide)

/-- Count weighted hits off the common sites, then charge the Taylor prefix
of length 133473 minus the number of common hits at the original rate.
Integer weights allow multiplicities. -/
theorem weighted_site {w Γ s} (h : Messages6979 w Γ s) (many : 1 < Γ.card)
    (weight : K → ℕ) :
    let r := (commonHits w Γ s).card
    let total := ∑ γ ∈ Γ, weight γ
    let occ := fun i : I => ∑ γ ∈ Γ.filter (fun γ => (s γ).eval (node i) = w i), weight γ
    ∃ i : I, (∃ γ ∈ Γ, (s γ).eval (node i) ≠ w i) ∧
      (179526 - r) * total ≤ (262144 - r) * occ i ∧
      179536 * (133473 - r) * total ≤ 133500 * 262144 * occ i := by
  intro r total occ
  let B := commonHits w Γ s
  let J := univ \ B
  have hr : r ≤ messageDegreeCap := h.common_le many
  unfold messageDegreeCap at hr
  have size : J.card = 262144 - r := by
    change (univ \ B).card = 262144 - B.card
    rw [card_sdiff_of_subset (subset_univ B), card_univ, IRSProfile.card_index]
  have row (γ : K) (hγ : γ ∈ Γ) :
      179526 - r ≤ (J.filter fun i => (s γ).eval (node i) = w i).card := by
    obtain ⟨T, ht, hits⟩ := h.hits γ hγ
    have sub : T \ B ⊆ J.filter (fun i => (s γ).eval (node i) = w i) := by
      intro i hi
      obtain ⟨hin, hout⟩ := mem_sdiff.mp hi
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hout⟩, hits i hin⟩
    have common : (T ∩ B).card ≤ r :=
      card_le_card (show T ∩ B ⊆ B from fun _ hi => (mem_inter.mp hi).2)
    have split := card_sdiff_add_card_inter T B
    exact le_trans (by omega : 179526 - r ≤ (T \ B).card) (card_le_card sub)
  obtain ⟨i, hi, best⟩ := Finset.exists_max_image J occ (Finset.card_pos.mp (by omega))
  have miss : ∃ γ ∈ Γ, (s γ).eval (node i) ≠ w i := by
    by_contra! fixed
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, fixed⟩)
  have raw : (179526 - r) * total ≤ (262144 - r) * occ i := by
    calc
      _ = ∑ γ ∈ Γ, (179526 - r) * weight γ := by simp only [total, Finset.mul_sum]
      _ ≤ ∑ γ ∈ Γ, ∑ _j ∈ J.filter (fun j => (s γ).eval (node j) = w j), weight γ := by
        refine sum_le_sum fun γ hγ => ?_
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (row γ hγ)
      _ = ∑ j ∈ J, occ j := by
        simp only [occ, Finset.sum_filter]
        rw [Finset.sum_comm]
      _ ≤ ∑ _j ∈ J, occ i := sum_le_sum best
      _ = (262144 - r) * occ i := by rw [sum_const, smul_eq_mul, size]
  refine ⟨i, miss, raw, ?_⟩
  -- Keep the nominal tariff with the actual agreement in the hit count.
  have scale : 179536 * (133473 - r) ≤ 133500 * (179526 - r) := by omega
  calc
    _ ≤ 133500 * (179526 - r) * total := Nat.mul_le_mul_right _ scale
    _ = 133500 * ((179526 - r) * total) := Nat.mul_assoc _ _ _
    _ ≤ 133500 * (262144 * occ i) := Nat.mul_le_mul_left _
      (raw.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
    _ = _ := (Nat.mul_assoc _ _ _).symm

/-- Fix one label b. Each other label hits at least 46066 of the at most
82618 sites missed by b. Each such site contributes at most d. -/
theorem section_capacity_79 {w Γ s} (h : Messages6979 w Γ s) (d : ℕ)
    (sections : ∀ i : I, (∃ γ ∈ Γ, (s γ).eval (node i) ≠ w i) →
      (Γ.filter fun γ => (s γ).eval (node i) = w i).card ≤ d) :
    46064 * Γ.card ≤ 82618 * d + 46064 := by
  classical
  by_cases small : Γ.card ≤ 1
  · omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < Γ.card)
  let hits (a : K) := univ.filter fun i : I => (s a).eval (node i) = w i
  let misses := univ \ hits b
  have many (a : K) (ha : a ∈ Γ) : 179526 ≤ (hits a).card := by
    obtain ⟨B, hB, he⟩ := h.hits a ha
    exact hB.trans (card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, he i hi⟩)
  have few : misses.card ≤ 82618 := by
    dsimp only [misses]
    rw [card_sdiff_of_subset (subset_univ (hits b)), card_univ, IRSProfile.card_index]
    have := many b hb
    omega
  have row (a : K) (ha : a ∈ Γ.erase b) :
      46066 ≤ (misses.filter fun i => i ∈ hits a).card := by
    have ha' := mem_of_mem_erase ha
    have overlap : (hits a ∩ hits b).card ≤ messageDegreeCap := by
      apply h.equal_sites ha' hb (ne_of_mem_erase ha)
      intro i hi
      have ea : (s a).eval (node i) = w i := (mem_filter.mp (mem_inter.mp hi).1).2
      have eb : (s b).eval (node i) = w i := (mem_filter.mp (mem_inter.mp hi).2).2
      exact ea.trans eb.symm
    unfold messageDegreeCap at overlap
    have eq : (misses.filter fun i => i ∈ hits a) = hits a \ hits b := by
      ext i
      simp [misses, and_comm]
    rw [eq]
    have := many a ha'
    have split := card_sdiff_add_card_inter (hits a) (hits b)
    omega
  have col (i : I) (hi : i ∈ misses) :
      ((Γ.erase b).filter fun a => i ∈ hits a).card ≤ d := by
    have miss : (s b).eval (node i) ≠ w i :=
      fun e => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, e⟩)
    refine (card_le_card ?_).trans (sections i ⟨b, hb, miss⟩)
    intro a ha
    obtain ⟨ha, hit⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_of_mem_erase ha, (mem_filter.mp hit).2⟩
  have bound : (Γ.card - 1) * 46066 ≤ 82618 * d := by
    calc
      _ = ∑ _a ∈ Γ.erase b, (46066 : ℕ) := by
        rw [sum_const, smul_eq_mul, card_erase_of_mem hb]
      _ ≤ ∑ a ∈ Γ.erase b, (misses.filter fun i => i ∈ hits a).card := sum_le_sum row
      _ = ∑ i ∈ misses, ((Γ.erase b).filter fun a => i ∈ hits a).card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
      _ ≤ ∑ _i ∈ misses, d := sum_le_sum col
      _ = misses.card * d := by rw [sum_const, smul_eq_mul]
      _ ≤ 82618 * d := Nat.mul_le_mul_right d few
  have hScaled := (Nat.mul_le_mul_left (Γ.card-1) (by decide : 46064 ≤ 46066)).trans bound
  omega

/-- One may also give the section bounds off any prescribed common set. -/
theorem off_common_capacity {w Γ s} (h : Messages6979 w Γ s) (d : ℕ)
    (B : Finset I) (fixed : ∀ i ∈ B, ∀ γ ∈ Γ, (s γ).eval (node i) = w i)
    (cap : ∀ i ∉ B, (Γ.filter fun γ => (s γ).eval (node i) = w i).card ≤ d) :
    46064 * Γ.card ≤ 82618 * d + 46064 := by
  apply section_capacity_79 h d
  rintro i ⟨γ, hγ, miss⟩
  exact cap i (fun hi => miss (fixed i hi γ hγ))

theorem curve_capacity_79 {w Γ s d} (h : Messages6979 w Γ s)
    (hc : CurveSections Γ s d) : 46064 * Γ.card ≤ 82618 * d + 46064 :=
  section_capacity_79 h d (fun i => hc (node i) (w i))

theorem curve_capacity_integral_79 {w Γ s d} (h : Messages6979 w Γ s)
    (hc : CurveSections Γ s d) (hd : 0 < d) : Γ.card ≤ 2 * d := by
  have := curve_capacity_79 h hc
  omega

theorem pieces_curve_capacity_integral_79 {w Γ s} (C : Pieces Γ) (h : Messages6979 w Γ s)
    (hc : C.curves s) (hd : ∀ i, 0 < C.degree i) : C.union.card ≤ 2 * C.total := by
  classical
  calc
    _ ≤ ∑ i, (C.piece i).card := card_biUnion_le
    _ ≤ ∑ i, 2 * C.degree i := sum_le_sum fun i _ =>
      curve_capacity_integral_79 (h.mono (C.subset i)) (hc i) (hd i)
    _ = _ := by rw [Pieces.total, mul_sum]

theorem surface_capacity_79 {w Γ s d} (h : Messages6979 w Γ s)
    (hs : SurfaceSections Γ s d) (hd : 0 < d) : Γ.card ≤ 4 * d := by
  classical
  have step (i : I) (hi : ∃ γ ∈ Γ, (s γ).eval (node i) ≠ w i) :
      (Γ.filter fun γ => (s γ).eval (node i) = w i).card ≤ 2 * d := by
    obtain ⟨C, cover, curves, pos, deg⟩ := hs (node i) (w i) hi
    have hh := h.mono (filter_subset (fun γ => (s γ).eval (node i) = w i) Γ)
    exact (card_le_card cover).trans
      ((pieces_curve_capacity_integral_79 C hh curves pos).trans (Nat.mul_le_mul_left 2 deg))
  have := section_capacity_79 h (2 * d) step
  omega

theorem pieces_surface_capacity_79 {w Γ s} (C : Pieces Γ) (h : Messages6979 w Γ s)
    (hs : C.surfaces s) (hd : ∀ i, 0 < C.degree i) : C.union.card ≤ 4 * C.total := by
  classical
  calc
    _ ≤ ∑ i, (C.piece i).card := card_biUnion_le
    _ ≤ ∑ i, 4 * C.degree i := sum_le_sum fun i _ =>
      surface_capacity_79 (h.mono (C.subset i)) (hs i) (hd i)
    _ = _ := by rw [Pieces.total, mul_sum]

end Incidence

section Shifts

/-- Subtract the same polynomial from word and scalars. A multiple of the
trimmed pole preserves its congruences and all the original hit sets. -/
theorem shift_by_multiple {w Γ s} (h : Messages6979 w Γ s) (P : PoleData Γ s)
    (T : Polynomial K) (div : P.H ∣ extend T)
    (small : P.H.natDegree ≤ 2368)
    (deg : ∀ γ ∈ Γ, (s γ - T).natDegree ≤ 131071 + P.H.natDegree) :
    Messages6979 (fun i => w i - T.eval (node i)) Γ (fun γ => s γ - T) ∧
    ∃ Q : PoleData Γ (fun γ => s γ - T), Q.H = P.H ∧ Q.z = P.z ∧
      Q.c = P.c ∧ Q.q = P.q ∧ Q.a₀ = P.a₀ ∧ Q.a₁ = P.a₁ := by
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro a ha b hb e
      exact h.distinct ha hb (sub_left_inj.mp e)
    · intro γ hγ
      exact (deg γ hγ).trans (by unfold messageDegreeCap; omega)
    · intro γ hγ
      obtain ⟨B, hB, hits⟩ := h.hits γ hγ
      refine ⟨B, hB, fun i hi => ?_⟩
      rw [eval_sub, hits i hi]
  · refine ⟨⟨P.H, P.monic, P.small, P.nodes, deg, P.z, P.injective, P.c, P.q, P.a₀, P.a₁,
        P.c_unit, P.q_unit, P.a₀_unit, P.regular, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
    intro γ hγ
    have diff := dvd_sub (P.residue γ hγ)
      (div.mul_left (P.c * (P.a₀ + C (P.z γ) * P.a₁)))
    simpa only [extend, Polynomial.map_sub, mul_sub, sub_add_eq_add_sub] using diff

/-- Pull back the entire chart along an injective relabelling. Taking the
identity map restricts it to any subfamily without choosing a new pole. -/
theorem reindex {w Γ s} (h : Messages6979 w Γ s) (P : PoleData Γ s)
    (Δ : Finset K) (f : K → K) (inj : Function.Injective f) (sub : ∀ z ∈ Δ, f z ∈ Γ) :
    Messages6979 w Δ (fun z => s (f z)) ∧
    ∃ Q : PoleData Δ (fun z => s (f z)), Q.H = P.H ∧ Q.z = (fun z => P.z (f z)) ∧
      Q.c = P.c ∧ Q.q = P.q ∧ Q.a₀ = P.a₀ ∧ Q.a₁ = P.a₁ := by
  refine ⟨⟨?_, fun z hz => h.degree _ (sub z hz), fun z hz => h.hits _ (sub z hz)⟩,
    ⟨P.H, P.monic, P.small, P.nodes, fun z hz => P.degree _ (sub z hz),
      fun z => P.z (f z), P.injective.comp inj, P.c, P.q, P.a₀, P.a₁,
      P.c_unit, P.q_unit, P.a₀_unit, fun z hz => P.regular _ (sub z hz),
      fun z hz => P.residue _ (sub z hz)⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro x hx y hy e
  exact inj (h.distinct (sub x hx) (sub y hy) e)

/-- As a set of shifted slopes, every subfamily has the same cardinality,
scalar incidences and pole data. Its seed map is just coefficient inclusion. -/
theorem shifted_incidence {u del Γ} (M : P1.ModelAt 34163 u del)
    (F : P1.FamilyAt 179526 M Γ) (P : PoleData Γ F.scalar)
    (seeds : P.z = (fun γ => embed (M.label γ))) (hi : M.overhead ≤ 2368)
    {Δ : Finset K} (sub : Δ ⊆ Γ) :
    (Δ.image M.label).card = Δ.card ∧
    Messages6979 M.word (Δ.image M.label) (fun z => F.scalar (z + M.shift)) ∧
    ∃ Q : PoleData (Δ.image M.label) (fun z => F.scalar (z + M.shift)),
      Q.H = P.H ∧ Q.z = (fun z => embed z) ∧
      Q.c = P.c ∧ Q.q = P.q ∧ Q.a₀ = P.a₀ ∧ Q.a₁ = P.a₁ := by
  have back : ∀ z ∈ Δ.image M.label, z + M.shift ∈ Γ := by
    intro z hz
    obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hz
    simpa only [P1.ModelAt.label, sub_add_cancel] using sub hγ
  obtain ⟨hm, Q, pole, labels, rest⟩ := reindex (messages_of_family M F hi) P
    (Δ.image M.label) (fun z => z + M.shift) (fun _ _ e => add_right_cancel e) back
  refine ⟨card_image_of_injective _ (fun _ _ e => sub_left_inj.mp e),
    hm, Q, pole, ?_, rest⟩
  rw [labels, seeds]
  funext z
  simp only [P1.ModelAt.label, add_sub_cancel_right]

end Shifts

section Residues
variable {Γ : Finset K} {s : K → Polynomial K} (P : PoleData Γ s)

/-- The denominator of the scalar residue, evaluated at the shifted seed. -/
def multiplier (γ : K) : Polynomial Geom := P.c * (P.a₀ + C (P.z γ) * P.a₁)

/-- Cross multiplication cancels the term containing both labels. -/
theorem residue_difference {γ ξ : K} (hγ : γ ∈ Γ) (hξ : ξ ∈ Γ) :
    P.H ∣ multiplier P γ * multiplier P ξ * (extend (s γ) - extend (s ξ)) -
      C (P.z ξ - P.z γ) * (P.q * P.c * P.a₀) := by
  obtain ⟨U, hU⟩ := dvd_sub ((P.residue γ hγ).mul_left (multiplier P ξ))
    ((P.residue ξ hξ).mul_left (multiplier P γ))
  refine ⟨U, ?_⟩
  rw [← hU, _root_.map_sub]
  unfold multiplier
  ring

/-- Distinct labels remain distinct even modulo each factor of the pole. -/
theorem difference_unit {γ ξ : K} (hγ : γ ∈ Γ) (hξ : ξ ∈ Γ) (ne : γ ≠ ξ) :
    IsCoprime (extend (s γ) - extend (s ξ)) P.H := by
  have hz : P.z ξ - P.z γ ≠ 0 := sub_ne_zero.mpr (fun e => ne (P.injective e.symm))
  have unit : IsCoprime (C (P.z ξ - P.z γ) * (P.q * P.c * P.a₀)) P.H := by
    have hu : IsUnit (C (P.z ξ - P.z γ)) := isUnit_C.mpr hz.isUnit
    rw [isCoprime_mul_unit_left_left hu]
    exact (P.q_unit.mul_left P.c_unit).mul_left P.a₀_unit
  obtain ⟨x, y, hxy⟩ := unit
  obtain ⟨U, hU⟩ := residue_difference P hγ hξ
  refine ⟨x * (multiplier P γ * multiplier P ξ), y - x * U, ?_⟩
  linear_combination hxy + x * hU

/-- Node incidence is equivalent before and after division. In particular the
quotient sees every hit, including those outside the witness support. -/
theorem quotient_hit_iff {γ : K} {T R : Polynomial Geom}
    (eqn : extend (s γ) = P.H * T + R) (i : I) (v : K) :
    (s γ).eval (node i) = v ↔ T.eval (embed (node i)) =
      (embed v - R.eval (embed (node i))) / P.H.eval (embed (node i)) := by
  have ev : embed ((s γ).eval (node i)) = (P.H * T + R).eval (embed (node i)) := by
    rw [← eqn, extend, Polynomial.eval_map_apply]
  rw [← embed.injective.eq_iff (a := (s γ).eval (node i)) (b := v), ev, eval_add,
    eval_mul, eq_div_iff (P.nodes i), eq_sub_iff_add_eq, mul_comm (T.eval _)]

/-- A representative of the residue of degree below the pole gives a
quotient of degree at most k - 1, also for the zero scalar. -/
theorem quotient_of_residue {γ : K} (hγ : γ ∈ Γ) (R : Polynomial Geom)
    (small : R.natDegree < P.H.natDegree)
    (res : P.H ∣ multiplier P γ * R + C (P.z γ) * P.q) :
    ∃ T : Polynomial Geom, T.natDegree ≤ 131071 ∧ extend (s γ) = P.H * T + R := by
  have div : P.H ∣ extend (s γ) - R := by
    apply (P.c_unit.mul_left (P.regular γ hγ)).symm.dvd_of_dvd_mul_left
    simpa [multiplier, mul_sub] using dvd_sub (P.residue γ hγ) res
  obtain ⟨T, hT⟩ := div
  refine ⟨T, ?_, sub_eq_iff_eq_add.mp hT⟩
  by_cases zero : T = 0
  · simp [zero]
  have deg : (extend (s γ)).natDegree ≤ 131071 + P.H.natDegree := by
    simpa only [extend, natDegree_map] using P.degree γ hγ
  have bound := (natDegree_sub_le (extend (s γ)) R).trans
    (max_le deg (by omega))
  rw [hT, P.monic.natDegree_mul' zero] at bound
  omega

/-- A representative always exists, by taking the actual monic remainder.
No separability assumption on the denominator is needed. -/
theorem residue_exists {γ : K} (hγ : γ ∈ Γ) :
    ∃ R : Polynomial Geom, R.natDegree < P.H.natDegree ∧
      P.H ∣ multiplier P γ * R + C (P.z γ) * P.q := by
  classical
  have ne : P.H ≠ 1 := by
    intro eq
    have hp := P.small.1
    simp [eq] at hp
  refine ⟨extend (s γ) %ₘ P.H, natDegree_modByMonic_lt _ P.monic ne, ?_⟩
  have diff := (dvd_modByMonic_sub (extend (s γ)) P.H).mul_left (multiplier P γ)
  have d := dvd_add diff (P.residue γ hγ)
  obtain ⟨U, hU⟩ := d
  refine ⟨U, ?_⟩
  rw [← hU]
  unfold multiplier
  ring

end Residues

section Input
variable {u : P1.Words} {del : Finset I} {Γ : Finset K}
variable (M : P1.ModelAt 34163 u del) (F : P1.FamilyAt 179526 M Γ)

/-- Common input to the two low sources. The last clause uses the support
of the original mark, so no new choice of hits is needed for the quotient. -/
theorem low_input (lo : 1 ≤ M.overhead) (hi : M.overhead ≤ 2368) :
    Messages6979 M.word Γ F.scalar ∧
    ∃ P : PoleData Γ F.scalar, P.H.natDegree = M.overhead.toNat ∧
      P.H.natDegree ≤ 2368 ∧ P.H ∣ extend M.E ∧ P.z = (fun γ => embed (M.label γ)) ∧
      ∀ γ (hγ : γ ∈ Γ), ∃ R T : Polynomial Geom,
        R.natDegree < P.H.natDegree ∧
        P.H ∣ multiplier P γ * R + C (P.z γ) * P.q ∧
        T.natDegree ≤ 131071 ∧ extend (F.scalar γ) = P.H * T + R ∧
        179526 ≤ (F.mark γ hγ).bad.support.card ∧
        ∀ i ∈ (F.mark γ hγ).bad.support,
          (P.H * T + R).eval (embed (node i)) = embed (M.word i) := by
  obtain ⟨P, deg, div, labels, _⟩ := pole_of_family M F lo hi
  refine ⟨messages_of_family M F hi, P, deg, by omega, div, labels, ?_⟩
  intro γ hγ
  obtain ⟨R, small, res⟩ := residue_exists P hγ
  obtain ⟨T, hT, eqn⟩ := quotient_of_residue P hγ R small res
  refine ⟨R, T, small, res, hT, eqn, (F.mark γ hγ).bad.agreement, ?_⟩
  intro i hi
  rw [← eqn, extend, Polynomial.eval_map_apply, (F.mark γ hγ).scalar_hits i hi]

/-- Direct version for consumers that index by the shifted slopes themselves.
The only assumptions on the original family are the two height inequalities. -/
theorem shifted_of_family (lo : 1 ≤ M.overhead) (hi : M.overhead ≤ 2368) :
    (Γ.image M.label).card = Γ.card ∧
    Messages6979 M.word (Γ.image M.label) (fun z => F.scalar (z + M.shift)) ∧
    ∃ Q : PoleData (Γ.image M.label) (fun z => F.scalar (z + M.shift)),
      Q.H.natDegree = M.overhead.toNat ∧ Q.H ∣ extend M.E ∧
      Q.z = (fun z => embed z) ∧ Q.c = extend M.factor ∧ Q.q = extend M.Q ∧
      Q.a₀ = extend M.A₀ ∧ Q.a₁ = extend M.A₁ := by
  obtain ⟨P, deg, div, seeds, hc, hq, ha, hb⟩ := pole_of_family M F lo hi
  obtain ⟨card, hm, Q, pole, z, c, q, a, b⟩ :=
    shifted_incidence M F P seeds hi (Δ := Γ) (Finset.Subset.rfl)
  exact ⟨card, hm, Q, by rw [pole, deg], by simpa only [pole] using div,
    z, c.trans hc, q.trans hq, a.trans ha, b.trans hb⟩

/-- Optional common polynomial shift. A multiple of the full denominator
is a multiple of the one trimmed for this family. -/
theorem shifted_low_input (lo : 1 ≤ M.overhead) (hi : M.overhead ≤ 2368)
    (T : Polynomial K) (multiple : M.E ∣ T)
    (deg : T.natDegree ≤ 131071 + M.overhead.toNat) :
    Messages6979 (fun i => M.word i - T.eval (node i)) Γ (fun γ => F.scalar γ - T) ∧
    ∃ Q : PoleData Γ (fun γ => F.scalar γ - T), Q.H.natDegree = M.overhead.toNat ∧
      Q.H ∣ extend M.E ∧ Q.z = (fun γ => embed (M.label γ)) := by
  obtain ⟨P, hp, div, seeds, _⟩ := pole_of_family M F lo hi
  have shift : P.H ∣ extend T := div.trans (Polynomial.map_dvd embed multiple)
  have bound (γ : K) (hγ : γ ∈ Γ) :
      (F.scalar γ - T).natDegree ≤ 131071 + P.H.natDegree := by
    rw [hp]
    exact (natDegree_sub_le _ _).trans (max_le (scalar_degree M F γ hγ) deg)
  obtain ⟨hm, Q, pole, labels, _⟩ :=
    shift_by_multiple (messages_of_family M F hi) P T shift (by omega) bound
  exact ⟨hm, Q, by rw [pole, hp], by simpa only [pole] using div, labels.trans seeds⟩

end Input

#print axioms messages_of_family
#print axioms Messages6979.extend_injective
#print axioms pole_of_family
#print axioms weighted_site
#print axioms section_capacity_79
#print axioms off_common_capacity
#print axioms pieces_curve_capacity_integral_79
#print axioms pieces_surface_capacity_79
#print axioms shifted_incidence
#print axioms shift_by_multiple
#print axioms residue_difference
#print axioms difference_unit
#print axioms quotient_hit_iff
#print axioms quotient_of_residue
#print axioms low_input
#print axioms shifted_of_family
#print axioms shifted_low_input

end
end Koala6979.Part19
