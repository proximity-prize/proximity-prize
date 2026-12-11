import ProximityPrize.SubmissionBinaryLower.H16JointUnion6412
import ProximityPrize.SubmissionBinaryLower.BandExhaustive6411
import ProximityPrize.SubmissionBinaryLower.Binary6410CertsT1T2
import ProximityPrize.SubmissionBinaryLower.FactorCasesS36410
import ProximityPrize.SubmissionBinaryLower.GradedTail6410
import ProximityPrize.SubmissionBinaryLower.LargeGap6412BankComplete
import ProximityPrize.SubmissionBinaryLower.BandUpperRegion6412
import ProximityPrize.SubmissionBinaryLower.Band1Mid6410
import ProximityPrize.SubmissionBinaryLower.Band1bComplement6410
import ProximityPrize.SubmissionBinaryLower.HighWeight6410
import ProximityPrize.SubmissionBinaryLower.BetaKernelProtocol6407
import ProximityPrize.SubmissionBinaryLower.StrictDensity6407
import ProximityPrize.SubmissionBinaryLower.UniformProtocol6407
import ProximityPrize.SubmissionBinaryLower.SpatialVariation6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6410LinearComplete

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6407HybridP64 (A BadOn6407 linePow eval_linePow)
open B6401FactorBound (G_val wdegBiDom_coeff_le_of_wdeg wdegBiDom_ge_natDegree_mul)
open B6407MixedTotal (three)
open BCHKSSubstitutionVanish
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem wf_bounds {F : ContactPoly (Polynomial K)}
    (hirr : Irreducible F) (hslope : F.natDegree = 1)
    (hquart : (F.coeff 1).natDegree = 4)
    (hlt : (wdeg wY F : ℚ) / (wY : ℚ) < 28 / 5) :
    5242874 ≤ wdeg wY F ∧ wdeg wY F < 5872020 := by
  have hf1_ne : F.coeff 1 ≠ 0 := by
    rw [← hslope, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hirr.ne_zero
  have hw1 : B6401SmallAlg.wdegBiDom wY (F.coeff 1) + (wY - 1) ≤ wdeg wY F := by
    simpa only [one_mul] using wdegBiDom_coeff_le_of_wdeg (le_rfl : wdeg wY F ≤ wdeg wY F) 1 hf1_ne
  have h1 := wdegBiDom_ge_natDegree_mul wY (F.coeff 1) hf1_ne
  rw [hquart] at h1
  have hwQ : (0 : ℚ) < (wY : ℚ) := by norm_num [wY]
  have hmul : (wdeg wY F : ℚ) * 5 < 28 * (wY : ℚ) := by
    have := (div_lt_div_iff₀ hwQ (by norm_num : (0 : ℚ) < 5)).mp hlt
    linarith
  have hnat : wdeg wY F * 5 < 28 * wY := by exact_mod_cast hmul
  have hw : wY = 1048575 := rfl
  rw [hw] at hw1 h1 hnat ⊢
  omega

private theorem fund_density {q : ℕ} (hq : q = 1 ∨ q = 2) : B6407Density.Funded q := by
  rcases hq with rfl | rfl
  · exact B6407Density.funded1
  · exact B6407Density.funded2

private theorem nonstationary_bound {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (lo : 5242874 ≤ f.WF) (seed : wYZ q f.F ≤ 1902)
    (hns : ¬ B6407StationaryQuartic.Stationary f)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (many : ∀ z ∈ S, A ≤ (Az z).card)
    (agree : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i)
    (bad : ∀ z ∈ S, BadOn6407 u₀ u₁ (Az z))
    (dense : ∀ z ∈ S, 2 * (f.WF : ℤ) - 6 * wY + 2 < B6407Density.density f.k (Az z)) :
    S.card ≤ 5000000000000000000 * q := by
  unfold B6407StationaryQuartic.Stationary at hns
  push Not at hns
  obtain ⟨r, s, ne⟩ := hns
  let G := B6407QuarticResidue.minor (2 * q) r s (f.F.coeff 1)
  have roots z (hz : z ∈ S) : triEval G z (P z) = 0 := by
    by_contra hne
    have mild := B6407QuarticResidue.mild_of_nonzero f lo r s z (P z) (Az z) (deg z hz)
      (fun i hi => (agree z hz i).mp hi) hne
    exact (not_le_of_gt (dense z hz)) mild
  have H : ∀ j i, ((G.coeff j).coeff i).natDegree ≤ 3804 :=
    B6407QuarticResidue.minor_seed (2 * q) r s (f.F.coeff 1) 1902 (natDegree_Z_le_of_wYZ seed 1)
  have qpos : 1 ≤ q := by clear * - hq; omega
  have found := B6407HybridP64.card_le_of_biPoly_pow u₀ u₁ q qpos G 2 3804 ne
    (B6407QuarticResidue.minor_degree _ _ _ _) H S P Az deg roots many
    (fun z hz i hi => (agree z hz i).mp hi) bad
  have hprice : max (3804 : ℚ) (B6407HybridP64.arklibBoundPowQ q 2 3804) ≤
      (5000000000000000000 * q : ℕ) := by
    rcases hq with rfl | rfl <;> decide +kernel
  exact (Nat.cast_le (α := ℚ)).mp (found.trans hprice)

private theorem spatial_stationary_bound {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (lo : 5242874 ≤ f.WF) (hi : f.WF < 5872020)
    (seed : wYZ q f.F ≤ 1902) (hs : B6407SpatialStationary.SpatialStationary f)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (many : ∀ z ∈ S, A ≤ (Az z).card)
    (agree : ∀ z ∈ S, ∀ i ∈ Az z, (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i)
    (bad : ∀ z ∈ S, BadOn6407 u₀ u₁ (Az z))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 20972) :
    S.card ≤ 5000000000000000000 * q := by
  let h := f.F.coeff 1
  have hn : h ≠ 0 := by
    intro e
    have hdeg : h.natDegree = 4 := f.quartic
    rw [e, natDegree_zero] at hdeg
    omega
  have he : h.coeff 4 ≠ 0 := by
    have dh : h.natDegree = 4 := f.quartic
    rw [← dh, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hn
  have hne : B6407SpatialStationary.testPoly h ≠ 0 := mul_ne_zero (C_ne_zero.mpr he) hn
  have hord : (B6407SpatialStationary.testPoly h).natDegree ≤ 4 :=
    natDegree_mul_le.trans (by rw [natDegree_C, zero_add]; exact f.quartic.le)
  have hH : ∀ j i, (((B6407SpatialStationary.testPoly h).coeff j).coeff i).natDegree ≤ 3804 := by
    intro j i
    change (((C (h.coeff 4) * h).coeff j).coeff i).natDegree ≤ 3804
    rw [coeff_C_mul, coeff_mul]
    apply natDegree_sum_le_of_forall_le
    intro pair _
    exact natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_Z_le_of_wYZ seed 1 4 pair.1) (natDegree_Z_le_of_wYZ seed 1 j pair.2))
  have qpos : 1 ≤ q := by clear * - hq; omega
  have root z (hz : z ∈ S) :=
    B6407SpatialStationary.vanish f lo hi hs z (P z) (Az z) (deg z hz) (many z hz) (agree z hz) (gap z hz)
  have found := B6407HybridP64.card_le_of_biPoly_pow u₀ u₁ q qpos
    (B6407SpatialStationary.testPoly h) 4 3804 hne hord hH S P Az deg root many agree bad
  have hprice : max (3804 : ℚ) (B6407HybridP64.arklibBoundPowQ q 4 3804) ≤
      (5000000000000000000 * q : ℕ) := by
    rcases hq with rfl | rfl <;> decide +kernel
  exact (Nat.cast_le (α := ℚ)).mp (found.trans hprice)

private theorem low_gap_bound {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (kcap : ∀ i, f.k i ≤ 3)
    (lo : 5242874 ≤ f.WF) (hi : f.WF < 5872020)
    (seed : wYZ q f.F ≤ 1902) (ht : mixed q f.F < 40 * q)
    (hch : B6407LabelAlphabet.charge f < 47822)
    (ncap : (three f).card ≤ 15940)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (van : ∀ z ∈ S, evalContact (evalZContact f.F z) (P z) = 0)
    (many : ∀ z ∈ S, A ≤ (Az z).card)
    (agree : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i)
    (bad : ∀ z ∈ S, BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z ∈ S, three f ⊆ Az z)
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 20972) :
    S.card ≤ 5000000000000000000 * q := by
  by_cases hhiW : 5540541 ≤ f.WF
  · have hhw := B6410HighWeight.labels hq f kcap (B6410Band1b.mixed_lower f) (by omega)
      ncap hhiW hi.le S P Az deg van many agree bad forced (fun z hz => by have := gap z hz; omega)
    omega
  · have hwf_le : f.WF ≤ 5540540 := by omega
    by_cases hmild : ∃ z ∈ S, B6407Density.Mild f.k (Az z) f.WF
    · obtain ⟨z, hz, small⟩ := hmild
      have hloQ : (5242874 : ℚ) / 1048575 ≤ (f.WF : ℚ) / wY := by
        change (5242874 : ℚ) / 1048575 ≤ (f.WF : ℚ) / 1048575
        exact div_le_div_of_nonneg_right (by exact_mod_cast lo) (by decide)
      have hhiQ : (f.WF : ℚ) / wY ≤ 28 / 5 := by
        apply (div_le_iff₀ (by decide : (0 : ℚ) < wY)).mpr
        change (f.WF : ℚ) ≤ (28 : ℚ) / 5 * 1048575
        norm_num
        exact_mod_cast hi.le
      obtain ⟨t, R, _, eq⟩ := B6407Density.of_witness f (fund_density hq) seed hloQ hhiQ (Az z) small (gap z hz)
      have outcomes a (ha : a ∈ S) :=
        eq.witnesses a (P a) (Az a) (deg a ha) (many a ha) (fun i hi' => (agree a ha i).mp hi') (van a ha) (gap a ha)
      have hle := B6407CapSound.priced_labels u₀ u₁ (t.plan.m - t.d) t.B t.plan.cap t.WP t.D q
        (BinaryWeightedMultiplicity.slotBudget q) t.witness hq eq.allowance R eq.proper eq.weight eq.degree eq.height
        S P Az deg (fun a ha => (outcomes a ha).1) many agree bad (fun a ha => (outcomes a ha).2)
      have hnat : S.card ≤ BinaryWeightedMultiplicity.slotBudget q := Nat.cast_le.mp hle
      unfold BinaryWeightedMultiplicity.slotBudget at hnat
      omega
    · have hdense : ∀ z ∈ S, 2 * (f.WF : ℤ) - 6 * wY + 2 < B6407Density.density f.k (Az z) :=
        fun z hz => lt_of_not_ge (fun small => hmild ⟨z, hz, small⟩)
      by_cases hout : B6407UniformProtocol.Outside f
      · by_cases hstat : B6407StationaryQuartic.Stationary f
        · by_cases hsp : B6407SpatialStationary.SpatialStationary f
          · exact spatial_stationary_bound hq f lo hi seed hsp S P Az deg many
              (fun z hz i hi' => (agree z hz i).mp hi') bad gap
          · exact B6407NativeLabelAssembly.native_protocol_6410 hq f lo hwf_le seed ht
              hout hstat hsp hch S P Az deg van many agree bad gap hdense
        · exact nonstationary_bound hq f lo seed hstat S P Az deg many agree bad hdense
      · unfold B6407UniformProtocol.Outside at hout
        push Not at hout
        have hu := B6407UniformFamily.labels_at_weight f hout.2 hout.1 seed S P Az deg many
          (fun z hz i hi' => (agree z hz i).mp hi') van
        rcases hq with rfl | rfl <;> omega

private theorem card_filter_exists_le {α β : Type*} [DecidableEq α]
    (S : Finset α) (T : Finset β) (p : β → α → Prop) [∀ b a, Decidable (p b a)]
    [DecidablePred fun a => ∃ b ∈ T, p b a] :
    (S.filter fun a => ∃ b ∈ T, p b a).card ≤ ∑ b ∈ T, (S.filter fun a => p b a).card := by
  have hsub : (S.filter fun a => ∃ b ∈ T, p b a) ⊆ T.biUnion fun b => S.filter fun a => p b a := by
    intro a ha
    obtain ⟨haS, b, hbT, hba⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_biUnion.mpr ⟨b, hbT, Finset.mem_filter.mpr ⟨haS, hba⟩⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

private theorem hard_quartic_model_bound {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (hz : wYZ q f.F ≤ 198) (hlo : 5242874 ≤ f.WF) (hhi : f.WF < 5872020)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (onF : ∀ z ∈ S, evalContact (evalZContact f.F z) (P z) = 0)
    (many : ∀ z ∈ S, A ≤ (Az z).card)
    (agree : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i)
    (bad : ∀ z ∈ S, BadOn6407 u₀ u₁ (Az z)) :
    S.card ≤ 5_500_000_000_000_000_000 * q := by
  have hz1902 : wYZ q f.F ≤ 1902 := hz.trans (by decide)
  by_cases hhigh1 : 106 * q + 1 ≤ mixed q f.F
  · have hh := BinaryHighFactor6410.high_factor hq f hz1902 hlo hhi.le hhigh1
      S P Az deg many (fun z hz' i hi' => (agree z hz' i).mp hi') onF bad
    rcases hq with rfl | rfl <;> omega
  · have hht106 : mixed q f.F ≤ 106 * q := by omega
    rcases B6410GroupedAlphabet.labels_or_small hq f hht106 S P Az deg onF many agree bad with hbig | hsmall
    · omega
    · have hch_le : B6407LabelAlphabet.charge f ≤ 47821 := by
        unfold B6407LabelAlphabet.charge
        unfold B6410GroupedAlphabet.twiceCharge at hsmall
        omega
      have h3_forced : (three f).card = (B6407LabelAlphabet.forced f).card := by
        unfold three B6407LabelAlphabet.forced; congr 1
      have hncap_filter : (Finset.univ.filter fun i => f.k i = 3).card ≤ 15940 := by
        change (B6407LabelAlphabet.forced f).card ≤ 15940
        unfold B6410GroupedAlphabet.twiceCharge at hsmall
        omega
      have hncap_three : (three f).card ≤ 15940 := by
        rw [h3_forced]; exact hncap_filter
      by_cases hhigh2 : 40 * q ≤ mixed q f.F
      · have hh := BinaryHighFactor6410.high_factor_of_order_three_cap hq f hz1902 hlo hhi.le hhigh2
          hncap_filter S P Az deg many (fun z hz' i hi' => (agree z hz' i).mp hi') onF bad
        rcases hq with rfl | rfl <;> omega
      · have hht40 : mixed q f.F < 40 * q := by omega
        have hmix198 : mixed q f.F ≤ 198 * q := by omega
        have kcap (i : I) : f.k i ≤ 3 :=
          BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
        let Sbad : Finset K :=
          S.filter fun z => ∃ i ∈ three f, (B6407LabelFibre.leading f i).eval z = 0
        have hSbad_card : Sbad.card ≤ 15940 * (106 * q) := by
          have ze (i : I) (hi3 : i ∈ three f) :
              (S.filter fun z => (B6407LabelFibre.leading f i).eval z = 0).card ≤ 106 * q := by
            have hex : B6407LabelFibre.exceptional f i :=
              B6407LabelFibre.order_three_exceptional f i (Finset.mem_filter.mp hi3).2
            have nz : B6407LabelFibre.leading f i ≠ 0 := B6407LabelFibre.leading_ne f i hex
            have dg : (B6407LabelFibre.leading f i).natDegree ≤ 106 * q :=
              B6407LabelFibre.leading_seed_cap f hht106 i
            calc (S.filter fun z => (B6407LabelFibre.leading f i).eval z = 0).card
                ≤ (B6407LabelFibre.leading f i).roots.toFinset.card := by
                  apply Finset.card_le_card; intro z hz'
                  rw [Multiset.mem_toFinset, Polynomial.mem_roots nz, Polynomial.IsRoot.def]
                  exact (Finset.mem_filter.mp hz').2
              _ ≤ (B6407LabelFibre.leading f i).roots.card := Multiset.toFinset_card_le _
              _ ≤ (B6407LabelFibre.leading f i).natDegree := Polynomial.card_roots' _
              _ ≤ 106 * q := dg
          calc Sbad.card
              ≤ ∑ i ∈ three f, (S.filter fun z => (B6407LabelFibre.leading f i).eval z = 0).card :=
                card_filter_exists_le S (three f) fun i z => (B6407LabelFibre.leading f i).eval z = 0
            _ ≤ ∑ _i ∈ three f, (106 * q) := Finset.sum_le_sum ze
            _ = (three f).card * (106 * q) := by simp
            _ ≤ 15940 * (106 * q) := Nat.mul_le_mul_right _ hncap_three
        let S' := S.filter fun z => ¬ ∃ i ∈ three f, (B6407LabelFibre.leading f i).eval z = 0
        have hS'_sub : S' ⊆ S := Finset.filter_subset _ S
        have hforced (z : K) (hz' : z ∈ S') : three f ⊆ Az z := by
          have hzS : z ∈ S := (Finset.mem_filter.mp hz').1
          have hzNB : ¬ ∃ i ∈ three f, (B6407LabelFibre.leading f i).eval z = 0 := (Finset.mem_filter.mp hz').2
          intro i hi3
          have safe : (B6407LabelFibre.leading f i).eval z ≠ 0 := fun h0 => hzNB ⟨i, hi3, h0⟩
          exact (agree z hzS i).mpr
            (B6407LabelFibre.order_three_fits f i (Finset.mem_filter.mp hi3).2 z safe (P z) (onF z hzS))
        let Sb2 := S'.filter fun z => 27000 ≤ G_val f.WF f.k (Az z)
        let Sb1 := S'.filter fun z => 20972 ≤ G_val f.WF f.k (Az z) ∧ G_val f.WF f.k (Az z) ≤ 26999
        let Slo := S'.filter fun z => G_val f.WF f.k (Az z) < 20972
        have hlo_card : Slo.card ≤ 5_000_000_000_000_000_000 * q :=
          low_gap_bound hq f kcap hlo hhi hz1902 hht40 (by omega) hncap_three Slo P Az
            (fun z hz' => deg z (hS'_sub (Finset.mem_filter.mp hz').1))
            (fun z hz' => onF z (hS'_sub (Finset.mem_filter.mp hz').1))
            (fun z hz' => many z (hS'_sub (Finset.mem_filter.mp hz').1))
            (fun z hz' => agree z (hS'_sub (Finset.mem_filter.mp hz').1))
            (fun z hz' => bad z (hS'_sub (Finset.mem_filter.mp hz').1))
            (fun z hz' => hforced z (Finset.mem_filter.mp hz').1)
            (fun z hz' => (Finset.mem_filter.mp hz').2)
        have hclean_cover : S.card ≤ Sbad.card+S'.card := by
          have cover : S⊆Sbad∪S' := by
            intro z hz
            by_cases zb : ∃ i∈three f,(B6407LabelFibre.leading f i).eval z=0
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,zb⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,zb⟩)
          exact (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
        have bank (U : Finset K) (sub : U⊆S') {cut fee : ℕ}
            (rec : ∀ (L : Finset K) (P' : K→K[X]) (Az' : K→Finset I),
              (∀ z∈L,(P' z).natDegree≤wY) →
              (∀ z∈L,evalContact (evalZContact f.F z) (P' z)=0) →
              (∀ z∈L,1481948≤(Az' z).card) →
              (∀ z∈L,∀ i∈Az' z,(P' z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i) →
              (∀ z∈L,BadOn6407 u₀ u₁ (Az' z)) →
              (∀ z∈L,∀ i,f.k i=3 → i∈Az' z) →
              (∀ z∈L,(cut:ℤ)≤G_val f.WF f.k (Az' z)) → L.card≤fee*q)
            (g : ∀ z∈U,(cut:ℤ)≤G_val f.WF f.k (Az z)) : U.card≤fee*q :=
          rec U P Az (fun z h => deg z (hS'_sub (sub h))) (fun z h => onF z (hS'_sub (sub h)))
            (fun z h => many z (hS'_sub (sub h))) (fun z h i hi => (agree z (hS'_sub (sub h)) i).mp hi)
            (fun z h => bad z (hS'_sub (sub h))) (fun z h i h3 => hforced z (sub h)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩)) g
        by_cases hw1 : f.WF≤5454042
        · let U := S'.filter fun z => 20972≤G_val f.WF f.k (Az z)
          have paid := bank U (Finset.filter_subset _ _) (cut:=20972) (fee:=499990000000000000)
            (B6412GapBank.band1OriginalLabels hq f hht40.le hlo hw1 hncap_filter)
            (fun z h => (Finset.mem_filter.mp h).2)
          have cover : S'⊆U∪Slo := by
            intro z hz
            by_cases g : 20972≤G_val f.WF f.k (Az z)
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,g⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,by omega⟩)
          have h := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
          omega
        by_cases already : S.card≤5500000000000000000*q
        · exact already
        have hb2 : Sb2.card≤199999000000000000*q := by
          by_cases lower : f.WF≤5516281
          · exact bank Sb2 (Finset.filter_subset _ _) (cut:=27000)
              (B6412GapBank.OriginalBand2R0Labels hq f hht40.le hlo lower hncap_filter)
              (fun z h => (Finset.mem_filter.mp h).2)
          by_cases upper : 5523450≤f.WF
          · exact bank Sb2 (Finset.filter_subset _ _) (cut:=27000)
              (B6412GapBank.OriginalBand2R2Labels hq f hht40.le upper hhi.le hncap_filter)
              (fun z h => (Finset.mem_filter.mp h).2)
          by_cases hit : ∃ z∈S',27000≤G_val f.WF f.k (Az z)
          · let U := S'.filter fun z => 27500≤G_val f.WF f.k (Az z)
            have big := bank U (Finset.filter_subset _ _) (cut:=27500) (fee:=200490000000000000)
              (B6412GapBank.RaisedBand2R1Labels hq f hht40.le (by omega) (by omega) hncap_filter)
              (fun z h => (Finset.mem_filter.mp h).2)
            have all := B6412BandEdges.hard_fiber_bound hq f (by omega) (by omega) hht106 hch_le S' P Az
              (fun z h => deg z (hS'_sub h)) (fun z h => onF z (hS'_sub h)) (fun z h => many z (hS'_sub h))
              (fun z h => agree z (hS'_sub h)) (fun z h => bad z (hS'_sub h)) hforced hlo_card big hit
            exact (already (by omega)).elim
          · have empty : Sb2=∅ := Finset.not_nonempty_iff_eq_empty.mp (by
              intro ex
              obtain ⟨z,h⟩ := ex
              have mem := Finset.mem_filter.mp h
              exact hit ⟨z,mem.1,mem.2⟩)
            simp [empty]
        have jointFail (hw : f.WF≤5540540) : B6412JointH16Total.Failed f ∧ B6407H16Total.Failed f := by
          constructor
          · rcases B6412JointH16Union.labels_or_failed hq f hlo hw hz1902 hht106 kcap hncap_three S' P Az
              (fun z h => deg z (hS'_sub h)) (fun z h => onF z (hS'_sub h))
              (fun z h => many z (hS'_sub h)) (fun z h => agree z (hS'_sub h))
              (fun z h => bad z (hS'_sub h)) hb2 with paid|failed
            · exfalso
              apply already
              omega
            · exact failed
          · rcases B6412OldJointUnion.labels_or_failed hq f hlo hw hz1902 hht106 kcap hncap_three S' P Az
              (fun z h => deg z (hS'_sub h)) (fun z h => onF z (hS'_sub h))
              (fun z h => many z (hS'_sub h)) (fun z h => agree z (hS'_sub h))
              (fun z h => bad z (hS'_sub h)) hb2 with paid|failed
            · exfalso
              apply already
              omega
            · exact failed
        have hb1 : Sb1.card ≤ 199_999_000_000_000_000 * q := by
          exact B6411FullBandNative.labels hq f (by omega) hhi hz1902 hht40 hch_le Sb1 P Az
              (fun z hz' => deg z (hS'_sub (Finset.mem_filter.mp hz').1))
              (fun z hz' => onF z (hS'_sub (Finset.mem_filter.mp hz').1))
              (fun z hz' => many z (hS'_sub (Finset.mem_filter.mp hz').1))
              (fun z hz' => agree z (hS'_sub (Finset.mem_filter.mp hz').1))
              (fun z hz' => bad z (hS'_sub (Finset.mem_filter.mp hz').1))
              (fun z hz' => (Finset.mem_filter.mp hz').2) jointFail
        have hcov : S ⊆ Sbad ∪ (Sb2 ∪ (Sb1 ∪ Slo)) := by
          intro z hzS
          by_cases hB : ∃ i ∈ three f, (B6407LabelFibre.leading f i).eval z = 0
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzS, hB⟩)
          · have hzS' : z ∈ S' := Finset.mem_filter.mpr ⟨hzS, hB⟩
            by_cases hg2 : 27000 ≤ G_val f.WF f.k (Az z)
            · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzS', hg2⟩))
            · by_cases hg1 : 20972 ≤ G_val f.WF f.k (Az z)
              · exact Finset.mem_union_right _ (Finset.mem_union_right _
                  (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzS', hg1, by omega⟩)))
              · exact Finset.mem_union_right _ (Finset.mem_union_right _
                  (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzS', by omega⟩)))
        have htot := (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add hSbad_card ((Finset.card_union_le _ _).trans
            (Nat.add_le_add hb2 ((Finset.card_union_le _ _).trans (Nat.add_le_add hb1 hlo_card))))))
        rcases hq with rfl | rfl <;> omega

theorem linear_bound_6410 :
    B6410FactorCases.LinearFactorBound 5_500_000_000_000_000_000 11_000_000_000_000_000_000 := by
  classical
  intro u₀ u₁ q hq F irr invariant slope hw _ hz S P Az deg onF many agree bad
  let W := wdeg wY F
  obtain ⟨fc, hF_eq, _⟩ :=
    (mem_kerD_iff_exists_unique_coords (wY := wY) (W := W) (s := 1) (by decide) F).mp
      ⟨invariant, slope.le, le_rfl⟩
  by_cases case4 : (F.coeff 1).natDegree = 4 ∧ (F.coeff 0).natDegree ≤ 5 ∧ (W : ℚ) / wY < 28 / 5
  · -- Hard quartic linear factor!
    obtain ⟨hquart, hdeg0, hlt⟩ := case4
    have ⟨hlo, hhi⟩ := wf_bounds irr slope hquart hlt
    have hdeg_all : ∀ j, (F.coeff j).natDegree ≤ 5 := by
      intro j
      rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hj2
      · exact hdeg0
      · omega
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < j)]; simp
    let Loc (i : I) : LocalPoly (Polynomial K) :=
      B6402PrimarySystem.localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) fc
    have hLoc_ne (i : I) : Loc i ≠ 0 :=
      B6401PointSurplus.localShift_ne_zero (Polynomial.C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ q i) fc
        (hF_eq ▸ irr.ne_zero)
    let k (i : I) : ℕ := B6401PointSurplus.exactTwOrd (Loc i)
    let f : Model u₀ u₁ q := {
      WF := W
      fc := fc
      F := F
      eq := hF_eq
      fw := rfl
      qz := hz.trans (by decide)
      slope := slope
      invariant := invariant
      irreducible := irr
      lifted := B6401Main.irreducible_liftCRat_of_irred irr (by omega)
      degree := hdeg_all
      quartic := hquart
      k := k
      ord := fun i => B6401PointSurplus.twOrdGE_exactTwOrd (hLoc_ne i)
      exactOrd := fun i => B6401PointSurplus.exists_twCoeff_exactTwOrd (hLoc_ne i)
      lower := (by decide : wY - 1 ≤ 5242874).trans hlo
    }
    have hcard_cap : S.card ≤ 5_500_000_000_000_000_000 * q :=
      hard_quartic_model_bound hq f hz hlo hhi S P Az deg onF many agree bad
    have hQ : (S.card : ℚ) ≤ ((5_500_000_000_000_000_000 * q : ℕ) : ℚ) := by exact_mod_cast hcard_cap
    rcases hq with rfl | rfl <;> (simp only [↓reduceIte, show (2 : ℕ) ≠ 1 by decide]; norm_num at hQ ⊢; linarith)
  · -- Outside hard quartic: `B6410CertsT1T2.small_linear` (`≤ 1.2e18`)!
    have hW_cMax : (W : ℚ) / (wY : ℚ) ≤ B6410CertsT1T2.cMax := by
      rw [div_le_iff₀ (by decide : (0 : ℚ) < wY)]
      have h : (W : ℚ) ≤ 20747271 := by exact_mod_cast hw
      norm_num [wY, B6410CertsT1T2.cMax]
      linarith
    have ci := B6410CertsT1T2.small_linear u₀ u₁ hq hW_cMax le_rfl fc
      (hF_eq ▸ B6401Main.irreducible_liftCRat_of_irred irr (by omega))
      (hF_eq ▸ slope) (by rw [← hF_eq]) (hF_eq ▸ hz) S P Az deg (hF_eq ▸ onF) many agree bad (hF_eq ▸ case4)
    rcases hq with rfl | rfl <;> (simp only [↓reduceIte, show (2 : ℕ) ≠ 1 by decide]; exact ci.trans (by norm_num))

end ProximityPrize.SubmissionBinaryLower.B6410LinearComplete
