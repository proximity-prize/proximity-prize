import ProximityPrize.SubmissionLower.Jet4_SymbolicPower
import ProximityPrize.SubmissionLower.Low48BentCycleCap

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-!
# Core Reusable Algebraic Engine for `Subcase 2b` (`Jet4_Subcase2bCore`)

Self-contained algebraic building blocks in namespace `Koala6978.Jet4.Subcase2bCore`:
1. **Section 1 (`SubspaceAvoidance`):**
   - Finite-field subspace covering avoidance (`exists_notMem_biUnion_proper_submodules_fin`):
     over `[Field k] [Fintype k]`, a `k`-vector space cannot be covered by `< Fintype.card k`
     proper `k`-subspaces (plus infinite-field companion).
   - Weighted degree additivity `weightedTotalDegree_mul_eq` over any field `k`, yielding
     `card_normalizedFactors_le_totalDegree` and `shape4_mul_eq`.
   - Coprime-partner extraction `exists_coprime_in_submodule_fin` / `_infinite` / `exists_coprime_row4K`
     (`|K1.K| ≥ K1.p = 2,130,706,433 > 15,000`).
2. **Section 2 (`SubBoxGrassmannGCD`):**
   - `shape4`, `Box4Submodule`, `LinearBoxSubmodule`, and `quotientSubmodule`.
   - Grassmann intersection lower bound `grassmann_inf_finrank`.
   - UFD common-divisor extraction `exists_gcd_quotient_submodule` + downward box shifting
     `quotientSubmodule_le_box4_sub` / `quotientSubmodule_le_linearBox_sub`.
   - Combined Sub-Box Grassmann + GCD Splitting + Coprime Pair lemmas
     (`subbox_grassmann_gcd_split_fin`, `subbox_grassmann_gcd_split_infinite`).
3. **Section 3 (`R7MultihomogSymbolic`):**
   - Tri-homogenization `R₇ = MvPolynomial (Fin 7) k` (`y₀, y₁, y₂, y₃` + `z_b, z_j, z_t`)
     and injective ring hom `triHomogMap : R₇ →+* MvPolynomial (Fin 3) R₄`.
   - Height-preserving prime homogenization `triHomogIdeal P`, finite-intersection Hochster–Huneke
     `(⋂_{P ∈ T} P^*)^{(2r)} ⊆ (⋂_{P ∈ T} P^*)^r` (`triHomog_symbolicPower_two_mul_le_pow`),
     and the arbitrary non-negative linear weight `W(b, j, t) = W_b * b + W_j * j + W_t * t`
     bound `r7_symbolic_power_weight_bound : r * C_W ≤ 2 * linWeight W_b W_j W_t (shape4 f)`.
4. **Section 4 (`MultiPrimeCauchyGreedy`):**
   - Pure-`ℕ` weighted Cauchy–Schwarz `nat_weighted_cauchy_schwarz`.
   - Head/tail mass Abel identities `sum_tsub_sq_mul_eq_sum_headMass`,
     `sum_tsub_sq_mul_add_tailMass`, `sum_tsub_mul_eq_sum_headMass`, `sum_tsub_mul_add_tailMass`.
   - Pure-`ℕ` greedy LP optimality `greedy_weighted_sum_le` and `greedy_sum_sq_le`.
5. **Section 5 (`BentBilinearForm`):**
   - Direct 5D `B_A (g₀ p q : K1_13.Shape) : ℕ` wrapper over `Low48Price.ambientMix`,
     with exact symmetry `B_A_symm`, exact Chamber-positive bilinear expansion,
     bilinearity (`B_A_add_left`, `B_A_add_right`), and monotonicity (`B_A_mono_left`,
     `B_A_mono_right`, `B_A_mono`).
-/

namespace Koala6978.Jet4.Subcase2bCore

noncomputable section

/-! ## Section 1: Finite-Field & Infinite-Field Subspace Covering Avoidance -/

section SubspaceAvoidance

open MvPolynomial Finset UniqueFactorizationMonoid
open scoped BigOperators

/-- **Finite-field subspace covering avoidance:**
Over a finite field `k`, a `k`-vector space `V` cannot be covered by fewer than `Fintype.card k`
proper `k`-subspaces. -/
theorem exists_notMem_biUnion_proper_submodules_fin {k V ι : Type*} [Field k] [Fintype k]
    [AddCommGroup V] [Module k V] [DecidableEq ι]
    (S : Finset ι) (U : ι → Submodule k V)
    (hcard : S.card < Fintype.card k) (hprop : ∀ i ∈ S, U i ≠ ⊤) :
    ∃ v : V, ∀ i ∈ S, v ∉ U i := by
  classical
  by_contra hcov
  push Not at hcov
  let P : ℕ → Prop := fun m => ∃ T : Finset ι, T ⊆ S ∧ T.card = m ∧ ∀ v : V, ∃ i ∈ T, v ∈ U i
  have hex : ∃ m, P m := ⟨S.card, S, Subset.rfl, rfl, hcov⟩
  let m₀ := Nat.find hex
  obtain ⟨T, hTS, hTcard, hTcov⟩ := Nat.find_spec hex
  have hTne : T.Nonempty := by
    obtain ⟨i, hi, _⟩ := hTcov 0
    exact ⟨i, hi⟩
  obtain ⟨i₀, hi₀⟩ := hTne
  have hmin : ¬ ∀ v : V, ∃ j ∈ T.erase i₀, v ∈ U j := by
    intro hsmall
    have hlt : (T.erase i₀).card < m₀ := by
      rw [Finset.card_erase_of_mem hi₀]
      change T.card - 1 < Nat.find hex
      rw [← hTcard]
      exact Nat.sub_lt (Finset.card_pos.mpr ⟨i₀, hi₀⟩) Nat.one_pos
    exact Nat.find_min hex hlt
      ⟨T.erase i₀, (Finset.erase_subset i₀ T).trans hTS, rfl, hsmall⟩
  push Not at hmin
  obtain ⟨u, hu⟩ := hmin
  have hui₀ : u ∈ U i₀ := by
    obtain ⟨j, hjT, hjU⟩ := hTcov u
    by_cases hji : j = i₀
    · rwa [← hji]
    · exact (hu j (Finset.mem_erase.mpr ⟨hji, hjT⟩) hjU).elim
  have hneTop : U i₀ ≠ ⊤ := hprop i₀ (hTS hi₀)
  obtain ⟨w, hw⟩ : ∃ w : V, w ∉ U i₀ := by
    by_contra hall
    push Not at hall
    exact hneTop (eq_top_iff.mpr fun x _ => hall x)
  have hline : ∀ t : k, ∃ j : ↥(T.erase i₀), w + t • u ∈ U j.val := by
    intro t
    obtain ⟨j, hjT, hjU⟩ := hTcov (w + t • u)
    have hji : j ≠ i₀ := by
      intro hEq
      subst hEq
      have htu : t • u ∈ U j := (U j).smul_mem t hui₀
      have hsub := (U j).sub_mem hjU htu
      rw [add_sub_cancel_right] at hsub
      exact hw hsub
    exact ⟨⟨j, Finset.mem_erase.mpr ⟨hji, hjT⟩⟩, hjU⟩
  choose g hg using hline
  have hcard_lt : Fintype.card ↥(T.erase i₀) < Fintype.card k := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem hi₀]
    exact (Nat.sub_le T.card 1).trans_lt ((Finset.card_le_card hTS).trans_lt hcard)
  obtain ⟨t₁, t₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard_lt
  have h1 : w + t₁ • u ∈ U (g t₁).val := hg t₁
  have h2 : w + t₂ • u ∈ U (g t₁).val := heq ▸ hg t₂
  have hdiff : (t₁ - t₂) • u ∈ U (g t₁).val := by
    have hsub := (U (g t₁).val).sub_mem h1 h2
    have hEq : (w + t₁ • u) - (w + t₂ • u) = (t₁ - t₂) • u := by
      rw [sub_smul]; abel
    rwa [hEq] at hsub
  have hunit : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr hne
  have hu_mem : u ∈ U (g t₁).val := by
    have hsm := (U (g t₁).val).smul_mem (t₁ - t₂)⁻¹ hdiff
    rwa [smul_smul, inv_mul_cancel₀ hunit, one_smul] at hsm
  exact hu (g t₁).val (g t₁).property hu_mem

/-- **Infinite-field subspace covering avoidance:**
Over an infinite field `k`, a `k`-vector space `V` cannot be covered by any finite family
of proper `k`-subspaces. -/
theorem exists_notMem_biUnion_proper_submodules_infinite {k V ι : Type*} [Field k] [Infinite k]
    [AddCommGroup V] [Module k V]
    (S : Finset ι) (U : ι → Submodule k V) (hprop : ∀ i ∈ S, U i ≠ ⊤) :
    ∃ v : V, ∀ i ∈ S, v ∉ U i := by
  obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun i : ↥S => U i.val) (fun i => hprop i.val i.property)
  exact ⟨v, fun i hi => hv ⟨i, hi⟩⟩

/-- Cardinality lower bound `K1.p ≤ Fintype.card K1.K` (`2,130,706,433 ≤ |K1.K|`). -/
theorem k1_p_le_card_K : K1.p ≤ Fintype.card K1.K := by
  have _ : Fact (Nat.Prime K1.p) := ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩
  have hinj : Function.Injective (ZMod.castHom (dvd_refl K1.p) K1.K) :=
    RingHom.injective _
  have hle := Fintype.card_le_of_injective _ hinj
  rwa [ZMod.card K1.p] at hle

/-- Explicit bound `15000 < Fintype.card K1.K` (with huge margin: `K1.p = 2,130,706,433`). -/
theorem card_K_gt_15000 : 15000 < Fintype.card K1.K :=
  (by decide : 15000 < K1.p).trans_le k1_p_le_card_K

/-- No irreducible polynomial divides every element of the submodule `W`. -/
def HasNoCommonDivisor {n : ℕ} {k : Type*} [Field k]
    (W : Submodule k (MvPolynomial (Fin n) k)) : Prop :=
  ∀ p : MvPolynomial (Fin n) k, Irreducible p → ∃ g ∈ W, ¬ p ∣ g

/-- Exact weighted-degree additivity `(a * b).weightedTotalDegree w = a.weightedTotalDegree w + b.weightedTotalDegree w`
over any field `k` for nonzero polynomials `a, b`. -/
theorem weightedTotalDegree_mul_eq {n : ℕ} {k : Type*} [Field k] (w : Fin n → ℕ)
    {a b : MvPolynomial (Fin n) k} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).weightedTotalDegree w = a.weightedTotalDegree w + b.weightedTotalDegree w := by
  classical
  apply le_antisymm (MvPolynomial.weightedTotalDegree_mul_le w a b)
  let key : (Fin n →₀ ℕ) → ℕ ×ₗ Lex (Fin n →₀ ℕ) := fun m => toLex (Finsupp.weight w m, toLex m)
  have hkey_inj : Function.Injective key := fun m₁ m₂ h => by
    have h2 := congrArg (fun x => (ofLex x).2) h
    exact toLex.injective h2
  have hkey_add : ∀ m₁ m₂ : Fin n →₀ ℕ, key (m₁ + m₂) =
      toLex ((ofLex (key m₁)).1 + (ofLex (key m₂)).1, (ofLex (key m₁)).2 + (ofLex (key m₂)).2) := by
    intro m₁ m₂
    simp only [key, map_add]
    rfl
  have hmax : ∀ {S : Finset (Fin n →₀ ℕ)}, S.Nonempty →
      ∃ m ∈ S, ∀ u ∈ S, key u ≤ key m := fun {S} hS => by
    obtain ⟨m, hm, hge⟩ := Finset.exists_max_image S key hS
    exact ⟨m, hm, hge⟩
  obtain ⟨ma, hma, hma_max⟩ := hmax (MvPolynomial.support_nonempty.mpr ha)
  obtain ⟨mb, hmb, hmb_max⟩ := hmax (MvPolynomial.support_nonempty.mpr hb)
  have hwa : Finsupp.weight w ma = a.weightedTotalDegree w := by
    apply le_antisymm
    · exact Finset.le_sup (f := fun m => Finsupp.weight w m) hma
    · exact Finset.sup_le fun u hu => by
        have hle := hma_max u hu
        rcases lt_or_eq_of_le hle with hlt | heq
        · rw [Prod.Lex.lt_iff] at hlt
          rcases hlt with h1 | ⟨h1, _⟩
          · exact h1.le
          · exact h1.le
        · exact (congrArg (fun x => (ofLex x).1) heq).le
  have hwb : Finsupp.weight w mb = b.weightedTotalDegree w := by
    apply le_antisymm
    · exact Finset.le_sup (f := fun m => Finsupp.weight w m) hmb
    · exact Finset.sup_le fun u hu => by
        have hle := hmb_max u hu
        rcases lt_or_eq_of_le hle with hlt | heq
        · rw [Prod.Lex.lt_iff] at hlt
          rcases hlt with h1 | ⟨h1, _⟩
          · exact h1.le
          · exact h1.le
        · exact (congrArg (fun x => (ofLex x).1) heq).le
  have hunique : ∀ u ∈ a.support, ∀ v ∈ b.support, u + v = ma + mb → u = ma ∧ v = mb := by
    intro u hu v hv huv
    have h1 := hma_max u hu
    have h2 := hmb_max v hv
    have hlt_imp : ∀ {x y : ℕ ×ₗ Lex (Fin n →₀ ℕ)}, x ≤ y → x ≠ y → x < y :=
      fun hle hne => lt_of_le_of_ne hle hne
    have hadd_lt_left : ∀ {x₁ y₁ x₂ y₂ : ℕ ×ₗ Lex (Fin n →₀ ℕ)},
        x₁ < y₁ → x₂ ≤ y₂ →
        toLex ((ofLex x₁).1 + (ofLex x₂).1, (ofLex x₁).2 + (ofLex x₂).2) <
        toLex ((ofLex y₁).1 + (ofLex y₂).1, (ofLex y₁).2 + (ofLex y₂).2) := by
      intro x₁ y₁ x₂ y₂ hlt₁ hle₂
      rw [Prod.Lex.lt_iff] at hlt₁ ⊢
      simp only [ofLex_toLex]
      rcases lt_or_eq_of_le hle₂ with hlt₂ | rfl
      · rw [Prod.Lex.lt_iff] at hlt₂
        rcases hlt₁ with h1 | ⟨h1, h1'⟩ <;> rcases hlt₂ with h2 | ⟨h2, h2'⟩
        · exact Or.inl (Nat.add_lt_add h1 h2)
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by omega, add_lt_add h1' h2'⟩
      · rcases hlt₁ with h1 | ⟨h1, h1'⟩
        · exact Or.inl (Nat.add_lt_add_right h1 _)
        · exact Or.inr ⟨by omega, add_lt_add_of_lt_of_le h1' le_rfl⟩
    have hu_eq : u = ma := by
      by_contra hne
      have hlt := hadd_lt_left (hlt_imp h1 (fun he => hne (hkey_inj he))) h2
      rw [← hkey_add, ← hkey_add, huv] at hlt
      exact lt_irrefl _ hlt
    exact ⟨hu_eq, add_left_cancel (hu_eq ▸ huv)⟩
  have hcoeff : (a * b).coeff (ma + mb) = a.coeff ma * b.coeff mb := by
    rw [MvPolynomial.coeff_mul]
    rw [Finset.sum_eq_single (ma, mb)]
    · intro x hx hne
      rw [Finset.mem_antidiagonal] at hx
      by_cases h1 : x.1 ∈ a.support
      · by_cases h2 : x.2 ∈ b.support
        · obtain ⟨rfl, rfl⟩ := hunique x.1 h1 x.2 h2 hx
          exact (hne rfl).elim
        · rw [MvPolynomial.notMem_support_iff.mp h2, mul_zero]
      · rw [MvPolynomial.notMem_support_iff.mp h1, zero_mul]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_antidiagonal.mpr rfl)
  have hmem : ma + mb ∈ (a * b).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hma) (MvPolynomial.mem_support_iff.mp hmb)
  have hle : Finsupp.weight w (ma + mb) ≤ (a * b).weightedTotalDegree w :=
    Finset.le_sup (f := fun m => Finsupp.weight w m) hmem
  rwa [map_add, hwa, hwb] at hle

/-- Exact total-degree additivity over any field `k`. -/
theorem totalDegree_mul_eq {n : ℕ} {k : Type*} [Field k]
    {a b : MvPolynomial (Fin n) k} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).totalDegree = a.totalDegree + b.totalDegree := by
  have h := weightedTotalDegree_mul_eq (1 : Fin n → ℕ) ha hb
  simpa only [MvPolynomial.weightedTotalDegree_one] using h

/-- Every irreducible polynomial in `MvPolynomial (Fin n) k` has `totalDegree ≥ 1`. -/
theorem one_le_totalDegree_of_irreducible {n : ℕ} {k : Type*} [Field k]
    {p : MvPolynomial (Fin n) k} (hp : Irreducible p) : 1 ≤ p.totalDegree := by
  by_contra h
  have h0 : p.totalDegree = 0 := by omega
  have hC : p = MvPolynomial.C (p.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
  have hc : p.coeff 0 ≠ 0 := fun hz => hp.ne_zero (by rw [hC, hz, map_zero])
  exact hp.not_isUnit (hC ▸ (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C)

/-- A nonzero polynomial `f` has at most `f.totalDegree` irreducible factors (counting multiplicity). -/
theorem card_normalizedFactors_le_totalDegree {n : ℕ} {k : Type*} [Field k]
    [NormalizationMonoid (MvPolynomial (Fin n) k)]
    {f : MvPolynomial (Fin n) k} (hf : f ≠ 0) :
    (normalizedFactors f).card ≤ f.totalDegree := by
  classical
  have hprod : Associated (normalizedFactors f).prod f := prod_normalizedFactors hf
  obtain ⟨u, hu⟩ := hprod
  have hu0 : (u : MvPolynomial (Fin n) k) ≠ 0 := u.isUnit.ne_zero
  have hp0 : (normalizedFactors f).prod ≠ 0 := fun hz => hf (by rw [← hu, hz, zero_mul])
  have hdeg_eq : f.totalDegree = (normalizedFactors f).prod.totalDegree +
      (u : MvPolynomial (Fin n) k).totalDegree := by
    conv_lhs => rw [← hu]
    rw [totalDegree_mul_eq hp0 hu0]
  have hms : ∀ (M : Multiset (MvPolynomial (Fin n) k)),
      (∀ p ∈ M, Irreducible p) → M.card ≤ M.prod.totalDegree := by
    intro M
    induction M using Multiset.induction_on with
    | empty => intro _; simp
    | cons p M ih =>
      intro hM
      have hp : Irreducible p := hM p (Multiset.mem_cons_self p M)
      have hM' : ∀ q ∈ M, Irreducible q := fun q hq => hM q (Multiset.mem_cons_of_mem hq)
      have hM0 : M.prod ≠ 0 := by
        intro hz
        rw [Multiset.prod_eq_zero_iff] at hz
        exact (hM' 0 hz).ne_zero rfl
      rw [Multiset.card_cons, Multiset.prod_cons, totalDegree_mul_eq hp.ne_zero hM0]
      have h1 := one_le_totalDegree_of_irreducible hp
      have h2 := ih hM'
      omega
  have hle := hms (normalizedFactors f) (fun p hp => irreducible_of_normalized_factor p hp)
  omega

/-- Coprimality criterion in a UFD: if no irreducible factor of `f₁` divides `f₂`, then
`IsRelPrime f₁ f₂`. -/
theorem isRelPrime_of_forall_normalizedFactors_not_dvd {n : ℕ} {k : Type*} [Field k]
    [NormalizationMonoid (MvPolynomial (Fin n) k)]
    {f₁ f₂ : MvPolynomial (Fin n) k} (hf₁ : f₁ ≠ 0)
    (hndvd : ∀ p ∈ normalizedFactors f₁, ¬ p ∣ f₂) :
    IsRelPrime f₁ f₂ := by
  intro d hd₁ hd₂
  by_contra hnu
  have hd0 : d ≠ 0 := fun hz => hf₁ (zero_dvd_iff.mp (hz ▸ hd₁))
  obtain ⟨p, hp_irr, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hd0
  obtain ⟨q, hq_mem, hqp⟩ := exists_mem_normalizedFactors_of_dvd hf₁ hp_irr (hpd.trans hd₁)
  exact hndvd q hq_mem (hqp.symm.dvd.trans (hpd.trans hd₂))

/-- **Coprime-partner extraction (finite field `k`):**
If `W : Submodule k (MvPolynomial (Fin n) k)` has no common irreducible divisor, and `f₁ ∈ W`
is nonzero with `f₁.totalDegree < Fintype.card k`, then `∃ f₂ ∈ W, f₂ ≠ 0 ∧ IsRelPrime f₁ f₂`. -/
theorem exists_coprime_in_submodule_fin {n : ℕ} {k : Type*} [Field k] [Fintype k]
    {W : Submodule k (MvPolynomial (Fin n) k)} (hncd : HasNoCommonDivisor W)
    {f₁ : MvPolynomial (Fin n) k} (hf₁W : f₁ ∈ W) (hf₁ : f₁ ≠ 0)
    (hdeg : f₁.totalDegree < Fintype.card k) :
    ∃ f₂ ∈ W, f₂ ≠ 0 ∧ IsRelPrime f₁ f₂ := by
  classical
  let _ : StrongNormalizationMonoid (MvPolynomial (Fin n) k) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let S : Finset (MvPolynomial (Fin n) k) := (normalizedFactors f₁).toFinset
  by_cases hS : S = ∅
  · refine ⟨f₁, hf₁W, hf₁, isRelPrime_of_forall_normalizedFactors_not_dvd hf₁ ?_⟩
    intro p hp
    have : p ∈ S := Multiset.mem_toFinset.mpr hp
    rw [hS] at this
    exact (Finset.notMem_empty p this).elim
  · let U (p : MvPolynomial (Fin n) k) : Submodule k W :=
      Submodule.comap W.subtype ((Ideal.span {p}).restrictScalars k)
    have hcard : S.card < Fintype.card k :=
      (Multiset.toFinset_card_le _).trans_lt ((card_normalizedFactors_le_totalDegree hf₁).trans_lt hdeg)
    have hprop : ∀ p ∈ S, U p ≠ ⊤ := by
      intro p hp htop
      have hirr : Irreducible p := irreducible_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
      obtain ⟨g, hgW, hndvd⟩ := hncd p hirr
      have hmem : (⟨g, hgW⟩ : W) ∈ U p := by rw [htop]; trivial
      exact hndvd (Ideal.mem_span_singleton.mp hmem)
    obtain ⟨⟨f₂, hf₂W⟩, hf₂⟩ := exists_notMem_biUnion_proper_submodules_fin S U hcard hprop
    have hndvd : ∀ p ∈ normalizedFactors f₁, ¬ p ∣ f₂ := by
      intro p hp hdvd
      exact hf₂ p (Multiset.mem_toFinset.mpr hp) (Ideal.mem_span_singleton.mpr hdvd)
    have hf₂0 : f₂ ≠ 0 := by
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      intro hz
      exact hndvd p (Multiset.mem_toFinset.mp hp) (hz ▸ dvd_zero p)
    exact ⟨f₂, hf₂W, hf₂0, isRelPrime_of_forall_normalizedFactors_not_dvd hf₁ hndvd⟩

/-- **Coprime-partner extraction (infinite field `k`, e.g., `K1_13_6.GenericField`):**
If `W : Submodule k (MvPolynomial (Fin n) k)` has no common irreducible divisor, and `f₁ ∈ W`
is nonzero, then `∃ f₂ ∈ W, f₂ ≠ 0 ∧ IsRelPrime f₁ f₂` (with NO degree bound). -/
theorem exists_coprime_in_submodule_infinite {n : ℕ} {k : Type*} [Field k] [Infinite k]
    {W : Submodule k (MvPolynomial (Fin n) k)} (hncd : HasNoCommonDivisor W)
    {f₁ : MvPolynomial (Fin n) k} (hf₁W : f₁ ∈ W) (hf₁ : f₁ ≠ 0) :
    ∃ f₂ ∈ W, f₂ ≠ 0 ∧ IsRelPrime f₁ f₂ := by
  classical
  let _ : StrongNormalizationMonoid (MvPolynomial (Fin n) k) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let S : Finset (MvPolynomial (Fin n) k) := (normalizedFactors f₁).toFinset
  by_cases hS : S = ∅
  · refine ⟨f₁, hf₁W, hf₁, isRelPrime_of_forall_normalizedFactors_not_dvd hf₁ ?_⟩
    intro p hp
    have : p ∈ S := Multiset.mem_toFinset.mpr hp
    rw [hS] at this
    exact (Finset.notMem_empty p this).elim
  · let U (p : MvPolynomial (Fin n) k) : Submodule k W :=
      Submodule.comap W.subtype ((Ideal.span {p}).restrictScalars k)
    have hprop : ∀ p ∈ S, U p ≠ ⊤ := by
      intro p hp htop
      have hirr : Irreducible p := irreducible_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
      obtain ⟨g, hgW, hndvd⟩ := hncd p hirr
      have hmem : (⟨g, hgW⟩ : W) ∈ U p := by rw [htop]; trivial
      exact hndvd (Ideal.mem_span_singleton.mp hmem)
    obtain ⟨⟨f₂, hf₂W⟩, hf₂⟩ := exists_notMem_biUnion_proper_submodules_infinite S U hprop
    have hndvd : ∀ p ∈ normalizedFactors f₁, ¬ p ∣ f₂ := by
      intro p hp hdvd
      exact hf₂ p (Multiset.mem_toFinset.mpr hp) (Ideal.mem_span_singleton.mpr hdvd)
    have hf₂0 : f₂ ≠ 0 := by
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      intro hz
      exact hndvd p (Multiset.mem_toFinset.mp hp) (hz ▸ dvd_zero p)
    exact ⟨f₂, hf₂W, hf₂0, isRelPrime_of_forall_normalizedFactors_not_dvd hf₁ hndvd⟩

/-- Specialized `Row4K := MvPolynomial (Fin 4) K1.K` coprime-partner corollary for `deg f₁ ≤ 15,000`. -/
abbrev Row4K := MvPolynomial (Fin 4) K1.K

theorem exists_coprime_row4K {W : Submodule K1.K Row4K} (hncd : HasNoCommonDivisor W)
    {f₁ : Row4K} (hf₁W : f₁ ∈ W) (hf₁ : f₁ ≠ 0) (hdeg : f₁.totalDegree ≤ 15000) :
    ∃ f₂ ∈ W, f₂ ≠ 0 ∧ IsRelPrime f₁ f₂ :=
  exists_coprime_in_submodule_fin hncd hf₁W hf₁ (hdeg.trans_lt card_K_gt_15000)

end SubspaceAvoidance

/-! ## Section 2: Sub-Box Grassmann + UFD GCD Splitting Lemma -/

section SubBoxGrassmannGCD

open MvPolynomial Finset
open scoped BigOperators

/-- 3-component shape `(totalDegree, indexDegree, degreeOf 3)` of a 4-variable polynomial. -/
def shape4 {k : Type*} [CommSemiring k] (f : MvPolynomial (Fin 4) k) : K1_13.Shape :=
  ⟨f.totalDegree, f.weightedTotalDegree (fun i : Fin 4 => i.val), f.degreeOf 3⟩

theorem shape4_b_eq {k : Type*} [CommSemiring k] (f : MvPolynomial (Fin 4) k) :
    (shape4 f).b = f.weightedTotalDegree (1 : Fin 4 → ℕ) :=
  (MvPolynomial.weightedTotalDegree_one f).symm

theorem shape4_j_eq {k : Type*} [CommSemiring k] (f : MvPolynomial (Fin 4) k) :
    (shape4 f).j = f.weightedTotalDegree (fun i : Fin 4 => i.val) := rfl

theorem shape4_t_eq {k : Type*} [CommSemiring k] (f : MvPolynomial (Fin 4) k) :
    (shape4 f).t = f.weightedTotalDegree (Pi.single (3 : Fin 4) 1) :=
  (MvPolynomial.weightedTotalDegree_piSingle (3 : Fin 4) f).symm

/-- Exact additivity of `shape4` under multiplication of nonzero polynomials over any field `k`. -/
theorem shape4_mul_eq {k : Type*} [Field k] {a b : MvPolynomial (Fin 4) k}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (shape4 (a * b)).b = (shape4 a).b + (shape4 b).b ∧
    (shape4 (a * b)).j = (shape4 a).j + (shape4 b).j ∧
    (shape4 (a * b)).t = (shape4 a).t + (shape4 b).t := by
  refine ⟨totalDegree_mul_eq ha hb, weightedTotalDegree_mul_eq (fun i : Fin 4 => i.val) ha hb, ?_⟩
  rw [shape4_t_eq, shape4_t_eq, shape4_t_eq]
  exact weightedTotalDegree_mul_eq (Pi.single (3 : Fin 4) 1) ha hb

/-- Monomial support of the 4-variable box `Box₄(B, J, T)`. -/
def Box4Support (B J T : ℕ) : Set (Fin 4 →₀ ℕ) :=
  {m | m.sum (fun _ c => c) ≤ B ∧ m.sum (fun i c => i.val * c) ≤ J ∧ m 3 ≤ T}

/-- Submodule of `MvPolynomial (Fin 4) k` supported in `Box₄(B, J, T)`. -/
def Box4Submodule (k : Type*) [Field k] (B J T : ℕ) : Submodule k (MvPolynomial (Fin 4) k) :=
  MvPolynomial.restrictSupport k (Box4Support B J T)

theorem mem_box4Submodule_iff {k : Type*} [Field k] {B J T : ℕ} {f : MvPolynomial (Fin 4) k} :
    f ∈ Box4Submodule k B J T ↔
      (shape4 f).b ≤ B ∧ (shape4 f).j ≤ J ∧ (shape4 f).t ≤ T := by
  rw [Box4Submodule, MvPolynomial.mem_restrictSupport_iff]
  simp only [Set.subset_def, Finset.mem_coe, Box4Support, shape4, MvPolynomial.totalDegree,
    MvPolynomial.weightedTotalDegree, MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
  constructor
  · intro h
    refine ⟨fun m hm => ?_, fun m hm => ?_, fun m hm => (h m hm).2.2⟩
    · simpa only [Finsupp.degree] using (h m hm).1
    · simpa only [Finsupp.weight_apply, smul_eq_mul, mul_comm] using (h m hm).2.1
  · rintro ⟨hb, hj, ht⟩ m hm
    refine ⟨?_, ?_, ht m hm⟩
    · simpa only [Finsupp.degree] using hb m hm
    · simpa only [Finsupp.weight_apply, smul_eq_mul, mul_comm] using hj m hm

/-- General linear-inequality (tapered) box submodule `{f | ∀ r, f.weightedTotalDegree (w r) ≤ C r}`. -/
def LinearBoxSubmodule {n m : ℕ} (k : Type*) [Field k]
    (w : Fin m → Fin n → ℕ) (C : Fin m → ℕ) : Submodule k (MvPolynomial (Fin n) k) :=
  MvPolynomial.restrictSupport k {e : Fin n →₀ ℕ | ∀ r : Fin m, Finsupp.weight (w r) e ≤ C r}

theorem mem_linearBoxSubmodule_iff {n m : ℕ} {k : Type*} [Field k]
    {w : Fin m → Fin n → ℕ} {C : Fin m → ℕ} {f : MvPolynomial (Fin n) k} :
    f ∈ LinearBoxSubmodule k w C ↔ ∀ r : Fin m, f.weightedTotalDegree (w r) ≤ C r := by
  rw [LinearBoxSubmodule, MvPolynomial.mem_restrictSupport_iff]
  simp only [Set.subset_def, Finset.mem_coe, MvPolynomial.weightedTotalDegree, Finset.sup_le_iff]
  exact ⟨fun h r e he => h e he r, fun h e he r => h r e he⟩

/-- **Grassmann intersection lower bound:**
For `W, B₂ ≤ B₀` inside a finite-dimensional ambient subspace `B₀`:
`finrank W + finrank B₂ ≤ finrank B₀ + finrank (W ⊓ B₂)`. -/
theorem grassmann_inf_finrank {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {B₀ W B₂ : Submodule k V} [Module.Finite k B₀]
    (hW : W ≤ B₀) (hB₂ : B₂ ≤ B₀) :
    Module.finrank k W + Module.finrank k B₂ ≤
      Module.finrank k B₀ + Module.finrank k ↥(W ⊓ B₂) := by
  have _ : Module.Finite k W := Module.Finite.of_injective (Submodule.inclusion hW)
    (Submodule.inclusion_injective hW)
  have _ : Module.Finite k B₂ := Module.Finite.of_injective (Submodule.inclusion hB₂)
    (Submodule.inclusion_injective hB₂)
  have hsup : Module.finrank k ↥(W ⊔ B₂) ≤ Module.finrank k B₀ :=
    Submodule.finrank_mono (sup_le hW hB₂)
  have heq := Submodule.finrank_sup_add_finrank_inf_eq W B₂
  omega

/-- Quotient subspace `W / h := { q | h * q ∈ W }`. -/
def quotientSubmodule {n : ℕ} {k : Type*} [Field k]
    (W : Submodule k (MvPolynomial (Fin n) k)) (h : MvPolynomial (Fin n) k) :
    Submodule k (MvPolynomial (Fin n) k) where
  carrier := {q | h * q ∈ W}
  add_mem' {a b} ha hb := by
    change h * (a + b) ∈ W
    rw [mul_add]
    exact W.add_mem ha hb
  zero_mem' := by
    change h * 0 ∈ W
    rw [mul_zero]
    exact W.zero_mem
  smul_mem' c {a} ha := by
    change h * (c • a) ∈ W
    rw [mul_smul_comm]
    exact W.smul_mem c ha

/-- Linear equivalence `quotientSubmodule W h ≃ₗ[k] W` when `h ≠ 0` divides every `f ∈ W`. -/
def quotientSubmoduleEquiv {n : ℕ} {k : Type*} [Field k]
    (W : Submodule k (MvPolynomial (Fin n) k)) {h : MvPolynomial (Fin n) k}
    (hh : h ≠ 0) (hdvd : ∀ f ∈ W, h ∣ f) :
    quotientSubmodule W h ≃ₗ[k] W :=
  LinearEquiv.ofBijective
    ({ toFun := fun q => ⟨h * q.val, q.property⟩
       map_add' := fun a b => Subtype.ext (mul_add h a.val b.val)
       map_smul' := fun c a => Subtype.ext (mul_smul_comm c h a.val) } :
       quotientSubmodule W h →ₗ[k] W)
    ⟨fun a b hab => Subtype.ext (mul_left_cancel₀ hh (congrArg Subtype.val hab)),
     fun ⟨f, hf⟩ => by
       obtain ⟨q, hq⟩ := hdvd f hf
       exact ⟨⟨q, by change h * q ∈ W; rw [← hq]; exact hf⟩, Subtype.ext hq.symm⟩⟩

theorem finrank_quotientSubmodule {n : ℕ} {k : Type*} [Field k]
    (W : Submodule k (MvPolynomial (Fin n) k)) {h : MvPolynomial (Fin n) k}
    (hh : h ≠ 0) (hdvd : ∀ f ∈ W, h ∣ f) :
    Module.finrank k (quotientSubmodule W h) = Module.finrank k W :=
  (quotientSubmoduleEquiv W hh hdvd).finrank_eq

/-- **UFD GCD Splitting Lemma:**
Every nonzero subspace `W : Submodule k (MvPolynomial (Fin n) k)` admits a nonzero common divisor
`h` such that `W' := quotientSubmodule W h` has `finrank W' = finrank W` and
`HasNoCommonDivisor W'`. -/
theorem exists_gcd_quotient_submodule {n : ℕ} {k : Type*} [Field k]
    (W : Submodule k (MvPolynomial (Fin n) k)) (hne : ∃ f ∈ W, f ≠ 0) :
    ∃ h : MvPolynomial (Fin n) k, h ≠ 0 ∧ (∀ f ∈ W, h ∣ f) ∧
      Module.finrank k (quotientSubmodule W h) = Module.finrank k W ∧
      HasNoCommonDivisor (quotientSubmodule W h) := by
  classical
  obtain ⟨f₀, hf₀W, hf₀⟩ := hne
  let degs : Finset ℕ := (Finset.range (f₀.totalDegree + 1)).filter fun d =>
    ∃ h : MvPolynomial (Fin n) k, h.totalDegree = d ∧ ∀ f ∈ W, h ∣ f
  have h0_mem : 0 ∈ degs := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
      1, MvPolynomial.totalDegree_one, fun f _ => one_dvd f⟩
  let dmax := degs.max' ⟨0, h0_mem⟩
  have hdmax_mem : dmax ∈ degs := Finset.max'_mem degs ⟨0, h0_mem⟩
  obtain ⟨h, hdeg, hdvd⟩ := (Finset.mem_filter.mp hdmax_mem).2
  have hh0 : h ≠ 0 := by
    intro hz
    exact hf₀ (zero_dvd_iff.mp (hz ▸ hdvd f₀ hf₀W))
  refine ⟨h, hh0, hdvd, finrank_quotientSubmodule W hh0 hdvd, ?_⟩
  intro p hp
  by_contra hall
  push Not at hall
  have hmul_dvd : ∀ f ∈ W, h * p ∣ f := by
    intro f hf
    obtain ⟨q, hq⟩ := hdvd f hf
    have hq_mem : q ∈ quotientSubmodule W h := by change h * q ∈ W; rw [← hq]; exact hf
    obtain ⟨r, hr⟩ := hall q hq_mem
    exact ⟨r, by rw [hq, hr, mul_assoc]⟩
  have hmul_deg : (h * p).totalDegree = dmax + p.totalDegree := by
    rw [totalDegree_mul_eq hh0 hp.ne_zero, hdeg]
  have hle_f0 : (h * p).totalDegree ≤ f₀.totalDegree := by
    obtain ⟨q, hq⟩ := hmul_dvd f₀ hf₀W
    have hhp0 : h * p ≠ 0 := mul_ne_zero hh0 hp.ne_zero
    have hq0 : q ≠ 0 := fun hz => hf₀ (by rw [hq, hz, mul_zero])
    rw [hq, totalDegree_mul_eq hhp0 hq0]
    omega
  have hmem_degs : (h * p).totalDegree ∈ degs :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle_f0), h * p, rfl, hmul_dvd⟩
  have hle_max : (h * p).totalDegree ≤ dmax := Finset.le_max' degs _ hmem_degs
  have hp1 : 1 ≤ p.totalDegree := one_le_totalDegree_of_irreducible hp
  omega

/-- Downward box-shifting for `Box4Submodule`: dividing out a common divisor `h` shifts
`Box₄(b₂, j₂, t₂)` down to `Box₄(b₂ - b(h), j₂ - j(h), t₂ - t(h))`. -/
theorem quotientSubmodule_le_box4_sub {k : Type*} [Field k] {b₂ j₂ t₂ : ℕ}
    {W₂ : Submodule k (MvPolynomial (Fin 4) k)} (hW₂ : W₂ ≤ Box4Submodule k b₂ j₂ t₂)
    {h : MvPolynomial (Fin 4) k} (hh : h ≠ 0) :
    quotientSubmodule W₂ h ≤
      Box4Submodule k (b₂ - (shape4 h).b) (j₂ - (shape4 h).j) (t₂ - (shape4 h).t) := by
  intro q hq
  rw [mem_box4Submodule_iff]
  by_cases hq0 : q = 0
  · subst hq0
    simp [shape4, MvPolynomial.weightedTotalDegree]
  · have hm := mem_box4Submodule_iff.mp (hW₂ hq)
    have hadd := shape4_mul_eq hh hq0
    omega

/-- Downward box-shifting for any tapered `LinearBoxSubmodule`: dividing out a common divisor `h`
shifts each linear bound `C r` down to `C r - h.weightedTotalDegree (w r)`. -/
theorem quotientSubmodule_le_linearBox_sub {n m : ℕ} {k : Type*} [Field k]
    {w : Fin m → Fin n → ℕ} {C : Fin m → ℕ}
    {W₂ : Submodule k (MvPolynomial (Fin n) k)} (hW₂ : W₂ ≤ LinearBoxSubmodule k w C)
    {h : MvPolynomial (Fin n) k} (hh : h ≠ 0) :
    quotientSubmodule W₂ h ≤
      LinearBoxSubmodule k w (fun r => C r - h.weightedTotalDegree (w r)) := by
  intro q hq
  rw [mem_linearBoxSubmodule_iff]
  intro r
  by_cases hq0 : q = 0
  · subst hq0; simp [MvPolynomial.weightedTotalDegree]
  · have hm := (mem_linearBoxSubmodule_iff.mp (hW₂ hq)) r
    have hadd := weightedTotalDegree_mul_eq (w r) hh hq0
    omega

/-- **Combined Sub-Box Grassmann + UFD GCD Splitting + Coprime Pair (finite field `k`):**
Given finite-dimensional `B₀`, `W ≤ B₀`, `B₂ ≤ B₀` with `finrank W + finrank B₂ ≥ finrank B₀ + 2`,
let `W₂ := W ⊓ B₂`. Then:
1. `2 ≤ finrank W₂`, and there exists `h ≠ 0` dividing all of `W₂` such that
   `W'₂ := quotientSubmodule W₂ h` satisfies `2 ≤ finrank W'₂` and `HasNoCommonDivisor W'₂`.
2. For any finite-dimensional `B₂'` with `W'₂ ≤ B₂'` and any `B₁ ≤ B₂'` with
   `finrank B₁ + finrank W'₂ ≥ finrank B₂' + 1`, if every `f ∈ B₁` has `f.totalDegree < Fintype.card k`,
   then `∃ f'₁ ∈ W'₂ ⊓ B₁, ∃ f'₂ ∈ W'₂, f'₁ ≠ 0 ∧ f'₂ ≠ 0 ∧ IsRelPrime f'₁ f'₂`! -/
theorem subbox_grassmann_gcd_split_fin {n : ℕ} {k : Type*} [Field k] [Fintype k]
    {B₀ W B₂ : Submodule k (MvPolynomial (Fin n) k)} [Module.Finite k B₀]
    (hW : W ≤ B₀) (hB₂ : B₂ ≤ B₀)
    (hdim : Module.finrank k B₀ + 2 ≤ Module.finrank k W + Module.finrank k B₂) :
    ∃ h : MvPolynomial (Fin n) k, h ≠ 0 ∧ (∀ f ∈ W ⊓ B₂, h ∣ f) ∧
      2 ≤ Module.finrank k (quotientSubmodule (W ⊓ B₂) h) ∧
      HasNoCommonDivisor (quotientSubmodule (W ⊓ B₂) h) ∧
      ∀ {B₂' B₁ : Submodule k (MvPolynomial (Fin n) k)} [Module.Finite k B₂'],
        quotientSubmodule (W ⊓ B₂) h ≤ B₂' → B₁ ≤ B₂' →
        Module.finrank k B₂' + 1 ≤ Module.finrank k B₁ +
          Module.finrank k (quotientSubmodule (W ⊓ B₂) h) →
        (∀ f ∈ B₁, f.totalDegree < Fintype.card k) →
        ∃ f'₁ ∈ quotientSubmodule (W ⊓ B₂) h ⊓ B₁,
          ∃ f'₂ ∈ quotientSubmodule (W ⊓ B₂) h,
            f'₁ ≠ 0 ∧ f'₂ ≠ 0 ∧ IsRelPrime f'₁ f'₂ := by
  have hW₂_rank : 2 ≤ Module.finrank k ↥(W ⊓ B₂) := by
    have hg := grassmann_inf_finrank hW hB₂
    omega
  have hW₂_ne : ∃ f ∈ W ⊓ B₂, f ≠ 0 := by
    have hpos : 0 < Module.finrank k ↥(W ⊓ B₂) := by omega
    have _ : Nontrivial ↥(W ⊓ B₂) := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨⟨f, hf⟩, hf0⟩ := exists_ne (0 : ↥(W ⊓ B₂))
    exact ⟨f, hf, fun hz => hf0 (Subtype.ext hz)⟩
  obtain ⟨h, hh0, hdvd, hrank, hncd⟩ := exists_gcd_quotient_submodule (W ⊓ B₂) hW₂_ne
  refine ⟨h, hh0, hdvd, hrank ▸ hW₂_rank, hncd, ?_⟩
  intro B₂' B₁ _ hW'le hB₁le hdim₁ hdegB₁
  have hinf_rank : 1 ≤ Module.finrank k ↥(quotientSubmodule (W ⊓ B₂) h ⊓ B₁) := by
    have hg := grassmann_inf_finrank hW'le hB₁le
    omega
  have hinf_pos : 0 < Module.finrank k ↥(quotientSubmodule (W ⊓ B₂) h ⊓ B₁) := by omega
  have _ : Nontrivial ↥(quotientSubmodule (W ⊓ B₂) h ⊓ B₁) :=
    Module.nontrivial_of_finrank_pos hinf_pos
  obtain ⟨⟨f'₁, hf'₁⟩, hf'₁_ne⟩ := exists_ne (0 : ↥(quotientSubmodule (W ⊓ B₂) h ⊓ B₁))
  have hf'₁0 : f'₁ ≠ 0 := fun hz => hf'₁_ne (Subtype.ext hz)
  obtain ⟨f'₂, hf'₂W, hf'₂0, hcop⟩ :=
    exists_coprime_in_submodule_fin hncd hf'₁.1 hf'₁0 (hdegB₁ f'₁ hf'₁.2)
  exact ⟨f'₁, hf'₁, f'₂, hf'₂W, hf'₁0, hf'₂0, hcop⟩

/-- **Combined Sub-Box Grassmann + UFD GCD Splitting + Coprime Pair (infinite field `k`):**
Same as `subbox_grassmann_gcd_split_fin` over any infinite field `k` (e.g., `K1_13_6.GenericField`),
with NO degree bound on `B₁`. -/
theorem subbox_grassmann_gcd_split_infinite {n : ℕ} {k : Type*} [Field k] [Infinite k]
    {B₀ W B₂ : Submodule k (MvPolynomial (Fin n) k)} [Module.Finite k B₀]
    (hW : W ≤ B₀) (hB₂ : B₂ ≤ B₀)
    (hdim : Module.finrank k B₀ + 2 ≤ Module.finrank k W + Module.finrank k B₂) :
    ∃ h : MvPolynomial (Fin n) k, h ≠ 0 ∧ (∀ f ∈ W ⊓ B₂, h ∣ f) ∧
      2 ≤ Module.finrank k (quotientSubmodule (W ⊓ B₂) h) ∧
      HasNoCommonDivisor (quotientSubmodule (W ⊓ B₂) h) ∧
      ∀ {B₂' B₁ : Submodule k (MvPolynomial (Fin n) k)} [Module.Finite k B₂'],
        quotientSubmodule (W ⊓ B₂) h ≤ B₂' → B₁ ≤ B₂' →
        Module.finrank k B₂' + 1 ≤ Module.finrank k B₁ +
          Module.finrank k (quotientSubmodule (W ⊓ B₂) h) →
        ∃ f'₁ ∈ quotientSubmodule (W ⊓ B₂) h ⊓ B₁,
          ∃ f'₂ ∈ quotientSubmodule (W ⊓ B₂) h,
            f'₁ ≠ 0 ∧ f'₂ ≠ 0 ∧ IsRelPrime f'₁ f'₂ := by
  have hW₂_rank : 2 ≤ Module.finrank k ↥(W ⊓ B₂) := by
    have hg := grassmann_inf_finrank hW hB₂
    omega
  have hW₂_ne : ∃ f ∈ W ⊓ B₂, f ≠ 0 := by
    have hpos : 0 < Module.finrank k ↥(W ⊓ B₂) := by omega
    have _ : Nontrivial ↥(W ⊓ B₂) := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨⟨f, hf⟩, hf0⟩ := exists_ne (0 : ↥(W ⊓ B₂))
    exact ⟨f, hf, fun hz => hf0 (Subtype.ext hz)⟩
  obtain ⟨h, hh0, hdvd, hrank, hncd⟩ := exists_gcd_quotient_submodule (W ⊓ B₂) hW₂_ne
  refine ⟨h, hh0, hdvd, hrank ▸ hW₂_rank, hncd, ?_⟩
  intro B₂' B₁ _ hW'le hB₁le hdim₁
  have hinf_rank : 1 ≤ Module.finrank k ↥(quotientSubmodule (W ⊓ B₂) h ⊓ B₁) := by
    have hg := grassmann_inf_finrank hW'le hB₁le
    omega
  have hinf_pos : 0 < Module.finrank k ↥(quotientSubmodule (W ⊓ B₂) h ⊓ B₁) := by omega
  have _ : Nontrivial ↥(quotientSubmodule (W ⊓ B₂) h ⊓ B₁) :=
    Module.nontrivial_of_finrank_pos hinf_pos
  obtain ⟨⟨f'₁, hf'₁⟩, hf'₁_ne⟩ := exists_ne (0 : ↥(quotientSubmodule (W ⊓ B₂) h ⊓ B₁))
  have hf'₁0 : f'₁ ≠ 0 := fun hz => hf'₁_ne (Subtype.ext hz)
  obtain ⟨f'₂, hf'₂W, hf'₂0, hcop⟩ :=
    exists_coprime_in_submodule_infinite hncd hf'₁.1 hf'₁0
  exact ⟨f'₁, hf'₁, f'₂, hf'₂W, hf'₁0, hf'₂0, hcop⟩

end SubBoxGrassmannGCD

/-! ## Section 3: `R₇` Multihomogenization & Arbitrary Linear-Weight Symbolic-Power Bound -/

section R7MultihomogSymbolic

open MvPolynomial Finset Koala6978.Jet4.AlgGeo
open scoped BigOperators

/-- Non-negative linear shape weight `W(b, j, t) = W_b * b + W_j * j + W_t * t`. -/
def linWeight (W_b W_j W_t : ℕ) (s : K1_13.Shape) : ℕ :=
  W_b * s.b + W_j * s.j + W_t * s.t

/-- Local symbolic power membership `f ∈ P^{(r)}` (order `≥ r` in `Localization.AtPrime P`). -/
def MemSymbolicPower {n : ℕ} {k : Type*} [Field k]
    (P : Ideal (MvPolynomial (Fin n) k)) [P.IsPrime] (r : ℕ) (f : MvPolynomial (Fin n) k) : Prop :=
  algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime P) f ∈
    IsLocalRing.maximalIdeal (Localization.AtPrime P) ^ r

/-- **Finite-intersection Frobenius bracket identity** (`(⋂_i P_i)^[q] = ⋂_i P_i^[q]`
over any field of char `p`, via `Jet4_SymbolicPower.frobCoord`). -/
private theorem frobeniusIdeal_iInf_le {n : ℕ} {k : Type*} [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ)
    {ι : Type*} (S : Finset ι) (P : ι → Ideal (MvPolynomial (Fin n) k))
    {f : MvPolynomial (Fin n) k}
    (hf : ∀ i ∈ S, f ∈ frobeniusIdeal (P i) (p ^ e)) :
    f ∈ frobeniusIdeal (⨅ i ∈ S, P i) (p ^ e) := by
  let b := Module.Basis.ofVectorSpace k (Koala6978.Jet4.AlgGeo.FrobSpace k p e)
  apply mem_frobeniusIdeal_of_forall_frobCoord_mem p e b
  intro j a
  simp only [Ideal.mem_iInf]
  intro i hi
  exact frobCoord_mem_of_mem_frobeniusIdeal p e b j a _ (hf i hi)

/-- **Finite-intersection Hochster–Huneke (`⋂_i P_i^{(h r)} ⊆ (⋂_i P_i)^r`)** whenever each
`m_{P_i}` is generated by `≤ h` elements (`1 ≤ h`). -/
theorem symbolic_power_iInf_subset_power_of_span {n : ℕ} {k : Type*} [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p]
    {ι : Type*} (S : Finset ι) (P : ι → Ideal (MvPolynomial (Fin n) k))
    (hP : ∀ i ∈ S, (P i).IsPrime) {h r : ℕ} (hh : 1 ≤ h)
    (hgen : ∀ i (hi : i ∈ S), haveI := hP i hi;
      ∃ (d : ℕ) (_ : d ≤ h) (x : Fin d → Localization.AtPrime (P i)),
        Ideal.span (Set.range x) = IsLocalRing.maximalIdeal (Localization.AtPrime (P i)))
    {f : MvPolynomial (Fin n) k}
    (hf : ∀ i (hi : i ∈ S), haveI := hP i hi;
      algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime (P i)) f ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime (P i)) ^ (h * r)) :
    f ∈ (⨅ i ∈ S, P i) ^ r := by
  by_cases hr0 : r = 0
  · subst hr0; simp [Ideal.one_eq_top]
  by_cases hf0 : f = 0
  · subst hf0; exact Ideal.zero_mem _
  have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let e : ℕ := (f ^ r).totalDegree + 1
  have hdeg_lt : (f ^ r).totalDegree < p ^ e := by
    have hlt : e < p ^ e := Nat.lt_pow_self (by omega : 1 < p)
    omega
  let q := p ^ e
  have hq1 : 1 ≤ q := Nat.one_le_pow e p (Fact.out : p.Prime).pos
  let a : ℕ := (q + r - 1) / r
  have ha_ge : q ≤ a * r := by
    have hmod : r * a + (q + r - 1) % r = q + r - 1 := Nat.div_add_mod (q + r - 1) r
    have hrem : (q + r - 1) % r < r := Nat.mod_lt _ hrpos
    rw [mul_comm] at hmod
    omega
  have ha_le : a * r ≤ q + r := by
    have h1 : a * r ≤ q + r - 1 := Nat.div_mul_le_self (q + r - 1) r
    omega
  have hfa_each : ∀ i ∈ S, f ^ a ∈ frobeniusIdeal (P i) q := by
    intro i hi
    let _ : (P i).IsPrime := hP i hi
    obtain ⟨d, hd, x, hx⟩ := hgen i hi
    have hfa_loc : algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime (P i)) (f ^ a) ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime (P i)) ^ (h * q) := by
      rw [map_pow]
      have hpow := Ideal.pow_mem_pow (hf i hi) a
      rw [← pow_mul] at hpow
      have hexp : h * q ≤ h * r * a := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left h (by rw [mul_comm]; exact ha_ge)
      exact Ideal.pow_le_pow_right hexp hpow
    have hfa_frob := (pow_le_frobeniusIdeal_of_span_fin hd hh hq1 hx) hfa_loc
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := P i)] at hfa_frob
    have hinj : Function.Injective
        (algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime (P i))) :=
      IsLocalization.injective (Localization.AtPrime (P i))
        (le_nonZeroDivisors_of_noZeroDivisors fun h0 =>
          (Ideal.mem_primeCompl_iff.mp h0) (P i).zero_mem)
    have _ : CharP (MvPolynomial (Fin n) k) p :=
      charP_of_injective_algebraMap (MvPolynomial.C_injective (R := k) (σ := Fin n)) p
    have _ : CharP (Localization.AtPrime (P i)) p :=
      charP_of_injective_algebraMap hinj p
    rw [frobeniusIdeal_map_eq_of_charP p (algebraMap _ (Localization.AtPrime (P i))) (P i) e] at hfa_frob
    rw [IsLocalization.mem_map_algebraMap_iff (P i).primeCompl] at hfa_frob
    obtain ⟨⟨⟨g, hg⟩, s⟩, hsg⟩ := hfa_frob
    have heq : (s : MvPolynomial (Fin n) k) * f ^ a = g := by
      apply hinj; rw [map_mul]; simpa [mul_comm] using hsg
    exact frobeniusIdeal_isPrimary p e s.2 (heq.symm ▸ hg)
  have hfa_inf : f ^ a ∈ frobeniusIdeal (⨅ i ∈ S, P i) q :=
    frobeniusIdeal_iInf_le p e S P hfa_each
  have hfar : f ^ (a * r) ∈ frobeniusIdeal ((⨅ i ∈ S, P i) ^ r) q := by
    have hpow := Ideal.pow_mem_pow hfa_inf r
    rw [← pow_mul] at hpow
    exact frobeniusIdeal_pow_le _ q r hpow
  have hfrfq : f ^ r * f ^ q ∈ frobeniusIdeal ((⨅ i ∈ S, P i) ^ r) q := by
    have hmul := Ideal.mul_mem_left _ (f ^ (q + r - a * r)) hfar
    have hexp : q + r - a * r + a * r = r + q := by omega
    rw [← pow_add, hexp, pow_add] at hmul
    exact hmul
  exact mem_of_mul_pow_mem_frobeniusIdeal p e (pow_ne_zero r hf0) hdeg_lt hfrfq

/-- Tri-degree of a monomial `m : Fin 7 →₀ ℕ` in `R₇ = k[y₀, y₁, y₂, y₃, z_b, z_j, z_t]`:
- coord `0` (`b`-degree): `m 0 + m 1 + m 2 + m 3 + m 4`
- coord `1` (`j`-degree): `m 1 + 2 * m 2 + 3 * m 3 + m 5`
- coord `2` (`t`-degree): `m 3 + m 6` -/
def triDeg7 (m : Fin 7 →₀ ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 (m 0 + m 1 + m 2 + m 3 + m 4) +
  Finsupp.single 1 (m 1 + 2 * m 2 + 3 * m 3 + m 5) +
  Finsupp.single 2 (m 3 + m 6)

/-- Projection of a 7-variable exponent to its first 4 (`y₀..y₃`) variables. -/
def proj4 (m : Fin 7 →₀ ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) +
  Finsupp.single 2 (m 2) + Finsupp.single 3 (m 3)

/-- Tri-homogenizing ring homomorphism `R₇ →+* MvPolynomial (Fin 3) R₄`:
- `y₀ ↦ C(X 0) * Z₀`
- `y₁ ↦ C(X 1) * Z₀ * Z₁`
- `y₂ ↦ C(X 2) * Z₀ * Z₁²`
- `y₃ ↦ C(X 3) * Z₀ * Z₁³ * Z₂`
- `z_b = X 4 ↦ Z₀`, `z_j = X 5 ↦ Z₁`, `z_t = X 6 ↦ Z₂`. -/
def triHomogMap (k : Type*) [CommRing k] :
    MvPolynomial (Fin 7) k →+* MvPolynomial (Fin 3) (MvPolynomial (Fin 4) k) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
    (fun i : Fin 7 =>
      match i.val with
      | 0 => MvPolynomial.C (MvPolynomial.X (0 : Fin 4)) * MvPolynomial.X (0 : Fin 3)
      | 1 => MvPolynomial.C (MvPolynomial.X (1 : Fin 4)) * MvPolynomial.X (0 : Fin 3) *
               MvPolynomial.X (1 : Fin 3)
      | 2 => MvPolynomial.C (MvPolynomial.X (2 : Fin 4)) * MvPolynomial.X (0 : Fin 3) *
               MvPolynomial.X (1 : Fin 3) ^ 2
      | 3 => MvPolynomial.C (MvPolynomial.X (3 : Fin 4)) * MvPolynomial.X (0 : Fin 3) *
               MvPolynomial.X (1 : Fin 3) ^ 3 * MvPolynomial.X (2 : Fin 3)
      | 4 => MvPolynomial.X (0 : Fin 3)
      | 5 => MvPolynomial.X (1 : Fin 3)
      | _ => MvPolynomial.X (2 : Fin 3))

private theorem triHomogMap_monomial {k : Type*} [CommRing k] (m : Fin 7 →₀ ℕ) (c : k) :
    triHomogMap k (MvPolynomial.monomial m c) =
      MvPolynomial.monomial (triDeg7 m) (MvPolynomial.monomial (proj4 m) c) := by
  have hx0 : triHomogMap k (MvPolynomial.X (0 : Fin 7)) =
      MvPolynomial.C (MvPolynomial.X 0) * MvPolynomial.X 0 := by simp [triHomogMap]
  have hx1 : triHomogMap k (MvPolynomial.X (1 : Fin 7)) =
      MvPolynomial.C (MvPolynomial.X 1) * MvPolynomial.X 0 * MvPolynomial.X 1 := by simp [triHomogMap]
  have hx2 : triHomogMap k (MvPolynomial.X (2 : Fin 7)) =
      MvPolynomial.C (MvPolynomial.X 2) * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 := by simp [triHomogMap]
  have hx3 : triHomogMap k (MvPolynomial.X (3 : Fin 7)) =
      MvPolynomial.C (MvPolynomial.X 3) * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3 *
        MvPolynomial.X 2 := by simp [triHomogMap]
  have hx4 : triHomogMap k (MvPolynomial.X (4 : Fin 7)) = MvPolynomial.X 0 := by simp [triHomogMap]
  have hx5 : triHomogMap k (MvPolynomial.X (5 : Fin 7)) = MvPolynomial.X 1 := by simp [triHomogMap]
  have hx6 : triHomogMap k (MvPolynomial.X (6 : Fin 7)) = MvPolynomial.X 2 := by simp [triHomogMap]
  have hC : triHomogMap k (MvPolynomial.C c) = MvPolynomial.C (MvPolynomial.C c) := by
    simp [triHomogMap]
  rw [MvPolynomial.monomial_eq, map_mul, hC, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    map_prod, Fin.prod_univ_seven]
  simp only [map_pow, hx0, hx1, hx2, hx3, hx4, hx5, hx6]
  have hpowX (i : Fin 3) (e : ℕ) : (MvPolynomial.X i : MvPolynomial (Fin 3) (MvPolynomial (Fin 4) k)) ^ e =
      MvPolynomial.monomial (Finsupp.single i e) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
  have hpowY (i : Fin 4) (e : ℕ) :
      (MvPolynomial.C (MvPolynomial.X i) : MvPolynomial (Fin 3) (MvPolynomial (Fin 4) k)) ^ e =
      MvPolynomial.C (MvPolynomial.monomial (Finsupp.single i e) 1) := by
    rw [← map_pow, MvPolynomial.X_pow_eq_monomial]
  simp only [mul_pow, ← pow_mul]
  trans ((MvPolynomial.C (MvPolynomial.C c) * MvPolynomial.C (MvPolynomial.X 0) ^ m 0 *
      MvPolynomial.C (MvPolynomial.X 1) ^ m 1 * MvPolynomial.C (MvPolynomial.X 2) ^ m 2 *
      MvPolynomial.C (MvPolynomial.X 3) ^ m 3) *
      (MvPolynomial.X 0 ^ (m 0 + m 1 + m 2 + m 3 + m 4) *
        MvPolynomial.X 1 ^ (m 1 + 2 * m 2 + 3 * m 3 + m 5) *
        MvPolynomial.X 2 ^ (m 3 + m 6)))
  · simp only [pow_add]; ring
  · simp only [hpowY, hpowX, ← map_mul, MvPolynomial.C_mul_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one]
    rfl

/-- Tri-homogenization `triHomog f ∈ R₇` of `f ∈ R₄` with shape `s = shape4 f`. -/
def triHomog {k : Type*} [CommRing k] (f : MvPolynomial (Fin 4) k) : MvPolynomial (Fin 7) k := by
  classical
  let s := shape4 f
  exact ∑ m ∈ f.support,
    MvPolynomial.monomial
      (Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) + Finsupp.single 2 (m 2) +
       Finsupp.single 3 (m 3) +
       Finsupp.single 4 (s.b - (m 0 + m 1 + m 2 + m 3)) +
       Finsupp.single 5 (s.j - (m 1 + 2 * m 2 + 3 * m 3)) +
       Finsupp.single 6 (s.t - m 3))
      (f.coeff m)

/-- Tri-degree exponent `(s.b, s.j, s.t) : Fin 3 →₀ ℕ`. -/
def shapeToFinsupp (s : K1_13.Shape) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 s.b + Finsupp.single 1 s.j + Finsupp.single 2 s.t

/-- Fundamental identity: `triHomogMap k (triHomog f) = monomial (shapeToFinsupp (shape4 f)) f`. -/
theorem triHomogMap_triHomog {k : Type*} [CommRing k] (f : MvPolynomial (Fin 4) k) :
    triHomogMap k (triHomog f) = MvPolynomial.monomial (shapeToFinsupp (shape4 f)) f := by
  classical
  unfold triHomog
  rw [map_sum]
  have hterm : ∀ m ∈ f.support,
      triHomogMap k (MvPolynomial.monomial
        (Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) + Finsupp.single 2 (m 2) +
         Finsupp.single 3 (m 3) +
         Finsupp.single 4 ((shape4 f).b - (m 0 + m 1 + m 2 + m 3)) +
         Finsupp.single 5 ((shape4 f).j - (m 1 + 2 * m 2 + 3 * m 3)) +
         Finsupp.single 6 ((shape4 f).t - m 3)) (f.coeff m)) =
      MvPolynomial.monomial (shapeToFinsupp (shape4 f)) (MvPolynomial.monomial m (f.coeff m)) := by
    intro m hm
    rw [triHomogMap_monomial]
    have hb : m 0 + m 1 + m 2 + m 3 ≤ (shape4 f).b := by
      have h := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four] at h
      exact h
    have hj : m 1 + 2 * m 2 + 3 * m 3 ≤ (shape4 f).j := by
      have h : Finsupp.weight (fun i : Fin 4 => i.val) m ≤ (shape4 f).j :=
        Finset.le_sup (f := fun u => Finsupp.weight (fun i : Fin 4 => i.val) u) hm
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at h
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, smul_eq_mul, mul_zero, zero_add] at h
      change m 1 * 1 + m 2 * 2 + m 3 * 3 ≤ (shape4 f).j at h
      omega
    have ht : m 3 ≤ (shape4 f).t := MvPolynomial.monomial_le_degreeOf 3 hm
    have hdeg : triDeg7 (Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) +
        Finsupp.single 2 (m 2) + Finsupp.single 3 (m 3) +
        Finsupp.single 4 ((shape4 f).b - (m 0 + m 1 + m 2 + m 3)) +
        Finsupp.single 5 ((shape4 f).j - (m 1 + 2 * m 2 + 3 * m 3)) +
        Finsupp.single 6 ((shape4 f).t - m 3)) = shapeToFinsupp (shape4 f) := by
      ext i
      fin_cases i <;>
        simp [triDeg7, shapeToFinsupp] <;> omega
    have hproj : proj4 (Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) +
        Finsupp.single 2 (m 2) + Finsupp.single 3 (m 3) +
        Finsupp.single 4 ((shape4 f).b - (m 0 + m 1 + m 2 + m 3)) +
        Finsupp.single 5 ((shape4 f).j - (m 1 + 2 * m 2 + 3 * m 3)) +
        Finsupp.single 6 ((shape4 f).t - m 3)) = m := by
      ext i
      fin_cases i <;> simp [proj4]
    rw [hdeg, hproj]
  rw [Finset.sum_congr rfl hterm, ← map_sum]
  exact congrArg (MvPolynomial.monomial (shapeToFinsupp (shape4 f))) (MvPolynomial.as_sum f).symm

/-- Every `d`-th coefficient of `triHomogMap k F` lies in `Box₄(d 0, d 1, d 2)`. -/
theorem shape4_coeff_triHomogMap_le {k : Type*} [CommRing k]
    (F : MvPolynomial (Fin 7) k) (d : Fin 3 →₀ ℕ) :
    (shape4 ((triHomogMap k F).coeff d)).b ≤ d 0 ∧
    (shape4 ((triHomogMap k F).coeff d)).j ≤ d 1 ∧
    (shape4 ((triHomogMap k F).coeff d)).t ≤ d 2 := by
  classical
  have hsum : triHomogMap k F =
      ∑ m ∈ F.support, MvPolynomial.monomial (triDeg7 m) (MvPolynomial.monomial (proj4 m) (F.coeff m)) := by
    conv_lhs => rw [MvPolynomial.as_sum F]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => triHomogMap_monomial m (F.coeff m)
  have hcoeff : (triHomogMap k F).coeff d =
      ∑ m ∈ F.support.filter (fun m => triDeg7 m = d), MvPolynomial.monomial (proj4 m) (F.coeff m) := by
    rw [hsum, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_filter]
  have hsupp : ∀ u ∈ ((triHomogMap k F).coeff d).support,
      u 0 + u 1 + u 2 + u 3 ≤ d 0 ∧ u 1 + 2 * u 2 + 3 * u 3 ≤ d 1 ∧ u 3 ≤ d 2 := by
    intro u hu
    rw [hcoeff] at hu
    have hmem := MvPolynomial.support_sum hu
    obtain ⟨m, hm, hu'⟩ := Finset.mem_biUnion.mp hmem
    have htd : triDeg7 m = d := (Finset.mem_filter.mp hm).2
    have hum : u = proj4 m := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hu')
    subst hum
    have h0 : d 0 = m 0 + m 1 + m 2 + m 3 + m 4 := by rw [← htd]; simp [triDeg7]
    have h1 : d 1 = m 1 + 2 * m 2 + 3 * m 3 + m 5 := by rw [← htd]; simp [triDeg7]
    have h2 : d 2 = m 3 + m 6 := by rw [← htd]; simp [triDeg7]
    simp [proj4]
    omega
  refine ⟨?_, ?_, ?_⟩
  · unfold shape4 MvPolynomial.totalDegree
    exact Finset.sup_le fun u hu => by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]
      exact (hsupp u hu).1
  · unfold shape4 MvPolynomial.weightedTotalDegree
    exact Finset.sup_le fun u hu => by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, smul_eq_mul, mul_zero, zero_add]
      have h := (hsupp u hu).2.1
      change u 1 * 1 + u 2 * 2 + u 3 * 3 ≤ d 1
      omega
  · unfold shape4
    rw [MvPolynomial.degreeOf_eq_sup]
    exact Finset.sup_le fun u hu => (hsupp u hu).2.2

/-- Injectivity of `triHomogMap k`. -/
theorem triHomogMap_injective (k : Type*) [CommRing k] : Function.Injective (triHomogMap k) := by
  classical
  intro F G hFG
  have hsub : triHomogMap k (F - G) = 0 := by rw [map_sub, hFG, sub_self]
  suffices H : F - G = 0 from sub_eq_zero.mp H
  ext m
  have hsum : triHomogMap k (F - G) =
      ∑ n ∈ (F - G).support,
        MvPolynomial.monomial (triDeg7 n) (MvPolynomial.monomial (proj4 n) ((F - G).coeff n)) := by
    conv_lhs => rw [MvPolynomial.as_sum (F - G)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun n _ => triHomogMap_monomial n ((F - G).coeff n)
  have hzero : ((triHomogMap k (F - G)).coeff (triDeg7 m)).coeff (proj4 m) = 0 := by
    rw [hsub]; simp
  rw [hsum, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum] at hzero
  have heq : ∀ n ∈ (F - G).support,
      ((MvPolynomial.monomial (triDeg7 n) (MvPolynomial.monomial (proj4 n) ((F - G).coeff n))).coeff
        (triDeg7 m)).coeff (proj4 m) =
      if n = m then (F - G).coeff m else 0 := by
    intro n _
    rw [MvPolynomial.coeff_monomial]
    by_cases h1 : triDeg7 n = triDeg7 m
    · rw [ite_eq_left h1, MvPolynomial.coeff_monomial]
      by_cases h2 : proj4 n = proj4 m
      · have hnm : n = m := by
          ext i
          have h0 : n 0 = m 0 := by
            have := DFunLike.congr_fun h2 0; simpa [proj4, Finsupp.single_apply] using this
          have h1' : n 1 = m 1 := by
            have := DFunLike.congr_fun h2 1; simpa [proj4, Finsupp.single_apply] using this
          have h2' : n 2 = m 2 := by
            have := DFunLike.congr_fun h2 2; simpa [proj4, Finsupp.single_apply] using this
          have h3' : n 3 = m 3 := by
            have := DFunLike.congr_fun h2 3; simpa [proj4, Finsupp.single_apply] using this
          have hd0 : n 0 + n 1 + n 2 + n 3 + n 4 = m 0 + m 1 + m 2 + m 3 + m 4 := by
            have := DFunLike.congr_fun h1 0; simpa [triDeg7, Finsupp.single_apply] using this
          have hd1 : n 1 + 2 * n 2 + 3 * n 3 + n 5 = m 1 + 2 * m 2 + 3 * m 3 + m 5 := by
            have := DFunLike.congr_fun h1 1; simpa [triDeg7, Finsupp.single_apply] using this
          have hd2 : n 3 + n 6 = m 3 + m 6 := by
            have := DFunLike.congr_fun h1 2; simpa [triDeg7] using this
          fin_cases i
          · exact h0
          · exact h1'
          · exact h2'
          · exact h3'
          · change n 4 = m 4; omega
          · change n 5 = m 5; omega
          · change n 6 = m 6; omega
        rw [ite_eq_left h2, ite_eq_left hnm, hnm]
      · have hnm : n ≠ m := fun he => h2 (congrArg proj4 he)
        rw [ite_eq_right h2, ite_eq_right hnm]
    · have hnm : n ≠ m := fun he => h1 (congrArg triDeg7 he)
      rw [ite_eq_right h1, ite_eq_right hnm]; simp
  rw [Finset.sum_congr rfl heq] at hzero
  by_cases hm : m ∈ (F - G).support
  · rw [Finset.sum_ite_eq' _ _ (fun _ => (F - G).coeff m), ite_eq_left hm] at hzero
    exact hzero
  · exact MvPolynomial.notMem_support_iff.mp hm

/-- Tri-homogenized ideal `P^* ⊂ R₇` of an ideal `P ⊂ R₄`. -/
def triHomogIdeal {k : Type*} [CommRing k] (P : Ideal (MvPolynomial (Fin 4) k)) :
    Ideal (MvPolynomial (Fin 7) k) :=
  RingHom.ker ((MvPolynomial.map (Ideal.Quotient.mk P)).comp (triHomogMap k))

theorem mem_triHomogIdeal_iff {k : Type*} [CommRing k] {P : Ideal (MvPolynomial (Fin 4) k)}
    {F : MvPolynomial (Fin 7) k} :
    F ∈ triHomogIdeal P ↔ ∀ d : Fin 3 →₀ ℕ, (triHomogMap k F).coeff d ∈ P := by
  simp only [triHomogIdeal, RingHom.mem_ker, RingHom.comp_apply, MvPolynomial.ext_iff,
    MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
    Ideal.Quotient.eq_zero_iff_mem]

theorem triHomogIdeal_isPrime {k : Type*} [CommRing k] {P : Ideal (MvPolynomial (Fin 4) k)}
    (hP : P.IsPrime) : (triHomogIdeal P).IsPrime := by
  let _ : P.IsPrime := hP
  exact RingHom.ker_isPrime _

theorem triHomog_mem_triHomogIdeal_iff {k : Type*} [CommRing k]
    {P : Ideal (MvPolynomial (Fin 4) k)} {f : MvPolynomial (Fin 4) k} :
    triHomog f ∈ triHomogIdeal P ↔ f ∈ P := by
  rw [mem_triHomogIdeal_iff, triHomogMap_triHomog]
  constructor
  · intro h
    have h0 := h (shapeToFinsupp (shape4 f))
    simpa only [MvPolynomial.coeff_monomial, ↓reduceIte] using h0
  · intro hf d
    rw [MvPolynomial.coeff_monomial]
    split_ifs
    · exact hf
    · exact P.zero_mem

private theorem z_notMem_triHomogIdeal {k : Type*} [CommRing k]
    {P : Ideal (MvPolynomial (Fin 4) k)} (hP : P.IsPrime) :
    MvPolynomial.X (4 : Fin 7) ∉ triHomogIdeal P ∧
    MvPolynomial.X (5 : Fin 7) ∉ triHomogIdeal P ∧
    MvPolynomial.X (6 : Fin 7) ∉ triHomogIdeal P := by
  have h1 : (1 : MvPolynomial (Fin 4) k) ∉ P := fun h => hP.ne_top (Ideal.eq_top_of_isUnit_mem P h isUnit_one)
  refine ⟨?_, ?_, ?_⟩
  · intro hm
    have h := (mem_triHomogIdeal_iff.mp hm) (Finsupp.single 0 1)
    have hx : triHomogMap k (MvPolynomial.X (4 : Fin 7)) = MvPolynomial.X 0 := by simp [triHomogMap]
    rw [hx, MvPolynomial.coeff_X, ite_eq_left rfl] at h
    exact h1 h
  · intro hm
    have h := (mem_triHomogIdeal_iff.mp hm) (Finsupp.single 1 1)
    have hx : triHomogMap k (MvPolynomial.X (5 : Fin 7)) = MvPolynomial.X 1 := by simp [triHomogMap]
    rw [hx, MvPolynomial.coeff_X, ite_eq_left rfl] at h
    exact h1 h
  · intro hm
    have h := (mem_triHomogIdeal_iff.mp hm) (Finsupp.single 2 1)
    have hx : triHomogMap k (MvPolynomial.X (6 : Fin 7)) = MvPolynomial.X 2 := by simp [triHomogMap]
    rw [hx, MvPolynomial.coeff_X, ite_eq_left rfl] at h
    exact h1 h

private def zPow7 {k : Type*} [CommRing k] (e : Fin 3 →₀ ℕ) : MvPolynomial (Fin 7) k :=
  MvPolynomial.X 4 ^ e 0 * MvPolynomial.X 5 ^ e 1 * MvPolynomial.X 6 ^ e 2

private theorem triHomogMap_zPow7 {k : Type*} [CommRing k] (e : Fin 3 →₀ ℕ) :
    triHomogMap k (zPow7 e) = MvPolynomial.monomial e 1 := by
  have h4 : triHomogMap k (MvPolynomial.X (4 : Fin 7)) = MvPolynomial.X 0 := by simp [triHomogMap]
  have h5 : triHomogMap k (MvPolynomial.X (5 : Fin 7)) = MvPolynomial.X 1 := by simp [triHomogMap]
  have h6 : triHomogMap k (MvPolynomial.X (6 : Fin 7)) = MvPolynomial.X 2 := by simp [triHomogMap]
  rw [zPow7, map_mul, map_mul, map_pow, map_pow, map_pow, h4, h5, h6,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, one_mul]
  refine congrArg (fun u => MvPolynomial.monomial u (1 : MvPolynomial (Fin 4) k)) ?_
  ext i; fin_cases i <;> simp

/-- Lifting `≤ h` local generators of `m_P` in `R₄` to `≤ h` local generators of `m_{P^*}` in `R₇`. -/
private theorem triHomogIdeal_local_generators {k : Type*} [Field k]
    (P : Ideal (MvPolynomial (Fin 4) k)) [P.IsPrime] {h : ℕ} (hht : P.height ≤ h) :
    let _ := triHomogIdeal_isPrime (inferInstance : P.IsPrime)
    ∃ (d : ℕ) (_ : d ≤ h) (x : Fin d → Localization.AtPrime (triHomogIdeal P)),
      Ideal.span (Set.range x) = IsLocalRing.maximalIdeal (Localization.AtPrime (triHomogIdeal P)) := by
  classical
  let R4 := MvPolynomial (Fin 4) k
  let R7 := MvPolynomial (Fin 7) k
  let Ph := triHomogIdeal P
  let _ : Ph.IsPrime := triHomogIdeal_isPrime inferInstance
  obtain ⟨d, hd, y, hy⟩ := exists_generators_maximalIdeal_of_height_le P hht
  have hlift : ∀ i : Fin d, ∃ g : R4, g ∈ P ∧ ∃ s : P.primeCompl,
      algebraMap R4 (Localization.AtPrime P) g = algebraMap R4 (Localization.AtPrime P) s * y i := by
    intro i
    obtain ⟨⟨g, s⟩, hgs⟩ := IsLocalization.surj P.primeCompl (y i)
    have hy_mem : y i ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
      rw [← hy]; exact Ideal.subset_span ⟨i, rfl⟩
    have hg_mem : algebraMap R4 (Localization.AtPrime P) g ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
      rw [← hgs]; exact Ideal.mul_mem_right _ _ hy_mem
    have hgP : g ∈ P := by
      rwa [← IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime P) P]
    exact ⟨g, hgP, s, by rw [← hgs, mul_comm]⟩
  choose g hgP sg hsg using hlift
  have hspan_g : Ideal.span (Set.range (fun i => algebraMap R4 (Localization.AtPrime P) (g i))) =
      IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [← Localization.AtPrime.map_eq_maximalIdeal (I := P)]
      exact Ideal.mem_map_of_mem _ (hgP i)
    · rw [← hy, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have hu : IsUnit (algebraMap R4 (Localization.AtPrime P) (sg i)) :=
        IsLocalization.map_units (Localization.AtPrime P) (sg i)
      obtain ⟨u, hu_eq⟩ := hu
      have hy_eq : y i = (u⁻¹ : (Localization.AtPrime P)ˣ) * algebraMap R4 (Localization.AtPrime P) (g i) := by
        rw [hsg i, ← hu_eq, ← mul_assoc, Units.inv_mul, one_mul]
      rw [hy_eq]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  let x : Fin d → Localization.AtPrime Ph := fun i =>
    algebraMap R7 (Localization.AtPrime Ph) (triHomog (g i))
  refine ⟨d, hd, x, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := Ph)]
    exact Ideal.mem_map_of_mem _ (triHomog_mem_triHomogIdeal_iff.mpr (hgP i))
  · rw [← Localization.AtPrime.map_eq_maximalIdeal (I := Ph), Ideal.map_le_iff_le_comap]
    intro F hF
    change algebraMap R7 (Localization.AtPrime Ph) F ∈ Ideal.span (Set.range x)
    have hcomp (e : Fin 3 →₀ ℕ) (he : e ∈ (triHomogMap k F).support) :
        ∃ s : R4, s ∉ P ∧ ∃ a : Fin d → R4, s * (triHomogMap k F).coeff e = ∑ i : Fin d, a i * g i := by
      have hcP : (triHomogMap k F).coeff e ∈ P := (mem_triHomogIdeal_iff.mp hF) e
      have hc_max : algebraMap R4 (Localization.AtPrime P) ((triHomogMap k F).coeff e) ∈
          Ideal.span (Set.range (fun i => algebraMap R4 (Localization.AtPrime P) (g i))) := by
        rw [hspan_g, ← Localization.AtPrime.map_eq_maximalIdeal (I := P)]
        exact Ideal.mem_map_of_mem _ hcP
      rw [Ideal.mem_span_range_iff_exists_fun] at hc_max
      obtain ⟨q, hq⟩ := hc_max
      have hq_lift : ∀ i : Fin d, ∃ n : R4, ∃ t : P.primeCompl,
          algebraMap R4 (Localization.AtPrime P) t * q i = algebraMap R4 (Localization.AtPrime P) n := by
        intro i
        obtain ⟨⟨n, t⟩, hnt⟩ := IsLocalization.surj P.primeCompl (q i)
        exact ⟨n, t, by rw [mul_comm]; exact hnt⟩
      choose n tn htn using hq_lift
      let T : P.primeCompl := ∏ i : Fin d, tn i
      have hclear : algebraMap R4 (Localization.AtPrime P) ((T : R4) * (triHomogMap k F).coeff e) =
          algebraMap R4 (Localization.AtPrime P)
            (∑ i : Fin d, (∏ j ∈ Finset.univ.erase i, (tn j : R4)) * n i * g i) := by
        rw [map_mul, ← hq, Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hTsplit : (T : R4) = (∏ j ∈ Finset.univ.erase i, (tn j : R4)) * (tn i : R4) := by
          rw [show (T : R4) = ∏ j : Fin d, (tn j : R4) from map_prod P.primeCompl.subtype tn Finset.univ,
            ← Finset.mul_prod_erase Finset.univ (fun j => (tn j : R4)) (Finset.mem_univ i), mul_comm]
        rw [hTsplit, map_mul, map_mul, map_mul, mul_assoc, ← mul_assoc (algebraMap R4 _ (tn i)),
          htn i, mul_assoc]
      have hinj : Function.Injective (algebraMap R4 (Localization.AtPrime P)) :=
        IsLocalization.injective (Localization.AtPrime P)
          (le_nonZeroDivisors_of_noZeroDivisors fun h0 => (Ideal.mem_primeCompl_iff.mp h0) P.zero_mem)
      exact ⟨T, T.2, fun i => (∏ j ∈ Finset.univ.erase i, (tn j : R4)) * n i, hinj hclear⟩
    choose sE hsE aE haE using fun e : ↥(triHomogMap k F).support => hcomp e.val e.property
    let Sprod : R4 := ∏ e : ↥(triHomogMap k F).support, sE e
    have hSprod_not : Sprod ∉ P := fun hm => by
      have := (inferInstance : P.IsPrime).prod_mem_iff.mp hm
      obtain ⟨e, _, heP⟩ := this
      exact hsE e heP
    have hzNot := z_notMem_triHomogIdeal (inferInstance : P.IsPrime)
    have hzPow_not (e : Fin 3 →₀ ℕ) : (zPow7 e : R7) ∉ Ph := by
      intro hm
      rcases (inferInstance : Ph.IsPrime).mem_or_mem hm with h1 | h2
      · rcases (inferInstance : Ph.IsPrime).mem_or_mem h1 with h1a | h1b
        · exact hzNot.1 ((inferInstance : Ph.IsPrime).mem_of_pow_mem _ h1a)
        · exact hzNot.2.1 ((inferInstance : Ph.IsPrime).mem_of_pow_mem _ h1b)
      · exact hzNot.2.2 ((inferInstance : Ph.IsPrime).mem_of_pow_mem _ h2)
    -- Pick a single big shift `D` dominating `shape4 (a_i * g_i)` across all `e, i`
    let bCoeff (e : ↥(triHomogMap k F).support) (i : Fin d) : R4 :=
      (∏ e' ∈ Finset.univ.erase e, sE e') * aE e i
    let D0 : ℕ := Finset.univ.sup fun e : ↥(triHomogMap k F).support =>
      Finset.univ.sup fun i : Fin d => (shape4 (bCoeff e i)).b + (shape4 (g i)).b
    let D1 : ℕ := Finset.univ.sup fun e : ↥(triHomogMap k F).support =>
      Finset.univ.sup fun i : Fin d => (shape4 (bCoeff e i)).j + (shape4 (g i)).j
    let D2 : ℕ := Finset.univ.sup fun e : ↥(triHomogMap k F).support =>
      Finset.univ.sup fun i : Fin d => (shape4 (bCoeff e i)).t + (shape4 (g i)).t
    let D : Fin 3 →₀ ℕ := Finsupp.single 0 D0 + Finsupp.single 1 D1 + Finsupp.single 2 D2
    let mult : R7 := triHomog Sprod * zPow7 D
    have hmult_not : mult ∉ Ph := fun hm =>
      ((inferInstance : Ph.IsPrime).mem_or_mem hm).elim
        (fun h1 => hSprod_not (triHomog_mem_triHomogIdeal_iff.mp h1)) (hzPow_not D)
    have hEq_R7 : mult * F =
        ∑ e : ↥(triHomogMap k F).support, ∑ i : Fin d,
          (triHomog (bCoeff e i) *
            zPow7 ((shapeToFinsupp (shape4 Sprod) + D + e.val) -
              (shapeToFinsupp (shape4 (bCoeff e i)) + shapeToFinsupp (shape4 (g i))))) *
          triHomog (g i) := by
      apply triHomogMap_injective k
      rw [(triHomogMap k).map_mul, (triHomogMap k).map_mul, triHomogMap_triHomog,
        triHomogMap_zPow7, MvPolynomial.monomial_mul_monomial, mul_one]
      conv_lhs => rw [MvPolynomial.as_sum (triHomogMap k F)]
      rw [Finset.mul_sum, ← Finset.sum_attach (triHomogMap k F).support, map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hSe : Sprod * (triHomogMap k F).coeff e.val = ∑ i : Fin d, bCoeff e i * g i := by
        have hSsplit : Sprod = (∏ e' ∈ Finset.univ.erase e, sE e') * sE e := by
          dsimp only [Sprod]
          rw [← Finset.mul_prod_erase Finset.univ sE (Finset.mem_univ e), mul_comm]
        rw [hSsplit, mul_assoc, haE e, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by dsimp only [bCoeff]; ring
      rw [MvPolynomial.monomial_mul_monomial, hSe, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(triHomogMap k).map_mul, (triHomogMap k).map_mul, triHomogMap_triHomog,
        triHomogMap_zPow7, triHomogMap_triHomog,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
      refine congrArg (fun u => MvPolynomial.monomial u (bCoeff e i * g i)) ?_
      have hle0 : (shape4 (bCoeff e i)).b + (shape4 (g i)).b ≤ D0 :=
        (Finset.le_sup (f := fun j => (shape4 (bCoeff e j)).b + (shape4 (g j)).b) (Finset.mem_univ i)).trans
          (Finset.le_sup (f := fun e' => Finset.univ.sup fun j =>
            (shape4 (bCoeff e' j)).b + (shape4 (g j)).b) (Finset.mem_univ e))
      have hle1 : (shape4 (bCoeff e i)).j + (shape4 (g i)).j ≤ D1 :=
        (Finset.le_sup (f := fun j => (shape4 (bCoeff e j)).j + (shape4 (g j)).j) (Finset.mem_univ i)).trans
          (Finset.le_sup (f := fun e' => Finset.univ.sup fun j =>
            (shape4 (bCoeff e' j)).j + (shape4 (g j)).j) (Finset.mem_univ e))
      have hle2 : (shape4 (bCoeff e i)).t + (shape4 (g i)).t ≤ D2 :=
        (Finset.le_sup (f := fun j => (shape4 (bCoeff e j)).t + (shape4 (g j)).t) (Finset.mem_univ i)).trans
          (Finset.le_sup (f := fun e' => Finset.univ.sup fun j =>
            (shape4 (bCoeff e' j)).t + (shape4 (g j)).t) (Finset.mem_univ e))
      ext idx
      fin_cases idx <;> simp [shapeToFinsupp, D] <;> omega
    have hmem_mul : algebraMap R7 (Localization.AtPrime Ph) (mult * F) ∈ Ideal.span (Set.range x) := by
      rw [hEq_R7, map_sum]
      refine Ideal.sum_mem _ fun e _ => ?_
      rw [map_sum]
      refine Ideal.sum_mem _ fun i _ => ?_
      rw [map_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    rw [map_mul] at hmem_mul
    have hu : IsUnit (algebraMap R7 (Localization.AtPrime Ph) mult) :=
      IsLocalization.map_units (Localization.AtPrime Ph) (⟨mult, hmult_not⟩ : Ph.primeCompl)
    obtain ⟨u, hu_eq⟩ := hu
    have hF_eq : algebraMap R7 (Localization.AtPrime Ph) F =
        (u⁻¹ : (Localization.AtPrime Ph)ˣ) * (algebraMap R7 (Localization.AtPrime Ph) mult *
          algebraMap R7 (Localization.AtPrime Ph) F) := by
      rw [← hu_eq, ← mul_assoc, Units.inv_mul, one_mul]
    rw [hF_eq]
    exact Ideal.mul_mem_left _ _ hmem_mul

/-- Lifting `f ∈ P^{(r)}` in `R₄` to `triHomog f ∈ (P^*)^{(r)}` in `R₇`. -/
theorem triHomog_mem_symbolicPower {k : Type*} [Field k]
    {P : Ideal (MvPolynomial (Fin 4) k)} [P.IsPrime] {r : ℕ} {f : MvPolynomial (Fin 4) k}
    (hf : MemSymbolicPower P r f) :
    let _ := triHomogIdeal_isPrime (inferInstance : P.IsPrime)
    MemSymbolicPower (triHomogIdeal P) r (triHomog f) := by
  classical
  let R4 := MvPolynomial (Fin 4) k
  let R7 := MvPolynomial (Fin 7) k
  let Ph := triHomogIdeal P
  let _ : Ph.IsPrime := triHomogIdeal_isPrime inferInstance
  unfold MemSymbolicPower at hf ⊢
  rw [← Localization.AtPrime.map_eq_maximalIdeal (I := P), ← Ideal.map_pow,
    IsLocalization.mem_map_algebraMap_iff P.primeCompl] at hf
  obtain ⟨⟨⟨g, hg⟩, s⟩, hsg⟩ := hf
  have hinj : Function.Injective (algebraMap R4 (Localization.AtPrime P)) :=
    IsLocalization.injective (Localization.AtPrime P)
      (le_nonZeroDivisors_of_noZeroDivisors fun h0 => (Ideal.mem_primeCompl_iff.mp h0) P.zero_mem)
  have hsf : (s : R4) * f = g := by
    apply hinj; rw [map_mul]; simpa [mul_comm] using hsg
  have htri_pow : ∀ {r' : ℕ} {u : R4}, u ∈ P ^ r' →
      ∃ d : Fin 3 →₀ ℕ, zPow7 d * triHomog u ∈ Ph ^ r' := by
    intro r'
    induction r' with
    | zero =>
      intro u _
      exact ⟨0, by simp [Ideal.one_eq_top]⟩
    | succ r' ih =>
      intro u hu
      refine Submodule.mul_induction_on hu ?_ ?_
      · intro a ha b hb
        obtain ⟨d, hd⟩ := ih ha
        by_cases ha0 : a = 0
        · subst ha0; simp [triHomog]
        by_cases hb0 : b = 0
        · subst hb0; simp [triHomog]
        have hadd := shape4_mul_eq ha0 hb0
        have hshape_eq : shapeToFinsupp (shape4 (a * b)) =
            shapeToFinsupp (shape4 a) + shapeToFinsupp (shape4 b) := by
          ext i; fin_cases i <;> simp [shapeToFinsupp, hadd.1, hadd.2.1, hadd.2.2]
        have htri_mul : triHomog (a * b) = triHomog a * triHomog b := by
          apply triHomogMap_injective k
          rw [(triHomogMap k).map_mul, triHomogMap_triHomog, triHomogMap_triHomog,
            triHomogMap_triHomog, MvPolynomial.monomial_mul_monomial, hshape_eq]
        refine ⟨d, ?_⟩
        rw [htri_mul, ← mul_assoc, pow_succ]
        exact Ideal.mul_mem_mul hd (triHomog_mem_triHomogIdeal_iff.mpr hb)
      · intro u₁ u₂ ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩
        let e₁ := d₁ + shapeToFinsupp (shape4 u₁)
        let e₂ := d₂ + shapeToFinsupp (shape4 u₂)
        let E : Fin 3 →₀ ℕ :=
          Finsupp.single 0 (max (max (e₁ 0) (e₂ 0)) (shape4 (u₁ + u₂)).b) +
          Finsupp.single 1 (max (max (e₁ 1) (e₂ 1)) (shape4 (u₁ + u₂)).j) +
          Finsupp.single 2 (max (max (e₁ 2) (e₂ 2)) (shape4 (u₁ + u₂)).t)
        let d := E - shapeToFinsupp (shape4 (u₁ + u₂))
        have hEq : (zPow7 d : R7) * triHomog (u₁ + u₂) =
            zPow7 (E - e₁) * (zPow7 d₁ * triHomog u₁) + zPow7 (E - e₂) * (zPow7 d₂ * triHomog u₂) := by
          apply triHomogMap_injective k
          rw [(triHomogMap k).map_add, (triHomogMap k).map_mul, (triHomogMap k).map_mul,
            (triHomogMap k).map_mul, (triHomogMap k).map_mul, (triHomogMap k).map_mul,
            triHomogMap_triHomog, triHomogMap_triHomog, triHomogMap_triHomog,
            triHomogMap_zPow7, triHomogMap_zPow7, triHomogMap_zPow7, triHomogMap_zPow7,
            triHomogMap_zPow7,
            MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
            MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
            MvPolynomial.monomial_mul_monomial,
            one_mul, one_mul, one_mul, one_mul, one_mul]
          have heq0 : d + shapeToFinsupp (shape4 (u₁ + u₂)) = E := by
            ext i; fin_cases i <;> simp [d, E, shapeToFinsupp]
          have heq1 : E - e₁ + (d₁ + shapeToFinsupp (shape4 u₁)) = E := by
            ext i; fin_cases i <;> simp [e₁, E, shapeToFinsupp]
          have heq2 : E - e₂ + (d₂ + shapeToFinsupp (shape4 u₂)) = E := by
            ext i; fin_cases i <;> simp [e₂, E, shapeToFinsupp]
          rw [heq0, heq1, heq2, ← map_add]
        refine ⟨d, ?_⟩
        rw [hEq]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hd₁) (Ideal.mul_mem_left _ _ hd₂)
  by_cases hf0 : f = 0
  · subst hf0; simp [triHomog]
  have hs0 : (s : R4) ≠ 0 := fun hz => s.2 (hz ▸ P.zero_mem)
  obtain ⟨d, hd⟩ := htri_pow hg
  have hadd := shape4_mul_eq hs0 hf0
  have htri_mul : triHomog g = triHomog (s : R4) * triHomog f := by
    rw [← hsf]
    apply triHomogMap_injective k
    rw [(triHomogMap k).map_mul, triHomogMap_triHomog, triHomogMap_triHomog, triHomogMap_triHomog,
      MvPolynomial.monomial_mul_monomial]
    refine congrArg (fun u => MvPolynomial.monomial u ((s : R4) * f)) ?_
    ext i; fin_cases i <;> simp [shapeToFinsupp, hadd.1, hadd.2.1, hadd.2.2]
  rw [htri_mul, ← mul_assoc] at hd
  let mult : R7 := zPow7 d * triHomog (s : R4)
  have hzNot := z_notMem_triHomogIdeal (inferInstance : P.IsPrime)
  have hmult_not : mult ∉ Ph := by
    intro hm
    rcases (inferInstance : Ph.IsPrime).mem_or_mem hm with h1 | h2
    · rcases (inferInstance : Ph.IsPrime).mem_or_mem h1 with h1a | h1b
      · rcases (inferInstance : Ph.IsPrime).mem_or_mem h1a with h1a' | h1b'
        · exact hzNot.1 ((inferInstance : Ph.IsPrime).mem_of_pow_mem _ h1a')
        · exact hzNot.2.1 ((inferInstance : Ph.IsPrime).mem_of_pow_mem _ h1b')
      · exact hzNot.2.2 ((inferInstance : Ph.IsPrime).mem_of_pow_mem _ h1b)
    · exact s.2 (triHomog_mem_triHomogIdeal_iff.mp h2)
  dsimp only
  rw [← Localization.AtPrime.map_eq_maximalIdeal (I := Ph), ← Ideal.map_pow]
  have hmem := Ideal.mem_map_of_mem (algebraMap R7 (Localization.AtPrime Ph)) hd
  change algebraMap R7 (Localization.AtPrime Ph) (mult * triHomog f) ∈ _ at hmem
  rw [map_mul] at hmem
  have hu : IsUnit (algebraMap R7 (Localization.AtPrime Ph) mult) :=
    IsLocalization.map_units (Localization.AtPrime Ph) (⟨mult, hmult_not⟩ : Ph.primeCompl)
  obtain ⟨u, hu_eq⟩ := hu
  have hfeq : algebraMap R7 (Localization.AtPrime Ph) (triHomog f) =
      (u⁻¹ : (Localization.AtPrime Ph)ˣ) * (algebraMap R7 (Localization.AtPrime Ph) mult *
        algebraMap R7 (Localization.AtPrime Ph) (triHomog f)) := by
    rw [← hu_eq, ← mul_assoc, Units.inv_mul, one_mul]
  rw [hfeq]
  exact Ideal.mul_mem_left _ _ hmem

/-- **Height-2 `R₇` Finite-Intersection Symbolic Power Containment (`(J^*)^{(2r)} ⊆ (J^*)^r`):**
For any finite set `T` of height-`≤ 2` primes `P_i ⊂ MvPolynomial (Fin 4) k` over a field `k`
of prime characteristic `p`:
`⋂_{i ∈ T} (P_i^*)^{(2 r)} ⊆ (⋂_{i ∈ T} P_i^*)^r`. -/
theorem triHomog_symbolicPower_two_mul_le_pow {k : Type*} [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p]
    {ι : Type*} (T : Finset ι) (P : ι → Ideal (MvPolynomial (Fin 4) k))
    (hP : ∀ i ∈ T, (P i).IsPrime) (hht : ∀ i ∈ T, (P i).height ≤ 2)
    (r : ℕ) {F : MvPolynomial (Fin 7) k}
    (hF : ∀ i (hi : i ∈ T), haveI := triHomogIdeal_isPrime (hP i hi);
      MemSymbolicPower (triHomogIdeal (P i)) (2 * r) F) :
    F ∈ (⨅ i ∈ T, triHomogIdeal (P i)) ^ r := by
  apply symbolic_power_iInf_subset_power_of_span p T (fun i => triHomogIdeal (P i))
    (fun i hi => triHomogIdeal_isPrime (hP i hi)) (by omega : 1 ≤ 2)
  · intro i hi
    let _ := hP i hi
    exact triHomogIdeal_local_generators (P i) (hht i hi)
  · intro i hi
    exact hF i hi

/-- If every nonzero `g ∈ ⋂_{i ∈ T} P_i` has `C_W ≤ linWeight W_b W_j W_t (shape4 g)`, then
every coefficient of `triHomogMap k H` for `H ∈ (⋂_{i ∈ T} P_i^*)^r` at tri-degree `d` with
`W_b * d 0 + W_j * d 1 + W_t * d 2 < r * C_W` vanishes. -/
private theorem coeff_triHomogMap_eq_zero_of_mem_pow {k : Type*} [CommRing k]
    {ι : Type*} (T : Finset ι) (P : ι → Ideal (MvPolynomial (Fin 4) k))
    {W_b W_j W_t C_W : ℕ}
    (hmin : ∀ g ∈ ⨅ i ∈ T, P i, g ≠ 0 → C_W ≤ linWeight W_b W_j W_t (shape4 g))
    {r : ℕ} {H : MvPolynomial (Fin 7) k} (hH : H ∈ (⨅ i ∈ T, triHomogIdeal (P i)) ^ r) :
    ∀ d : Fin 3 →₀ ℕ, W_b * d 0 + W_j * d 1 + W_t * d 2 < r * C_W →
      (triHomogMap k H).coeff d = 0 := by
  classical
  induction r generalizing H with
  | zero =>
    intro d hd; omega
  | succ r ih =>
    refine Submodule.mul_induction_on hH ?_ ?_
    · intro a ha b hb d hd
      rw [map_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun uv huv => ?_
      rw [Finset.mem_antidiagonal] at huv
      have hsum_w :
          (W_b * uv.1 0 + W_j * uv.1 1 + W_t * uv.1 2) +
          (W_b * uv.2 0 + W_j * uv.2 1 + W_t * uv.2 2) =
          W_b * d 0 + W_j * d 1 + W_t * d 2 := by
        have h0 : uv.1 0 + uv.2 0 = d 0 := by rw [← huv]; rfl
        have h1 : uv.1 1 + uv.2 1 = d 1 := by rw [← huv]; rfl
        have h2 : uv.1 2 + uv.2 2 = d 2 := by rw [← huv]; rfl
        rw [← h0, ← h1, ← h2]; ring
      by_cases h1 : W_b * uv.1 0 + W_j * uv.1 1 + W_t * uv.1 2 < r * C_W
      · rw [ih ha uv.1 h1, zero_mul]
      · have h2 : W_b * uv.2 0 + W_j * uv.2 1 + W_t * uv.2 2 < C_W := by
          rw [Nat.succ_mul] at hd; omega
        have hb_mem : (triHomogMap k b).coeff uv.2 ∈ ⨅ i ∈ T, P i := by
          rw [Ideal.mem_iInf]; intro i; rw [Ideal.mem_iInf]; intro hi
          rw [Ideal.mem_iInf] at hb
          have hbi := Ideal.mem_iInf.mp (hb i) hi
          exact (mem_triHomogIdeal_iff.mp hbi) uv.2
        have hzero : (triHomogMap k b).coeff uv.2 = 0 := by
          by_contra hne
          have hge := hmin _ hb_mem hne
          have hle := shape4_coeff_triHomogMap_le b uv.2
          have hlw : linWeight W_b W_j W_t (shape4 ((triHomogMap k b).coeff uv.2)) ≤
              W_b * uv.2 0 + W_j * uv.2 1 + W_t * uv.2 2 := by
            unfold linWeight
            exact Nat.add_le_add
              (Nat.add_le_add (Nat.mul_le_mul_left _ hle.1) (Nat.mul_le_mul_left _ hle.2.1))
              (Nat.mul_le_mul_left _ hle.2.2)
          omega
        rw [hzero, mul_zero]
    · intro a b ha hb d hd
      rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha d hd, hb d hd, add_zero]

/-- **`R₇` Multihomogenization Arbitrary Linear-Weight Bound:**
For any non-negative linear weight `W(b, j, t) = W_b * b + W_j * j + W_t * t`, any prime `p`,
any field `k` of characteristic `p`, and any finite set `T` of height-`≤ 2` primes
`P_i ⊂ MvPolynomial (Fin 4) k`:
If every nonzero `g ∈ ⋂_{i ∈ T} P_i` satisfies `C_W ≤ W(shape4 g)`, then every nonzero
`f ∈ ⋂_{i ∈ T} P_i^{(r)}` satisfies:
`r * C_W ≤ 2 * W(shape4 f)`! -/
theorem r7_symbolic_power_weight_bound {k : Type*} [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p]
    {ι : Type*} (T : Finset ι) (P : ι → Ideal (MvPolynomial (Fin 4) k))
    (hP : ∀ i ∈ T, (P i).IsPrime) (hht : ∀ i ∈ T, (P i).height ≤ 2)
    {W_b W_j W_t C_W r : ℕ}
    (hmin : ∀ g ∈ ⨅ i ∈ T, P i, g ≠ 0 → C_W ≤ linWeight W_b W_j W_t (shape4 g))
    {f : MvPolynomial (Fin 4) k} (hf0 : f ≠ 0)
    (hf : ∀ i (hi : i ∈ T), haveI := hP i hi; MemSymbolicPower (P i) r f) :
    r * C_W ≤ 2 * linWeight W_b W_j W_t (shape4 f) := by
  have hsq_mem : (triHomog f) ^ 2 ∈ (⨅ i ∈ T, triHomogIdeal (P i)) ^ r := by
    apply triHomog_symbolicPower_two_mul_le_pow p T P hP hht r
    intro i hi
    let _ := hP i hi
    let _ := triHomogIdeal_isPrime (hP i hi)
    have h1 : MemSymbolicPower (triHomogIdeal (P i)) r (triHomog f) :=
      triHomog_mem_symbolicPower (hf i hi)
    unfold MemSymbolicPower at h1 ⊢
    rw [map_pow, show 2 * r = r * 2 by ring, pow_mul]
    exact Ideal.pow_mem_pow h1 2
  by_contra hlt
  push Not at hlt
  let d : Fin 3 →₀ ℕ := 2 • shapeToFinsupp (shape4 f)
  have hd_w : W_b * d 0 + W_j * d 1 + W_t * d 2 < r * C_W := by
    have h0 : d 0 = 2 * (shape4 f).b := by simp [d, shapeToFinsupp]
    have h1 : d 1 = 2 * (shape4 f).j := by simp [d, shapeToFinsupp]
    have h2 : d 2 = 2 * (shape4 f).t := by simp [d, shapeToFinsupp]
    rw [h0, h1, h2]
    unfold linWeight at hlt
    have hmul : W_b * (2 * (shape4 f).b) + W_j * (2 * (shape4 f).j) + W_t * (2 * (shape4 f).t) =
        2 * (W_b * (shape4 f).b + W_j * (shape4 f).j + W_t * (shape4 f).t) := by ring
    omega
  have hzero := coeff_triHomogMap_eq_zero_of_mem_pow T P hmin hsq_mem d hd_w
  have hcoeff : (triHomogMap k ((triHomog f) ^ 2)).coeff d = f ^ 2 := by
    rw [map_pow, triHomogMap_triHomog, MvPolynomial.monomial_pow, MvPolynomial.coeff_monomial,
      ite_eq_left rfl]
  rw [hcoeff] at hzero
  exact pow_ne_zero 2 hf0 hzero

/-- Convenience specialization of `r7_symbolic_power_weight_bound` at characteristic `K1.p`
(applicable directly to `K1.K`, `K1_13_6.GenericField`, and `K1_13_6.GeoField`). -/
theorem r7_symbolic_power_weight_bound_K1p {k : Type*} [Field k] [CharP k K1.p]
    {ι : Type*} (T : Finset ι) (P : ι → Ideal (MvPolynomial (Fin 4) k))
    (hP : ∀ i ∈ T, (P i).IsPrime) (hht : ∀ i ∈ T, (P i).height ≤ 2)
    {W_b W_j W_t C_W r : ℕ}
    (hmin : ∀ g ∈ ⨅ i ∈ T, P i, g ≠ 0 → C_W ≤ linWeight W_b W_j W_t (shape4 g))
    {f : MvPolynomial (Fin 4) k} (hf0 : f ≠ 0)
    (hf : ∀ i (hi : i ∈ T), haveI := hP i hi; MemSymbolicPower (P i) r f) :
    r * C_W ≤ 2 * linWeight W_b W_j W_t (shape4 f) := by
  have _ : Fact (Nat.Prime K1.p) := ⟨k1_p_prime⟩
  exact r7_symbolic_power_weight_bound K1.p T P hP hht hmin hf0 hf

end R7MultihomogSymbolic

/-! ## Section 4: Multi-Prime Cauchy–Schwarz & Pure-`ℕ` Greedy LP (`greedy_sum_sq`) Helpers -/

section MultiPrimeCauchyGreedy

open Finset
open scoped BigOperators

/-- **Pure-`ℕ` weighted Cauchy–Schwarz inequality:**
`(∑ x ∈ T, a x * m x)^2 ≤ (∑ x ∈ T, m x) * (∑ x ∈ T, a x ^ 2 * m x)`. -/
theorem nat_weighted_cauchy_schwarz {α : Type*} (T : Finset α) (a m : α → ℕ) :
    (∑ x ∈ T, a x * m x) ^ 2 ≤ (∑ x ∈ T, m x) * (∑ x ∈ T, a x ^ 2 * m x) := by
  zify
  have hnonneg : (0 : ℤ) ≤ ∑ x ∈ T, ∑ y ∈ T,
      (m x : ℤ) * (m y : ℤ) * ((a x : ℤ) - (a y : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by positivity
  have hexpand :
      (∑ x ∈ T, ∑ y ∈ T, (m x : ℤ) * (m y : ℤ) * ((a x : ℤ) - (a y : ℤ)) ^ 2) =
      2 * ((∑ x ∈ T, (m x : ℤ)) * (∑ x ∈ T, (a x : ℤ) ^ 2 * (m x : ℤ)) -
           (∑ x ∈ T, (a x : ℤ) * (m x : ℤ)) ^ 2) := by
    have hterm : ∀ x y : α,
        (m x : ℤ) * (m y : ℤ) * ((a x : ℤ) - (a y : ℤ)) ^ 2 =
        (m x : ℤ) * ((a y : ℤ) ^ 2 * (m y : ℤ)) +
        ((a x : ℤ) ^ 2 * (m x : ℤ)) * (m y : ℤ) -
        2 * ((a x : ℤ) * (m x : ℤ)) * ((a y : ℤ) * (m y : ℤ)) := fun x y => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ x ∈ T, ∑ y ∈ T, (m x : ℤ) * ((a y : ℤ) ^ 2 * (m y : ℤ))) =
        (∑ x ∈ T, (m x : ℤ)) * (∑ y ∈ T, (a y : ℤ) ^ 2 * (m y : ℤ)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum ..).symm
    have h2 : (∑ x ∈ T, ∑ y ∈ T, ((a x : ℤ) ^ 2 * (m x : ℤ)) * (m y : ℤ)) =
        (∑ x ∈ T, (a x : ℤ) ^ 2 * (m x : ℤ)) * (∑ y ∈ T, (m y : ℤ)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum ..).symm
    have h3 : (∑ x ∈ T, ∑ y ∈ T, 2 * ((a x : ℤ) * (m x : ℤ)) * ((a y : ℤ) * (m y : ℤ))) =
        2 * (∑ x ∈ T, (a x : ℤ) * (m x : ℤ)) * (∑ y ∈ T, (a y : ℤ) * (m y : ℤ)) := by
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
    rw [h1, h2, h3]; ring
  linarith

/-- Head mass `M(T_{≤ j}) := ∑_{P ∈ T, k P ≤ j} m P`. -/
def headMass {α : Type*} (T : Finset α) (k m : α → ℕ) (j : ℕ) : ℕ := by
  classical
  exact ∑ P ∈ T.filter (fun P => k P ≤ j), m P

/-- Tail mass `M(T_{≥ j}) := ∑_{P ∈ T, k P ≥ j} m P`. -/
def tailMass {α : Type*} (T : Finset α) (k m : α → ℕ) (j : ℕ) : ℕ := by
  classical
  exact ∑ P ∈ T.filter (fun P => j ≤ k P), m P

theorem headMass_add_tailMass {α : Type*} (T : Finset α) (k m : α → ℕ) (j : ℕ) :
    headMass T k m j + tailMass T k m (j + 1) = ∑ P ∈ T, m P := by
  classical
  unfold headMass tailMass
  have hcomp : T.filter (fun P => j + 1 ≤ k P) = T.filter (fun P => ¬ (k P ≤ j)) := by
    ext P; simp only [Finset.mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  rw [hcomp, Finset.sum_filter_add_sum_filter_not]

theorem headMass_mono {α : Type*} (T : Finset α) (k m : α → ℕ) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    headMass T k m j₁ ≤ headMass T k m j₂ := by
  classical
  unfold headMass
  exact Finset.sum_le_sum_of_subset fun P hP => by
    obtain ⟨hPT, hk⟩ := Finset.mem_filter.mp hP
    exact Finset.mem_filter.mpr ⟨hPT, hk.trans h⟩

theorem tailMass_antitone {α : Type*} (T : Finset α) (k m : α → ℕ) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    tailMass T k m j₂ ≤ tailMass T k m j₁ := by
  classical
  unfold tailMass
  exact Finset.sum_le_sum_of_subset fun P hP => by
    obtain ⟨hPT, hk⟩ := Finset.mem_filter.mp hP
    exact Finset.mem_filter.mpr ⟨hPT, h.trans hk⟩

private theorem tsub_eq_sum_range (r k : ℕ) :
    r - k = ∑ j ∈ Finset.range r, if k ≤ j then 1 else 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ← ih]
    split_ifs with hk <;> omega

private theorem tsub_sq_eq_sum_range (r k : ℕ) :
    (r - k) ^ 2 = ∑ j ∈ Finset.range r, if k ≤ j then 2 * (r - 1 - j) + 1 else 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    by_cases hkr : k ≤ r
    · have h1 : (r + 1 - k) ^ 2 = (r - k) ^ 2 + 2 * (r - k) + 1 := by
        have : r + 1 - k = (r - k) + 1 := by omega
        rw [this]; ring
      rw [h1, ih, tsub_eq_sum_range r k, Finset.sum_range_succ, ite_eq_left hkr,
        Nat.add_sub_cancel, Nat.sub_self, Nat.mul_zero, zero_add]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjr : j < r := Finset.mem_range.mp hj
      split_ifs with hk <;> omega
    · have h0 : r + 1 - k = 0 := by omega
      rw [h0, zero_pow (by decide)]
      symm
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjr : j < r + 1 := Finset.mem_range.mp hj
      rw [ite_eq_right (by omega)]

private theorem sum_range_odd_desc (r : ℕ) :
    (∑ j ∈ Finset.range r, (2 * (r - 1 - j) + 1)) = r ^ 2 := by
  have h := tsub_sq_eq_sum_range r 0
  simp only [Nat.sub_zero, Nat.zero_le, ↓reduceIte] at h
  exact h.symm

/-- **Linear Abel / level-set identity (head mass form):**
`∑_{P ∈ T} (r - k P) * m P = ∑_{j < r} headMass T k m j`. -/
theorem sum_tsub_mul_eq_sum_headMass {α : Type*} (T : Finset α) (k m : α → ℕ) (r : ℕ) :
    (∑ P ∈ T, (r - k P) * m P) = ∑ j ∈ Finset.range r, headMass T k m j := by
  classical
  calc
    (∑ P ∈ T, (r - k P) * m P)
      = ∑ P ∈ T, (∑ j ∈ Finset.range r, if k P ≤ j then 1 else 0) * m P :=
          Finset.sum_congr rfl fun P _ => by rw [tsub_eq_sum_range]
    _ = ∑ P ∈ T, ∑ j ∈ Finset.range r, if k P ≤ j then m P else 0 := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    _ = ∑ j ∈ Finset.range r, ∑ P ∈ T, if k P ≤ j then m P else 0 := Finset.sum_comm
    _ = ∑ j ∈ Finset.range r, headMass T k m j :=
          Finset.sum_congr rfl fun j _ => by rw [headMass, Finset.sum_filter]

/-- **Linear Abel / level-set identity (tail mass form):**
`∑_{P ∈ T} (r - k P) * m P + ∑_{j < r} tailMass T k m (j + 1) = r * ∑_{P ∈ T} m P`. -/
theorem sum_tsub_mul_add_tailMass {α : Type*} (T : Finset α) (k m : α → ℕ) (r : ℕ) :
    (∑ P ∈ T, (r - k P) * m P) + (∑ j ∈ Finset.range r, tailMass T k m (j + 1)) =
      r * ∑ P ∈ T, m P := by
  rw [sum_tsub_mul_eq_sum_headMass, ← Finset.sum_add_distrib]
  simp_rw [headMass_add_tailMass]
  simp

/-- **Quadratic Abel / level-set identity (head mass form):**
`∑_{P ∈ T} (r - k P)^2 * m P = ∑_{j < r} (2 * (r - 1 - j) + 1) * headMass T k m j`. -/
theorem sum_tsub_sq_mul_eq_sum_headMass {α : Type*} (T : Finset α) (k m : α → ℕ) (r : ℕ) :
    (∑ P ∈ T, (r - k P) ^ 2 * m P) =
      ∑ j ∈ Finset.range r, (2 * (r - 1 - j) + 1) * headMass T k m j := by
  classical
  calc
    (∑ P ∈ T, (r - k P) ^ 2 * m P)
      = ∑ P ∈ T, (∑ j ∈ Finset.range r, if k P ≤ j then 2 * (r - 1 - j) + 1 else 0) * m P :=
          Finset.sum_congr rfl fun P _ => by rw [tsub_sq_eq_sum_range]
    _ = ∑ P ∈ T, ∑ j ∈ Finset.range r, if k P ≤ j then (2 * (r - 1 - j) + 1) * m P else 0 := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    _ = ∑ j ∈ Finset.range r, ∑ P ∈ T, if k P ≤ j then (2 * (r - 1 - j) + 1) * m P else 0 :=
          Finset.sum_comm
    _ = ∑ j ∈ Finset.range r, (2 * (r - 1 - j) + 1) * headMass T k m j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [headMass, Finset.mul_sum, Finset.sum_filter]

/-- **Quadratic Abel / level-set identity (tail mass form):**
`∑_{P ∈ T} (r - k P)^2 * m P + ∑_{j < r} (2 * (r - 1 - j) + 1) * tailMass T k m (j + 1) = r^2 * ∑_{P ∈ T} m P`. -/
theorem sum_tsub_sq_mul_add_tailMass {α : Type*} (T : Finset α) (k m : α → ℕ) (r : ℕ) :
    (∑ P ∈ T, (r - k P) ^ 2 * m P) +
      (∑ j ∈ Finset.range r, (2 * (r - 1 - j) + 1) * tailMass T k m (j + 1)) =
      r ^ 2 * ∑ P ∈ T, m P := by
  rw [sum_tsub_sq_mul_eq_sum_headMass, ← Finset.sum_add_distrib]
  have hterm : ∀ j ∈ Finset.range r,
      (2 * (r - 1 - j) + 1) * headMass T k m j +
        (2 * (r - 1 - j) + 1) * tailMass T k m (j + 1) =
      (2 * (r - 1 - j) + 1) * ∑ P ∈ T, m P := fun j _ => by
    rw [← Nat.mul_add, headMass_add_tailMass]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_range_odd_desc]

/-- Greedy allocation filling prefix capacities `u 0, u 1, ...` up to total budget `S`. -/
def greedyAlloc (u : ℕ → ℕ) (S : ℕ) (j : ℕ) : ℕ :=
  min (u j) (S - ∑ i ∈ Finset.range j, u i)

theorem greedyAlloc_le_cap (u : ℕ → ℕ) (S j : ℕ) : greedyAlloc u S j ≤ u j :=
  min_le_left _ _

theorem sum_greedyAlloc_eq (u : ℕ → ℕ) (S r : ℕ) :
    (∑ j ∈ Finset.range r, greedyAlloc u S j) = min S (∑ j ∈ Finset.range r, u j) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    unfold greedyAlloc
    omega

/-- **Pure-`ℕ` Greedy LP Optimality (`greedy_weighted_sum_le`):**
For any non-increasing weights `w` (`j₁ ≤ j₂ < r → w j₂ ≤ w j₁`), capacities `u`, and any
feasible allocation `x` (`∀ j < r, x j ≤ u j` and `∑_{j < r} x j ≤ S`):
`∑_{j < r} w j * x j ≤ ∑_{j < r} w j * greedyAlloc u S j`. -/
theorem greedy_weighted_sum_le (r : ℕ) (w u x : ℕ → ℕ) (S : ℕ)
    (hw : ∀ j₁ j₂, j₁ ≤ j₂ → j₂ < r → w j₂ ≤ w j₁)
    (hx_cap : ∀ j < r, x j ≤ u j)
    (hx_sum : (∑ j ∈ Finset.range r, x j) ≤ S) :
    (∑ j ∈ Finset.range r, w j * x j) ≤ ∑ j ∈ Finset.range r, w j * greedyAlloc u S j := by
  by_cases hfull : (∑ j ∈ Finset.range r, u j) ≤ S
  · refine Finset.sum_le_sum fun j hj => Nat.mul_le_mul_left _ ?_
    have hjr : j < r := Finset.mem_range.mp hj
    have hpre : (∑ i ∈ Finset.range j, u i) + u j ≤ ∑ i ∈ Finset.range r, u i := by
      rw [← Finset.sum_range_succ]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt hjr))
    have hg : greedyAlloc u S j = u j := by
      unfold greedyAlloc; omega
    rw [hg]
    exact hx_cap j hjr
  · push Not at hfull
    -- Find the unique pivot `k < r` where prefix sum first exceeds `S`
    have hex : ∃ k, S < ∑ i ∈ Finset.range (k + 1), u i := ⟨r - 1, by
      have hrpos : 1 ≤ r := by
        by_contra h0
        have hr0 : r = 0 := by omega
        subst hr0; simp at hfull
      rwa [Nat.sub_add_cancel hrpos]⟩
    let k := Nat.find hex
    have hk_gt : S < ∑ i ∈ Finset.range (k + 1), u i := Nat.find_spec hex
    have hk_lt : k < r := by
      by_contra hge
      have h1 : ∑ i ∈ Finset.range r, u i ≤ ∑ i ∈ Finset.range k, u i :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      have hk_pre : ∑ i ∈ Finset.range k, u i ≤ S := by
        cases hk0 : k with
        | zero => simp
        | succ m =>
          have := Nat.find_min hex (show m < k by omega)
          omega
      omega
    have hk_pre : ∑ i ∈ Finset.range k, u i ≤ S := by
      cases hk0 : k with
      | zero => simp
      | succ m =>
        have := Nat.find_min hex (show m < k by omega)
        omega
    have hsum_g : ∑ j ∈ Finset.range r, greedyAlloc u S j = S := by
      rw [sum_greedyAlloc_eq]; omega
    -- Compare every term in `ℤ` against pivot weight `w k`!
    zify
    have hdiff : ∀ j ∈ Finset.range r,
        (w k : ℤ) * ((greedyAlloc u S j : ℤ) - (x j : ℤ)) ≤
        (w j : ℤ) * ((greedyAlloc u S j : ℤ) - (x j : ℤ)) := by
      intro j hj
      have hjr : j < r := Finset.mem_range.mp hj
      rcases lt_trichotomy j k with hlt | rfl | hgt
      · have hpre_j : (∑ i ∈ Finset.range j, u i) + u j ≤ S := by
          rw [← Finset.sum_range_succ]
          exact (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt hlt))).trans hk_pre
        have hgj : greedyAlloc u S j = u j := by unfold greedyAlloc; omega
        have hge : (0 : ℤ) ≤ (greedyAlloc u S j : ℤ) - (x j : ℤ) := by
          rw [hgj]; have hcap : x j ≤ u j := hx_cap j hjr; omega
        have hwk : (w k : ℤ) ≤ (w j : ℤ) := by exact_mod_cast hw j k hlt.le hk_lt
        nlinarith
      · exact le_rfl
      · have hpre_j : S < ∑ i ∈ Finset.range j, u i :=
          hk_gt.trans_le (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt hgt)))
        have hgj : greedyAlloc u S j = 0 := by unfold greedyAlloc; omega
        have hle : (greedyAlloc u S j : ℤ) - (x j : ℤ) ≤ 0 := by rw [hgj]; simp
        have hwk : (w j : ℤ) ≤ (w k : ℤ) := by exact_mod_cast hw k j hgt.le hjr
        nlinarith
    have hsum_ineq := Finset.sum_le_sum hdiff
    rw [← Finset.mul_sum, Finset.sum_sub_distrib] at hsum_ineq
    have hsub_ge : (0 : ℤ) ≤ (∑ j ∈ Finset.range r, (greedyAlloc u S j : ℤ)) -
        (∑ j ∈ Finset.range r, (x j : ℤ)) := by
      have hg' : (∑ j ∈ Finset.range r, (greedyAlloc u S j : ℤ)) = (S : ℤ) := by exact_mod_cast hsum_g
      have hx' : (∑ j ∈ Finset.range r, (x j : ℤ)) ≤ (S : ℤ) := by exact_mod_cast hx_sum
      linarith
    have h0 : (0 : ℤ) ≤ (w k : ℤ) * ((∑ j ∈ Finset.range r, (greedyAlloc u S j : ℤ)) -
        (∑ j ∈ Finset.range r, (x j : ℤ))) := mul_nonneg (Int.natCast_nonneg _) hsub_ge
    have hrhs : (∑ j ∈ Finset.range r, (w j : ℤ) * ((greedyAlloc u S j : ℤ) - (x j : ℤ))) =
        (∑ j ∈ Finset.range r, (w j : ℤ) * (greedyAlloc u S j : ℤ)) -
        (∑ j ∈ Finset.range r, (w j : ℤ) * (x j : ℤ)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    linarith

/-- **Pure-`ℕ` `greedy_sum_sq` Bound:**
For any finite set `T`, orders `k : α → ℕ`, masses `m : α → ℕ`, head-mass upper bounds
`∀ j < r, headMass T k m j ≤ u j`, and linear budget `∑_{P ∈ T} (r - k P) * m P ≤ S`:
`∑_{P ∈ T} (r - k P)^2 * m P ≤ ∑_{j < r} (2 * (r - 1 - j) + 1) * greedyAlloc u S j`. -/
theorem greedy_sum_sq_le {α : Type*} (T : Finset α) (k m : α → ℕ) (r : ℕ) (u : ℕ → ℕ) (S : ℕ)
    (hhead : ∀ j < r, headMass T k m j ≤ u j)
    (hsum : (∑ P ∈ T, (r - k P) * m P) ≤ S) :
    (∑ P ∈ T, (r - k P) ^ 2 * m P) ≤
      ∑ j ∈ Finset.range r, (2 * (r - 1 - j) + 1) * greedyAlloc u S j := by
  rw [sum_tsub_sq_mul_eq_sum_headMass]
  rw [sum_tsub_mul_eq_sum_headMass] at hsum
  exact greedy_weighted_sum_le r (fun j => 2 * (r - 1 - j) + 1) u (headMass T k m) S
    (fun j₁ j₂ h12 h2r => by omega) hhead hsum

end MultiPrimeCauchyGreedy

/-! ## Section 5: Direct 5D `B_A(g₀; p, q)` Bilinear Form Wrapper -/

section BentBilinearForm

open K1_13 (Shape InBox)

/-- Graph cap of `g₀` (`Low48BentSupport.graph g₀`). -/
def bentGraph77 (g₀ : Shape) : Low48Price.BentCap := Low48BentSupport.graph g₀

/-- `k`-step lifted cap of `g₀` (`Low48BentSupport.lifted g₀ k`). -/
def bentLift77 (k : ℕ) (g₀ : Shape) : Low48Price.BentCap := Low48BentSupport.lifted g₀ k

/-- Direct 5D `B_A(g₀; p, q)` mixed-volume wrapper over `Low48Price.ambientMix` at
`L = K1_13.taylorLength = 133,672`. -/
def B_A (g₀ p q : Shape) : ℕ :=
  Low48Price.ambientMix
    [(p, 0), (q, 0), bentGraph77 g₀,
     bentLift77 (K1_13.taylorLength - 4) g₀,
     bentLift77 (K1_13.taylorLength - 3) g₀]

/-- Signed integer version of `Low48Price.ambientMix` on a 5-tuple of caps. -/
def ambientMixZ (c0 c1 c2 c3 c4 : Low48Price.BentCap) : ℤ :=
  ([c0, c1, c2, c3, c4].sublists.foldl (fun acc boxes =>
    let s := boxes.foldl Low48Price.addBent (⟨0, 0, 0⟩, 0)
    acc + (-1 : ℤ) ^ (5 - boxes.length) *
      Low48Price.bentIntegral s.1.b s.1.j s.1.t s.2) 0)

theorem ambientMix_eq_toNat (c0 c1 c2 c3 c4 : Low48Price.BentCap) :
    Low48Price.ambientMix [c0, c1, c2, c3, c4] = (ambientMixZ c0 c1 c2 c3 c4).toNat := rfl

private def dStep (dB dJ dT dH : ℤ) (f : ℤ → ℤ → ℤ → ℤ → ℤ) (b j t h : ℤ) : ℤ :=
  f (b + dB) (j + dJ) (t + dT) (h + dH) - f b j t h

private theorem dStep_comm (b1 j1 t1 h1 b2 j2 t2 h2 : ℤ) (f : ℤ → ℤ → ℤ → ℤ → ℤ) :
    dStep b1 j1 t1 h1 (dStep b2 j2 t2 h2 f) = dStep b2 j2 t2 h2 (dStep b1 j1 t1 h1 f) := by
  funext b j t h; unfold dStep
  have hb : b + b1 + b2 = b + b2 + b1 := by ring
  have hj : j + j1 + j2 = j + j2 + j1 := by ring
  have ht : t + t1 + t2 = t + t2 + t1 := by ring
  have hh : h + h1 + h2 = h + h2 + h1 := by ring
  rw [hb, hj, ht, hh]; ring

private theorem ambientMixZ_eq_d5 (c0 c1 c2 c3 c4 : Low48Price.BentCap) :
    ambientMixZ c0 c1 c2 c3 c4 =
      dStep c0.1.b c0.1.j c0.1.t c0.2
        (dStep c1.1.b c1.1.j c1.1.t c1.2
          (dStep c2.1.b c2.1.j c2.1.t c2.2
            (dStep c3.1.b c3.1.j c3.1.t c3.2
              (dStep c4.1.b c4.1.j c4.1.t c4.2 Low48Price.bentIntegral)))) 0 0 0 0 := by
  unfold ambientMixZ
  have hsub : [c0, c1, c2, c3, c4].sublists =
      [[], [c0], [c1], [c0, c1], [c2], [c0, c2], [c1, c2], [c0, c1, c2],
       [c3], [c0, c3], [c1, c3], [c0, c1, c3], [c2, c3], [c0, c2, c3], [c1, c2, c3], [c0, c1, c2, c3],
       [c4], [c0, c4], [c1, c4], [c0, c1, c4], [c2, c4], [c0, c2, c4], [c1, c2, c4], [c0, c1, c2, c4],
       [c3, c4], [c0, c3, c4], [c1, c3, c4], [c0, c1, c3, c4], [c2, c3, c4], [c0, c2, c3, c4],
       [c1, c2, c3, c4], [c0, c1, c2, c3, c4]] := rfl
  rw [hsub]
  rcases c0 with ⟨⟨b0, j0, t0⟩, h0⟩
  rcases c1 with ⟨⟨b1, j1, t1⟩, h1⟩
  rcases c2 with ⟨⟨b2, j2, t2⟩, h2⟩
  rcases c3 with ⟨⟨b3, j3, t3⟩, h3⟩
  rcases c4 with ⟨⟨b4, j4, t4⟩, h4⟩
  simp only [List.foldl, List.length, Low48Price.addBent, K1_13.Shape.plus, dStep,
    Nat.cast_add, Nat.cast_zero, zero_add]
  norm_num only
  ring

/-- **Unconditional symmetry of `B_A`:** `B_A g₀ p q = B_A g₀ q p`. -/
theorem B_A_symm (g₀ p q : Shape) : B_A g₀ p q = B_A g₀ q p := by
  unfold B_A
  rw [ambientMix_eq_toNat, ambientMix_eq_toNat, ambientMixZ_eq_d5, ambientMixZ_eq_d5]
  rw [dStep_comm (p.b : ℤ) p.j p.t (0 : ℕ) (q.b : ℤ) q.j q.t (0 : ℕ)]

/-- Exact symmetric trilinear polarization `pol3 f (u₂,v₂,w₂,h₂) (u₃,v₃,w₃,h₃) (u₄,v₄,w₄,h₄)`
for 3-factor monomials in Chamber coordinates `(u, v, w, h) = (B - J, J - 3T, T - 2H, H)`. -/
private def s3 (a2 a3 a4 b2 b3 b4 c2 c3 c4 : ℤ) : ℤ :=
  a2 * b3 * c4 + a2 * b4 * c3 + a3 * b2 * c4 + a3 * b4 * c2 + a4 * b2 * c3 + a4 * b3 * c2

private theorem s3_nonneg {a2 a3 a4 b2 b3 b4 c2 c3 c4 : ℤ}
    (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4)
    (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3) (hb4 : 0 ≤ b4)
    (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) (hc4 : 0 ≤ c4) :
    0 ≤ s3 a2 a3 a4 b2 b3 b4 c2 c3 c4 := by
  unfold s3; positivity

/-- Chamber-coordinate bilinear form for `ambientMixZ (p, 0) (q, 0) c₂ c₃ c₄` with
`uᵢ = bᵢ - jᵢ`, `vᵢ = jᵢ - 3 tᵢ`, `wᵢ = tᵢ - 2 hᵢ`, `hᵢ = cᵢ.2`. -/
private def chamberMixZ (pb pj pt qb qj qt u2 v2 w2 h2 u3 v3 w3 h3 u4 v4 w4 h4 : ℤ) : ℤ :=
  let cBJ := 15360 * (h2 * h3 * h4) +
    7680 * (w2 * h3 * h4 + w3 * h2 * h4 + w4 * h2 * h3) +
    2880 * (w2 * w3 * h4 + w2 * w4 * h3 + w3 * w4 * h2) +
    1920 * (v2 * h3 * h4 + v3 * h2 * h4 + v4 * h2 * h3) +
    960 * s3 v2 v3 v4 w2 w3 w4 h2 h3 h4
  let cBT := 3840 * (h2 * h3 * h4) +
    1920 * (v2 * h3 * h4 + v3 * h2 * h4 + v4 * h2 * h3) +
    960 * (v2 * v3 * h4 + v2 * v4 * h3 + v3 * v4 * h2)
  let cBJJJ := 21120 * (h2 * h3 * h4) +
    10560 * (w2 * h3 * h4 + w3 * h2 * h4 + w4 * h2 * h3) +
    3360 * (w2 * w3 * h4 + w2 * w4 * h3 + w3 * w4 * h2) +
    960 * (v2 * h3 * h4 + v3 * h2 * h4 + v4 * h2 * h3) +
    480 * s3 v2 v3 v4 w2 w3 w4 h2 h3 h4 +
    1920 * (u2 * h3 * h4 + u3 * h2 * h4 + u4 * h2 * h3) +
    960 * s3 u2 u3 u4 w2 w3 w4 h2 h3 h4
  let cJT := 21120 * (h2 * h3 * h4) +
    3840 * (w2 * h3 * h4 + w3 * h2 * h4 + w4 * h2 * h3) +
    7680 * (v2 * h3 * h4 + v3 * h2 * h4 + v4 * h2 * h3) +
    1920 * s3 v2 v3 v4 w2 w3 w4 h2 h3 h4 +
    480 * (v2 * v3 * h4 + v2 * v4 * h3 + v3 * v4 * h2) +
    1920 * (u2 * h3 * h4 + u3 * h2 * h4 + u4 * h2 * h3) +
    960 * s3 u2 u3 u4 v2 v3 v4 h2 h3 h4
  let uq := qb - qj
  let vq := qj - 3 * qt
  pb * (cBJ * qj + cBT * qt) +
  pj * (cBJ * uq + cBJJJ * qj + cJT * qt) +
  pt * (cBT * uq + (cBT + cJT) * vq + 2 * cBT * qt)

/-- Exact polynomial identity equating `ambientMixZ (p, 0) (q, 0) c₂ c₃ c₄` with the manifestly
Chamber-positive bilinear form `chamberMixZ`. -/
private theorem ambientMixZ_eq_chamberMixZ (p q : Shape) (c2 c3 c4 : Low48Price.BentCap) :
    ambientMixZ (p, 0) (q, 0) c2 c3 c4 =
      chamberMixZ p.b p.j p.t q.b q.j q.t
        (c2.1.b - c2.1.j) (c2.1.j - 3 * c2.1.t) (c2.1.t - 2 * c2.2) c2.2
        (c3.1.b - c3.1.j) (c3.1.j - 3 * c3.1.t) (c3.1.t - 2 * c3.2) c3.2
        (c4.1.b - c4.1.j) (c4.1.j - 3 * c4.1.t) (c4.1.t - 2 * c4.2) c4.2 := by
  rw [ambientMixZ_eq_d5]
  -- Eliminate all 32 `bentIntegral` evaluations via `dStep` on each monomial of `bentIntegral`
  -- Factor `dStep` directly on `(p, 0), (q, 0), c2, c3, c4` by generalizing the 18 integer coordinates!
  have hgen (pb pj pt qb qj qt b2 j2 t2 h2 b3 j3 t3 h3 b4 j4 t4 h4 : ℤ) :
      dStep pb pj pt 0
        (dStep qb qj qt 0
          (dStep b2 j2 t2 h2
            (dStep b3 j3 t3 h3
              (dStep b4 j4 t4 h4 Low48Price.bentIntegral)))) 0 0 0 0 =
      chamberMixZ pb pj pt qb qj qt
        (b2 - j2) (j2 - 3 * t2) (t2 - 2 * h2) h2
        (b3 - j3) (j3 - 3 * t3) (t3 - 2 * h3) h3
        (b4 - j4) (j4 - 3 * t4) (t4 - 2 * h4) h4 := by
    -- Compute `dStep pb pj pt 0 (dStep qb qj qt 0 bentIntegral)` explicitly as (deg-3 part) + (deg-≤ 2 remainder),
    -- then apply `dStep` for `c2, c3, c4` (which annihilates the deg-≤ 2 remainder!).
    let ch : ℤ := 2160 * pt * qt ^ 3 - 3600 * pt * qj * qt ^ 2 + 1680 * pt * qj ^ 2 * qt -
      240 * pt * qj ^ 3 + 4320 * pt * qb * qt ^ 2 - 2880 * pt * qb * qj * qt +
      480 * pt * qb * qj ^ 2 + 3240 * pt ^ 2 * qt ^ 2 - 3600 * pt ^ 2 * qj * qt +
      840 * pt ^ 2 * qj ^ 2 + 4320 * pt ^ 2 * qb * qt - 1440 * pt ^ 2 * qb * qj +
      2160 * pt ^ 3 * qt - 1200 * pt ^ 3 * qj + 1440 * pt ^ 3 * qb - 1200 * pj * qt ^ 3 +
      1680 * pj * qj * qt ^ 2 - 720 * pj * qj ^ 2 * qt - 1440 * pj * qb * qt ^ 2 +
      960 * pj * qb * qj * qt - 3600 * pj * pt * qt ^ 2 + 3360 * pj * pt * qj * qt -
      720 * pj * pt * qj ^ 2 - 2880 * pj * pt * qb * qt + 960 * pj * pt * qb * qj -
      3600 * pj * pt ^ 2 * qt + 1680 * pj * pt ^ 2 * qj - 1440 * pj * pt ^ 2 * qb +
      840 * pj ^ 2 * qt ^ 2 - 720 * pj ^ 2 * qj * qt + 480 * pj ^ 2 * qb * qt +
      1680 * pj ^ 2 * pt * qt - 720 * pj ^ 2 * pt * qj + 480 * pj ^ 2 * pt * qb -
      240 * pj ^ 3 * qt + 1440 * pb * qt ^ 3 - 1440 * pb * qj * qt ^ 2 +
      480 * pb * qj ^ 2 * qt + 4320 * pb * pt * qt ^ 2 - 2880 * pb * pt * qj * qt +
      480 * pb * pt * qj ^ 2 + 4320 * pb * pt ^ 2 * qt - 1440 * pb * pt ^ 2 * qj -
      1440 * pb * pj * qt ^ 2 + 960 * pb * pj * qj * qt - 2880 * pb * pj * pt * qt +
      960 * pb * pj * pt * qj + 480 * pb * pj ^ 2 * qt
    let chh : ℤ := -1440 * pt * qt ^ 2 + 1920 * pt * qj * qt - 480 * pt * qj ^ 2 -
      2880 * pt * qb * qt + 960 * pt * qb * qj - 1440 * pt ^ 2 * qt + 960 * pt ^ 2 * qj -
      1440 * pt ^ 2 * qb + 960 * pj * qt ^ 2 - 960 * pj * qj * qt + 720 * pj * qj ^ 2 +
      960 * pj * qb * qt - 960 * pj * qb * qj + 1920 * pj * pt * qt - 960 * pj * pt * qj +
      960 * pj * pt * qb - 480 * pj ^ 2 * qt + 720 * pj ^ 2 * qj - 480 * pj ^ 2 * qb -
      1440 * pb * qt ^ 2 + 960 * pb * qj * qt - 480 * pb * qj ^ 2 - 2880 * pb * pt * qt +
      960 * pb * pt * qj + 960 * pb * pj * qt - 960 * pb * pj * qj
    let cth : ℤ := 6480 * pt * qt ^ 2 - 7200 * pt * qj * qt + 1680 * pt * qj ^ 2 +
      8640 * pt * qb * qt - 2880 * pt * qb * qj + 6480 * pt ^ 2 * qt - 3600 * pt ^ 2 * qj +
      4320 * pt ^ 2 * qb - 3600 * pj * qt ^ 2 + 3360 * pj * qj * qt - 720 * pj * qj ^ 2 -
      2880 * pj * qb * qt + 960 * pj * qb * qj - 7200 * pj * pt * qt + 3360 * pj * pt * qj -
      2880 * pj * pt * qb + 1680 * pj ^ 2 * qt - 720 * pj ^ 2 * qj + 480 * pj ^ 2 * qb +
      4320 * pb * qt ^ 2 - 2880 * pb * qj * qt + 480 * pb * qj ^ 2 + 8640 * pb * pt * qt -
      2880 * pb * pt * qj - 2880 * pb * pj * qt + 960 * pb * pj * qj
    let cjh : ℤ := -3600 * pt * qt ^ 2 + 3360 * pt * qj * qt - 720 * pt * qj ^ 2 -
      2880 * pt * qb * qt + 960 * pt * qb * qj - 3600 * pt ^ 2 * qt + 1680 * pt ^ 2 * qj -
      1440 * pt ^ 2 * qb + 1680 * pj * qt ^ 2 - 1440 * pj * qj * qt + 960 * pj * qb * qt +
      3360 * pj * pt * qt - 1440 * pj * pt * qj + 960 * pj * pt * qb - 720 * pj ^ 2 * qt -
      1440 * pb * qt ^ 2 + 960 * pb * qj * qt - 2880 * pb * pt * qt + 960 * pb * pt * qj +
      960 * pb * pj * qt
    let cbh : ℤ := 4320 * pt * qt ^ 2 - 2880 * pt * qj * qt + 480 * pt * qj ^ 2 +
      4320 * pt ^ 2 * qt - 1440 * pt ^ 2 * qj - 1440 * pj * qt ^ 2 + 960 * pj * qj * qt -
      2880 * pj * pt * qt + 960 * pj * pt * qj + 480 * pj ^ 2 * qt
    have h2step : ∀ (b j t h : ℤ),
        dStep pb pj pt 0 (dStep qb qj qt 0 Low48Price.bentIntegral) b j t h =
        (pb * qj + pj * qb) * (640 * h ^ 3 + 960 * t * h ^ 2 - 1440 * t ^ 2 * h - 960 * j * h ^ 2 +
          960 * j * t * h) +
        (pb * qt + pt * qb) * (640 * h ^ 3 - 2880 * t * h ^ 2 + 4320 * t ^ 2 * h + 960 * j * h ^ 2 -
          2880 * j * t * h + 480 * j ^ 2 * h) +
        (pj * qj) * (-960 * h ^ 3 - 960 * t * h ^ 2 + 1680 * t ^ 2 * h + 1440 * j * h ^ 2 -
          1440 * j * t * h - 960 * b * h ^ 2 + 960 * b * t * h) +
        (pj * qt + pt * qj) * (-320 * h ^ 3 + 1920 * t * h ^ 2 - 3600 * t ^ 2 * h - 960 * j * h ^ 2 +
          3360 * j * t * h - 720 * j ^ 2 * h + 960 * b * h ^ 2 - 2880 * b * t * h + 960 * b * j * h) +
        (pt * qt) * (320 * h ^ 3 - 2880 * t * h ^ 2 + 6480 * t ^ 2 * h + 1920 * j * h ^ 2 -
          7200 * j * t * h + 1680 * j ^ 2 * h - 2880 * b * h ^ 2 + 8640 * b * t * h - 2880 * b * j * h) +
        (ch * h + chh * h ^ 2 + cth * t * h + cjh * j * h + cbh * b * h) := by
      intro b j t h
      unfold dStep Low48Price.bentIntegral
      dsimp only [ch, chh, cth, cjh, cbh]
      ring
    -- Commute `(qb,qj,qt,0)` inside `(c2, c3, c4)` first, then `(pb,pj,pt,0)` inside `(c2, c3, c4)`:
    rw [dStep_comm qb qj qt 0 b2 j2 t2 h2, dStep_comm qb qj qt 0 b3 j3 t3 h3,
      dStep_comm qb qj qt 0 b4 j4 t4 h4,
      dStep_comm pb pj pt 0 b2 j2 t2 h2, dStep_comm pb pj pt 0 b3 j3 t3 h3,
      dStep_comm pb pj pt 0 b4 j4 t4 h4]
    have hfun : dStep pb pj pt 0 (dStep qb qj qt 0 Low48Price.bentIntegral) = fun b j t h =>
        (pb * qj + pj * qb) * (640 * h ^ 3 + 960 * t * h ^ 2 - 1440 * t ^ 2 * h - 960 * j * h ^ 2 +
          960 * j * t * h) +
        (pb * qt + pt * qb) * (640 * h ^ 3 - 2880 * t * h ^ 2 + 4320 * t ^ 2 * h + 960 * j * h ^ 2 -
          2880 * j * t * h + 480 * j ^ 2 * h) +
        (pj * qj) * (-960 * h ^ 3 - 960 * t * h ^ 2 + 1680 * t ^ 2 * h + 1440 * j * h ^ 2 -
          1440 * j * t * h - 960 * b * h ^ 2 + 960 * b * t * h) +
        (pj * qt + pt * qj) * (-320 * h ^ 3 + 1920 * t * h ^ 2 - 3600 * t ^ 2 * h - 960 * j * h ^ 2 +
          3360 * j * t * h - 720 * j ^ 2 * h + 960 * b * h ^ 2 - 2880 * b * t * h + 960 * b * j * h) +
        (pt * qt) * (320 * h ^ 3 - 2880 * t * h ^ 2 + 6480 * t ^ 2 * h + 1920 * j * h ^ 2 -
          7200 * j * t * h + 1680 * j ^ 2 * h - 2880 * b * h ^ 2 + 8640 * b * t * h - 2880 * b * j * h) +
        (ch * h + chh * h ^ 2 + cth * t * h + cjh * j * h + cbh * b * h) := funext fun b =>
      funext fun j => funext fun t => funext fun h => h2step b j t h
    rw [hfun]
    -- Apply 3-fold `dStep` linearly to the 5 degree-3 basis polynomials + annihilate the deg-≤ 2 remainder!
    have hd3_add (f₁ f₂ : ℤ → ℤ → ℤ → ℤ → ℤ) :
        dStep b2 j2 t2 h2 (dStep b3 j3 t3 h3 (dStep b4 j4 t4 h4 (fun b j t h => f₁ b j t h + f₂ b j t h))) 0 0 0 0 =
        dStep b2 j2 t2 h2 (dStep b3 j3 t3 h3 (dStep b4 j4 t4 h4 f₁)) 0 0 0 0 +
        dStep b2 j2 t2 h2 (dStep b3 j3 t3 h3 (dStep b4 j4 t4 h4 f₂)) 0 0 0 0 := by
      simp only [dStep]; ring
    have hd3_mul (c : ℤ) (f₁ : ℤ → ℤ → ℤ → ℤ → ℤ) :
        dStep b2 j2 t2 h2 (dStep b3 j3 t3 h3 (dStep b4 j4 t4 h4 (fun b j t h => c * f₁ b j t h))) 0 0 0 0 =
        c * dStep b2 j2 t2 h2 (dStep b3 j3 t3 h3 (dStep b4 j4 t4 h4 f₁)) 0 0 0 0 := by
      simp only [dStep]; ring
    have hd3_rem :
        dStep b2 j2 t2 h2 (dStep b3 j3 t3 h3 (dStep b4 j4 t4 h4
          (fun b j t h => ch * h + chh * h ^ 2 + cth * t * h + cjh * j * h + cbh * b * h))) 0 0 0 0 = 0 := by
      simp only [dStep]; ring
    rw [hd3_add, hd3_add, hd3_add, hd3_add, hd3_add, hd3_rem, add_zero,
      hd3_mul, hd3_mul, hd3_mul, hd3_mul, hd3_mul]
    have hp1 : dStep b2 j2 t2 h2 (dStep b3 j3 t3 h3 (dStep b4 j4 t4 h4 (fun _ j t h =>
        640 * h ^ 3 + 960 * t * h ^ 2 - 1440 * t ^ 2 * h - 960 * j * h ^ 2 + 960 * j * t * h))) 0 0 0 0 =
      15360 * (h2 * h3 * h4) +
      7680 * ((t2 - 2 * h2) * h3 * h4 + (t3 - 2 * h3) * h2 * h4 + (t4 - 2 * h4) * h2 * h3) +
      2880 * ((t2 - 2 * h2) * (t3 - 2 * h3) * h4 + (t2 - 2 * h2) * (t4 - 2 * h4) * h3 +
        (t3 - 2 * h3) * (t4 - 2 * h4) * h2) +
      1920 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
      960 * s3 (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) (t2 - 2 * h2) (t3 - 2 * h3) (t4 - 2 * h4) h2 h3 h4 := by
      simp only [dStep, s3]; ring
    have hp2 : dStep b2 j2 t2 h2 (dStep b3 j3 t3 h3 (dStep b4 j4 t4 h4 (fun _ j t h =>
        640 * h ^ 3 - 2880 * t * h ^ 2 + 4320 * t ^ 2 * h + 960 * j * h ^ 2 - 2880 * j * t * h +
          480 * j ^ 2 * h))) 0 0 0 0 =
      3840 * (h2 * h3 * h4) +
      1920 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
      960 * ((j2 - 3 * t2) * (j3 - 3 * t3) * h4 + (j2 - 3 * t2) * (j4 - 3 * t4) * h3 +
        (j3 - 3 * t3) * (j4 - 3 * t4) * h2) := by
      simp only [dStep]; ring
    have hp3 : dStep b2 j2 t2 h2 (dStep b3 j3 t3 h3 (dStep b4 j4 t4 h4 (fun b j t h =>
        -960 * h ^ 3 - 960 * t * h ^ 2 + 1680 * t ^ 2 * h + 1440 * j * h ^ 2 - 1440 * j * t * h -
          960 * b * h ^ 2 + 960 * b * t * h))) 0 0 0 0 =
      (21120 * (h2 * h3 * h4) +
        10560 * ((t2 - 2 * h2) * h3 * h4 + (t3 - 2 * h3) * h2 * h4 + (t4 - 2 * h4) * h2 * h3) +
        3360 * ((t2 - 2 * h2) * (t3 - 2 * h3) * h4 + (t2 - 2 * h2) * (t4 - 2 * h4) * h3 +
          (t3 - 2 * h3) * (t4 - 2 * h4) * h2) +
        960 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
        480 * s3 (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) (t2 - 2 * h2) (t3 - 2 * h3) (t4 - 2 * h4) h2 h3 h4 +
        1920 * ((b2 - j2) * h3 * h4 + (b3 - j3) * h2 * h4 + (b4 - j4) * h2 * h3) +
        960 * s3 (b2 - j2) (b3 - j3) (b4 - j4) (t2 - 2 * h2) (t3 - 2 * h3) (t4 - 2 * h4) h2 h3 h4) -
      (15360 * (h2 * h3 * h4) +
        7680 * ((t2 - 2 * h2) * h3 * h4 + (t3 - 2 * h3) * h2 * h4 + (t4 - 2 * h4) * h2 * h3) +
        2880 * ((t2 - 2 * h2) * (t3 - 2 * h3) * h4 + (t2 - 2 * h2) * (t4 - 2 * h4) * h3 +
          (t3 - 2 * h3) * (t4 - 2 * h4) * h2) +
        1920 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
        960 * s3 (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) (t2 - 2 * h2) (t3 - 2 * h3) (t4 - 2 * h4) h2 h3 h4) := by
      simp only [dStep, s3]; ring
    have hp4 : dStep b2 j2 t2 h2 (dStep b3 j3 t3 h3 (dStep b4 j4 t4 h4 (fun b j t h =>
        -320 * h ^ 3 + 1920 * t * h ^ 2 - 3600 * t ^ 2 * h - 960 * j * h ^ 2 + 3360 * j * t * h -
          720 * j ^ 2 * h + 960 * b * h ^ 2 - 2880 * b * t * h + 960 * b * j * h))) 0 0 0 0 =
      21120 * (h2 * h3 * h4) +
      3840 * ((t2 - 2 * h2) * h3 * h4 + (t3 - 2 * h3) * h2 * h4 + (t4 - 2 * h4) * h2 * h3) +
      7680 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
      1920 * s3 (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) (t2 - 2 * h2) (t3 - 2 * h3) (t4 - 2 * h4) h2 h3 h4 +
      480 * ((j2 - 3 * t2) * (j3 - 3 * t3) * h4 + (j2 - 3 * t2) * (j4 - 3 * t4) * h3 +
        (j3 - 3 * t3) * (j4 - 3 * t4) * h2) +
      1920 * ((b2 - j2) * h3 * h4 + (b3 - j3) * h2 * h4 + (b4 - j4) * h2 * h3) +
      960 * s3 (b2 - j2) (b3 - j3) (b4 - j4) (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) h2 h3 h4 := by
      simp only [dStep, s3]; ring
    have hp5 : dStep b2 j2 t2 h2 (dStep b3 j3 t3 h3 (dStep b4 j4 t4 h4 (fun b j t h =>
        320 * h ^ 3 - 2880 * t * h ^ 2 + 6480 * t ^ 2 * h + 1920 * j * h ^ 2 - 7200 * j * t * h +
          1680 * j ^ 2 * h - 2880 * b * h ^ 2 + 8640 * b * t * h - 2880 * b * j * h))) 0 0 0 0 =
      2 * (3840 * (h2 * h3 * h4) +
        1920 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
        960 * ((j2 - 3 * t2) * (j3 - 3 * t3) * h4 + (j2 - 3 * t2) * (j4 - 3 * t4) * h3 +
          (j3 - 3 * t3) * (j4 - 3 * t4) * h2)) -
      3 * ((3840 * (h2 * h3 * h4) +
        1920 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
        960 * ((j2 - 3 * t2) * (j3 - 3 * t3) * h4 + (j2 - 3 * t2) * (j4 - 3 * t4) * h3 +
          (j3 - 3 * t3) * (j4 - 3 * t4) * h2)) +
        (21120 * (h2 * h3 * h4) +
          3840 * ((t2 - 2 * h2) * h3 * h4 + (t3 - 2 * h3) * h2 * h4 + (t4 - 2 * h4) * h2 * h3) +
          7680 * ((j2 - 3 * t2) * h3 * h4 + (j3 - 3 * t3) * h2 * h4 + (j4 - 3 * t4) * h2 * h3) +
          1920 * s3 (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) (t2 - 2 * h2) (t3 - 2 * h3) (t4 - 2 * h4) h2 h3 h4 +
          480 * ((j2 - 3 * t2) * (j3 - 3 * t3) * h4 + (j2 - 3 * t2) * (j4 - 3 * t4) * h3 +
            (j3 - 3 * t3) * (j4 - 3 * t4) * h2) +
          1920 * ((b2 - j2) * h3 * h4 + (b3 - j3) * h2 * h4 + (b4 - j4) * h2 * h3) +
          960 * s3 (b2 - j2) (b3 - j3) (b4 - j4) (j2 - 3 * t2) (j3 - 3 * t3) (j4 - 3 * t4) h2 h3 h4)) := by
      simp only [dStep, s3]; ring
    rw [hp1, hp2, hp3, hp4, hp5]
    unfold chamberMixZ
    ring
  simpa only [Nat.cast_zero] using hgen p.b p.j p.t q.b q.j q.t
    c2.1.b c2.1.j c2.1.t c2.2 c3.1.b c3.1.j c3.1.t c3.2 c4.1.b c4.1.j c4.1.t c4.2

/-- Non-negativity of `ambientMixZ (p, 0) (q, 0) c2 c3 c4` whenever `q, c2, c3, c4` are Chamber. -/
theorem ambientMixZ_nonneg {p q : Shape} {c2 c3 c4 : Low48Price.BentCap}
    (hq : Low48BentLattice.Chamber (q, 0))
    (h2 : Low48BentLattice.Chamber c2)
    (h3 : Low48BentLattice.Chamber c3)
    (h4 : Low48BentLattice.Chamber c4) :
    0 ≤ ambientMixZ (p, 0) (q, 0) c2 c3 c4 := by
  rw [ambientMixZ_eq_chamberMixZ]
  unfold chamberMixZ
  have huq : (0 : ℤ) ≤ (q.b : ℤ) - q.j := by have := hq.1; dsimp only at this; omega
  have hvq : (0 : ℤ) ≤ (q.j : ℤ) - 3 * q.t := by have := hq.2.1; dsimp only at this; omega
  have hu2 : (0 : ℤ) ≤ (c2.1.b : ℤ) - c2.1.j := by have := h2.1; omega
  have hv2 : (0 : ℤ) ≤ (c2.1.j : ℤ) - 3 * c2.1.t := by have := h2.2.1; omega
  have hw2 : (0 : ℤ) ≤ (c2.1.t : ℤ) - 2 * c2.2 := by have := h2.2.2; omega
  have hu3 : (0 : ℤ) ≤ (c3.1.b : ℤ) - c3.1.j := by have := h3.1; omega
  have hv3 : (0 : ℤ) ≤ (c3.1.j : ℤ) - 3 * c3.1.t := by have := h3.2.1; omega
  have hw3 : (0 : ℤ) ≤ (c3.1.t : ℤ) - 2 * c3.2 := by have := h3.2.2; omega
  have hu4 : (0 : ℤ) ≤ (c4.1.b : ℤ) - c4.1.j := by have := h4.1; omega
  have hv4 : (0 : ℤ) ≤ (c4.1.j : ℤ) - 3 * c4.1.t := by have := h4.2.1; omega
  have hw4 : (0 : ℤ) ≤ (c4.1.t : ℤ) - 2 * c4.2 := by have := h4.2.2; omega
  have hh2 : (0 : ℤ) ≤ c2.2 := Int.natCast_nonneg _
  have hh3 : (0 : ℤ) ≤ c3.2 := Int.natCast_nonneg _
  have hh4 : (0 : ℤ) ≤ c4.2 := Int.natCast_nonneg _
  have hs1 := s3_nonneg hv2 hv3 hv4 hw2 hw3 hw4 hh2 hh3 hh4
  have hs2 := s3_nonneg hu2 hu3 hu4 hw2 hw3 hw4 hh2 hh3 hh4
  have hs3 := s3_nonneg hu2 hu3 hu4 hv2 hv3 hv4 hh2 hh3 hh4
  positivity

/-- Monotonicity of `ambientMixZ` in its first shape `p` whenever `q, c2, c3, c4` are Chamber. -/
theorem ambientMixZ_mono_left {p p' q : Shape} {c2 c3 c4 : Low48Price.BentCap}
    (hp : InBox p p')
    (hq : Low48BentLattice.Chamber (q, 0))
    (h2 : Low48BentLattice.Chamber c2)
    (h3 : Low48BentLattice.Chamber c3)
    (h4 : Low48BentLattice.Chamber c4) :
    ambientMixZ (p, 0) (q, 0) c2 c3 c4 ≤ ambientMixZ (p', 0) (q, 0) c2 c3 c4 := by
  rw [ambientMixZ_eq_chamberMixZ, ambientMixZ_eq_chamberMixZ]
  unfold chamberMixZ
  have huq : (0 : ℤ) ≤ (q.b : ℤ) - q.j := by have := hq.1; dsimp only at this; omega
  have hvq : (0 : ℤ) ≤ (q.j : ℤ) - 3 * q.t := by have := hq.2.1; dsimp only at this; omega
  have hu2 : (0 : ℤ) ≤ (c2.1.b : ℤ) - c2.1.j := by have := h2.1; omega
  have hv2 : (0 : ℤ) ≤ (c2.1.j : ℤ) - 3 * c2.1.t := by have := h2.2.1; omega
  have hw2 : (0 : ℤ) ≤ (c2.1.t : ℤ) - 2 * c2.2 := by have := h2.2.2; omega
  have hu3 : (0 : ℤ) ≤ (c3.1.b : ℤ) - c3.1.j := by have := h3.1; omega
  have hv3 : (0 : ℤ) ≤ (c3.1.j : ℤ) - 3 * c3.1.t := by have := h3.2.1; omega
  have hw3 : (0 : ℤ) ≤ (c3.1.t : ℤ) - 2 * c3.2 := by have := h3.2.2; omega
  have hu4 : (0 : ℤ) ≤ (c4.1.b : ℤ) - c4.1.j := by have := h4.1; omega
  have hv4 : (0 : ℤ) ≤ (c4.1.j : ℤ) - 3 * c4.1.t := by have := h4.2.1; omega
  have hw4 : (0 : ℤ) ≤ (c4.1.t : ℤ) - 2 * c4.2 := by have := h4.2.2; omega
  have hh2 : (0 : ℤ) ≤ c2.2 := Int.natCast_nonneg _
  have hh3 : (0 : ℤ) ≤ c3.2 := Int.natCast_nonneg _
  have hh4 : (0 : ℤ) ≤ c4.2 := Int.natCast_nonneg _
  have hs1 := s3_nonneg hv2 hv3 hv4 hw2 hw3 hw4 hh2 hh3 hh4
  have hs2 := s3_nonneg hu2 hu3 hu4 hw2 hw3 hw4 hh2 hh3 hh4
  have hs3 := s3_nonneg hu2 hu3 hu4 hv2 hv3 hv4 hh2 hh3 hh4
  have hpb : (p.b : ℤ) ≤ p'.b := Int.ofNat_le.mpr hp.1
  have hpj : (p.j : ℤ) ≤ p'.j := Int.ofNat_le.mpr hp.2.1
  have hpt : (p.t : ℤ) ≤ p'.t := Int.ofNat_le.mpr hp.2.2
  have hqb : (0 : ℤ) ≤ q.b := Int.natCast_nonneg _
  have hqj : (0 : ℤ) ≤ q.j := Int.natCast_nonneg _
  have hqt : (0 : ℤ) ≤ q.t := Int.natCast_nonneg _
  dsimp only
  apply add_le_add
  · apply add_le_add
    · exact mul_le_mul_of_nonneg_right hpb (by positivity)
    · exact mul_le_mul_of_nonneg_right hpj (by positivity)
  · exact mul_le_mul_of_nonneg_right hpt (by positivity)

/-- **Left monotonicity of `B_A`:** if `g₀` satisfies the bent Chamber conditions
(`g₀.j ≤ g₀.b`, `1 ≤ g₀.t`, `3 * g₀.t + 3 ≤ g₀.j`), `q` is Chamber (`q.j ≤ q.b ∧ 3 * q.t ≤ q.j`),
and `InBox p p'`, then `B_A g₀ p q ≤ B_A g₀ p' q`. -/
theorem B_A_mono_left {g₀ p p' q : Shape}
    (hb : g₀.j ≤ g₀.b) (ht : 1 ≤ g₀.t) (hj : 3 * g₀.t + 3 ≤ g₀.j)
    (hq : q.j ≤ q.b ∧ 3 * q.t ≤ q.j) (hp : InBox p p') :
    B_A g₀ p q ≤ B_A g₀ p' q := by
  unfold B_A
  rw [ambientMix_eq_toNat, ambientMix_eq_toNat]
  have hqC : Low48BentLattice.Chamber (q, 0) := ⟨hq.1, hq.2, Nat.zero_le _⟩
  have h2 : Low48BentLattice.Chamber (bentGraph77 g₀) := Low48BentSupport.graph_chamber ht hj
  have h3 : Low48BentLattice.Chamber (bentLift77 (K1_13.taylorLength - 4) g₀) :=
    Low48BentSupport.lifted_chamber hb hj (by decide)
  have h4 : Low48BentLattice.Chamber (bentLift77 (K1_13.taylorLength - 3) g₀) :=
    Low48BentSupport.lifted_chamber hb hj (by decide)
  exact Int.toNat_le_toNat (ambientMixZ_mono_left hp hqC h2 h3 h4)

/-- **Right monotonicity of `B_A`:** if `g₀` satisfies the bent Chamber conditions, `p` is Chamber,
and `InBox q q'`, then `B_A g₀ p q ≤ B_A g₀ p q'`. -/
theorem B_A_mono_right {g₀ p q q' : Shape}
    (hb : g₀.j ≤ g₀.b) (ht : 1 ≤ g₀.t) (hj : 3 * g₀.t + 3 ≤ g₀.j)
    (hp : p.j ≤ p.b ∧ 3 * p.t ≤ p.j) (hq : InBox q q') :
    B_A g₀ p q ≤ B_A g₀ p q' := by
  rw [B_A_symm g₀ p q, B_A_symm g₀ p q']
  exact B_A_mono_left hb ht hj hp hq

/-- **Joint monotonicity of `B_A`:** if `g₀` satisfies the bent Chamber conditions, `q` and `p'`
are Chamber, `InBox p p'`, and `InBox q q'`, then `B_A g₀ p q ≤ B_A g₀ p' q'`. -/
theorem B_A_mono {g₀ p p' q q' : Shape}
    (hb : g₀.j ≤ g₀.b) (ht : 1 ≤ g₀.t) (hj : 3 * g₀.t + 3 ≤ g₀.j)
    (hq : q.j ≤ q.b ∧ 3 * q.t ≤ q.j) (hp' : p'.j ≤ p'.b ∧ 3 * p'.t ≤ p'.j)
    (hle_p : InBox p p') (hle_q : InBox q q') :
    B_A g₀ p q ≤ B_A g₀ p' q' :=
  (B_A_mono_left hb ht hj hq hle_p).trans (B_A_mono_right hb ht hj hp' hle_q)

/-- **Left additivity of `B_A`:** `B_A g₀ (p₁.plus p₂) q = B_A g₀ p₁ q + B_A g₀ p₂ q`
whenever `g₀` and `q` are Chamber-valid. -/
theorem B_A_add_left {g₀ p₁ p₂ q : Shape}
    (hb : g₀.j ≤ g₀.b) (ht : 1 ≤ g₀.t) (hj : 3 * g₀.t + 3 ≤ g₀.j)
    (hq : q.j ≤ q.b ∧ 3 * q.t ≤ q.j) :
    B_A g₀ (p₁.plus p₂) q = B_A g₀ p₁ q + B_A g₀ p₂ q := by
  unfold B_A
  rw [ambientMix_eq_toNat, ambientMix_eq_toNat, ambientMix_eq_toNat]
  have hqC : Low48BentLattice.Chamber (q, 0) := ⟨hq.1, hq.2, Nat.zero_le _⟩
  have h2 : Low48BentLattice.Chamber (bentGraph77 g₀) := Low48BentSupport.graph_chamber ht hj
  have h3 : Low48BentLattice.Chamber (bentLift77 (K1_13.taylorLength - 4) g₀) :=
    Low48BentSupport.lifted_chamber hb hj (by decide)
  have h4 : Low48BentLattice.Chamber (bentLift77 (K1_13.taylorLength - 3) g₀) :=
    Low48BentSupport.lifted_chamber hb hj (by decide)
  have hn1 := ambientMixZ_nonneg (p := p₁) hqC h2 h3 h4
  have hn2 := ambientMixZ_nonneg (p := p₂) hqC h2 h3 h4
  have haddZ :
      ambientMixZ (p₁.plus p₂, 0) (q, 0) (bentGraph77 g₀)
        (bentLift77 (K1_13.taylorLength - 4) g₀) (bentLift77 (K1_13.taylorLength - 3) g₀) =
      ambientMixZ (p₁, 0) (q, 0) (bentGraph77 g₀)
        (bentLift77 (K1_13.taylorLength - 4) g₀) (bentLift77 (K1_13.taylorLength - 3) g₀) +
      ambientMixZ (p₂, 0) (q, 0) (bentGraph77 g₀)
        (bentLift77 (K1_13.taylorLength - 4) g₀) (bentLift77 (K1_13.taylorLength - 3) g₀) := by
    rw [ambientMixZ_eq_chamberMixZ, ambientMixZ_eq_chamberMixZ, ambientMixZ_eq_chamberMixZ]
    simp only [K1_13.Shape.plus, Nat.cast_add, chamberMixZ]
    ring
  rw [haddZ]
  omega

/-- **Right additivity of `B_A`:** `B_A g₀ p (q₁.plus q₂) = B_A g₀ p q₁ + B_A g₀ p q₂`
whenever `g₀` and `p` are Chamber-valid. -/
theorem B_A_add_right {g₀ p q₁ q₂ : Shape}
    (hb : g₀.j ≤ g₀.b) (ht : 1 ≤ g₀.t) (hj : 3 * g₀.t + 3 ≤ g₀.j)
    (hp : p.j ≤ p.b ∧ 3 * p.t ≤ p.j) :
    B_A g₀ p (q₁.plus q₂) = B_A g₀ p q₁ + B_A g₀ p q₂ := by
  rw [B_A_symm g₀ p (q₁.plus q₂), B_A_symm g₀ p q₁, B_A_symm g₀ p q₂]
  exact B_A_add_left hb ht hj hp

end BentBilinearForm

end

end Koala6978.Jet4.Subcase2bCore
