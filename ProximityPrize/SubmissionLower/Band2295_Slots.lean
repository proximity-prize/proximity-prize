import ProximityPrize.SubmissionLower.Band2295_ProfBridge

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

/-!
# Helper Classification, Shrinking Dispatchers & Profile Row Builders (`Band2295_Slots`)

Provides the complete bridge from a family `F : Family M Γ` on `[2295, 2325]` to:
1. Canonical 5-helper classification (`HelperKind`: `.unit | .aff | .nonaff`) with full
   `HelperPhysicalModel`, `forbid_helper`, and associated-prime algebra.
2. `HelperSlot.ofShrunkPencil` + `avoids_of_shrunk_relPrime` + the 4 `shr_h0_3700` covers.
3. Unified shrinking dispatchers (`shrunk_t1`, `shrunk_hvy`, `shrunk_D`, `shrunk_24`,
   `shrunk_26`, `shrunk_h0_3700`) and profile row builders `buildRows_all5_*` and
   `buildRows_general` for all 29 verified `WideProfiles`!
-/

namespace Koala6971.Band2295.Slots
noncomputable section

open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 Research6966 PhysicalWindow
open K1 (I K p)
open K1_14 (L Shape Jet jetAt)
open K1_14_1 (PoleData CRTLift evaluated evaluated_shape evaluated_mono MarkResidues nodeL)
open K1_14_2 (toJet UsesSeed jetMarkHom eval_toJet)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Far6969RescueGeometry (Model Family word contact_at_mark)
open DifferentialContact (Native)
open PrefixRows (Common)
open Koala6971.Band2295.Helper5
  (bankAt helperBank helperReserve helperU helperCutoff helper_nonzero helper_not_two
   helper_cutoff_fit helper_common_caps)
open Koala6971.Band2295.WideData (freeShape copies)
open Koala6971.Band2295.WideShrink
  (Profile HelperSlot Rows free_rows_with_contact native_mono)
open Koala6971.Band2295.RescueSrc (IsHeavy)
open Koala6971.Band2295.RescuePlansA (forbidCutoff forbid_helper)
open Koala6971.Band2295.RescueTables (ProfId profKilledSlot profReqT1 profReqHvy profReqD profReq24 profReq26)
open Koala6971.Band2295.ProfBridge (profOf profValid)
open scoped Classical BigOperators

/-! ### 1. Helper Classification & Associated-Prime Algebra -/

/-- Exact trichotomy for helper bank `k : Fin 5` at height `h ∈ [2295, 2325]`. -/
inductive HelperKind {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (k : Fin 5) where
  | unit
      (hno : ∀ Q : Jet, ¬ Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) Q)
  | aff (G : Jet)
      (com : Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G)
      (prime : Prime G) (slope : G.natDegree = 1) (jd1 : jetDegree G = 1) (sd56 : seedDegree G ≤ 56)
  | nonaff (G : Jet) (phys : HelperPhysicalModel.Model Crt G)
      (com : Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G)
      (prime : Prime G) (slope : G.natDegree = 1)
      (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7)
      (sd1 : 1 ≤ seedDegree G) (sd56 : seedDegree G ≤ 56)
      (sdLt : seedDegree G < forbidCutoff k (jetDegree G))
      (wtLow : jetDegree G * (131071 - h - 1) ≤
        RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
      (wtConst : jetDegree G * 128746 - 1 ≤
        RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)

/-- Classify helper `k` unconditionally on `2295 ≤ h ≤ 2325`. -/
def classifyHelper {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (k : Fin 5) : HelperKind Crt word k :=
  if hex : ∃ G : Jet, Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G then
    let G := Classical.choose hex
    let com : Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G :=
      Classical.choose_spec hex
    have hiAll : h ≤ 33775 := hi.trans (by decide)
    have hcaps := helper_common_caps k Crt word lo hiAll com.1 com.2.2.1 com.2.1 com.2.2.2
    have hprime : Prime G := Prefix6969MiddleTransfer.prime_of_irred com.1
    if hjd1 : jetDegree G = 1 then
      .aff G com hprime hcaps.1 hjd1 hcaps.2.2.2.2
    else
      have hjd2 : 2 ≤ jetDegree G := by omega
      have hjd7 : jetDegree G ≤ 7 := hcaps.2.2.1
      have hsd1 : 1 ≤ seedDegree G := hcaps.2.2.2.1
      have hsd56 : seedDegree G ≤ 56 := hcaps.2.2.2.2
      let phys : HelperPhysicalModel.Model Crt G :=
        Classical.choice (HelperPhysicalModel.exists_model Crt com.1 com.2.1)
      have hraw : 0 < 131071 - h := by omega
      have hlower := HelperWeightCap.weight_lower phys com.1.ne_zero (131071 - h) hraw
      have hwtLow : jetDegree G * (131071 - h - 1) ≤
          RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
        rw [hcaps.1] at hlower
        have h1 : jetDegree G * (131071 - h - 1) + 1 ≤ (131071 - h) * jetDegree G := by
          have : (131071 - h) * jetDegree G = jetDegree G * (131071 - h - 1) + jetDegree G := by
            rw [Nat.mul_comm, ← Nat.mul_succ, show (131071 - h - 1).succ = 131071 - h by omega]
          omega
        omega
      have hwtConst : jetDegree G * 128746 - 1 ≤
          RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
        rw [hcaps.1] at hlower
        have hend : 128746 ≤ 131071 - h := by omega
        have hm := Nat.mul_le_mul_left (jetDegree G) hend
        rw [Nat.mul_comm (jetDegree G) (131071 - h)] at hm
        omega
      have hsdLt : seedDegree G < forbidCutoff k (jetDegree G) :=
        forbid_helper lo hi Crt word phys k com hjd2 hjd7 hwtConst
      .nonaff G phys com hprime hcaps.1 hjd2 hjd7 hsd1 hsd56 hsdLt hwtLow hwtConst
  else
    .unit (fun Q hQ => hex ⟨Q, hQ⟩)

/-- Canonical exception polynomial attached to a `HelperKind` (`1` for `.unit`, `G` otherwise). -/
def HelperKind.ex {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {word : K1.I → L} {k : Fin 5} :
    HelperKind Crt word k → Jet
  | .unit _ => 1
  | .aff G .. => G
  | .nonaff G .. => G

def HelperKind.isNonaff {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {word : K1.I → L} {k : Fin 5} :
    HelperKind Crt word k → Prop
  | .nonaff .. => True
  | _ => False

def HelperKind.CanonProp {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {word : K1.I → L} {k : Fin 5}
    (canonEx : Jet) : HelperKind Crt word k → Prop
  | .unit _ => canonEx = 1
  | .aff G .. => canonEx = G
  | .nonaff .. => Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) canonEx

theorem associated_jetAt_zero {G₁ G₂ : Jet} (h : Associated G₁ G₂) (z : K) (R : Polynomial K) :
    jetAt G₁ z R = 0 ↔ jetAt G₂ z R = 0 := by
  obtain ⟨u, rfl⟩ := h
  rw [← eval_toJet z R G₁, ← eval_toJet z R (G₁ * ↑u)]
  simp only [map_mul, mul_eq_zero]
  have hu : jetMarkHom z R (toJet (↑u : Jet)) ≠ 0 := by
    intro h0
    have h1 : jetMarkHom z R (toJet ((↑u : Jet) * ↑u⁻¹)) = 1 := by simp
    rw [map_mul, map_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  simp [hu]

theorem common_of_associated {V : Submodule K1_14.FX Jet} {G₁ G₂ : Jet}
    (h : Associated G₁ G₂) (h1 : Common V G₁) : Common V G₂ := by
  obtain ⟨u, rfl⟩ := h
  have hirr : Irreducible (G₁ * (↑u : Jet)) := by
    refine ⟨fun hu => h1.1.not_isUnit (isUnit_of_mul_isUnit_left hu), fun a b hab => ?_⟩
    have hmul : G₁ = a * (b * (↑u⁻¹ : Jet)) := by
      calc G₁ = (G₁ * ↑u) * ↑u⁻¹ := by simp
        _ = (a * b) * ↑u⁻¹ := by rw [hab]
        _ = a * (b * ↑u⁻¹) := mul_assoc _ _ _
    rcases h1.1.isUnit_or_isUnit hmul with ha | hb
    · exact Or.inl ha
    · exact Or.inr (isUnit_of_mul_isUnit_left hb)
  have hu0 : (↑u : Jet) ≠ 0 := u.ne_zero
  have hdvd21 : G₁ * (↑u : Jet) ∣ G₁ := ⟨↑u⁻¹, by simp⟩
  refine ⟨hirr, ?_, ?_, fun Q hQ => hdvd21.trans (h1.2.2.2 Q hQ)⟩
  · have hdeg := Polynomial.natDegree_mul h1.1.ne_zero hu0
    have := h1.2.1
    omega
  · obtain ⟨j, i, hij⟩ := h1.2.2.1
    by_contra hno
    have h0 : seedDegree (G₁ * (u : Jet)) = 0 :=
      Nat.le_zero.mp ((K1_14_2_2_2_1.seedDegree_le (G₁ * (u : Jet)) 0).2 fun j' i' => by
        by_contra hpos
        exact hno ⟨j', i', by omega⟩)
    have h0' : seedDegree G₁ = 0 := by
      have hmul := K1_14_2_2_2_1.seedDegree_mul h1.1.ne_zero hu0
      rw [h0] at hmul
      omega
    have hge := (K1_14_2_2_2_1.seedDegree_le G₁ 0).1 (le_of_eq h0') j i
    omega

theorem isRelPrime_of_not_associated {G₁ G₂ : Jet} (p1 : Prime G₁) (p2 : Prime G₂)
    (hna : ¬ Associated G₁ G₂) : IsRelPrime G₁ G₂ := by
  rw [p1.irreducible.isRelPrime_iff_not_dvd]
  intro hdvd
  obtain ⟨c, rfl⟩ := hdvd
  rcases p2.irreducible.isUnit_or_isUnit rfl with h1 | hc
  · exact p1.not_isUnit h1
  · exact hna ⟨hc.unit, rfl⟩

theorem avoids_helper_of_not_associated {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (k : Fin 5)
    (hk : HelperKind Crt word k) {G : Jet} (hprime : Prime G) (hsl : 0 < G.natDegree)
    (hus : UsesSeed G) (hjd2 : 2 ≤ jetDegree G)
    (hdiff : ∀ G' phys com p' sl' j2 j7 s1 s56 sL wL wC,
      hk = .nonaff G' phys com p' sl' j2 j7 s1 s56 sL wL wC → ¬ Associated G G') :
    ∃ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), ¬ G ∣ Q := by
  have hiAll : h ≤ 33775 := hi.trans (by decide)
  by_contra! hall
  have hcomG : Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G :=
    ⟨hprime.irreducible, hsl, hus, hall⟩
  cases hk with
  | unit hno => exact hno G hcomG
  | aff G' com' p' _ jd1 _ =>
    have hna : ¬ Associated G G' := by
      intro ha
      have hG1 : jetDegree G = jetDegree G' := by
        obtain ⟨u, rfl⟩ := ha
        have h1 : jetDegree G ≤ jetDegree (G * ↑u) := by
          rw [K1_14_2_2_2_1.jetDegree_mul hprime.ne_zero u.ne_zero]; omega
        have h2 : jetDegree (G * ↑u) ≤ jetDegree G := by
          have hinv : G = (G * ↑u) * ↑u⁻¹ := by simp
          conv_rhs => rw [hinv]
          rw [K1_14_2_2_2_1.jetDegree_mul (mul_ne_zero hprime.ne_zero u.ne_zero) u⁻¹.ne_zero]; omega
        omega
      omega
    exact helper_not_two k Crt word lo hiAll hprime.irreducible com'.1
      (isRelPrime_of_not_associated hprime p' hna) hsl com'.2.1 hus com'.2.2.1 hall com'.2.2.2
  | nonaff G' phys com' p' sl' j2 j7 s1 s56 sL wL wC =>
    have hna := hdiff G' phys com' p' sl' j2 j7 s1 s56 sL wL wC rfl
    exact helper_not_two k Crt word lo hiAll hprime.irreducible com'.1
      (isRelPrime_of_not_associated hprime p' hna) hsl com'.2.1 hus com'.2.2.1 hall com'.2.2.2

theorem helperCutoff_le_zero (k : Fin 5) (h : ℕ) :
    helperCutoff k h ≤ Lower6960.HelperSource.cutoffCount (helperBank k).shape 179720 h 0 - 1 := by
  fin_cases k <;>
    simp [helperCutoff, Lower6960.HelperSource.cutoffCount, helperBank, helperReserve] <;> omega

theorem avoids_helper0_of_avoids {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (k : Fin 5) {G : Jet}
    (hav : ∃ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), ¬ G ∣ Q) :
    ∃ Q ∈ evaluated Crt word (helperBank k).shape
      (Lower6960.HelperSource.cutoffCount (helperBank k).shape 179720 h 0 - 1), ¬ G ∣ Q := by
  obtain ⟨Q, hQ, hnd⟩ := hav
  exact ⟨Q, evaluated_mono Crt word rfl rfl rfl le_rfl (helperCutoff_le_zero k h) hQ, hnd⟩

/-- Combinatorial pigeonhole for pair-avoidance banks: if every pair of distinct indices in `L`
has at least one element satisfying `P`, then there is at most one `f ∈ L` that can fail `P`. -/
theorem exists_atMostOne_fail {α : Type*} (L : List α) (hne : L ≠ []) (P : α → Prop)
    (hpair : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → P x ∨ P y) :
    ∃ f ∈ L, ∀ x ∈ L, x ≠ f → P x := by
  by_cases hall : ∀ x ∈ L, P x
  · cases L with
    | nil => exact (hne rfl).elim
    | cons a _ => exact ⟨a, List.mem_cons_self .., fun x hx _ => hall x hx⟩
  · push Not at hall
    obtain ⟨f, hf, hnf⟩ := hall
    refine ⟨f, hf, fun x hx hne' => ?_⟩
    rcases hpair x hx f hf hne' with hxP | hfP
    · exact hxP
    · exact (hnf hfP).elim

/-! ### 2. Shrunk-Pencil Slot Constructor, `H_0 @ 3700` Covers & Shrinking Dispatchers -/

/-- Exact mirror of `WideShrink.HelperSlot.ofPencil` when the base helper `H_k` is already shrunk
to `bankAt k U`. Produces `out.exception = 1` with shape `maxShape (bankAt k U).shape sQ`. -/
theorem HelperSlot.ofShrunkPencil {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (P : Fin 21 → Jet) (nz : ∀ i, P i ≠ 0) (pcaps : ∀ i, RowCaps (P i) (freeShape i))
    (k : Fin 5) (U : ℕ) {G Q : Jet} {sQ : Shape} {cutQ rQ : ℕ}
    (lo : 2295 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2325)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (hshr : Common (evaluated Crt (word M) (bankAt k U).shape (helperCutoff k M.overhead.toNat)) G ∧
      (∃ H ∈ evaluated Crt (word M) (bankAt k U).shape (helperCutoff k M.overhead.toNat), H ≠ 0) ∧
      (∀ Q₁ Q₂,
        Common (evaluated Crt (word M) (bankAt k U).shape (helperCutoff k M.overhead.toNat)) Q₁ →
        Common (evaluated Crt (word M) (bankAt k U).shape (helperCutoff k M.overhead.toNat)) Q₂ →
        IsRelPrime Q₁ Q₂ → False))
    (hQmem : Q ∈ evaluated Crt (word M) sQ cutQ)
    (hQavoid : ¬ G ∣ Q)
    (hrQ : helperReserve k ≤ rQ)
    (hQfit : cutQ + 2 * M.overhead.toNat * rQ < sQ.m * 179720) :
    ∃ sl : HelperSlot F P (Band2295.Pencil.maxShape (bankAt k U).shape sQ) (helperReserve k),
      sl.out.exception = 1 := by
  have hiAll : M.overhead.toNat ≤ 33775 := hi.trans (by decide)
  let V := evaluated Crt (word M) (bankAt k U).shape (helperCutoff k M.overhead.toNat)
  obtain ⟨out, hout⟩ := Band2295.Pencil.prepare_pencil P freeShape copies V
    (bankAt k U).shape sQ hshr.1 hshr.2.2 hQavoid nz pcaps hshr.2.1
    (fun _ hH => evaluated_shape Crt (word M) hH)
    (evaluated_shape Crt (word M) hQmem)
  have hm : (bankAt k U).shape.m = (helperBank k).shape.m := by fin_cases k <;> rfl
  refine ⟨⟨V ⊔ Submodule.span K1_14.FX {Q}, out, ?_⟩, hout⟩
  intro γ hγ
  apply Band2295.Pencil.native_of_mem_sup
  · intro H hH
    have hfit : helperCutoff k M.overhead.toNat + 2 * M.overhead.toNat * helperReserve k <
        (bankAt k U).shape.m * 179720 := by
      rw [hm]; exact helper_cutoff_fit k lo hiAll
    exact contact_at_mark F Crt noPole residues hH hfit γ hγ
  · exact native_mono (Nat.add_le_add_right hrQ 1)
      (contact_at_mark F Crt noPole residues hQmem hQfit γ hγ)

theorem avoids_of_shrunk_relPrime {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (k' : Fin 5) (U' : ℕ) {G G' : Jet}
    (hshr : Common (evaluated Crt word (bankAt k' U').shape (helperCutoff k' h)) G' ∧
      (∃ H ∈ evaluated Crt word (bankAt k' U').shape (helperCutoff k' h), H ≠ 0) ∧
      (∀ Q₁ Q₂,
        Common (evaluated Crt word (bankAt k' U').shape (helperCutoff k' h)) Q₁ →
        Common (evaluated Crt word (bankAt k' U').shape (helperCutoff k' h)) Q₂ →
        IsRelPrime Q₁ Q₂ → False))
    (hirr : Irreducible G) (hsl : 0 < G.natDegree) (hus : UsesSeed G) (hcop : IsRelPrime G G') :
    ∃ Q ∈ evaluated Crt word (bankAt k' U').shape (helperCutoff k' h), ¬ G ∣ Q := by
  by_contra! hall
  exact hshr.2.2 G G' ⟨hirr, hsl, hus, hall⟩ hshr.1 hcop

/-- Convenience predicate: `H_k` shrinks cleanly to `bankAt k U` for `G`. -/
abbrev Shrunk {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (k : Fin 5) (U : ℕ) (G : Jet) : Prop :=
  Common (evaluated Crt word (bankAt k U).shape (helperCutoff k h)) G ∧
  (∃ H ∈ evaluated Crt word (bankAt k U).shape (helperCutoff k h), H ≠ 0) ∧
  (∀ Q₁ Q₂,
    Common (evaluated Crt word (bankAt k U).shape (helperCutoff k h)) Q₁ →
    Common (evaluated Crt word (bankAt k U).shape (helperCutoff k h)) Q₂ →
    IsRelPrime Q₁ Q₂ → False)

theorem shr_h0_3700_a3 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 3 ≤ jetDegree G) (wd : 386237 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 25 ≤ seedDegree G) : Shrunk Crt word 0 3700 G :=
  HelperForbid.shrink_core 0 3700 3 386237 25 [2322, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_h0_3700_a5 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 5 ≤ jetDegree G) (wd : 643729 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 12 ≤ seedDegree G) : Shrunk Crt word 0 3700 G :=
  HelperForbid.shrink_core 0 3700 5 643729 12 [2297, 2308, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_h0_3700_a6 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 6 ≤ jetDegree G) (wd : 772475 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 7 ≤ seedDegree G) : Shrunk Crt word 0 3700 G :=
  HelperForbid.shrink_core 0 3700 6 772475 7 [2310, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

theorem shr_h0_3700_a7 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : Common (evaluated Crt word (helperBank 0).shape (helperCutoff 0 h)) G)
    (jd : 7 ≤ jetDegree G) (wd : 901221 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : 1 ≤ seedDegree G) : Shrunk Crt word 0 3700 G :=
  HelperForbid.shrink_core 0 3700 7 901221 1 [2322, 2325] (by decide) (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (Compact.triangleCover (by decide +kernel)) lo hi Crt word phys com jd wd ud

/-- Exact predicates matching `flags` bits `1` (`D`), `2` (`24`), `4` (`26`). -/
def isD (a s : ℕ) : Prop :=
  (a = 2 ∧ 24 ≤ s) ∨ (a = 3 ∧ 20 ≤ s) ∨ (a = 4 ∧ 16 ≤ s) ∨ (a = 5 ∧ 11 ≤ s) ∨ (a = 6 ∧ 6 ≤ s) ∨ 7 ≤ a

def is24 (a s : ℕ) : Prop :=
  (a = 2 ∧ 25 ≤ s) ∨ (a = 3 ∧ 21 ≤ s) ∨ (a = 4 ∧ 17 ≤ s) ∨ (a = 5 ∧ 12 ≤ s) ∨ (a = 6 ∧ 7 ≤ s) ∨ 7 ≤ a

def is26 (a s : ℕ) : Prop :=
  (a = 2 ∧ 26 ≤ s) ∨ (a = 3 ∧ 23 ≤ s) ∨ (a = 4 ∧ 18 ≤ s) ∨ (a = 5 ∧ 14 ≤ s) ∨ (a = 6 ∧ 9 ≤ s) ∨ (7 ≤ a ∧ 3 ≤ s)

def hvyU : Fin 5 → ℕ | 0 => 4280 | 1 => 5040 | 2 => 6600 | 3 => 13180 | 4 => 28840
def dU   : Fin 5 → ℕ | 0 => 3870 | 1 => 4515 | 2 => 5925 | 3 => 11780 | 4 => 25750
def u24  : Fin 5 → ℕ | 0 => 3815 | 1 => 4445 | 2 => 5835 | 3 => 11620 | 4 => 25380
def u26  : Fin 5 → ℕ | 0 => 5829 | 1 => 7094 | 2 => 5750 | 3 => 11460 | 4 => 25010

theorem shrunk_hvy {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (k : Fin 5) {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G)
    (hwt : jetDegree G * 128746 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hh : IsHeavy G) : Shrunk Crt word k (hvyU k) G := by
  fin_cases k <;> rcases hh with ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩
  · exact RescueSrc.shr_hvy_0_a2 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_hvy_0_a3 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_hvy_0_a4 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_hvy_0_a5 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_hvy_0_a6 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_hvy_0_a7 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_hvy_1_a2 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_hvy_1_a3 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_hvy_1_a4 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_hvy_1_a5 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_hvy_1_a6 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_hvy_1_a7 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_hvy_2_a2 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_hvy_2_a3 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_hvy_2_a4 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_hvy_2_a5 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_hvy_2_a6 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_hvy_2_a7 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_hvy_3_a2 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_hvy_3_a3 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_hvy_3_a4 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_hvy_3_a5 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_hvy_3_a6 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_hvy_3_a7 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_hvy_4_a2 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_hvy_4_a3 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_hvy_4_a4 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_hvy_4_a5 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_hvy_4_a6 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_hvy_4_a7 lo hi Crt word phys com (by omega) (by omega) hs

theorem shrunk_D {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (k : Fin 5) {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G)
    (hs1 : 1 ≤ seedDegree G)
    (hwt : jetDegree G * 128746 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hD : isD (jetDegree G) (seedDegree G)) : Shrunk Crt word k (dU k) G := by
  have hwt7 : 7 ≤ jetDegree G → 901221 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
    intro h7; have := Nat.mul_le_mul_right 128746 h7; omega
  fin_cases k <;> rcases hD with ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | hd
  · exact RescueSrc.shr_D_0_a2 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_D_0_a3 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_D_0_a4 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_D_0_a5 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_D_0_a6 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_D_0_a7 lo hi Crt word phys com hd (hwt7 hd) hs1
  · exact RescueSrc.shr_D_1_a2 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_D_1_a3 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_D_1_a4 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_D_1_a5 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_D_1_a6 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_D_1_a7 lo hi Crt word phys com hd (hwt7 hd) hs1
  · exact RescueSrc.shr_D_2_a2 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_D_2_a3 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_D_2_a4 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_D_2_a5 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_D_2_a6 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_D_2_a7 lo hi Crt word phys com hd (hwt7 hd) hs1
  · exact RescueSrc.shr_D_3_a2 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_D_3_a3 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_D_3_a4 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_D_3_a5 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_D_3_a6 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_D_3_a7 lo hi Crt word phys com hd (hwt7 hd) hs1
  · exact RescueSrc.shr_D_4_a2 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_D_4_a3 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_D_4_a4 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_D_4_a5 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_D_4_a6 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_D_4_a7 lo hi Crt word phys com hd (hwt7 hd) hs1

theorem shrunk_24 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (k : Fin 5) {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G)
    (hs1 : 1 ≤ seedDegree G)
    (hwt : jetDegree G * 128746 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (h24 : is24 (jetDegree G) (seedDegree G)) : Shrunk Crt word k (u24 k) G := by
  have hwt7 : 7 ≤ jetDegree G → 901221 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
    intro h7; have := Nat.mul_le_mul_right 128746 h7; omega
  fin_cases k <;> rcases h24 with ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | hd
  · exact RescueSrc.shr_24_0_a2 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_24_0_a3 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_24_0_a4 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_24_0_a5 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_24_0_a6 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_24_0_a7 lo hi Crt word phys com hd (hwt7 hd) hs1
  · exact RescueSrc.shr_24_1_a2 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_24_1_a3 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_24_1_a4 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_24_1_a5 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_24_1_a6 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_24_1_a7 lo hi Crt word phys com hd (hwt7 hd) hs1
  · exact RescueSrc.shr_24_2_a2 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_24_2_a3 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_24_2_a4 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_24_2_a5 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_24_2_a6 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_24_2_a7 lo hi Crt word phys com hd (hwt7 hd) hs1
  · exact RescueSrc.shr_24_3_a2 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_24_3_a3 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_24_3_a4 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_24_3_a5 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_24_3_a6 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_24_3_a7 lo hi Crt word phys com hd (hwt7 hd) hs1
  · exact RescueSrc.shr_24_4_a2 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_24_4_a3 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_24_4_a4 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_24_4_a5 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_24_4_a6 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_24_4_a7 lo hi Crt word phys com hd (hwt7 hd) hs1

theorem shrunk_26 {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (k : Fin 5) (hk2 : 2 ≤ k.val) {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G)
    (hwt : jetDegree G * 128746 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (h26 : is26 (jetDegree G) (seedDegree G)) : Shrunk Crt word k (u26 k) G := by
  have hwt7 : 7 ≤ jetDegree G → 901221 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
    intro h7; have := Nat.mul_le_mul_right 128746 h7; omega
  fin_cases k
  · simp at hk2
  · simp at hk2
  all_goals rcases h26 with ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩
  · exact RescueSrc.shr_26_2_a2 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_26_2_a3 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_26_2_a4 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_26_2_a5 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_26_2_a6 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_26_2_a7 lo hi Crt word phys com hd (hwt7 hd) hs
  · exact RescueSrc.shr_26_3_a2 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_26_3_a3 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_26_3_a4 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_26_3_a5 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_26_3_a6 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_26_3_a7 lo hi Crt word phys com hd (hwt7 hd) hs
  · exact RescueSrc.shr_26_4_a2 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_26_4_a3 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_26_4_a4 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_26_4_a5 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_26_4_a6 lo hi Crt word phys com (by omega) (by omega) hs
  · exact RescueSrc.shr_26_4_a7 lo hi Crt word phys com hd (hwt7 hd) hs

/-! ### 3. Raw Slot & Profile Row Builders (`buildRows_*`) -/

/-- Build a raw `HelperSlot` at `(helperBank k).shape` matching `canonEx k` (where for non-affine
slots, `canonEx k` is the class representative prime `G_i` with `Common V_k G_i`). -/
theorem slotOfRaw {u del} {M : Model u del} {Γ : Finset K} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (P : Fin 21 → Jet) (nz : ∀ i, P i ≠ 0) (pcaps : ∀ i, RowCaps (P i) (freeShape i))
    (lo : 2295 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2325)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (k : Fin 5) (hk : HelperKind Crt (word M) k)
    (canonEx : Jet)
    (hcanon : hk.CanonProp canonEx) :
    ∃ sl : HelperSlot F P (helperBank k).shape (helperReserve k), sl.out.exception = canonEx := by
  cases hk with
  | unit hno =>
    dsimp [HelperKind.CanonProp] at hcanon
    rw [hcanon]
    exact HelperSlot.ofRawUnit P nz pcaps k lo hi noPole residues hno
  | aff G com _ _ _ _ =>
    dsimp [HelperKind.CanonProp] at hcanon
    rw [hcanon]
    exact HelperSlot.ofRawKnown P nz pcaps k lo hi noPole residues com
  | nonaff _ _ _ _ _ _ _ _ _ _ _ _ =>
    dsimp [HelperKind.CanonProp] at hcanon
    exact HelperSlot.ofRawKnown P nz pcaps k lo hi noPole residues hcanon

/-- Build a shrunk `HelperSlot` at `(bankAt k U).shape` with `out.exception = G`. -/
theorem slotOfShrunk {u del} {M : Model u del} {Γ : Finset K} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (P : Fin 21 → Jet) (nz : ∀ i, P i ≠ 0) (pcaps : ∀ i, RowCaps (P i) (freeShape i))
    (lo : 2295 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2325)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (k : Fin 5) (U : ℕ) (hU : U ≤ (helperBank k).shape.U) {G : Jet}
    (hshr : Shrunk Crt (word M) k U G) :
    ∃ sl : HelperSlot F P (bankAt k U).shape (helperReserve k), sl.out.exception = G :=
  HelperSlot.ofShrunk P nz pcaps k U hU lo hi noPole residues hshr

/-- Case II row builder: all 5 helpers share `G`, shrunk uniformly to `(U0..U4)`. -/
theorem buildRows_all5 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2295 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2325)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (pid : ProfId) (U : Fin 5 → ℕ)
    (hsh : ∀ k : Fin 5, (profOf pid).helperShape k = (bankAt k (U k)).shape)
    (hU : ∀ k : Fin 5, U k ≤ (helperBank k).shape.U)
    {G : Jet} (hshr : ∀ k : Fin 5, Shrunk Crt (word M) k (U k) G) :
    ∃ R : Rows (profOf pid) F Crt, ∀ k : Fin 5, (R.slot k).out.exception = G := by
  obtain ⟨P, nz, pcaps, hPcon⟩ := free_rows_with_contact F Crt lo hi noPole residues
  have hslot : ∀ k : Fin 5, ∃ sl : HelperSlot F P ((profOf pid).helperShape k) (helperReserve k),
      sl.out.exception = G := by
    intro k
    rw [hsh k]
    exact slotOfShrunk P nz pcaps lo hi noPole residues k (U k) (hU k) (hshr k)
  choose sl hsl using hslot
  exact ⟨Rows.ofSlots (profOf pid) (profValid pid) P hPcon sl, hsl⟩

private theorem bankK3_fit {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) :
    (Lower6960.HelperSource.cutoffCount HelperForbid.bankK3.shape 179720 h 20 - 1) + 2 * h * 20 <
      HelperForbid.bankK3.shape.m * 179720 := by
  have hw := Lower6960.HelperSource.width_at_height HelperForbid.bankK3 179720 2295 h 20 lo
    (hi.trans (by decide)) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
  exact Lower6960.FreeSource.buffered_fit HelperForbid.bankK3 179720 h 20 hw

private theorem shrunk_cutoff_fit (k : Fin 5) (U : ℕ) {h : ℕ} (lo : 2295 ≤ h) (hi : h ≤ 2325) :
    helperCutoff k h + 2 * h * helperReserve k < (bankAt k U).shape.m * 179720 := by
  have hm : (bankAt k U).shape.m = (helperBank k).shape.m := by fin_cases k <;> rfl
  rw [hm]
  exact helper_cutoff_fit k lo (hi.trans (by decide))

/-- Data bundle carrying the canonical prime / shrinking certificates for all 5 slots,
ready for `buildRows_general`. -/
structure SlotData {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) where
  hk : ∀ k : Fin 5, HelperKind Crt word k
  canon : Fin 5 → Jet
  hcanon : ∀ k : Fin 5, (hk k).CanonProp (canon k)
  nonaffPhys : ∀ k : Fin 5, (hk k).isNonaff →
    ∃ (phys : HelperPhysicalModel.Model Crt (canon k)),
      Prime (canon k) ∧ (canon k).natDegree = 1 ∧ 2 ≤ jetDegree (canon k) ∧ jetDegree (canon k) ≤ 7 ∧
      1 ≤ seedDegree (canon k) ∧
      jetDegree (canon k) * 128746 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw

/-- Master row builder for EVERY non-Case-II `ProfId` (`p0_raw`, `p1_killH0`, `p2_killH1`,
`p4_killH3`, and all 18 `pC_*` profiles)! -/
private theorem forall_fin5 {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) :
    ∀ k : Fin 5, P k := by
  intro ⟨k, hk⟩
  interval_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem buildRows_general {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2295 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2325)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (sd : SlotData Crt (word M))
    (pid : ProfId)
    (hnotC2 : pid ≠ .p8_all5_mid ∧ pid ≠ .p9_all5_a3s1 ∧ pid ≠ .p10_all5_a2s1 ∧
              pid ≠ .p10b_all5_a2s25 ∧ pid ≠ .p9b_all5_a3s9 ∧ pid ≠ .p9b2_all5_a3s12 ∧ pid ≠ .p9c_all5_a3s15)
    (hKill0 : profKilledSlot pid = some 0 →
      (sd.hk 0).isNonaff ∧
      (∃ Q ∈ evaluated Crt (word M) (helperBank 1).shape (helperCutoff 1 M.overhead.toNat), ¬ sd.canon 0 ∣ Q) ∧
      (pid = .pC_kH0_h14H → ¬ Associated (sd.canon 0) (sd.canon 1)))
    (hKill1 : profKilledSlot pid = some 1 →
      (sd.hk 1).isNonaff ∧
      (∃ Q ∈ evaluated Crt (word M) (helperBank 2).shape (helperCutoff 2 M.overhead.toNat), ¬ sd.canon 1 ∣ Q) ∧
      (pid ≠ .p2_killH1 → ¬ Associated (sd.canon 1) (sd.canon 2)))
    (hKill3 : pid = .p4_killH3 →
      (sd.hk 3).isNonaff ∧ 6 ≤ jetDegree (sd.canon 3))
    (hT1 : ∀ k : Fin 5, ((profReqT1 pid >>> k.val) &&& 1) == 1 →
      (sd.hk k).isNonaff)
    (hHvy : ∀ k : Fin 5, ((profReqHvy pid >>> k.val) &&& 1) == 1 →
      (sd.hk k).isNonaff ∧ IsHeavy (sd.canon k))
    (hD : ∀ k : Fin 5, ((profReqD pid >>> k.val) &&& 1) == 1 →
      (sd.hk k).isNonaff ∧ isD (jetDegree (sd.canon k)) (seedDegree (sd.canon k)))
    (h24 : ∀ k : Fin 5, ((profReq24 pid >>> k.val) &&& 1) == 1 →
      (sd.hk k).isNonaff ∧ is24 (jetDegree (sd.canon k)) (seedDegree (sd.canon k)))
    (h26 : ∀ k : Fin 5, ((profReq26 pid >>> k.val) &&& 1) == 1 →
      (sd.hk k).isNonaff ∧ is26 (jetDegree (sd.canon k)) (seedDegree (sd.canon k)))
    (h3700 : pid = .pC_h0_3700_234_26 → Shrunk Crt (word M) 0 3700 (sd.canon 0)) :
    ∃ R : Rows (profOf pid) F Crt,
      ∀ k : Fin 5,
        (profKilledSlot pid = some k.val → (R.slot k).out.exception = 1) ∧
        (profKilledSlot pid ≠ some k.val → (R.slot k).out.exception = sd.canon k) := by
  obtain ⟨P, nz, pcaps, hPcon⟩ := free_rows_with_contact F Crt lo hi noPole residues
  have mkRaw (k : Fin 5) :
      ∃ sl : HelperSlot F P (helperBank k).shape (helperReserve k), sl.out.exception = sd.canon k :=
    slotOfRaw P nz pcaps lo hi noPole residues k (sd.hk k) (sd.canon k) (sd.hcanon k)
  have comOf (k : Fin 5) (hna : (sd.hk k).isNonaff) :
      Common (evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat)) (sd.canon k) := by
    have hc := sd.hcanon k
    cases h : sd.hk k <;> rw [h] at hc hna
    · exact False.elim hna
    · exact False.elim hna
    · exact hc
  have getT1 (k : Fin 5) (hna : (sd.hk k).isNonaff) :
      Shrunk Crt (word M) k (match k.val with | 0 => 5450 | 1 => 6570 | 2 => 8585 | 3 => 16620 | _ => 37290) (sd.canon k) := by
    obtain ⟨phys, _, _, jd2, _, sd1, wt⟩ := sd.nonaffPhys k hna
    have hw2 : 257491 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw := by
      have := Nat.mul_le_mul_right 128746 jd2; omega
    fin_cases k
    · exact HelperForbid.shr_t1_0 lo hi Crt (word M) phys (comOf 0 hna) jd2 hw2 sd1
    · exact HelperForbid.shr_t1_1 lo hi Crt (word M) phys (comOf 1 hna) jd2 hw2 sd1
    · exact HelperForbid.shr_t1_2 lo hi Crt (word M) phys (comOf 2 hna) jd2 hw2 sd1
    · exact HelperForbid.shr_t1_3 lo hi Crt (word M) phys (comOf 3 hna) jd2 hw2 sd1
    · exact HelperForbid.shr_t1_4 lo hi Crt (word M) phys (comOf 4 hna) jd2 hw2 sd1
  have getHvy (k : Fin 5) (hna : (sd.hk k).isNonaff)
      (hh : IsHeavy (sd.canon k)) : Shrunk Crt (word M) k (hvyU k) (sd.canon k) := by
    obtain ⟨phys, _, _, _, _, _, wt⟩ := sd.nonaffPhys k hna
    exact shrunk_hvy lo hi Crt (word M) k phys (comOf k hna) wt hh
  have getD (k : Fin 5) (hna : (sd.hk k).isNonaff)
      (hd : isD (jetDegree (sd.canon k)) (seedDegree (sd.canon k))) : Shrunk Crt (word M) k (dU k) (sd.canon k) := by
    obtain ⟨phys, _, _, _, _, sd1, wt⟩ := sd.nonaffPhys k hna
    exact shrunk_D lo hi Crt (word M) k phys (comOf k hna) sd1 wt hd
  have get24 (k : Fin 5) (hna : (sd.hk k).isNonaff)
      (h2 : is24 (jetDegree (sd.canon k)) (seedDegree (sd.canon k))) : Shrunk Crt (word M) k (u24 k) (sd.canon k) := by
    obtain ⟨phys, _, _, _, _, sd1, wt⟩ := sd.nonaffPhys k hna
    exact shrunk_24 lo hi Crt (word M) k phys (comOf k hna) sd1 wt h2
  have get26 (k : Fin 5) (hk2 : 2 ≤ k.val) (hna : (sd.hk k).isNonaff)
      (h2 : is26 (jetDegree (sd.canon k)) (seedDegree (sd.canon k))) : Shrunk Crt (word M) k (u26 k) (sd.canon k) := by
    obtain ⟨phys, _, _, _, _, _, wt⟩ := sd.nonaffPhys k hna
    exact shrunk_26 lo hi Crt (word M) k hk2 phys (comOf k hna) wt h2
  -- Helper to assemble `Rows` once all 5 slots exist with the right exception invariant:
  have finish :
      (∀ k : Fin 5, ∃ sl : HelperSlot F P ((profOf pid).helperShape k) (helperReserve k),
        (profKilledSlot pid = some k.val → sl.out.exception = 1) ∧
        (profKilledSlot pid ≠ some k.val → sl.out.exception = sd.canon k)) →
      ∃ R : Rows (profOf pid) F Crt,
        ∀ k : Fin 5,
          (profKilledSlot pid = some k.val → (R.slot k).out.exception = 1) ∧
          (profKilledSlot pid ≠ some k.val → (R.slot k).out.exception = sd.canon k) := by
    intro h
    choose sl hsl using h
    exact ⟨Rows.ofSlots (profOf pid) (profValid pid) P hPcon sl, hsl⟩
  apply finish
  cases pid with
  | p8_all5_mid => exact (hnotC2.1 rfl).elim
  | p9_all5_a3s1 => exact (hnotC2.2.1 rfl).elim
  | p10_all5_a2s1 => exact (hnotC2.2.2.1 rfl).elim
  | p10b_all5_a2s25 => exact (hnotC2.2.2.2.1 rfl).elim
  | p9b_all5_a3s9 => exact (hnotC2.2.2.2.2.1 rfl).elim
  | p9b2_all5_a3s12 => exact (hnotC2.2.2.2.2.2.1 rfl).elim
  | p9c_all5_a3s15 => exact (hnotC2.2.2.2.2.2.2 rfl).elim
  | p0_raw =>
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · obtain ⟨sl, hsl⟩ := mkRaw 0; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 1; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 2; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 3; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 4; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
  | p1_killH0 =>
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · obtain ⟨hna0, hav, _⟩ := hKill0 rfl
      obtain ⟨sl, hsl⟩ := HelperSlot.ofNeighbor P nz pcaps 0 1 (by decide) lo hi noPole residues (comOf 0 hna0) hav
      exact ⟨sl, fun _ => hsl, by simp [profKilledSlot]⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 1; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 2; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 3; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 4; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
  | p2_killH1 =>
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · obtain ⟨sl, hsl⟩ := mkRaw 0; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna1, hav, _⟩ := hKill1 rfl
      obtain ⟨sl, hsl⟩ := HelperSlot.ofNeighbor P nz pcaps 1 2 (by decide) lo hi noPole residues (comOf 1 hna1) hav
      exact ⟨sl, fun _ => hsl, by simp [profKilledSlot]⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 2; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 3; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 4; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
  | p4_killH3 =>
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · obtain ⟨sl, hsl⟩ := mkRaw 0; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 1; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 2; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna3, h6⟩ := hKill3 rfl
      obtain ⟨phys, _, _, _, _, sd1, wt⟩ := sd.nonaffPhys 3 hna3
      have hw6 : 772475 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw := by
        have := Nat.mul_le_mul_right 128746 h6; omega
      obtain ⟨Q, hQm, hQnd⟩ := HelperForbid.avoid_K3_a6 lo hi Crt (word M) phys
        (comOf 3 hna3).1 (comOf 3 hna3).2.1 (comOf 3 hna3).2.2.1 h6 hw6 sd1
      obtain ⟨sl, hsl⟩ := HelperSlot.ofPencil P nz pcaps 3 lo hi noPole residues (comOf 3 hna3)
        hQm hQnd (by decide) (bankK3_fit lo hi)
      exact ⟨sl, fun _ => hsl, by simp [profKilledSlot]⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 4; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
  | pC_h0H =>
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · obtain ⟨hna, hh⟩ := hHvy 0 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 0 4280 (by decide) (getHvy 0 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 1; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 2; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 3; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 4; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
  | pC_h1H =>
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · obtain ⟨sl, hsl⟩ := mkRaw 0; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, hh⟩ := hHvy 1 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 1 5040 (by decide) (getHvy 1 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 2; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 3; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 4; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
  | pC_h4H =>
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · obtain ⟨sl, hsl⟩ := mkRaw 0; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 1; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 2; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 3; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, hh⟩ := hHvy 4 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 4 28840 (by decide) (getHvy 4 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
  | pC_h01H =>
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · obtain ⟨hna, hh⟩ := hHvy 0 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 0 4280 (by decide) (getHvy 0 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, hh⟩ := hHvy 1 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 1 5040 (by decide) (getHvy 1 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 2; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 3; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 4; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
  | pC_h04H =>
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · obtain ⟨hna, hh⟩ := hHvy 0 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 0 4280 (by decide) (getHvy 0 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 1; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 2; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 3; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, hh⟩ := hHvy 4 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 4 28840 (by decide) (getHvy 4 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
  | pC_h14H =>
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · obtain ⟨sl, hsl⟩ := mkRaw 0; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, hh⟩ := hHvy 1 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 1 5040 (by decide) (getHvy 1 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 2; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 3; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, hh⟩ := hHvy 4 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 4 28840 (by decide) (getHvy 4 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
  | pC_h0234H =>
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · obtain ⟨hna, hh⟩ := hHvy 0 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 0 4280 (by decide) (getHvy 0 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 1; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, hh⟩ := hHvy 2 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 2 6600 (by decide) (getHvy 2 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, hh⟩ := hHvy 3 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 3 13180 (by decide) (getHvy 3 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, hh⟩ := hHvy 4 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 4 28840 (by decide) (getHvy 4 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
  | pC_h234D =>
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · obtain ⟨sl, hsl⟩ := mkRaw 0; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 1; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, hd⟩ := hD 2 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 2 5925 (by decide) (getD 2 hna hd)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, hd⟩ := hD 3 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 3 11780 (by decide) (getD 3 hna hd)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, hd⟩ := hD 4 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 4 25750 (by decide) (getD 4 hna hd)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
  | pC_h234_24 =>
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · obtain ⟨sl, hsl⟩ := mkRaw 0; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 1; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, h2⟩ := h24 2 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 2 5835 (by decide) (get24 2 hna h2)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, h2⟩ := h24 3 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 3 11620 (by decide) (get24 3 hna h2)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, h2⟩ := h24 4 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 4 25380 (by decide) (get24 4 hna h2)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
  | pC_t0_234_24 =>
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · have hna := hT1 0 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 0 5450 (by decide) (getT1 0 hna)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 1; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, h2⟩ := h24 2 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 2 5835 (by decide) (get24 2 hna h2)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, h2⟩ := h24 3 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 3 11620 (by decide) (get24 3 hna h2)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, h2⟩ := h24 4 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 4 25380 (by decide) (get24 4 hna h2)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
  | pC_h0H_234_24 =>
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · obtain ⟨hna, hh⟩ := hHvy 0 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 0 4280 (by decide) (getHvy 0 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 1; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, h2⟩ := h24 2 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 2 5835 (by decide) (get24 2 hna h2)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, h2⟩ := h24 3 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 3 11620 (by decide) (get24 3 hna h2)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, h2⟩ := h24 4 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 4 25380 (by decide) (get24 4 hna h2)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
  | pC_h0H_234_26 =>
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · obtain ⟨hna, hh⟩ := hHvy 0 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 0 4280 (by decide) (getHvy 0 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 1; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, h2⟩ := h26 2 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 2 5750 (by decide) (get26 2 (by decide) hna h2)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, h2⟩ := h26 3 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 3 11460 (by decide) (get26 3 (by decide) hna h2)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, h2⟩ := h26 4 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 4 25010 (by decide) (get26 4 (by decide) hna h2)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
  | pC_h0_3700_234_26 =>
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 0 3700 (by decide) (h3700 rfl)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 1; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, h2⟩ := h26 2 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 2 5750 (by decide) (get26 2 (by decide) hna h2)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, h2⟩ := h26 3 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 3 11460 (by decide) (get26 3 (by decide) hna h2)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, h2⟩ := h26 4 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 4 25010 (by decide) (get26 4 (by decide) hna h2)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
  | pC_kH0_h14H =>
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · obtain ⟨hna0, _, hdiff⟩ := hKill0 rfl
      obtain ⟨hna1, hh1⟩ := hHvy 1 (by decide)
      obtain ⟨_, p0, _, _, _, _, _⟩ := sd.nonaffPhys 0 hna0
      obtain ⟨_, p1, _, _, _, _, _⟩ := sd.nonaffPhys 1 hna1
      have hshr0 := getT1 0 hna0
      have hshr1 := getHvy 1 hna1 hh1
      obtain ⟨Q, hQm, hQnd⟩ := avoids_of_shrunk_relPrime Crt (word M) 1 5040 hshr1
        p0.irreducible (comOf 0 hna0).2.1 (comOf 0 hna0).2.2.1 (isRelPrime_of_not_associated p0 p1 (hdiff rfl))
      obtain ⟨sl, hsl⟩ := HelperSlot.ofShrunkPencil P nz pcaps 0 5450 lo hi noPole residues
        hshr0 hQm hQnd (by decide) (shrunk_cutoff_fit 1 5040 lo hi)
      exact ⟨sl, fun _ => hsl, by simp [profKilledSlot]⟩
    · obtain ⟨hna, hh⟩ := hHvy 1 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 1 5040 (by decide) (getHvy 1 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 2; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 3; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, hh⟩ := hHvy 4 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 4 28840 (by decide) (getHvy 4 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
  | pC_kH1_h24H =>
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · obtain ⟨sl, hsl⟩ := mkRaw 0; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna1, _, hdiff⟩ := hKill1 rfl
      obtain ⟨hna2, hh2⟩ := hHvy 2 (by decide)
      obtain ⟨_, p1, _, _, _, _, _⟩ := sd.nonaffPhys 1 hna1
      obtain ⟨_, p2, _, _, _, _, _⟩ := sd.nonaffPhys 2 hna2
      have hshr1 := getT1 1 hna1
      have hshr2 := getHvy 2 hna2 hh2
      obtain ⟨Q, hQm, hQnd⟩ := avoids_of_shrunk_relPrime Crt (word M) 2 6600 hshr2
        p1.irreducible (comOf 1 hna1).2.1 (comOf 1 hna1).2.2.1
        (isRelPrime_of_not_associated p1 p2 (hdiff (by decide)))
      obtain ⟨sl, hsl⟩ := HelperSlot.ofShrunkPencil P nz pcaps 1 6570 lo hi noPole residues
        hshr1 hQm hQnd (by decide) (shrunk_cutoff_fit 2 6600 lo hi)
      exact ⟨sl, fun _ => hsl, by simp [profKilledSlot]⟩
    · obtain ⟨hna, hh⟩ := hHvy 2 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 2 6600 (by decide) (getHvy 2 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 3; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, hh⟩ := hHvy 4 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 4 28840 (by decide) (getHvy 4 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
  | pC_kH1_h0234H =>
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · obtain ⟨hna, hh⟩ := hHvy 0 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 0 4280 (by decide) (getHvy 0 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna1, _, hdiff⟩ := hKill1 rfl
      obtain ⟨hna2, hh2⟩ := hHvy 2 (by decide)
      obtain ⟨_, p1, _, _, _, _, _⟩ := sd.nonaffPhys 1 hna1
      obtain ⟨_, p2, _, _, _, _, _⟩ := sd.nonaffPhys 2 hna2
      have hshr1 := getT1 1 hna1
      have hshr2 := getHvy 2 hna2 hh2
      obtain ⟨Q, hQm, hQnd⟩ := avoids_of_shrunk_relPrime Crt (word M) 2 6600 hshr2
        p1.irreducible (comOf 1 hna1).2.1 (comOf 1 hna1).2.2.1
        (isRelPrime_of_not_associated p1 p2 (hdiff (by decide)))
      obtain ⟨sl, hsl⟩ := HelperSlot.ofShrunkPencil P nz pcaps 1 6570 lo hi noPole residues
        hshr1 hQm hQnd (by decide) (shrunk_cutoff_fit 2 6600 lo hi)
      exact ⟨sl, fun _ => hsl, by simp [profKilledSlot]⟩
    · obtain ⟨hna, hh⟩ := hHvy 2 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 2 6600 (by decide) (getHvy 2 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, hh⟩ := hHvy 3 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 3 13180 (by decide) (getHvy 3 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, hh⟩ := hHvy 4 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 4 28840 (by decide) (getHvy 4 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
  | pC_kH1_h234D =>
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · obtain ⟨sl, hsl⟩ := mkRaw 0; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna1, _, hdiff⟩ := hKill1 rfl
      obtain ⟨hna2, hd2⟩ := hD 2 (by decide)
      obtain ⟨_, p1, _, _, _, _, _⟩ := sd.nonaffPhys 1 hna1
      obtain ⟨_, p2, _, _, _, _, _⟩ := sd.nonaffPhys 2 hna2
      have hshr1 := getT1 1 hna1
      have hshr2 := getD 2 hna2 hd2
      obtain ⟨Q, hQm, hQnd⟩ := avoids_of_shrunk_relPrime Crt (word M) 2 5925 hshr2
        p1.irreducible (comOf 1 hna1).2.1 (comOf 1 hna1).2.2.1
        (isRelPrime_of_not_associated p1 p2 (hdiff (by decide)))
      obtain ⟨sl, hsl⟩ := HelperSlot.ofShrunkPencil P nz pcaps 1 6570 lo hi noPole residues
        hshr1 hQm hQnd (by decide) (shrunk_cutoff_fit 2 5925 lo hi)
      exact ⟨sl, fun _ => hsl, by simp [profKilledSlot]⟩
    · obtain ⟨hna, hd⟩ := hD 2 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 2 5925 (by decide) (getD 2 hna hd)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, hd⟩ := hD 3 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 3 11780 (by decide) (getD 3 hna hd)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, hd⟩ := hD 4 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 4 25750 (by decide) (getD 4 hna hd)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
  | pC_kH1_h0H_234_24 =>
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · obtain ⟨hna, hh⟩ := hHvy 0 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 0 4280 (by decide) (getHvy 0 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna1, _, hdiff⟩ := hKill1 rfl
      obtain ⟨hna2, h2⟩ := h24 2 (by decide)
      obtain ⟨_, p1, _, _, _, _, _⟩ := sd.nonaffPhys 1 hna1
      obtain ⟨_, p2, _, _, _, _, _⟩ := sd.nonaffPhys 2 hna2
      have hshr1 := getT1 1 hna1
      have hshr2 := get24 2 hna2 h2
      obtain ⟨Q, hQm, hQnd⟩ := avoids_of_shrunk_relPrime Crt (word M) 2 5835 hshr2
        p1.irreducible (comOf 1 hna1).2.1 (comOf 1 hna1).2.2.1
        (isRelPrime_of_not_associated p1 p2 (hdiff (by decide)))
      obtain ⟨sl, hsl⟩ := HelperSlot.ofShrunkPencil P nz pcaps 1 6570 lo hi noPole residues
        hshr1 hQm hQnd (by decide) (shrunk_cutoff_fit 2 5835 lo hi)
      exact ⟨sl, fun _ => hsl, by simp [profKilledSlot]⟩
    · obtain ⟨hna, h2⟩ := h24 2 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 2 5835 (by decide) (get24 2 hna h2)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, h2⟩ := h24 3 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 3 11620 (by decide) (get24 3 hna h2)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, h2⟩ := h24 4 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 4 25380 (by decide) (get24 4 hna h2)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩

end
end Koala6971.Band2295.Slots
