import ProximityPrize.SubmissionLower.Band2316_ProfBridge

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

/-!
# Helper Classification, Shrinking Dispatchers & Profile Row Builders (`Band2316_Slots`)

Provides the complete bridge from a family `F : Family M Γ` on `[2316, 2350]` to:
1. Canonical 5-helper classification (`HelperKind`: `.unit | .aff | .nonaff`) with full
   `HelperPhysicalModel`, `forbid_helper`, and associated-prime algebra.
2. `HelperSlot.ofShrunkPencil`, `avoids_of_shrunk_relPrime`, and `shrunk_hvy`.
3. Profile row builders `buildRows_all5` (5 Case II profiles) and `buildRows_general`
   (all 15 non-solo profiles).
-/

namespace Koala6972.Band2316.Slots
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
open Koala6972.Band2316.Helper5
  (bankAt helperBank helperReserve helperU helperCutoff helper_nonzero helper_not_two
   helper_cutoff_fit helper_common_caps)
open Koala6972.Band2316.WideData (freeShape copies)
open Koala6972.Band2316.WideShrink
  (Profile HelperSlot Rows free_rows_with_contact native_mono)
open Koala6972.Band2316.RescueSrc (IsHeavy)
open Koala6972.Band2316.HelperForbid (forbidCutoff forbid_helper)
open Koala6972.Band2316.RescueTables (ProfId profKilledSlot profReqT1 profReqHvy)
open Koala6972.Band2316.ProfBridge (profOf profValid)
open scoped Classical BigOperators

/-! ### 1. Helper Classification & Associated-Prime Algebra -/

/-- Exact trichotomy for helper bank `k : Fin 5` at height `h ∈ [2316, 2350]`. -/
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
      (wtConst : jetDegree G * 128721 - 1 ≤
        RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)

/-- Classify helper `k` unconditionally on `2316 ≤ h ≤ 2350`. -/
def classifyHelper {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (k : Fin 5) : HelperKind Crt word k :=
  if hex : ∃ G : Jet, Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G then
    let G := Classical.choose hex
    let com : Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G :=
      Classical.choose_spec hex
    have hiAll : h ≤ 33793 := hi.trans (by decide)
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
      have hwtConst : jetDegree G * 128721 - 1 ≤
          RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
        rw [hcaps.1] at hlower
        have hend : 128721 ≤ 131071 - h := by omega
        have hm := Nat.mul_le_mul_left (jetDegree G) hend
        rw [Nat.mul_comm (jetDegree G) (131071 - h)] at hm
        omega
      have hsdLt : seedDegree G < forbidCutoff k (jetDegree G) :=
        forbid_helper lo hi Crt word phys k com hjd2 hjd7 hwtConst
      .nonaff G phys com hprime hcaps.1 hjd2 hjd7 hsd1 hsd56 hsdLt hwtLow hwtConst
  else
    .unit (fun Q hQ => hex ⟨Q, hQ⟩)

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

theorem avoids_helper_of_not_associated {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (k : Fin 5)
    (hk : HelperKind Crt word k) {G : Jet} (hprime : Prime G) (hsl : 0 < G.natDegree)
    (hus : UsesSeed G) (hjd2 : 2 ≤ jetDegree G)
    (hdiff : ∀ G' phys com p' sl' j2 j7 s1 s56 sL wL wC,
      hk = .nonaff G' phys com p' sl' j2 j7 s1 s56 sL wL wC → ¬ Associated G G') :
    ∃ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), ¬ G ∣ Q := by
  have hiAll : h ≤ 33793 := hi.trans (by decide)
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

/-! ### 2. Shrunk-Pencil Constructor & Shrinking Dispatchers -/

abbrev Shrunk {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (k : Fin 5) (U : ℕ) (G : Jet) : Prop :=
  Common (evaluated Crt word (bankAt k U).shape (helperCutoff k h)) G ∧
  (∃ H ∈ evaluated Crt word (bankAt k U).shape (helperCutoff k h), H ≠ 0) ∧
  (∀ Q₁ Q₂,
    Common (evaluated Crt word (bankAt k U).shape (helperCutoff k h)) Q₁ →
    Common (evaluated Crt word (bankAt k U).shape (helperCutoff k h)) Q₂ →
    IsRelPrime Q₁ Q₂ → False)

theorem HelperSlot.ofShrunkPencil {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (P : Fin 21 → Jet) (nz : ∀ i, P i ≠ 0) (pcaps : ∀ i, RowCaps (P i) (freeShape i))
    (k : Fin 5) (U : ℕ) {G Q : Jet} {sQ : Shape} {cutQ rQ : ℕ}
    (lo : 2316 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2350)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (hshr : Shrunk Crt (word M) k U G)
    (hQmem : Q ∈ evaluated Crt (word M) sQ cutQ)
    (hQavoid : ¬ G ∣ Q)
    (hrQ : helperReserve k ≤ rQ)
    (hQfit : cutQ + 2 * M.overhead.toNat * rQ < sQ.m * 179711) :
    ∃ sl : HelperSlot F P (Band2316.Pencil.maxShape (bankAt k U).shape sQ) (helperReserve k),
      sl.out.exception = 1 := by
  have hiAll : M.overhead.toNat ≤ 33793 := hi.trans (by decide)
  let V := evaluated Crt (word M) (bankAt k U).shape (helperCutoff k M.overhead.toNat)
  obtain ⟨out, hout⟩ := Band2316.Pencil.prepare_pencil P freeShape copies V
    (bankAt k U).shape sQ hshr.1 hshr.2.2 hQavoid nz pcaps hshr.2.1
    (fun _ hH => evaluated_shape Crt (word M) hH)
    (evaluated_shape Crt (word M) hQmem)
  have hm : (bankAt k U).shape.m = (helperBank k).shape.m := by fin_cases k <;> rfl
  refine ⟨⟨V ⊔ Submodule.span K1_14.FX {Q}, out, ?_⟩, hout⟩
  intro γ hγ
  apply Band2316.Pencil.native_of_mem_sup
  · intro H hH
    have hfit : helperCutoff k M.overhead.toNat + 2 * M.overhead.toNat * helperReserve k <
        (bankAt k U).shape.m * 179711 := by
      rw [hm]; exact helper_cutoff_fit k lo hiAll
    exact contact_at_mark F Crt noPole residues hH hfit γ hγ
  · exact native_mono (Nat.add_le_add_right hrQ 1)
      (contact_at_mark F Crt noPole residues hQmem hQfit γ hγ)

theorem avoids_of_shrunk_relPrime {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (k' : Fin 5) (U' : ℕ) {G G' : Jet}
    (hshr : Shrunk Crt word k' U' G')
    (hirr : Irreducible G) (hsl : 0 < G.natDegree) (hus : UsesSeed G) (hcop : IsRelPrime G G') :
    ∃ Q ∈ evaluated Crt word (bankAt k' U').shape (helperCutoff k' h), ¬ G ∣ Q := by
  by_contra! hall
  exact hshr.2.2 G G' ⟨hirr, hsl, hus, hall⟩ hshr.1 hcop

def hvyU : Fin 5 → ℕ | 0 => 3996 | 1 => 4780 | 2 => 6328 | 3 => 11780 | 4 => 27660

theorem shrunk_hvy {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (k : Fin 5) {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (com : Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G)
    (hwt : jetDegree G * 128721 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (hh : IsHeavy G) : Shrunk Crt word k (hvyU k) G := by
  fin_cases k <;> rcases hh with ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩ | ⟨hd, hs⟩
  · exact HelperForbid.shr_hvy_0_a2 lo hi Crt word phys com (by omega) (by omega) hs
  · exact HelperForbid.shr_hvy_0_a3 lo hi Crt word phys com (by omega) (by omega) hs
  · exact HelperForbid.shr_hvy_0_a4 lo hi Crt word phys com (by omega) (by omega) hs
  · exact HelperForbid.shr_hvy_0_a5 lo hi Crt word phys com (by omega) (by omega) hs
  · exact HelperForbid.shr_hvy_0_a6 lo hi Crt word phys com (by omega) (by omega) hs
  · exact HelperForbid.shr_hvy_0_a7 lo hi Crt word phys com (by omega) (by omega) hs
  · exact HelperForbid.shr_hvy_1_a2 lo hi Crt word phys com (by omega) (by omega) hs
  · exact HelperForbid.shr_hvy_1_a3 lo hi Crt word phys com (by omega) (by omega) hs
  · exact HelperForbid.shr_hvy_1_a4 lo hi Crt word phys com (by omega) (by omega) hs
  · exact HelperForbid.shr_hvy_1_a5 lo hi Crt word phys com (by omega) (by omega) hs
  · exact HelperForbid.shr_hvy_1_a6 lo hi Crt word phys com (by omega) (by omega) hs
  · exact HelperForbid.shr_hvy_1_a7 lo hi Crt word phys com (by omega) (by omega) hs
  · exact HelperForbid.shr_hvy_2_a2 lo hi Crt word phys com (by omega) (by omega) hs
  · exact HelperForbid.shr_hvy_2_a3 lo hi Crt word phys com (by omega) (by omega) hs
  · exact HelperForbid.shr_hvy_2_a4 lo hi Crt word phys com (by omega) (by omega) hs
  · exact HelperForbid.shr_hvy_2_a5 lo hi Crt word phys com (by omega) (by omega) hs
  · exact HelperForbid.shr_hvy_2_a6 lo hi Crt word phys com (by omega) (by omega) hs
  · exact HelperForbid.shr_hvy_2_a7 lo hi Crt word phys com (by omega) (by omega) hs
  · exact HelperForbid.shr_hvy_3_a2 lo hi Crt word phys com (by omega) (by omega) hs
  · exact HelperForbid.shr_hvy_3_a3 lo hi Crt word phys com (by omega) (by omega) hs
  · exact HelperForbid.shr_hvy_3_a4 lo hi Crt word phys com (by omega) (by omega) hs
  · exact HelperForbid.shr_hvy_3_a5 lo hi Crt word phys com (by omega) (by omega) hs
  · exact HelperForbid.shr_hvy_3_a6 lo hi Crt word phys com (by omega) (by omega) hs
  · exact HelperForbid.shr_hvy_3_a7 lo hi Crt word phys com (by omega) (by omega) hs
  · exact HelperForbid.shr_hvy_4_a2 lo hi Crt word phys com (by omega) (by omega) hs
  · exact HelperForbid.shr_hvy_4_a3 lo hi Crt word phys com (by omega) (by omega) hs
  · exact HelperForbid.shr_hvy_4_a4 lo hi Crt word phys com (by omega) (by omega) hs
  · exact HelperForbid.shr_hvy_4_a5 lo hi Crt word phys com (by omega) (by omega) hs
  · exact HelperForbid.shr_hvy_4_a6 lo hi Crt word phys com (by omega) (by omega) hs
  · exact HelperForbid.shr_hvy_4_a7 lo hi Crt word phys com (by omega) (by omega) hs

/-! ### 3. Raw Slot & Profile Row Builders (`buildRows_all5`, `buildRows_general`) -/

theorem slotOfRaw {u del} {M : Model u del} {Γ : Finset K} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (P : Fin 21 → Jet) (nz : ∀ i, P i ≠ 0) (pcaps : ∀ i, RowCaps (P i) (freeShape i))
    (lo : 2316 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2350)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (k : Fin 5) (hk : HelperKind Crt (word M) k)
    (canonEx : Jet) (hcanon : hk.CanonProp canonEx) :
    ∃ sl : HelperSlot F P (helperBank k).shape (helperReserve k), sl.out.exception = canonEx := by
  cases hk with
  | unit hno =>
    dsimp [HelperKind.CanonProp] at hcanon; rw [hcanon]
    exact HelperSlot.ofRawUnit P nz pcaps k lo hi noPole residues hno
  | aff G com _ _ _ _ =>
    dsimp [HelperKind.CanonProp] at hcanon; rw [hcanon]
    exact HelperSlot.ofRawKnown P nz pcaps k lo hi noPole residues com
  | nonaff _ _ _ _ _ _ _ _ _ _ _ _ =>
    dsimp [HelperKind.CanonProp] at hcanon
    exact HelperSlot.ofRawKnown P nz pcaps k lo hi noPole residues hcanon

theorem slotOfShrunk {u del} {M : Model u del} {Γ : Finset K} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (P : Fin 21 → Jet) (nz : ∀ i, P i ≠ 0) (pcaps : ∀ i, RowCaps (P i) (freeShape i))
    (lo : 2316 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2350)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (k : Fin 5) (U : ℕ) (hU : U ≤ (helperBank k).shape.U) {G : Jet}
    (hshr : Shrunk Crt (word M) k U G) :
    ∃ sl : HelperSlot F P (bankAt k U).shape (helperReserve k), sl.out.exception = G :=
  HelperSlot.ofShrunk P nz pcaps k U hU lo hi noPole residues hshr

theorem buildRows_all5 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2316 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2350)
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
    intro k; rw [hsh k]
    exact slotOfShrunk P nz pcaps lo hi noPole residues k (U k) (hU k) (hshr k)
  choose sl hsl using hslot
  exact ⟨Rows.ofSlots (profOf pid) (profValid pid) P hPcon sl, hsl⟩

private theorem shrunk_cutoff_fit (k : Fin 5) (U : ℕ) {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) :
    helperCutoff k h + 2 * h * helperReserve k < (bankAt k U).shape.m * 179711 := by
  have hm : (bankAt k U).shape.m = (helperBank k).shape.m := by fin_cases k <;> rfl
  rw [hm]
  exact helper_cutoff_fit k lo (hi.trans (by decide))

structure SlotData {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) where
  hk : ∀ k : Fin 5, HelperKind Crt word k
  canon : Fin 5 → Jet
  hcanon : ∀ k : Fin 5, (hk k).CanonProp (canon k)
  nonaffPhys : ∀ k : Fin 5, (hk k).isNonaff →
    ∃ (phys : HelperPhysicalModel.Model Crt (canon k)),
      Prime (canon k) ∧ (canon k).natDegree = 1 ∧ 2 ≤ jetDegree (canon k) ∧ jetDegree (canon k) ≤ 7 ∧
      1 ≤ seedDegree (canon k) ∧
      jetDegree (canon k) * 128721 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw

private theorem forall_fin5 {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) :
    ∀ k : Fin 5, P k := by
  intro ⟨k, hk⟩; interval_cases k <;> assumption

theorem buildRows_general {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2316 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2350)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (sd : SlotData Crt (word M))
    (pid : ProfId)
    (hnotC2 : pid ≠ .p_all5_a2s1 ∧ pid ≠ .p_all5_a2s25 ∧ pid ≠ .p_all5_a3s1 ∧
              pid ≠ .p_all5_a3s9 ∧ pid ≠ .p_all5_a3s15)
    (hKill0 : profKilledSlot pid = some 0 →
      (sd.hk 0).isNonaff ∧
      (∃ Q ∈ evaluated Crt (word M) (helperBank 1).shape (helperCutoff 1 M.overhead.toNat), ¬ sd.canon 0 ∣ Q) ∧
      ((pid = .p_kH0_t1 ∨ pid = .p_kH0_h14H) → ¬ Associated (sd.canon 0) (sd.canon 1)))
    (hKill1 : profKilledSlot pid = some 1 →
      (sd.hk 1).isNonaff ∧
      (∃ Q ∈ evaluated Crt (word M) (helperBank 2).shape (helperCutoff 2 M.overhead.toNat), ¬ sd.canon 1 ∣ Q) ∧
      (pid = .p_kH1_h24H → ¬ Associated (sd.canon 1) (sd.canon 2)))
    (hT1 : ∀ k : Fin 5, ((profReqT1 pid >>> k.val) &&& 1) == 1 →
      (sd.hk k).isNonaff)
    (hHvy : ∀ k : Fin 5, ((profReqHvy pid >>> k.val) &&& 1) == 1 →
      (sd.hk k).isNonaff ∧ IsHeavy (sd.canon k)) :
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
      Shrunk Crt (word M) k (match k.val with | 0 => 5316 | 1 => 6412 | 2 => 8457 | 3 => 15797 | _ => 36650) (sd.canon k) := by
    obtain ⟨phys, _, _, jd2, _, sd1, wt⟩ := sd.nonaffPhys k hna
    have hw2 : 257441 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw := by
      have := Nat.mul_le_mul_right 128721 jd2; omega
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
  have finish :
      (∀ k : Fin 5, ∃ sl : HelperSlot F P ((profOf pid).helperShape k) (helperReserve k),
        (profKilledSlot pid = some k.val → sl.out.exception = 1) ∧
        (profKilledSlot pid ≠ some k.val → sl.out.exception = sd.canon k)) →
      ∃ R : Rows (profOf pid) F Crt,
        ∀ k : Fin 5,
          (profKilledSlot pid = some k.val → (R.slot k).out.exception = 1) ∧
          (profKilledSlot pid ≠ some k.val → (R.slot k).out.exception = sd.canon k) := by
    intro h; choose sl hsl using h
    exact ⟨Rows.ofSlots (profOf pid) (profValid pid) P hPcon sl, hsl⟩
  apply finish
  cases pid with
  | p_all5_a2s1  => exact (hnotC2.1 rfl).elim
  | p_all5_a2s25 => exact (hnotC2.2.1 rfl).elim
  | p_all5_a3s1  => exact (hnotC2.2.2.1 rfl).elim
  | p_all5_a3s9  => exact (hnotC2.2.2.2.1 rfl).elim
  | p_all5_a3s15 => exact (hnotC2.2.2.2.2 rfl).elim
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
  | p_kH0_t1 =>
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · obtain ⟨hna0, _, hdiff⟩ := hKill0 rfl
      have hna1 := hT1 1 (by decide)
      obtain ⟨_, p0, _, _, _, _, _⟩ := sd.nonaffPhys 0 hna0
      obtain ⟨_, p1, _, _, _, _, _⟩ := sd.nonaffPhys 1 hna1
      have hshr0 := getT1 0 hna0
      have hshr1 := getT1 1 hna1
      obtain ⟨Q, hQm, hQnd⟩ := avoids_of_shrunk_relPrime Crt (word M) 1 6412 hshr1
        p0.irreducible (comOf 0 hna0).2.1 (comOf 0 hna0).2.2.1 (isRelPrime_of_not_associated p0 p1 (hdiff (Or.inl rfl)))
      obtain ⟨sl, hsl⟩ := HelperSlot.ofShrunkPencil P nz pcaps 0 5316 lo hi noPole residues
        hshr0 hQm hQnd (by decide) (shrunk_cutoff_fit 1 6412 lo hi)
      exact ⟨sl, fun _ => hsl, by simp [profKilledSlot]⟩
    · have hna := hT1 1 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 1 6412 (by decide) (getT1 1 hna)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · have hna := hT1 2 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 2 8457 (by decide) (getT1 2 hna)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · have hna := hT1 3 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 3 15797 (by decide) (getT1 3 hna)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · have hna := hT1 4 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 4 36650 (by decide) (getT1 4 hna)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
  | p_h0H =>
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · obtain ⟨hna, hh⟩ := hHvy 0 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 0 3996 (by decide) (getHvy 0 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 1; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 2; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 3; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 4; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
  | p_h1H =>
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · obtain ⟨sl, hsl⟩ := mkRaw 0; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, hh⟩ := hHvy 1 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 1 4780 (by decide) (getHvy 1 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 2; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 3; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 4; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
  | p_h4H =>
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · obtain ⟨sl, hsl⟩ := mkRaw 0; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 1; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 2; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 3; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, hh⟩ := hHvy 4 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 4 27660 (by decide) (getHvy 4 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
  | p_h01H =>
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · obtain ⟨hna, hh⟩ := hHvy 0 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 0 3996 (by decide) (getHvy 0 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, hh⟩ := hHvy 1 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 1 4780 (by decide) (getHvy 1 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 2; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 3; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 4; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
  | p_h04H =>
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · obtain ⟨hna, hh⟩ := hHvy 0 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 0 3996 (by decide) (getHvy 0 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 1; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 2; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 3; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, hh⟩ := hHvy 4 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 4 27660 (by decide) (getHvy 4 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
  | p_h14H =>
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · obtain ⟨sl, hsl⟩ := mkRaw 0; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, hh⟩ := hHvy 1 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 1 4780 (by decide) (getHvy 1 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 2; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 3; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, hh⟩ := hHvy 4 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 4 27660 (by decide) (getHvy 4 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
  | p_h014H =>
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · obtain ⟨hna, hh⟩ := hHvy 0 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 0 3996 (by decide) (getHvy 0 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, hh⟩ := hHvy 1 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 1 4780 (by decide) (getHvy 1 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 2; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 3; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, hh⟩ := hHvy 4 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 4 27660 (by decide) (getHvy 4 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
  | p_kH0_h4H =>
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · obtain ⟨hna0, hav, _⟩ := hKill0 rfl
      obtain ⟨sl, hsl⟩ := HelperSlot.ofNeighbor P nz pcaps 0 1 (by decide) lo hi noPole residues (comOf 0 hna0) hav
      exact ⟨sl, fun _ => hsl, by simp [profKilledSlot]⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 1; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 2; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 3; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, hh⟩ := hHvy 4 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 4 27660 (by decide) (getHvy 4 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
  | p_kH0_h14H =>
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · obtain ⟨hna0, _, hdiff⟩ := hKill0 rfl
      obtain ⟨hna1, hh1⟩ := hHvy 1 (by decide)
      obtain ⟨_, p0, _, _, _, _, _⟩ := sd.nonaffPhys 0 hna0
      obtain ⟨_, p1, _, _, _, _, _⟩ := sd.nonaffPhys 1 hna1
      have hshr0 := getT1 0 hna0
      have hshr1 := getHvy 1 hna1 hh1
      obtain ⟨Q, hQm, hQnd⟩ := avoids_of_shrunk_relPrime Crt (word M) 1 4780 hshr1
        p0.irreducible (comOf 0 hna0).2.1 (comOf 0 hna0).2.2.1 (isRelPrime_of_not_associated p0 p1 (hdiff (Or.inr rfl)))
      obtain ⟨sl, hsl⟩ := HelperSlot.ofShrunkPencil P nz pcaps 0 5316 lo hi noPole residues
        hshr0 hQm hQnd (by decide) (shrunk_cutoff_fit 1 4780 lo hi)
      exact ⟨sl, fun _ => hsl, by simp [profKilledSlot]⟩
    · obtain ⟨hna, hh⟩ := hHvy 1 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 1 4780 (by decide) (getHvy 1 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 2; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 3; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, hh⟩ := hHvy 4 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 4 27660 (by decide) (getHvy 4 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
  | p_kH1_h4H =>
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · obtain ⟨sl, hsl⟩ := mkRaw 0; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna1, hav, _⟩ := hKill1 rfl
      obtain ⟨sl, hsl⟩ := HelperSlot.ofNeighbor P nz pcaps 1 2 (by decide) lo hi noPole residues (comOf 1 hna1) hav
      exact ⟨sl, fun _ => hsl, by simp [profKilledSlot]⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 2; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 3; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, hh⟩ := hHvy 4 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 4 27660 (by decide) (getHvy 4 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
  | p_kH1_h24H =>
    refine forall_fin5 ?_ ?_ ?_ ?_ ?_
    · obtain ⟨sl, hsl⟩ := mkRaw 0; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna1, _, hdiff⟩ := hKill1 rfl
      obtain ⟨hna2, hh2⟩ := hHvy 2 (by decide)
      obtain ⟨_, p1, _, _, _, _, _⟩ := sd.nonaffPhys 1 hna1
      obtain ⟨_, p2, _, _, _, _, _⟩ := sd.nonaffPhys 2 hna2
      have hshr1 := getT1 1 hna1
      have hshr2 := getHvy 2 hna2 hh2
      obtain ⟨Q, hQm, hQnd⟩ := avoids_of_shrunk_relPrime Crt (word M) 2 6328 hshr2
        p1.irreducible (comOf 1 hna1).2.1 (comOf 1 hna1).2.2.1 (isRelPrime_of_not_associated p1 p2 (hdiff rfl))
      obtain ⟨sl, hsl⟩ := HelperSlot.ofShrunkPencil P nz pcaps 1 6412 lo hi noPole residues
        hshr1 hQm hQnd (by decide) (shrunk_cutoff_fit 2 6328 lo hi)
      exact ⟨sl, fun _ => hsl, by simp [profKilledSlot]⟩
    · obtain ⟨hna, hh⟩ := hHvy 2 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 2 6328 (by decide) (getHvy 2 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨sl, hsl⟩ := mkRaw 3; exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩
    · obtain ⟨hna, hh⟩ := hHvy 4 (by decide)
      obtain ⟨sl, hsl⟩ := slotOfShrunk P nz pcaps lo hi noPole residues 4 27660 (by decide) (getHvy 4 hna hh)
      exact ⟨sl, by simp [profKilledSlot], fun _ => hsl⟩

end
end Koala6972.Band2316.Slots
