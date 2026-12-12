import ProximityPrize.SubmissionLower.Band2351_Helper5
import ProximityPrize.SubmissionLower.Band2351_ZH2313Rescue
import ProximityPrize.SubmissionLower.Band2351_ZFastCeil

set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

/-!
# Composable Single-Prime Rescue Cardinality Engine (`Band2351_RescueCore`)

Bridges ANY avoiding stage rows (`Q i ∈ evaluated Crt (word M) (plan.bank i).shape (plan.cutoff h i)`,
`¬ G ∣ Q i`) directly into `Prefix6969Rescue.Run` → `Invoice.early_event` → `Prefix6969Early.graph_exit`
on `Band.near` (`d = 133499`, `M.overhead ≤ 2428 ≤ 2428`), giving a standalone cardinality bound
`T(G).card ≤ cap` that composes cleanly across `|P| = 1..5` and all `Band2351_WideProfiles`!
-/

namespace Koala6976.Band2351.RescueCore
open B2351
noncomputable section

open Finset Polynomial
open _root_.Lower6960 B2351.Lower6960 B2351.Research6969 Research6966
open Koala6976.Band2351.Helper5 (helperBank helperReserve helperCutoff)
open K1 (I K p)
open K1_14 (L Shape Jet jetAt)
open K1_14_1 (PoleData CRTLift evaluated evaluated_shape evaluated_mono MarkResidues nodeL)
open K1_14_2 (Ambient toJet jetMarkHom UsesSeed)
open K1_14_2_2 (RowCaps Active mass)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Far6969RescueGeometry (Model Family word contact_at_mark zero_of_contact OnSurface)
open DifferentialContact (Native)
open scoped Classical BigOperators

abbrev RPlan := Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan
abbrev RRun := @Research6970.Height2313.Lower6960.Prefix6969Rescue.Run
abbrev REarlyPrice := Research6970.Height2313.Lower6960.Prefix6969Rescue.EarlyPrice

/-- `RowCaps` on `Prefix6969Rescue.graphShape a s` from `G.natDegree = 1`, `jetDegree G ≤ a`,
`seedDegree G ≤ s`. -/
theorem graphShape_caps {G : Jet} {a s : ℕ}
    (slope : G.natDegree = 1) (hjd : jetDegree G ≤ a) (hsd : seedDegree G ≤ s) :
    RowCaps G (Research6970.Height2313.Lower6960.Prefix6969Rescue.graphShape a s) := by
  intro j i hne
  have hjle : j ≤ 1 := by
    have h1 : j ≤ G.natDegree := Polynomial.le_natDegree_of_ne_zero (by
      intro hz; rw [hz, Polynomial.coeff_zero] at hne; exact hne rfl)
    omega
  have hjb : i + j ≤ a := (K1_14_2_2_2_1.jetDegree_le G a).mp hjd j i hne
  have hsu : ((G.coeff j).coeff i).totalDegree ≤ s := (K1_14_2_2_2_1.seedDegree_le G s).mp hsd j i
  exact ⟨hjb, hjle, hsu⟩

/-- Transfer an avoiding row `Q ∈ evaluated Crt word bank.shape (cutoffCount bank.shape 179662 h r₀ - 1)`
to any smaller reserve `r ≤ r₀` via `K1_14_1.evaluated_mono`. -/
theorem row_of_larger_reserve {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (bank : P1_7.Bank) {r r₀ : ℕ} (hr : r ≤ r₀) {G Q : Jet}
    (hmem : Q ∈ evaluated Crt word bank.shape (HelperSource.cutoffCount bank.shape 179662 h r₀ - 1))
    (havoid : ¬ G ∣ Q) :
    ∃ Q' ∈ evaluated Crt word bank.shape (HelperSource.cutoffCount bank.shape 179662 h r - 1),
      ¬ G ∣ Q' := by
  refine ⟨Q, evaluated_mono Crt word rfl rfl rfl le_rfl ?_ hmem, havoid⟩
  unfold HelperSource.cutoffCount
  have : 2 * h * r ≤ 2 * h * r₀ := Nat.mul_le_mul_left (2 * h) hr
  omega

/-- Transfer an avoiding row from helper `H_k` (`evaluated Crt word (helperBank k).shape (helperCutoff k h)`)
to any stage reserve `r ≤ helperReserve k` (in particular `r = 0`!). -/
theorem row_of_helper {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (k : Fin 5) {r : ℕ} (hr : r ≤ helperReserve k) {G : Jet}
    (havoid : ∃ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), ¬ G ∣ Q) :
    ∃ Q ∈ evaluated Crt word (helperBank k).shape
        (HelperSource.cutoffCount (helperBank k).shape 179662 h r - 1), ¬ G ∣ Q := by
  obtain ⟨Q, hmem, hav⟩ := havoid
  exact row_of_larger_reserve Crt word (helperBank k) hr hmem hav

/-- Build `Prefix6969Rescue.Run F Crt G plan` directly from explicit avoiding rows at each stage. -/
theorem run_of_rows {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D) (plan : RPlan)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (irr : Irreducible G) (capsG : RowCaps G plan.primeShape)
    (wide : ∀ i : Fin plan.count,
      HelperSource.WidthGuard (plan.bank i) 179662 M.overhead.toNat (plan.reserve i))
    (rows : ∀ i : Fin plan.count,
      ∃ Q ∈ evaluated Crt (word M) (plan.bank i).shape (plan.cutoff M.overhead.toNat i), ¬ G ∣ Q) :
    Nonempty (Research6970.Height2313.Lower6960.Prefix6969Rescue.Run F Crt G plan) := by
  choose Q inside avoid using rows
  have caps (i : Fin plan.count) : RowCaps (Q i) (plan.bank i).shape :=
    evaluated_shape Crt (word M) (inside i)
  have contact (i : Fin plan.count) (γ : K) (hγ : γ ∈ Γ) :
      Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (plan.reserve i + 1) (Q i) :=
    contact_at_mark F Crt noPole residues (inside i)
      (FreeSource.buffered_fit (plan.bank i) 179662 _ (plan.reserve i) (wide i)) γ hγ
  obtain ⟨ini⟩ := Research6970.Height2313.Lower6960.Prefix6969Rescue.initial_cover F irr (avoid plan.first) capsG (caps plan.first)
    (fun γ hγ => zero_of_contact (contact plan.first γ hγ))
  obtain ⟨kept, start, intro_pass, anti, passed, cap, cut⟩ :=
    Research6970.Height2313.Lower6960.Prefix6969Rescue.history_from_initial irr capsG Q ini avoid caps contact
  exact ⟨⟨Q, inside, avoid, ini, kept, start, intro_pass, anti, passed, cap, cut⟩⟩

/-- Fast closed-form Nat upper bound for `EarlyPrice.fee + graph_exit_extra` on `Band.near` (`d = 133499`). -/
def earlyTotalCap (x : REarlyPrice) (eStop vStop : ℕ) : ℕ :=
  let sw := (2 * 262144 * 133499 * x.seed + 179662 - 1) / 179662 + 4
  let ow := ((2 * 262144 * 133499 * (x.degree - 1) * (179662 - 133499) +
      (262144 - 133499) * 179662) + 179662 * (179662 - 133499) - 1) /
      (179662 * (179662 - 133499)) + 4
  x.fee + (sw ^ 2 - x.credit 0) * eStop + (2 * sw * ow - x.credit 1) * vStop

/-- **Standalone Single-Prime Rescue Cardinality Bound (`Band.near`, `M.overhead ≤ 2428`)**:
Given ANY `plan`, `x : EarlyPrice`, `cert : x.Valid plan .near`, avoiding stage rows for `G`,
and integer caps `eStop, vStop` on `plan.history x.stop`, proves directly:
`(Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)).card ≤ totalCap`. -/
theorem rescue_card_of_rows {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (plan : RPlan) (x : REarlyPrice)
    (cert : x.Valid plan .near)
    (eStop vStop totalCap : ℕ)
    (heStop : plan.history x.stop 0 < (eStop + 1 : ℚ))
    (hvStop : plan.history x.stop 1 < (vStop + 1 : ℚ))
    (hTotal : earlyTotalCap x eStop vStop ≤ totalCap)
    (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (prime : Prime G) (slope : G.natDegree = 1) (hjd2 : 2 ≤ jetDegree G)
    (hjd : jetDegree G ≤ x.degree) (hsd : seedDegree G ≤ x.seed)
    (wide : ∀ i : Fin plan.count,
      HelperSource.WidthGuard (plan.bank i) 179662 M.overhead.toNat (plan.reserve i))
    (rows : ∀ i : Fin plan.count,
      ∃ Q ∈ evaluated Crt (word M) (plan.bank i).shape (plan.cutoff M.overhead.toNat i), ¬ G ∣ Q) :
    (Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)).card ≤ totalCap := by
  let T := Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)
  let FT : Family M T :=
    ⟨F.scalar, fun γ hγ => F.mark γ (mem_filter.mp hγ).1, F.distinct.mono (filter_subset _ _)⟩
  have hsubRes : ∀ γ ∈ T, MarkResidues D (M.label γ) (FT.scalar γ) :=
    fun γ hγ => residues γ (mem_filter.mp hγ).1
  have hroots : ∀ γ ∈ T, jetAt G (M.label γ) (FT.scalar γ) = 0 :=
    fun γ hγ => (mem_filter.mp hγ).2
  have geomCaps : RowCaps G (Research6970.Height2313.Lower6960.Prefix6969Rescue.graphShape x.degree x.seed) :=
    graphShape_caps slope hjd hsd
  have planCaps : RowCaps G plan.primeShape := cert.graph_shape.symm ▸ geomCaps
  obtain ⟨R⟩ := run_of_rows FT Crt plan noPole hsubRes prime.irreducible planCaps wide rows
  have hiNear : M.overhead.toNat ≤ Research6970.Height2313.Lower6960.Prefix6969Main.Band.near.last := hi.trans (by decide)
  obtain ⟨event⟩ := Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.early_event R cert.degree_min cert.seed_pos prime slope
    geomCaps cert.char hiNear hroots cert.tau_nonneg cert.tau_le_one cert.rank_small x.credit
    cert.fits cert.exact_fee cert.retained
  let B := event.book
  obtain ⟨surfaces, geom, marked⟩ := Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.Book.surfaces B
  let Pset := Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.paid B
  let Sset := T \ Pset
  have hcard : T.card ≤ Pset.card + Sset.card := by
    have hsub : T ⊆ Pset ∪ Sset := fun γ hγ => by
      by_cases hp : γ ∈ Pset
      · exact mem_union_left _ hp
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hγ, hp⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hphys : (131071 : ℤ) + M.overhead ≤ (133499 : ℤ) := by omega
  have hmass0 : mass B.final 0 ≤ eStop := by
    have hm := R.live_mass x.stop cert.fits 0
    rw [← event.final] at hm
    have hlt : (mass B.final 0 : ℚ) < ((eStop + 1 : ℕ) : ℚ) := by
      have := hm.trans_lt heStop
      push_cast; exact this
    have hn : mass B.final 0 < eStop + 1 := by exact_mod_cast hlt
    omega
  have hmass1 : mass B.final 1 ≤ vStop := by
    have hm := R.live_mass x.stop cert.fits 1
    rw [← event.final] at hm
    have hlt : (mass B.final 1 : ℚ) < ((vStop + 1 : ℕ) : ℚ) := by
      have := hm.trans_lt hvStop
      push_cast; exact this
    have hn : mass B.final 1 < vStop + 1 := by exact_mod_cast hlt
    omega
  have hexit := Research6970.Height2313.Lower6960.Prefix6969Early.graph_exit FT (sdiff_subset : Sset ⊆ T) prime slope hjd2
    cert.seed_pos geomCaps hphys (by decide) (by decide) (by decide)
    (fun q hq => (geom q hq).1) B.final
    (fun J hJ => (R.parent_geom (Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.Book.final_initial B hJ)).1)
    (fun q hq => let ⟨_, J, hJ, horg⟩ := geom q hq; ⟨J, hJ, horg⟩)
    (fun γ hγ => by
      have hmT := (mem_sdiff.mp hγ).1
      have hnp := (mem_sdiff.mp hγ).2
      rcases Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.Book.paid_or_regular B hmT (hroots γ hmT) with hp | ⟨_, hsurv⟩
      · exact (hnp hp).elim
      · exact marked γ hmT hsurv)
    (fun γ hγ => hroots γ (mem_sdiff.mp hγ).1)
    (fun γ hγ => by
      have hmT := (mem_sdiff.mp hγ).1
      have hnp := (mem_sdiff.mp hγ).2
      rcases Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.Book.paid_or_regular B hmT (hroots γ hmT) with hp | ⟨hreg, _⟩
      · exact (hnp hp).elim
      · exact hreg)
    x.credit hmass0 hmass1
  have hbill := event.count
  change Pset.card + (∑ k : Fin 4, x.credit k * mass B.final k) ≤ x.fee at hbill
  have hsw := JointRouted.seedWeight_eq 133499 x.seed
  have how := JointRouted.ordWeight_eq 133499 (x.degree - 1) (by decide)
  rw [hsw, how] at hexit
  change Sset.card ≤ _ at hexit
  dsimp only [earlyTotalCap] at hTotal
  change T.card ≤ totalCap
  omega

/-- WidthGuard monotonicity in height: checking at `h = 2371` covers all `h ∈ [2371, 2428]`
(actually `cutoffCount = m * A - 2 * h * r` decreases with `h`, while `B * (131071 - h)` ALSO decreases;
so check `B * (131071 - 2371) ≤ m * 179662 - 2 * 2428 * r` directly!). -/
theorem widthGuard_of_endpoints (bank : P1_7.Bank) (r h : ℕ)
    (lo : 2371 ≤ h) (hi : h ≤ 2428)
    (hcheck : bank.shape.B * (131071 - 2371) < bank.shape.m * 179662 - 2 * 2428 * r) :
    _root_.Lower6960.HelperSource.WidthGuard bank 179662 h r := by
  unfold _root_.Lower6960.HelperSource.WidthGuard _root_.Lower6960.HelperSource.cutoffCount
  have h1 : bank.shape.B * (131071 - h) ≤ bank.shape.B * (131071 - 2371) :=
    Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lo _)
  have h2 : 2 * h * r ≤ 2 * 2428 * r :=
    Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 hi)
  have h3 : bank.shape.m * 179662 - 2 * 2428 * r ≤ bank.shape.m * 179662 - 2 * h * r :=
    Nat.sub_le_sub_left h2 _
  exact (h1.trans_lt hcheck).trans_le h3

end
end Koala6976.Band2351.RescueCore
