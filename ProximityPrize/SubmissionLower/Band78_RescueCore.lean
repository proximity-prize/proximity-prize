import ProximityPrize.SubmissionLower.Band78_PacketS2
import ProximityPrize.SubmissionLower.R6970Height2313Rescue
import ProximityPrize.SubmissionLower.Z6969FastCeil

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

/-!
# Shared Near-Band Single-Prime Rescue and Composable `NormalPiece` Engine (`Band78_RescueCore`)

Shared across all near-band windows `[2397, 2619]` at `A = 179516`, `Band.near` (`D_NEAR = 133690`).
Exports:
1. `TerminalPass`, `terminal_failure`, `graphShape_caps`, `row_of_larger_reserve`,
   `run_of_rows`, `earlyTotalCap`, `rescue_card_of_rows`, `widthGuard_of_endpoints`.
2. `NormalPiece` (parametric in terminal envelope `env : Shape`), with `.empty`, `.ofCard`,
   `.mono`, `.union`, `normalShapeEnv`, and `normal_piece_of_rows`.
-/

namespace Koala6978.Band78.RescueCore
noncomputable section

open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 _root_.Research6966
open K1 (I K p)
open K1_14 (L Shape Jet jetAt)
open K1_14_1 (PoleData CRTLift evaluated evaluated_shape evaluated_mono MarkResidues nodeL)
open K1_14_2 (Ambient toJet jetMarkHom UsesSeed)
open K1_14_2_2 (RowCaps Active mass sum_union_le sectionDegree)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_3 (Surface Parent)
open Far6969RescueGeometry (Model Family word contact_at_mark zero_of_contact OnSurface)
open DifferentialContact (Native)
open scoped Classical BigOperators

abbrev RPlan := Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan
abbrev RRun := @Research6970.Height2313.Lower6960.Prefix6969Rescue.Run
abbrev REarlyPrice := Research6970.Height2313.Lower6960.Prefix6969Rescue.EarlyPrice

/-- Ideal-level terminal pass against an arbitrary envelope `env : Shape` at `A = 179516`. -/
def TerminalPass (env : Shape) {h : ℕ} {D : PoleData h} (Crt : CRTLift D)
    (w : I → L) (J : Ideal Ambient) : Prop :=
  ∀ s : Shape, TerminalBanks.inside s env →
    ∀ P ∈ evaluated Crt w s (s.m * 179516 - 1), toJet P ∈ J

theorem terminal_failure {env : Shape} {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (w : I → L)
    {J : Ideal Ambient} (failed : ¬ TerminalPass env Crt w J) :
    ∃ (s : Shape) (P : Jet), 0 < s.m ∧ P ∈ evaluated Crt w s (s.m * 179516 - 1) ∧
      RowCaps P env ∧ toJet P ∉ J := by
  classical
  unfold TerminalPass at failed
  push Not at failed
  obtain ⟨s, ⟨sm, sb, sj, su⟩, P, inside, proper⟩ := failed
  refine ⟨s, P, sm, inside, ?_, proper⟩
  intro j i nz
  obtain ⟨b, v, u⟩ := evaluated_shape Crt w inside j i nz
  exact ⟨b.trans sb, v.trans sj, u.trans su⟩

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

theorem row_of_larger_reserve {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (bank : P1_7.Bank) {r r₀ : ℕ} (hr : r ≤ r₀) {G Q : Jet}
    (hmem : Q ∈ evaluated Crt word bank.shape (HelperSource.cutoffCount bank.shape 179516 h r₀ - 1))
    (havoid : ¬ G ∣ Q) :
    ∃ Q' ∈ evaluated Crt word bank.shape (HelperSource.cutoffCount bank.shape 179516 h r - 1),
      ¬ G ∣ Q' := by
  refine ⟨Q, evaluated_mono Crt word rfl rfl rfl le_rfl ?_ hmem, havoid⟩
  unfold HelperSource.cutoffCount
  have : 2 * h * r ≤ 2 * h * r₀ := Nat.mul_le_mul_left (2 * h) hr
  omega

theorem run_of_rows {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D) (plan : RPlan)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (irr : Irreducible G) (capsG : RowCaps G plan.primeShape)
    (wide : ∀ i : Fin plan.count,
      HelperSource.WidthGuard (plan.bank i) 179516 M.overhead.toNat (plan.reserve i))
    (rows : ∀ i : Fin plan.count,
      ∃ Q ∈ evaluated Crt (word M) (plan.bank i).shape (plan.cutoff M.overhead.toNat i), ¬ G ∣ Q) :
    Nonempty (Research6970.Height2313.Lower6960.Prefix6969Rescue.Run F Crt G plan) := by
  choose Q inside avoid using rows
  have caps (i : Fin plan.count) : RowCaps (Q i) (plan.bank i).shape :=
    evaluated_shape Crt (word M) (inside i)
  have contact (i : Fin plan.count) (γ : K) (hγ : γ ∈ Γ) :
      Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (plan.reserve i + 1) (Q i) :=
    contact_at_mark F Crt noPole residues (inside i)
      (FreeSource.buffered_fit (plan.bank i) 179516 _ (plan.reserve i) (wide i)) γ hγ
  obtain ⟨ini⟩ := Research6970.Height2313.Lower6960.Prefix6969Rescue.initial_cover F irr
    (avoid plan.first) capsG (caps plan.first) (fun γ hγ => zero_of_contact (contact plan.first γ hγ))
  obtain ⟨kept, start, intro_pass, anti, passed, cap, cut⟩ :=
    Research6970.Height2313.Lower6960.Prefix6969Rescue.history_from_initial irr capsG Q ini avoid caps contact
  exact ⟨⟨Q, caps, avoid, ini, kept, start, intro_pass, anti, passed, cap, cut⟩⟩

/-- Closed-form Nat upper bound for `EarlyPrice.fee + graph_exit_extra` on `Band.near` (`D = 133690`, `A = 179516`). -/
def earlyTotalCap (x : REarlyPrice) (eStop vStop : ℕ) : ℕ :=
  let sw := (2 * 262144 * 133690 * x.seed + 179516 - 1) / 179516 + 4
  let ow := ((2 * 262144 * 133690 * (x.degree - 1) * (179516 - 133690) +
      (262144 - 133690) * 179516) + 179516 * (179516 - 133690) - 1) /
      (179516 * (179516 - 133690)) + 4
  x.fee + (sw ^ 2 - x.credit 0) * eStop + (2 * sw * ow - x.credit 1) * vStop

/-- Standalone single-prime rescue cardinality bound on `Band.near` (`M.overhead ≤ 2619`). -/
theorem rescue_card_of_rows {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (plan : RPlan) (x : REarlyPrice)
    (cert : x.Valid plan .near)
    (eStop vStop totalCap : ℕ)
    (heStop : plan.history x.stop 0 < (eStop + 1 : ℚ))
    (hvStop : plan.history x.stop 1 < (vStop + 1 : ℚ))
    (hTotal : earlyTotalCap x eStop vStop ≤ totalCap)
    (hi : M.overhead.toNat ≤ 2619)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (prime : Prime G) (slope : G.natDegree = 1) (hjd2 : 2 ≤ jetDegree G)
    (hjd : jetDegree G ≤ x.degree) (hsd : seedDegree G ≤ x.seed)
    (wide : ∀ i : Fin plan.count,
      HelperSource.WidthGuard (plan.bank i) 179516 M.overhead.toNat (plan.reserve i))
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
  have hiNear : M.overhead.toNat ≤ Research6970.Height2313.Lower6960.Prefix6969Main.Band.near.last :=
    hi.trans (by decide)
  obtain ⟨event⟩ := Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.early_event R
    cert.degree_min cert.seed_pos prime slope geomCaps cert.char hiNear hroots
    cert.tau_nonneg cert.tau_le_one cert.rank_small x.credit cert.fits cert.exact_fee cert.retained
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
  have hphys : (131071 : ℤ) + M.overhead ≤ (133690 : ℤ) := by omega
  have hmass0 : mass B.final 0 ≤ eStop := by
    have hm := R.live_mass x.stop cert.fits 0
    rw [← event.final] at hm
    have hlt : (mass B.final 0 : ℚ) < ((eStop + 1 : ℕ) : ℚ) := by
      have := hm.trans_lt heStop; push_cast; exact this
    have hn : mass B.final 0 < eStop + 1 := by exact_mod_cast hlt
    omega
  have hmass1 : mass B.final 1 ≤ vStop := by
    have hm := R.live_mass x.stop cert.fits 1
    rw [← event.final] at hm
    have hlt : (mass B.final 1 : ℚ) < ((vStop + 1 : ℕ) : ℚ) := by
      have := hm.trans_lt hvStop; push_cast; exact this
    have hn : mass B.final 1 < vStop + 1 := by exact_mod_cast hlt
    omega
  have hexit := Research6970.Height2313.Lower6960.Prefix6969Early.graph_exit FT (sdiff_subset : Sset ⊆ T)
    prime slope hjd2 cert.seed_pos geomCaps hphys (by decide) (by decide) (by decide)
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
  have hsw := JointRouted.seedWeight_eq 133690 x.seed
  have how := JointRouted.ordWeight_eq 133690 (x.degree - 1) (by decide)
  rw [hsw, how] at hexit
  change Sset.card ≤ _ at hexit
  dsimp only [earlyTotalCap] at hTotal
  change T.card ≤ totalCap
  omega

/-- Parametric `WidthGuard` monotonicity on `[lo, hi]`. -/
theorem widthGuard_of_endpoints {lo hi : ℕ} (bank : P1_7.Bank) (r h : ℕ)
    (hlo : lo ≤ h) (hhi : h ≤ hi)
    (hcheck : bank.shape.B * (131071 - lo) < bank.shape.m * 179516 - 2 * hi * r) :
    _root_.Lower6960.HelperSource.WidthGuard bank 179516 h r := by
  unfold _root_.Lower6960.HelperSource.WidthGuard _root_.Lower6960.HelperSource.cutoffCount
  have h1 : bank.shape.B * (131071 - h) ≤ bank.shape.B * (131071 - lo) :=
    Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hlo _)
  have h2 : 2 * h * r ≤ 2 * hi * r :=
    Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 hhi)
  have h3 : bank.shape.m * 179516 - 2 * hi * r ≤ bank.shape.m * 179516 - 2 * h * r :=
    Nat.sub_le_sub_left h2 _
  exact (h1.trans_lt hcheck).trans_le h3

/-- Self-contained `TerminalBanks.Pass` cover piece for a mark subset `T ⊆ Γ` against envelope `env`. -/
structure NormalPiece {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (env : Shape) (T : Finset K) (fee eCap vCap : ℕ) where
  paid : Finset K
  surfaces : Finset Surface
  src : Finset (Ideal Ambient)
  paid_le : paid.card ≤ fee
  active : ∀ J ∈ src, Active J
  mass0 : mass src 0 ≤ eCap
  mass1 : mass src 1 ≤ vCap
  geo : ∀ q ∈ surfaces, Parent q
  terminal : ∀ q ∈ surfaces, TerminalBanks.Pass Crt (word M) 179516 env q
  origin : ∀ q ∈ surfaces, ∃ J ∈ src, q.asIdeal = J.comap toJet
  cover : ∀ γ ∈ T, γ ∈ paid ∨ ∃ q ∈ surfaces, OnSurface F q γ

namespace NormalPiece

def empty {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D) (env : Shape) :
    NormalPiece F Crt env ∅ 0 0 0 where
  paid := ∅
  surfaces := ∅
  src := ∅
  paid_le := by simp
  active := by simp
  mass0 := by simp [mass]
  mass1 := by simp [mass]
  geo := by simp
  terminal := by simp
  origin := by simp
  cover := by simp

def ofCard {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D) (env : Shape)
    {T : Finset K} {cap : ℕ} (hcard : T.card ≤ cap) :
    NormalPiece F Crt env T cap 0 0 where
  paid := T
  surfaces := ∅
  src := ∅
  paid_le := hcard
  active := by simp
  mass0 := by simp [mass]
  mass1 := by simp [mass]
  geo := by simp
  terminal := by simp
  origin := by simp
  cover := fun _ hγ => Or.inl hγ

def mono {u del} {M : Model u del} {Γ : Finset K} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {env : Shape}
    {T T' : Finset K} {fee eCap vCap fee' eCap' vCap' : ℕ}
    (P : NormalPiece F Crt env T fee eCap vCap)
    (hsub : T' ⊆ T) (hf : fee ≤ fee') (he : eCap ≤ eCap') (hv : vCap ≤ vCap') :
    NormalPiece F Crt env T' fee' eCap' vCap' where
  paid := P.paid
  surfaces := P.surfaces
  src := P.src
  paid_le := P.paid_le.trans hf
  active := P.active
  mass0 := P.mass0.trans he
  mass1 := P.mass1.trans hv
  geo := P.geo
  terminal := P.terminal
  origin := P.origin
  cover := fun γ hγ => P.cover γ (hsub hγ)

def union {u del} {M : Model u del} {Γ : Finset K} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {env : Shape}
    {T₁ T₂ : Finset K} {f₁ e₁ v₁ f₂ e₂ v₂ : ℕ}
    (P₁ : NormalPiece F Crt env T₁ f₁ e₁ v₁) (P₂ : NormalPiece F Crt env T₂ f₂ e₂ v₂) :
    NormalPiece F Crt env (T₁ ∪ T₂) (f₁ + f₂) (e₁ + e₂) (v₁ + v₂) where
  paid := P₁.paid ∪ P₂.paid
  surfaces := P₁.surfaces ∪ P₂.surfaces
  src := P₁.src ∪ P₂.src
  paid_le := (card_union_le _ _).trans (Nat.add_le_add P₁.paid_le P₂.paid_le)
  active := fun J hJ => (mem_union.mp hJ).elim (P₁.active J) (P₂.active J)
  mass0 := (sum_union_le (fun I => sectionDegree I 0) P₁.src P₂.src).trans
    (Nat.add_le_add P₁.mass0 P₂.mass0)
  mass1 := (sum_union_le (fun I => sectionDegree I 1) P₁.src P₂.src).trans
    (Nat.add_le_add P₁.mass1 P₂.mass1)
  geo := fun q hq => (mem_union.mp hq).elim (P₁.geo q) (P₂.geo q)
  terminal := fun q hq => (mem_union.mp hq).elim (P₁.terminal q) (P₂.terminal q)
  origin := fun q hq => (mem_union.mp hq).elim
    (fun h => let ⟨J, hJ, ho⟩ := P₁.origin q h; ⟨J, mem_union_left _ hJ, ho⟩)
    (fun h => let ⟨J, hJ, ho⟩ := P₂.origin q h; ⟨J, mem_union_right _ hJ, ho⟩)
  cover := fun γ hγ => (mem_union.mp hγ).elim
    (fun h => (P₁.cover γ h).elim (fun hp => Or.inl (mem_union_left _ hp))
      (fun ⟨q, hq, hon⟩ => Or.inr ⟨q, mem_union_left _ hq, hon⟩))
    (fun h => (P₂.cover γ h).elim (fun hp => Or.inl (mem_union_right _ hp))
      (fun ⟨q, hq, hon⟩ => Or.inr ⟨q, mem_union_right _ hq, hon⟩))

end NormalPiece

/-- Terminal normal shape sequence using arbitrary envelope `env : Shape` at the final step. -/
def normalShapeEnv (env : Shape) (plan : RPlan) (i : ℕ) : Shape :=
  if i + 1 < plan.count then plan.cutShape i else env

private theorem book_normal_env {env : Shape} (henvJB : env.J ≤ env.B)
    {u del} {M : Model u del} {Γ : Finset K} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {G : Jet} {plan : RPlan}
    (R : Research6970.Height2313.Lower6960.Prefix6969Rescue.Run F Crt G plan)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ)) :
    let term := (R.live (plan.count - 1)).filter (TerminalPass env Crt (word M))
    ∃ B : Research6970.Height2313.Lower6960.Prefix6969Rescue.Book R,
      B.steps = plan.count ∧ B.final = term ∧
      B.shape = normalShapeEnv env plan ∧ B.capacity = plan.history := by
  intro term
  let lost := R.live (plan.count - 1) \ term
  have oneCut (J : Ideal Ambient) (mem : J ∈ lost) :
      ∃ C : K1_14_2_2.CutCover,
        (∀ fee, C.cost fee ≤ K1_14_2_2.dot (K1_14_2_2.weight env fee) (sectionDegree J)) ∧
        ∀ γ ∈ Γ, Far6969RescueGeometry.OnMark F J γ →
          γ ∈ C.direct ∨ ∃ Q ∈ C.curves, Far6969RescueGeometry.OnMark F Q γ := by
    obtain ⟨present, absent⟩ := mem_sdiff.mp mem
    have hfail : ¬ TerminalPass env Crt (word M) J :=
      fun pass => absent (mem_filter.mpr ⟨present, pass⟩)
    obtain ⟨s, P, multiplicity, inside, cap, avoids⟩ := terminal_failure Crt (word M) hfail
    have zero (γ : K) (hit : γ ∈ Γ) : jetAt P (M.label γ) (F.scalar γ) = 0 := by
      apply Far6969RescueGeometry.zero_of_contact (r := 0)
      apply Far6969RescueGeometry.contact_at_mark F Crt noPole residues inside _ γ hit
      simpa only [Nat.mul_zero, Nat.add_zero] using
        Nat.sub_lt (Nat.mul_pos multiplicity (by decide : 0 < 179516)) (by decide : 0 < 1)
    exact Far6969RescueGeometry.proper_cut F _ henvJB (R.parent_geom present).1 cap avoids zero
  let C (J : Ideal Ambient) : K1_14_2_2.CutCover :=
    if mem : J ∈ lost then Classical.choose (oneCut J mem) else K1_14_2_2.emptyCut
  have spec (J : Ideal Ambient) (mem : J ∈ lost) :
      (∀ fee, (C J).cost fee ≤ K1_14_2_2.dot (K1_14_2_2.weight env fee) (sectionDegree J)) ∧
        ∀ γ ∈ Γ, Far6969RescueGeometry.OnMark F J γ →
          γ ∈ (C J).direct ∨ ∃ Q ∈ (C J).curves, Far6969RescueGeometry.OnMark F Q γ := by
    simpa only [C, dite_eq_left mem] using Classical.choose_spec (oneCut J mem)
  let Cₜ := K1_14_2_2.joinCuts lost C
  have cₜ : ∀ fee, Cₜ.cost fee ≤
      K1_14_2_2.dot (K1_14_2_2.weight env fee) (mass lost) := fun fee =>
    (K1_14_2_2.joinCuts_cost _ _ _).trans
      ((sum_le_sum fun J mem => (spec J mem).1 fee).trans_eq (K1_14_2_2.sum_dot _ _))
  have hₜ : ∀ γ ∈ Γ, (∃ J ∈ lost, Far6969RescueGeometry.OnMark F J γ) →
      γ ∈ Cₜ.direct ∨ ∃ J ∈ Cₜ.curves, Far6969RescueGeometry.OnMark F J γ := by
    rintro γ hγ ⟨J, mem, on⟩
    rcases (spec J mem).2 γ hγ on with point | ⟨Q, hQ, hmark⟩
    · exact Or.inl (mem_biUnion.mpr ⟨J, mem, point⟩)
    · exact Or.inr ⟨Q, mem_biUnion.mpr ⟨J, mem, hQ⟩, hmark⟩
  let live (i : ℕ) := if i < plan.count then R.live i else term
  let shape := normalShapeEnv env plan
  have step (i : ℕ) (hi : i < plan.count) : live (i + 1) ⊆ live i := by
    by_cases next : i + 1 < plan.count
    · simpa only [live, ite_eq_left hi, ite_eq_left next] using R.next_sub i
    · have eq : i = plan.count - 1 := by omega
      have old : live i = R.live (plan.count - 1) := by rw [show live i = R.live i from ite_eq_left hi, eq]
      have new : live (i + 1) = term := by simp only [live, ite_eq_right next]
      rw [old, new]
      exact filter_subset _ _
  have pick (i : ℕ) : ∃ C' : K1_14_2_2.CutCover, i < plan.count →
      (∀ fee, C'.cost fee ≤ K1_14_2_2.dot (K1_14_2_2.weight (shape i) fee) (mass (live i \ live (i + 1)))) ∧
      ∀ γ ∈ Γ, (∃ J ∈ live i \ live (i + 1), Far6969RescueGeometry.OnMark F J γ) →
        γ ∈ C'.direct ∨ ∃ J ∈ C'.curves, Far6969RescueGeometry.OnMark F J γ := by
    by_cases hn : i < plan.count
    · by_cases next : i + 1 < plan.count
      · obtain ⟨Ci, ci, hCi⟩ := R.cut_cover next
        exact ⟨Ci, fun _ => by simpa only [shape, normalShapeEnv, live, ite_eq_left hn, ite_eq_left next,
          Research6970.Height2313.Lower6960.Prefix6969Rescue.Run.lost] using And.intro ci hCi⟩
      · have eq : i = plan.count - 1 := by omega
        have old : live i = R.live (plan.count - 1) := by rw [show live i = R.live i from ite_eq_left hn, eq]
        have new : live (i + 1) = term := by simp only [live, ite_eq_right next]
        have last : shape i = env := by simp only [shape, normalShapeEnv, ite_eq_right next]
        exact ⟨Cₜ, fun _ => by simpa only [last, old, new] using And.intro cₜ hₜ⟩
    · exact ⟨K1_14_2_2.emptyCut, fun h => (hn h).elim⟩
  choose Cs valid using pick
  have initialCap (i : ℕ) (hi : i < plan.count) (k : Fin 4) :
      P1_7_4.massQ (live i) k ≤ (plan.initialCap k : ℚ) := by
    simp only [live, ite_eq_left hi]
    have sub : R.live i ⊆ R.initial.rankExit ∪ R.initial.parents := by
      rw [← R.start]
      exact (R.antitone (Nat.zero_le _)).trans subset_union_right
    exact (Nat.cast_le (α := ℚ)).mpr ((K1_14_2_2.mass_mono sub k).trans (R.initial.fits k))
  refine ⟨⟨plan.count, live, shape, plan.history, ?_, step,
    fun i hi k => by simpa only [live, ite_eq_left hi] using R.live_mass i hi k,
    initialCap, Cs, fun i h => (valid i h).1, fun i h => (valid i h).2⟩, rfl, ?_, rfl, rfl⟩
  · simpa only [live, ite_eq_left plan.positive] using R.live_start
  · change live plan.count = term
    simp only [live, Nat.lt_irrefl, ite_false]

/-- Build a `NormalPiece` for `T(G)` against arbitrary envelope `env` on `Band.near` (`M.overhead ≤ 2619`). -/
theorem normal_piece_of_rows {env : Shape} (henvJB : env.J ≤ env.B)
    {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (plan : RPlan) (a s fee eStop vStop : ℕ) (τ scale : ℚ)
    (ha : 2 ≤ a) (hs : 0 < s) (hchar : (2 * a - 1) * s < p)
    (hshape : plan.primeShape =
      Research6970.Height2313.Lower6960.Prefix6969Rescue.graphShape a s)
    (ht0 : 0 ≤ τ) (ht1 : τ ≤ 1)
    (hrank : Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.rankB plan < p)
    (hfee : Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.eventFee
      plan plan.count (normalShapeEnv env plan) plan.history a s τ scale ≤ fee)
    (hcredit : ∀ k : Fin 4, (0 : ℚ) ≤
      Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.eventRunning
        plan plan.count (normalShapeEnv env plan) a s τ scale k)
    (heStop : plan.history (plan.count - 1) 0 < (eStop + 1 : ℚ))
    (hvStop : plan.history (plan.count - 1) 1 < (vStop + 1 : ℚ))
    (hi : M.overhead.toNat ≤ 2619)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (prime : Prime G) (slope : G.natDegree = 1)
    (hjd : jetDegree G ≤ a) (hsd : seedDegree G ≤ s)
    (wide : ∀ i : Fin plan.count,
      HelperSource.WidthGuard (plan.bank i) 179516 M.overhead.toNat (plan.reserve i))
    (rows : ∀ i : Fin plan.count,
      ∃ Q ∈ evaluated Crt (word M) (plan.bank i).shape (plan.cutoff M.overhead.toNat i), ¬ G ∣ Q) :
    Nonempty (NormalPiece F Crt env
      (Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)) fee eStop vStop) := by
  let T := Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)
  let FT : Family M T :=
    ⟨F.scalar, fun γ hγ => F.mark γ (mem_filter.mp hγ).1, F.distinct.mono (filter_subset _ _)⟩
  have hsubRes : ∀ γ ∈ T, MarkResidues D (M.label γ) (FT.scalar γ) :=
    fun γ hγ => residues γ (mem_filter.mp hγ).1
  have hroots : ∀ γ ∈ T, jetAt G (M.label γ) (FT.scalar γ) = 0 :=
    fun γ hγ => (mem_filter.mp hγ).2
  have geomCaps : RowCaps G (Research6970.Height2313.Lower6960.Prefix6969Rescue.graphShape a s) :=
    graphShape_caps slope hjd hsd
  have planCaps : RowCaps G plan.primeShape := hshape.symm ▸ geomCaps
  obtain ⟨R⟩ := run_of_rows FT Crt plan noPole hsubRes prime.irreducible planCaps wide rows
  have hiNear : M.overhead.toNat ≤ Research6970.Height2313.Lower6960.Prefix6969Main.Band.near.last :=
    hi.trans (by decide)
  obtain ⟨B, hsteps, hfinal, hbshape, hbcap⟩ := book_normal_env henvJB R noPole hsubRes
  obtain ⟨surfaces, geom, marked⟩ :=
    Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.Book.surfaces B
  have hpaid : (Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.paid B).card ≤ fee := by
    have hc := (Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.paid_count B
      ha hs prime slope geomCaps hchar hiNear hroots ht0 ht1 hrank (fun _ => 0)
      (fun k => by
        rw [Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.eventRunning_eq B a s τ scale,
            hsteps, hbshape]
        simpa using hcredit k)).trans (by
      show Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.eventFee
        plan B.steps B.shape B.capacity a s τ scale ≤ fee
      rwa [hsteps, hbshape, hbcap])
    change (Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.paid B).card +
      (∑ k : Fin 4, 0 * mass B.final k) ≤ fee at hc
    simpa only [zero_mul, Finset.sum_const_zero, Nat.add_zero] using hc
  have hm0 : mass B.final 0 ≤ eStop := by
    have hsub : B.final ⊆ R.live (plan.count - 1) := by rw [hfinal]; exact filter_subset _ _
    have hm : (mass B.final 0 : ℚ) ≤ plan.history (plan.count - 1) 0 :=
      ((Nat.cast_le (α := ℚ)).mpr (K1_14_2_2.mass_mono hsub 0)).trans
        (R.live_mass (plan.count - 1) (Nat.sub_lt plan.positive (by decide)) 0)
    have hlt : (mass B.final 0 : ℚ) < ((eStop + 1 : ℕ) : ℚ) := by
      have := hm.trans_lt heStop; push_cast; exact this
    have hn : mass B.final 0 < eStop + 1 := by exact_mod_cast hlt
    omega
  have hm1 : mass B.final 1 ≤ vStop := by
    have hsub : B.final ⊆ R.live (plan.count - 1) := by rw [hfinal]; exact filter_subset _ _
    have hm : (mass B.final 1 : ℚ) ≤ plan.history (plan.count - 1) 1 :=
      ((Nat.cast_le (α := ℚ)).mpr (K1_14_2_2.mass_mono hsub 1)).trans
        (R.live_mass (plan.count - 1) (Nat.sub_lt plan.positive (by decide)) 1)
    have hlt : (mass B.final 1 : ℚ) < ((vStop + 1 : ℕ) : ℚ) := by
      have := hm.trans_lt hvStop; push_cast; exact this
    have hn : mass B.final 1 < vStop + 1 := by exact_mod_cast hlt
    omega
  refine ⟨⟨Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.paid B, surfaces, B.final,
    hpaid,
    fun J hJ => (R.parent_geom (Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.Book.final_initial B hJ)).1,
    hm0, hm1,
    fun q hq => (geom q hq).1,
    fun q hq => by
      obtain ⟨_, J, hJ, horg⟩ := geom q hq
      have hterm : J ∈ (R.live (plan.count - 1)).filter (TerminalPass env Crt (word M)) :=
        hfinal ▸ hJ
      intro s hs P hP
      rw [horg]
      exact (mem_filter.mp hterm).2 s hs P hP,
    fun q hq => let ⟨_, J, hJ, horg⟩ := geom q hq; ⟨J, hJ, horg⟩,
    fun γ hγ => by
      rcases Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.paid_cover B hγ (hroots γ hγ) with hp | ⟨J, hJ, hon⟩
      · exact Or.inl hp
      · exact Or.inr (marked γ hγ ⟨J, hJ, hon⟩)⟩⟩

theorem run_of_marked {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D) (plan : RPlan)
    {G : Jet} (irr : Irreducible G) (capsG : RowCaps G plan.primeShape)

    (rows : ∀ i : Fin plan.count, ∃ Q : Jet, ¬ G ∣ Q ∧ RowCaps Q (plan.bank i).shape ∧
      ∀ γ ∈ Γ, Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (plan.reserve i + 1) Q) :
    Nonempty (Research6970.Height2313.Lower6960.Prefix6969Rescue.Run F Crt G plan) := by
  choose Q avoid caps contact using rows
  obtain ⟨ini⟩ := Research6970.Height2313.Lower6960.Prefix6969Rescue.initial_cover F irr
    (avoid plan.first) capsG (caps plan.first) (fun γ hγ => zero_of_contact (contact plan.first γ hγ))
  obtain ⟨kept, start, intro_pass, anti, passed, cap, cut⟩ :=
    Research6970.Height2313.Lower6960.Prefix6969Rescue.history_from_initial irr capsG Q ini avoid caps contact
  exact ⟨⟨Q, caps, avoid, ini, kept, start, intro_pass, anti, passed, cap, cut⟩⟩


theorem constant_row {u del} {M : Model u del} {Γ T : Finset K} (F : Family M Γ)
    {G : Jet} (slope : G.natDegree = 1) {H : K1_14.Equation} (hn : H ≠ 0)
    {a : Shape} (hb : H.natDegree ≤ a.B) (hu : ∀ i, (H.coeff i).totalDegree ≤ a.U)
    (mark : ∀ γ ∈ T, K1_14.atMark H (M.label γ) (F.scalar γ) = 0) :
    ∃ Q : Jet, ¬ G ∣ Q ∧ RowCaps Q a ∧ ∀ γ ∈ T,
      Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) 1 Q := by
  refine ⟨Polynomial.C H,?_,?_,?_⟩
  · intro h
    have h1 := Polynomial.natDegree_le_of_dvd h (Polynomial.C_ne_zero.mpr hn)
    rw [slope, Polynomial.natDegree_C] at h1
    omega
  · intro j i nz
    by_cases hz : j = 0
    · subst j
      rw [Polynomial.coeff_C_zero] at nz ⊢
      exact ⟨by simpa using (Polynomial.le_natDegree_of_ne_zero nz).trans hb,
        Nat.zero_le _, hu i⟩
    · simp [Polynomial.coeff_C,hz] at nz
  · intro γ hγ l hl
    have he : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    change toJet (Polynomial.C H) ∈ RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))
    rw [RingHom.mem_ker, K1_14_2.eval_toJet, K1_14.jetAt, Polynomial.eval₂_C]
    exact mark γ hγ

theorem normal_piece_of_marked {env : Shape} (henvJB : env.J ≤ env.B)
    {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (plan : RPlan) (a s fee eStop vStop : ℕ) (τ scale : ℚ)
    (ha : 2 ≤ a) (hs : 0 < s) (hchar : (2 * a - 1) * s < p)
    (hshape : plan.primeShape =
      Research6970.Height2313.Lower6960.Prefix6969Rescue.graphShape a s)
    (ht0 : 0 ≤ τ) (ht1 : τ ≤ 1)
    (hrank : Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.rankB plan < p)
    (hfee : Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.eventFee
      plan plan.count (normalShapeEnv env plan) plan.history a s τ scale ≤ fee)
    (hcredit : ∀ k : Fin 4, (0 : ℚ) ≤
      Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.eventRunning
        plan plan.count (normalShapeEnv env plan) a s τ scale k)
    (heStop : plan.history (plan.count - 1) 0 < (eStop + 1 : ℚ))
    (hvStop : plan.history (plan.count - 1) 1 < (vStop + 1 : ℚ))
    (hi : M.overhead.toNat ≤ 2619)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (prime : Prime G) (slope : G.natDegree = 1)
    (hjd : jetDegree G ≤ a) (hsd : seedDegree G ≤ s)
    {T : Finset K} (sub : T ⊆ Γ) (roots : ∀ γ ∈ T, jetAt G (M.label γ) (F.scalar γ) = 0)
    (rows : ∀ i : Fin plan.count, ∃ Q : Jet, ¬ G ∣ Q ∧ RowCaps Q (plan.bank i).shape ∧
      ∀ γ ∈ T, Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (plan.reserve i + 1) Q) :
    Nonempty (NormalPiece F Crt env T fee eStop vStop) := by
  let FT : Family M T :=
    ⟨F.scalar, fun γ hγ => F.mark γ (sub hγ), F.distinct.mono sub⟩
  have hsubRes : ∀ γ ∈ T, MarkResidues D (M.label γ) (FT.scalar γ) :=
    fun γ hγ => residues γ (sub hγ)
  have hroots : ∀ γ ∈ T, jetAt G (M.label γ) (FT.scalar γ) = 0 := roots
  have geomCaps : RowCaps G (Research6970.Height2313.Lower6960.Prefix6969Rescue.graphShape a s) :=
    graphShape_caps slope hjd hsd
  have planCaps : RowCaps G plan.primeShape := hshape.symm ▸ geomCaps
  obtain ⟨R⟩ := run_of_marked FT Crt plan prime.irreducible planCaps rows
  have hiNear : M.overhead.toNat ≤ Research6970.Height2313.Lower6960.Prefix6969Main.Band.near.last :=
    hi.trans (by decide)
  obtain ⟨B, hsteps, hfinal, hbshape, hbcap⟩ := book_normal_env henvJB R noPole hsubRes
  obtain ⟨surfaces, geom, marked⟩ :=
    Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.Book.surfaces B
  have hpaid : (Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.paid B).card ≤ fee := by
    have hc := (Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.paid_count B
      ha hs prime slope geomCaps hchar hiNear hroots ht0 ht1 hrank (fun _ => 0)
      (fun k => by
        rw [Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.eventRunning_eq B a s τ scale,
            hsteps, hbshape]
        simpa using hcredit k)).trans (by
      show Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.eventFee
        plan B.steps B.shape B.capacity a s τ scale ≤ fee
      rwa [hsteps, hbshape, hbcap])
    change (Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.paid B).card +
      (∑ k : Fin 4, 0 * mass B.final k) ≤ fee at hc
    simpa only [zero_mul, Finset.sum_const_zero, Nat.add_zero] using hc
  have hm0 : mass B.final 0 ≤ eStop := by
    have hsub : B.final ⊆ R.live (plan.count - 1) := by rw [hfinal]; exact filter_subset _ _
    have hm : (mass B.final 0 : ℚ) ≤ plan.history (plan.count - 1) 0 :=
      ((Nat.cast_le (α := ℚ)).mpr (K1_14_2_2.mass_mono hsub 0)).trans
        (R.live_mass (plan.count - 1) (Nat.sub_lt plan.positive (by decide)) 0)
    have hlt : (mass B.final 0 : ℚ) < ((eStop + 1 : ℕ) : ℚ) := by
      have := hm.trans_lt heStop; push_cast; exact this
    have hn : mass B.final 0 < eStop + 1 := by exact_mod_cast hlt
    omega
  have hm1 : mass B.final 1 ≤ vStop := by
    have hsub : B.final ⊆ R.live (plan.count - 1) := by rw [hfinal]; exact filter_subset _ _
    have hm : (mass B.final 1 : ℚ) ≤ plan.history (plan.count - 1) 1 :=
      ((Nat.cast_le (α := ℚ)).mpr (K1_14_2_2.mass_mono hsub 1)).trans
        (R.live_mass (plan.count - 1) (Nat.sub_lt plan.positive (by decide)) 1)
    have hlt : (mass B.final 1 : ℚ) < ((vStop + 1 : ℕ) : ℚ) := by
      have := hm.trans_lt hvStop; push_cast; exact this
    have hn : mass B.final 1 < vStop + 1 := by exact_mod_cast hlt
    omega
  refine ⟨⟨Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.paid B, surfaces, B.final,
    hpaid,
    fun J hJ => (R.parent_geom (Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.Book.final_initial B hJ)).1,
    hm0, hm1,
    fun q hq => (geom q hq).1,
    fun q hq => by
      obtain ⟨_, J, hJ, horg⟩ := geom q hq
      have hterm : J ∈ (R.live (plan.count - 1)).filter (TerminalPass env Crt (word M)) :=
        hfinal ▸ hJ
      intro s hs P hP
      rw [horg]
      exact (mem_filter.mp hterm).2 s hs P hP,
    fun q hq => let ⟨_, J, hJ, horg⟩ := geom q hq; ⟨J, hJ, horg⟩,
    fun γ hγ => by
      rcases Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.paid_cover B hγ (hroots γ hγ) with hp | ⟨J, hJ, hon⟩
      · exact Or.inl hp
      · exact Or.inr (marked γ hγ ⟨J, hJ, hon⟩)⟩⟩


theorem normal_with_exception {u del} {M : Model u del} {Γ T S : Finset K} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {env : Shape}
    {fee e v extra total : ℕ}
    (p : Nonempty (NormalPiece F Crt env S fee e v)) (excluded : (T \ S).card ≤ extra)
    (budget : fee + extra ≤ total) :
    Nonempty (NormalPiece F Crt env T total e v) := by
  obtain ⟨x⟩ := p
  have sub : T ⊆ S ∪ (T \ S) := by
    intro γ h
    by_cases hz : γ ∈ S
    · exact Finset.mem_union_left _ hz
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h,hz⟩)
  exact ⟨(x.union (NormalPiece.ofCard F Crt env excluded)).mono sub budget (by simp) (by simp)⟩

#print axioms constant_row
#print axioms normal_piece_of_marked
#print axioms normal_with_exception

end
end Koala6978.Band78.RescueCore
