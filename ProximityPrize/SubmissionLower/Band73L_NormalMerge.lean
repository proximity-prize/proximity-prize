import ProximityPrize.SubmissionLower.Band73L_WideShrink
import ProximityPrize.SubmissionLower.Band73L_RescueCore

namespace LowBand

set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

/-!
# Composable `NormalPiece` & Unified `Packet` Merger (`Band2283_NormalMerge`)

Unifies:
- unit exceptions `(0, 0, 0)`,
- pure cardinality bounds (`affineFee`, `LowWeight`, `Order2Tail`) `(cap, 0, 0)`,
- `Invoice.normal_event` rescue pieces (`SurfacePass`, `(fee, eStop, vStop)`),
and merges ANY finite union of them with ANY `WideShrink.Rows prof F Crt` directly into a single
`Koala6972.Band2283.Packet391k.Packet` with ZERO `graph_exit` quadratic blowup!
-/

namespace Koala6972.Band2283.NormalMerge
noncomputable section

open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 Research6966
open Koala6972.Band2283.WideShrink (Profile Rows)
open Koala6972.Band2283.RescueCore (RPlan graphShape_caps run_of_rows)
open K1 (I K p)
open K1_14 (L Shape Jet jetAt)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (RowCaps Active mass sum_union_le sectionDegree)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_3 (Surface Parent)
open Far6969RescueGeometry (Model Family word OnSurface)
open scoped Classical BigOperators

/-- A self-contained `SurfacePass` cover piece for a mark subset `T ⊆ Γ`, carrying explicit
`paid`, `surfaces`, and parent `src` bounds `(fee, eCap, vCap)`. -/
structure NormalPiece {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (T : Finset K) (fee eCap vCap : ℕ) where
  paid : Finset K
  surfaces : Finset Surface
  src : Finset (Ideal Ambient)
  paid_le : paid.card ≤ fee
  active : ∀ J ∈ src, Active J
  mass0 : mass src 0 ≤ eCap
  mass1 : mass src 1 ≤ vCap
  geo : ∀ q ∈ surfaces, Parent q
  terminal : ∀ q ∈ surfaces, Koala6972.Band2283.Wide.SurfacePass Crt (word M) q
  origin : ∀ q ∈ surfaces, ∃ J ∈ src, q.asIdeal = J.comap toJet
  cover : ∀ γ ∈ T, γ ∈ paid ∨ ∃ q ∈ surfaces, OnSurface F q γ

namespace NormalPiece

/-- Empty piece `(0, 0, 0)`. -/
def empty {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D) :
    NormalPiece F Crt ∅ 0 0 0 where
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

/-- Pure cardinality piece `(cap, 0, 0)` (e.g., `affineFee`, `LowWeight`, `Order2Tail`). -/
def ofCard {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    {T : Finset K} {cap : ℕ} (hcard : T.card ≤ cap) :
    NormalPiece F Crt T cap 0 0 where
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

/-- Subset restriction of a `NormalPiece`. -/
def mono {u del} {M : Model u del} {Γ : Finset K} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    {T T' : Finset K} {fee eCap vCap fee' eCap' vCap' : ℕ}
    (P : NormalPiece F Crt T fee eCap vCap)
    (hsub : T' ⊆ T) (hf : fee ≤ fee') (he : eCap ≤ eCap') (hv : vCap ≤ vCap') :
    NormalPiece F Crt T' fee' eCap' vCap' where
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

/-- Disjoint/overlapping union of two `NormalPiece`s (all 3 budgets add cleanly!). -/
def union {u del} {M : Model u del} {Γ : Finset K} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    {T₁ T₂ : Finset K} {f₁ e₁ v₁ f₂ e₂ v₂ : ℕ}
    (P₁ : NormalPiece F Crt T₁ f₁ e₁ v₁) (P₂ : NormalPiece F Crt T₂ f₂ e₂ v₂) :
    NormalPiece F Crt (T₁ ∪ T₂) (f₁ + f₂) (e₁ + e₂) (v₁ + v₂) where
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

/-- Build a `NormalPiece` for `T(G)` directly from `Invoice.normal_event` on ANY `RPlan`
and ANY `a ≥ 2, s ≥ 1` (`Band.near`, `M.overhead ≤ 2291`)! -/
theorem normal_piece_of_rows {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (plan : RPlan) (a s fee eStop vStop : ℕ) (τ scale : ℚ)
    (ha : 2 ≤ a) (hs : 0 < s) (hchar : (2 * a - 1) * s < p)
    (hshape : plan.primeShape =
      Research6970.Height2313.Lower6960.Prefix6969Rescue.graphShape a s)
    (ht0 : 0 ≤ τ) (ht1 : τ ≤ 1)
    (hrank : Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.rankB plan < p)
    (hfee : Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.eventFee
      plan plan.count plan.normalShape plan.history a s τ scale ≤ fee)
    (hcredit : ∀ k : Fin 4, (0 : ℚ) ≤
      Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.eventRunning
        plan plan.count plan.normalShape a s τ scale k)
    (heStop : plan.history (plan.count - 1) 0 < (eStop + 1 : ℚ))
    (hvStop : plan.history (plan.count - 1) 1 < (vStop + 1 : ℚ))
    (hi : M.overhead.toNat ≤ 2291)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (prime : Prime G) (slope : G.natDegree = 1)
    (hjd : jetDegree G ≤ a) (hsd : seedDegree G ≤ s)
    (wide : ∀ i : Fin plan.count,
      HelperSource.WidthGuard (plan.bank i) 179701 M.overhead.toNat (plan.reserve i))
    (rows : ∀ i : Fin plan.count,
      ∃ Q ∈ evaluated Crt (word M) (plan.bank i).shape (plan.cutoff M.overhead.toNat i), ¬ G ∣ Q) :
    Nonempty (NormalPiece F Crt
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
  have hiNear : M.overhead.toNat ≤ 2377 := hi.trans (by decide)
  obtain ⟨event⟩ := Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.normal_event
    R ha hs prime slope geomCaps hchar hiNear hroots ht0 ht1 hrank (fun _ => 0)
    noPole hsubRes hfee hcredit
  let B := event.book
  obtain ⟨surfaces, geom, marked⟩ :=
    Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.Book.surfaces B
  have hpaid : (Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.paid B).card ≤ fee := by
    have hc := event.count
    change (Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.paid B).card +
      (∑ k : Fin 4, 0 * mass B.final k) ≤ fee at hc
    simpa only [zero_mul, Finset.sum_const_zero, Nat.add_zero] using hc
  have hm0 : mass B.final 0 ≤ eStop := by
    have hm := Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.Run.mass_terminal R 0
    rw [← event.final] at hm
    have hlt : (mass B.final 0 : ℚ) < ((eStop + 1 : ℕ) : ℚ) := by
      have := hm.trans_lt heStop; push_cast; exact this
    have hn : mass B.final 0 < eStop + 1 := by exact_mod_cast hlt
    omega
  have hm1 : mass B.final 1 ≤ vStop := by
    have hm := Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.Run.mass_terminal R 1
    rw [← event.final] at hm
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
      have hterm : J ∈ R.terminal := event.final ▸ hJ
      intro s hs P hP
      rw [horg]
      exact (mem_filter.mp hterm).2 s
        ⟨hs.1, hs.2.1.trans (by decide), hs.2.2.1, hs.2.2.2.trans (by decide)⟩ P hP,
    fun q hq => let ⟨_, J, hJ, horg⟩ := geom q hq; ⟨J, hJ, horg⟩,
    fun γ hγ => by
      rcases event.cover γ hγ with hp | ⟨J, hJ, hon⟩
      · exact Or.inl hp
      · have hJ' : J ∈ B.final := event.final.symm ▸ hJ
        exact Or.inr (marked γ hγ ⟨J, hJ', hon⟩)⟩⟩

/-- **Master `WideShrink` + `NormalPiece` Merger**: combines ANY `WideShrink.Rows prof F Crt`
with ANY `NormalPiece` covering the helper zero-locus `Γ \ R.marks` directly into ONE
`Koala6972.Band2283.Packet391k.Packet`! -/
theorem packet_of_profile_and_piece {prof : Profile} {u del} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : Rows prof F Crt) (hi : M.overhead.toNat ≤ 2291)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {feeP eP vP : ℕ}
    (P : NormalPiece F Crt
      (Γ.filter (fun γ => ∃ k : Fin 5,
        jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0)) feeP eP vP) :
    Nonempty (Koala6972.Band2283.Packet391k.Packet F Crt
      (prof.prefixCap + feeP + prof.retainedCredit 0 * eP +
        (prof.retainedCredit 1 + prof.retainedCredit 2) * vP)
      (prof.retainedCredit 0) (prof.retainedCredit 1 + prof.retainedCredit 2)
      (prof.degCap + eP) (prof.widCap + vP)) := by
  obtain ⟨J, C, A, count, ms, mg, mo, covered⟩ := R.main_prefix (hi.trans (by decide)) noPole residues
  let allSurf := A ∪ P.surfaces
  let allSrc := J.final ∪ P.src
  have hgeo : ∀ q ∈ allSurf, Parent q := fun q hq =>
    (mem_union.mp hq).elim (fun h => (mg q h).1) (P.geo q)
  have hterm : ∀ q ∈ allSurf, Koala6972.Band2283.Wide.SurfacePass Crt (word M) q := fun q hq =>
    (mem_union.mp hq).elim (fun h => (mg q h).2) (P.terminal q)
  have hact : ∀ I ∈ allSrc, Active I := fun I hI =>
    (mem_union.mp hI).elim (fun h => (J.kept_geom (mem_filter.mp h).1).1) (P.active I)
  have horg : ∀ q ∈ allSurf, ∃ I ∈ allSrc, q.asIdeal = I.comap toJet := fun q hq =>
    (mem_union.mp hq).elim
      (fun h => let ⟨I, hI, ho⟩ := mo q h; ⟨I, mem_union_left _ hI, ho⟩)
      (fun h => let ⟨I, hI, ho⟩ := P.origin q h; ⟨I, mem_union_right _ hI, ho⟩)
  obtain ⟨f, project⟩ := JointProjection.exists_product allSurf hgeo
  have measures := JointProjection.measures project allSrc hact horg
  have mdMain : mass J.final 0 ≤ prof.degCap := by
    have hq : (mass J.final 0 : ℚ) < ((prof.degCap + 1 : ℕ) : ℚ) := by
      have := (ms 0).trans_lt R.valid.deg_bound; push_cast; exact this
    have hn : mass J.final 0 < prof.degCap + 1 := by exact_mod_cast hq
    omega
  have mvMain : mass J.final 1 ≤ prof.widCap := by
    have hq : (mass J.final 1 : ℚ) < ((prof.widCap + 1 : ℕ) : ℚ) := by
      have := (ms 1).trans_lt R.valid.wid_bound; push_cast; exact this
    have hn : mass J.final 1 < prof.widCap + 1 := by exact_mod_cast hq
    omega
  have hm0_union : mass allSrc 0 ≤ mass J.final 0 + mass P.src 0 :=
    sum_union_le (fun I => sectionDegree I 0) J.final P.src
  have hm1_union : mass allSrc 1 ≤ mass J.final 1 + mass P.src 1 :=
    sum_union_le (fun I => sectionDegree I 1) J.final P.src
  have hmixMain : mass J.final 1 ≤ mass J.final 2 :=
    _root_.Research6969.MixedSectionCredit.mass_le _
      (fun I hI => (J.kept_geom (mem_filter.mp hI).1).1)
  have hretMain : prof.retainedCredit 0 * mass J.final 0 +
      (prof.retainedCredit 1 + prof.retainedCredit 2) * mass J.final 1 ≤
        prof.retainedCharge J.final := by
    unfold Profile.retainedCharge
    simp only [Fin.sum_univ_four]
    have h2 := Nat.mul_le_mul_left (prof.retainedCredit 2) hmixMain
    have hadd : (prof.retainedCredit 1 + prof.retainedCredit 2) * mass J.final 1 =
        prof.retainedCredit 1 * mass J.final 1 + prof.retainedCredit 2 * mass J.final 1 :=
      Nat.add_mul ..
    omega
  have hdeg_f : f.natDegree ≤ mass J.final 0 + mass P.src 0 := measures.1.trans hm0_union
  have hwid_f : K1_14_4.seedDegree f ≤ mass J.final 1 + mass P.src 1 := measures.2.trans hm1_union
  have hord_le : prof.retainedCredit 0 * f.natDegree ≤
      prof.retainedCredit 0 * mass J.final 0 + prof.retainedCredit 0 * eP := by
    have h1 := Nat.mul_le_mul_left (prof.retainedCredit 0) (hdeg_f.trans (Nat.add_le_add_left P.mass0 _))
    rw [Nat.mul_add] at h1; exact h1
  have hseed_le : (prof.retainedCredit 1 + prof.retainedCredit 2) * K1_14_4.seedDegree f ≤
      (prof.retainedCredit 1 + prof.retainedCredit 2) * mass J.final 1 +
      (prof.retainedCredit 1 + prof.retainedCredit 2) * vP := by
    have h1 := Nat.mul_le_mul_left (prof.retainedCredit 1 + prof.retainedCredit 2)
      (hwid_f.trans (Nat.add_le_add_left P.mass1 _))
    rw [Nat.mul_add] at h1; exact h1
  have hpaid_union := card_union_le C.paid P.paid
  have hPpaid := P.paid_le
  have hPm0 := P.mass0
  have hPm1 := P.mass1
  refine ⟨⟨C.paid ∪ P.paid, allSurf, f, project, hgeo, hterm,
    hdeg_f.trans (Nat.add_le_add mdMain hPm0),
    hwid_f.trans (Nat.add_le_add mvMain hPm1),
    by omega,
    ?_⟩⟩
  intro γ mem
  by_cases hall : ∀ k : Fin 5, jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) ≠ 0
  · rcases covered γ (mem_filter.mpr ⟨mem, hall⟩) with paid | ⟨q, hq, hon⟩
    · exact Or.inl (mem_union_left _ paid)
    · exact Or.inr ⟨q, mem_union_left _ hq, hon⟩
  · push Not at hall
    rcases P.cover γ (mem_filter.mpr ⟨mem, hall⟩) with paid | ⟨q, hq, hon⟩
    · exact Or.inl (mem_union_right _ paid)
    · exact Or.inr ⟨q, mem_union_right _ hq, hon⟩

end
end Koala6972.Band2283.NormalMerge

end LowBand
