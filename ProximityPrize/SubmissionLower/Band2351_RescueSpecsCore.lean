import ProximityPrize.SubmissionLower.Band2351_WideShrink
import ProximityPrize.SubmissionLower.Band2351_RescueCore

section Merged_Band2351_NormalMerge

set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

/-!
# Composable `NormalPiece` & Unified `Packet` Merger (`Band2351_NormalMerge`)

Unifies:
- unit exceptions `(0, 0, 0)`,
- pure cardinality bounds (`affineFee`, `LowWeight`, `Order2Tail`) `(cap, 0, 0)`,
- `Invoice.normal_event` rescue pieces (`SurfacePass`, `(fee, eStop, vStop)`),
and merges ANY finite union of them with ANY `WideShrink.Rows prof F Crt` directly into a single
`Koala6976.Band2351.Packet530k.Packet` with ZERO `graph_exit` quadratic blowup!
-/

namespace Koala6976.Band2351.NormalMerge
open B2351
noncomputable section

open Finset Polynomial
open _root_.Lower6960 B2351.Lower6960 B2351.Research6969 Research6966
open Koala6976.Band2351.WideShrink (Profile Rows)
open Koala6976.Band2351.RescueCore (RPlan graphShape_caps run_of_rows)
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
  terminal : ∀ q ∈ surfaces, Koala6976.Band2351.Wide.SurfacePass Crt (word M) q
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
and ANY `a ≥ 2, s ≥ 1` (`Band.near`, `M.overhead ≤ 2428`)! -/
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
    (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (prime : Prime G) (slope : G.natDegree = 1)
    (hjd : jetDegree G ≤ a) (hsd : seedDegree G ≤ s)
    (wide : ∀ i : Fin plan.count,
      HelperSource.WidthGuard (plan.bank i) 179662 M.overhead.toNat (plan.reserve i))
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
  have hiNear : M.overhead.toNat ≤ 2428 := hi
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
`Koala6976.Band2351.Packet530k.Packet`! -/
theorem packet_of_profile_and_piece {prof : Profile} {u del} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : Rows prof F Crt) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {feeP eP vP : ℕ}
    (P : NormalPiece F Crt
      (Γ.filter (fun γ => ∃ k : Fin 5,
        jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0)) feeP eP vP) :
    Nonempty (Koala6976.Band2351.Packet530k.Packet F Crt
      (prof.prefixCap + feeP + prof.retainedCredit 0 * eP +
        (prof.retainedCredit 1 + prof.retainedCredit 2) * vP)
      (prof.retainedCredit 0) (prof.retainedCredit 1 + prof.retainedCredit 2)
      (prof.degCap + eP) (prof.widCap + vP)) := by
  obtain ⟨J, C, A, count, ms, mg, mo, covered⟩ := R.main_prefix (hi.trans (by decide)) noPole residues
  let allSurf := A ∪ P.surfaces
  let allSrc := J.final ∪ P.src
  have hgeo : ∀ q ∈ allSurf, Parent q := fun q hq =>
    (mem_union.mp hq).elim (fun h => (mg q h).1) (P.geo q)
  have hterm : ∀ q ∈ allSurf, Koala6976.Band2351.Wide.SurfacePass Crt (word M) q := fun q hq =>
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
    B2351.Research6969.MixedSectionCredit.mass_le _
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
end Koala6976.Band2351.NormalMerge

end Merged_Band2351_NormalMerge


set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

/-!
# Computable Rescue Certificate Verifier & 29-Book Unified Closer (`Band2351_RescueSpecs`)

1. **Computable `NormalSpec` & `EarlySpec`**: mirrors `Prefix6969Rescue.Invoice` in pure computable
   `Nat`/`Rat` arithmetic so batches of `NormalPiece` and `EarlyPrice` rescue certificates verify in
   milliseconds via `decide +kernel`, with ZERO per-certificate proof boilerplate.
2. **Unified 29-Book Closer (`count_of_fitsAnyBook`)**: dispatches any `(WideShrink.Rows prof, NormalPiece)`
   directly into whichever of the 29 verified books (`3` `OrdinaryClaim` + `14` `MergeBook` + `12`
   `MergeBookExtra`) satisfies `(degCap + eP ≤ mDeg, widCap + vP ≤ mWid, repricedFee ≤ book.fee)`.
-/

namespace Koala6976.Band2351.RescueSpecsCore
open B2351

open Finset Polynomial
open _root_.Lower6960 B2351.Lower6960 B2351.Research6969 Research6966
open K1 (I K p)
open K1_14 (L Shape Jet jetAt)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL poleProduct)
open K1_14_2_2 (weight)
open K1_14_2_2_4 (pairCap)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Far6969RescueGeometry (Model Family word beforeCuts)
open Koala6976.Band2351.WideShrink (Profile Rows reprice_packet)
open Koala6976.Band2351.NormalMerge (NormalPiece normal_piece_of_rows packet_of_profile_and_piece)
open Koala6976.Band2351.RescueCore (RPlan REarlyPrice earlyTotalCap rescue_card_of_rows widthGuard_of_endpoints)
open Research6970.Height2313.Lower6960.Prefix6969Rescue (graphShape)
open Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice
  (eventCut eventLossWeight eventRunning eventLossLimit eventFee rankB rankJ pivot rankWeight rankRound
   seedRate ordRate incidence)
open B2351.Research6970.Height2313.Lower6960.Prefix6969Main (Band)

/-! ### 1. Computable Mirror of `Prefix6969Rescue.Invoice` -/

abbrev nearLambda : ℚ := ((262144 : ℚ) / 179662) * 133499
abbrev nearMu : ℚ := (262144 - 133499 : ℚ) / (179662 - 133499 : ℚ)
abbrev nearInc : ℚ := 2 * (262144 : ℚ) * 133499 / 179662

private theorem nearLambda_eq : nearLambda = Band.lambda .near := by
  unfold nearLambda Band.lambda Band.last; decide +kernel
private theorem nearMu_eq : nearMu = Band.mu .near := by
  unfold nearMu Band.mu Band.last; decide +kernel
private theorem nearInc_eq : nearInc = incidence := by
  unfold nearInc incidence MarkedAdaptive.price Research6970.Height2313.Lower6960.Prefix6969Rates.endpointDegree
  decide +kernel

def fastSeedRate (u : ℕ) : ℕ := (2 * 262144 * 133499 * u + 179662 - 1) / 179662 + 4

def fastOrdRate (a : ℕ) : ℕ :=
  (2 * 262144 * 133499 * (a - 1) * (179662 - 133499) + (262144 - 133499) * 179662 +
    179662 * (179662 - 133499) - 1) / (179662 * (179662 - 133499)) + 4

private theorem fastSeedRate_eq {u : ℕ} (hu : u ≤ 56) : fastSeedRate u = seedRate u := by
  unfold seedRate; rw [← nearInc_eq]
  interval_cases u <;> decide +kernel

private theorem fastOrdRate_eq {a : ℕ} (ha2 : 2 ≤ a) (ha7 : a ≤ 7) : fastOrdRate a = ordRate a := by
  unfold ordRate; rw [← nearInc_eq]
  have hmu : Band.mu .near = nearMu := nearMu_eq.symm
  change fastOrdRate a = (nearInc * (a - 1 : ℕ) + Band.mu .near).ceil.toNat + 4
  rw [hmu]
  interval_cases a <;> decide +kernel

def fastDot (w m : Fin 4 → ℚ) : ℚ :=
  w 0 * m 0 + w 1 * m 1 + w 2 * m 2 + w 3 * m 3

private theorem fastDot_eq (w m : Fin 4 → ℚ) : fastDot w m = P1_7_4.dotQ w m := by
  unfold fastDot P1_7_4.dotQ
  simp only [Fin.sum_univ_four]

def fastSumN : ℕ → (ℕ → ℚ) → ℚ
  | 0, _ => 0
  | n + 1, f => fastSumN n f + f n

private theorem fastSumN_eq (n : ℕ) (f : ℕ → ℚ) :
    fastSumN n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [fastSumN]
  | succ k ih => rw [fastSumN, Finset.sum_range_succ, ih]

def fastRunning (v : ℕ → Fin 4 → ℚ) : ℕ → Fin 4 → ℚ
  | 0 => fun _ => 0
  | i + 1 => fun k => max (fastRunning v i k) (v i k)

private theorem fastRunning_eq (v : ℕ → Fin 4 → ℚ) (n : ℕ) :
    fastRunning v n = P1_7_4.running v n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    funext j
    simp only [fastRunning, P1_7_4.running, ih]

def fastWeightedBill (n : ℕ) (v cap : ℕ → Fin 4 → ℚ) : ℚ :=
  fastSumN n (fun i => fastDot (fun k => fastRunning v (i + 1) k - fastRunning v i k) (cap i))

private theorem fastWeightedBill_eq (n : ℕ) (v cap : ℕ → Fin 4 → ℚ) :
    fastWeightedBill n v cap = P1_7_4.weightedBill n v cap := by
  unfold fastWeightedBill P1_7_4.weightedBill
  rw [fastSumN_eq]
  apply Finset.sum_congr rfl; intro i _
  rw [← fastDot_eq]
  congr 1; funext k; simp only [fastRunning_eq]

def fastBeforeCuts (x : P1_7_4.Mass) (f : ℕ → P1_7_4.Mass) : ℕ → P1_7_4.Mass
  | 0 => x
  | i + 1 => f i

private theorem fastBeforeCuts_eq (x : P1_7_4.Mass) (f : ℕ → P1_7_4.Mass) :
    fastBeforeCuts x f = beforeCuts x f := by
  funext n; cases n <;> rfl

def stageBank (stages : List (P1_7.Bank × ℕ)) (i : ℕ) : P1_7.Bank :=
  (stages.getD i (stages.headD ⟨⟨⟨0,0,0,0⟩,0,0⟩,0⟩)).1

def stageRes (stages : List (P1_7.Bank × ℕ)) (i : ℕ) : ℕ :=
  (stages.getD i (stages.headD ⟨⟨⟨0,0,0,0⟩,0,0⟩,0⟩)).2

def fastInitCap (stages : List (P1_7.Bank × ℕ)) (a s : ℕ) : Fin 4 → ℕ :=
  pairCap (graphShape a s) (stageBank stages 0).shape

def fastHistory (stages : List (P1_7.Bank × ℕ)) (a s : ℕ) : ℕ → Fin 4 → ℚ
  | 0 => fun k => (fastInitCap stages a s k : ℚ)
  | i + 1 =>
    if i + 1 < stages.length then
      fun k => min (fastHistory stages a s i k)
        ((pairCap (graphShape a s) (stageBank stages (i + 1)).shape k : ℚ) /
          ((stageRes stages (i + 1) + 1 : ℕ) : ℚ))
    else fastHistory stages a s i

def fastCutShape (stages : List (P1_7.Bank × ℕ)) (i : ℕ) : Shape :=
  if i + 1 < stages.length then (stageBank stages (i + 1)).shape else ⟨0, 0, 0, 0⟩

def fastNormalShape (stages : List (P1_7.Bank × ℕ)) (i : ℕ) : Shape :=
  if i + 1 < stages.length then fastCutShape stages i else ⟨3000, 4184, 900, 530820⟩

def fastRankWeight (stages : List (P1_7.Bank × ℕ)) (a s : ℕ) (τ scale : ℚ) : Fin 4 → ℚ :=
  let rB : ℚ := (fastInitCap stages a s 2 + 2 : ℕ)
  let rJ : ℚ := (fastInitCap stages a s 1 + 1 : ℕ)
  let piv : ℚ := min (scale * rJ) (τ * rB)
  ![0, 4 * nearLambda * rB * τ + nearMu - 4 * nearLambda * piv,
    4 * nearLambda * rJ * (1 - τ) + rB, 0]

def fastRankRound (stages : List (P1_7.Bank × ℕ)) (a s : ℕ) (τ scale : ℚ) : ℚ :=
  let rB : ℚ := (fastInitCap stages a s 2 + 2 : ℕ)
  let rJ : ℚ := (fastInitCap stages a s 1 + 1 : ℕ)
  let piv : ℚ := min (scale * rJ) (τ * rB)
  let rw := fastRankWeight stages a s τ scale
  rw 1 + 2 * rw 2 + 2 * nearLambda * piv ^ 2 + 1

def fastEventCut (shape : ℕ → Shape) (fee : Fin 3) (i : ℕ) : Fin 4 → ℚ :=
  fun k => (weight (shape i) fee k : ℚ)

def fastEventLossWeight (shape : ℕ → Shape) (a s : ℕ) (i : ℕ) : Fin 4 → ℚ :=
  fun k => (fastSeedRate s : ℚ) * fastEventCut shape 0 i k +
    (fastOrdRate a : ℚ) * fastEventCut shape 1 i k

def fastEventRunning (stages : List (P1_7.Bank × ℕ)) (steps : ℕ) (shape : ℕ → Shape)
    (a s : ℕ) (τ scale : ℚ) : Fin 4 → ℚ :=
  fastRunning (fastBeforeCuts (fastRankWeight stages a s τ scale) (fastEventLossWeight shape a s))
    (steps + 1)

def fastEventLossLimit (stages : List (P1_7.Bank × ℕ)) (steps : ℕ) (shape : ℕ → Shape)
    (a s : ℕ) (τ scale : ℚ) : ℚ :=
  fastWeightedBill (steps + 1)
    (fastBeforeCuts (fastRankWeight stages a s τ scale) (fastEventLossWeight shape a s))
    (fastBeforeCuts (fun k => (fastInitCap stages a s k : ℚ)) (fastHistory stages a s)) +
  fastWeightedBill steps (fastEventCut shape 0) (fastHistory stages a s) +
  fastRankRound stages a s τ scale

def fastPtBill (stages : List (P1_7.Bank × ℕ)) (steps : ℕ) (shape : ℕ → Shape) (a s : ℕ) : ℚ :=
  fastWeightedBill steps (fastEventCut shape 2) (fun _ k => (fastInitCap stages a s k : ℚ))

def fastFixedTail (stages : List (P1_7.Bank × ℕ)) (a s : ℕ) : ℕ :=
  ((p + 1) * fastInitCap stages a s 2 + fastInitCap stages a s 3) +
    fastInitCap stages a s 0 + (2 * a - 1) * ((p + 1) * s)

/-! ### 2. Computable `NormalSpec` & `EarlySpec` Structures and Soundness -/


def stageValid (st : P1_7.Bank × ℕ) : Bool :=
  Nat.blt st.2 K1.p &&
  Nat.ble st.1.shape.J st.1.shape.B &&
  Nat.blt (Nat.mul st.1.shape.B 128700)
    (Nat.sub (Nat.mul st.1.shape.m 179662) (Nat.mul 4856 st.2))

def planHeaderOk (stages : List (P1_7.Bank × ℕ)) (a s : ℕ) : Bool :=
  let ic := fastInitCap stages a s
  Nat.blt 0 stages.length &&
  Nat.beq (stageRes stages 0) 0 &&
  stages.all stageValid &&
  Nat.ble 2 a && Nat.ble a 7 &&
  Nat.blt 0 s && Nat.ble s 56 &&
  Nat.blt (Nat.mul (Nat.sub (Nat.mul 2 a) 1) s) K1.p &&
  Nat.blt (ic 0) K1.p &&
  Nat.blt (ic 1) K1.p &&
  Nat.blt (ic 2) K1.p &&
  Nat.blt (ic 3) K1.p &&
  Nat.blt (Nat.add (ic 2) 2) K1.p

/-! ### 1b. Zero-`ℚ` Pure-`Nat` Single-Pass Accumulator Engine (`QPos`) -/

abbrev QPos := ℕ × ℕ

def qAdd (a b : QPos) : QPos :=
  cond (Nat.beq a.1 0) b
    (cond (Nat.beq b.1 0) a
      (cond (Nat.beq a.2 b.2) (Nat.add a.1 b.1, a.2)
        (Nat.add (Nat.mul a.1 b.2) (Nat.mul b.1 a.2), Nat.mul a.2 b.2)))

def qMulNat (k : ℕ) (a : QPos) : QPos :=
  cond (Nat.beq k 0 || Nat.beq a.1 0) (0, 1) (Nat.mul k a.1, a.2)

def qMul (a b : QPos) : QPos :=
  cond (Nat.beq a.1 0 || Nat.beq b.1 0) (0, 1) (Nat.mul a.1 b.1, Nat.mul a.2 b.2)

def qMin (a b : QPos) : QPos :=
  cond (Nat.ble (Nat.mul a.1 b.2) (Nat.mul b.1 a.2)) a b

def qStepAcc (rOld : QPos) (v : ℕ) (h acc : QPos) : QPos × QPos :=
  let vr := Nat.mul v rOld.2
  cond (Nat.ble vr rOld.1) (rOld, acc)
    ((v, 1), qAdd acc (qMul (Nat.sub vr rOld.1, rOld.2) h))

def nStepAcc (cOld w0 : ℕ) (h acc : QPos) : ℕ × QPos :=
  cond (Nat.ble w0 cOld) (cOld, acc) (w0, qAdd acc (qMulNat (Nat.sub w0 cOld) h))

def nMax (a b : ℕ) : ℕ := cond (Nat.ble a b) b a

structure SimState where
  h0 : QPos
  h1 : QPos
  h2 : QPos
  h3 : QPos
  r0 : QPos
  r1 : QPos
  r2 : QPos
  r3 : QPos
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  p0 : ℕ
  p1 : ℕ
  p2 : ℕ
  p3 : ℕ
  lossAcc : QPos

def simInit (i0 i1 i2 i3 τNum τDen scaleNum scaleDen : ℕ) : SimState :=
  let rB := Nat.add i2 2
  let rJ := Nat.add i1 1
  let Dp := Nat.mul scaleDen τDen
  let piv1 := Nat.mul (Nat.mul scaleNum rJ) τDen
  let piv2 := Nat.mul (Nat.mul τNum rB) scaleDen
  let pivN := cond (Nat.ble piv1 piv2) piv1 piv2
  let rw1 : QPos :=
    (Nat.add (Nat.mul 6462074348634112 (Nat.sub piv2 pivN)) (Nat.mul 23112617990 Dp),
     Nat.mul 8293736906 Dp)
  let rw2 : QPos :=
    (Nat.add (Nat.mul (Nat.mul 139983847424 rJ) (Nat.sub τDen τNum))
       (Nat.mul (Nat.mul rB 179662) τDen),
     Nat.mul 179662 τDen)
  let pivSq : QPos :=
    (Nat.add (Nat.mul 69991923712 (Nat.mul pivN pivN)) (Nat.mul 179662 (Nat.mul Dp Dp)),
     Nat.mul 179662 (Nat.mul Dp Dp))
  let rRound := qAdd (qAdd rw1 (qMulNat 2 rw2)) pivSq
  let bill0 := qAdd (qMulNat i1 rw1) (qMulNat i2 rw2)
  { h0 := (i0, 1), h1 := (i1, 1), h2 := (i2, 1), h3 := (i3, 1),
    r0 := (0, 1), r1 := rw1, r2 := rw2, r3 := (0, 1),
    c0 := 0, c1 := 0, c2 := 0, c3 := 0,
    p0 := 0, p1 := 0, p2 := 0, p3 := 0,
    lossAcc := qAdd bill0 rRound }

private def simStepWith (stages : List (P1_7.Bank × ℕ)) (a s i : ℕ) (sh : Shape)
    (st : SimState) (r0' r1' r2' r3' : QPos) (c0' c1' c2' c3' : ℕ) (acc' : QPos) : SimState :=
  let hasNext := Nat.blt (Nat.add i 1) stages.length
  let gsh := graphShape a s
  let nsh := (stageBank stages (Nat.add i 1)).shape
  let nd := Nat.add (stageRes stages (Nat.add i 1)) 1
  { h0 := cond hasNext (qMin st.h0 (pairCap gsh nsh 0, nd)) st.h0,
    h1 := cond hasNext (qMin st.h1 (pairCap gsh nsh 1, nd)) st.h1,
    h2 := cond hasNext (qMin st.h2 (pairCap gsh nsh 2, nd)) st.h2,
    h3 := cond hasNext (qMin st.h3 (pairCap gsh nsh 3, nd)) st.h3,
    r0 := r0', r1 := r1', r2 := r2', r3 := r3',
    c0 := c0', c1 := c1', c2 := c2', c3 := c3',
    p0 := nMax st.p0 (weight sh 2 0),
    p1 := nMax st.p1 (weight sh 2 1),
    p2 := nMax st.p2 (weight sh 2 2),
    p3 := nMax st.p3 (weight sh 2 3),
    lossAcc := acc' }

def simStepSh (stages : List (P1_7.Bank × ℕ)) (a s sr orr i : ℕ) (sh : Shape)
    (st : SimState) : SimState :=
  match qStepAcc st.r0 (Nat.add (Nat.mul sr (weight sh 0 0)) (Nat.mul orr (weight sh 1 0))) st.h0 st.lossAcc with
  | (r0', a1) => match qStepAcc st.r1 (Nat.add (Nat.mul sr (weight sh 0 1)) (Nat.mul orr (weight sh 1 1))) st.h1 a1 with
  | (r1', a2) => match qStepAcc st.r2 (Nat.add (Nat.mul sr (weight sh 0 2)) (Nat.mul orr (weight sh 1 2))) st.h2 a2 with
  | (r2', a3) => match qStepAcc st.r3 (Nat.add (Nat.mul sr (weight sh 0 3)) (Nat.mul orr (weight sh 1 3))) st.h3 a3 with
  | (r3', a4) => match nStepAcc st.c0 (weight sh 0 0) st.h0 a4 with
  | (c0', b1) => match nStepAcc st.c1 (weight sh 0 1) st.h1 b1 with
  | (c1', b2) => match nStepAcc st.c2 (weight sh 0 2) st.h2 b2 with
  | (c2', b3) => match nStepAcc st.c3 (weight sh 0 3) st.h3 b3 with
  | (c3', b4) => simStepWith stages a s i sh st r0' r1' r2' r3' c0' c1' c2' c3' b4

def simStep (stages : List (P1_7.Bank × ℕ)) (a s sr orr : ℕ) (isNormal : Bool)
    (i : ℕ) (st : SimState) : SimState :=
  simStepSh stages a s sr orr i
    (cond (Nat.blt (Nat.add i 1) stages.length)
      (stageBank stages (Nat.add i 1)).shape
      (cond isNormal ⟨3000, 4184, 900, 530820⟩ ⟨0, 0, 0, 0⟩)) st

def simRun (stages : List (P1_7.Bank × ℕ)) (a s sr orr : ℕ) (isNormal : Bool)
    (init : SimState) : ℕ → SimState
  | 0 => init
  | k + 1 => simStep stages a s sr orr isNormal k (simRun stages a s sr orr isNormal init k)

def simPtBill (i0 i1 i2 i3 : ℕ) (st : SimState) : ℕ :=
  Nat.add (Nat.add (Nat.add (Nat.mul st.p0 i0) (Nat.mul st.p1 i1))
    (Nat.mul st.p2 i2)) (Nat.mul st.p3 i3)

structure NormalSpec where
  stages : List (P1_7.Bank × ℕ)
  a : ℕ
  s : ℕ
  fee : ℕ
  lossCap : ℕ
  ptCap : ℕ
  eStop : ℕ
  vStop : ℕ
  τNum : ℕ
  τDen : ℕ
  scaleNum : ℕ
  scaleDen : ℕ

def NormalSpec.ok (sp : NormalSpec) : Bool :=
  let ic := fastInitCap sp.stages sp.a sp.s
  let i0 := ic 0; let i1 := ic 1; let i2 := ic 2; let i3 := ic 3
  let n := sp.stages.length
  let st := simRun sp.stages sp.a sp.s (fastSeedRate sp.s) (fastOrdRate sp.a) true
    (simInit i0 i1 i2 i3 sp.τNum sp.τDen sp.scaleNum sp.scaleDen) n
  planHeaderOk sp.stages sp.a sp.s &&
  Nat.blt 0 sp.τDen && Nat.ble sp.τNum sp.τDen && Nat.blt 0 sp.scaleDen &&
  Nat.ble st.lossAcc.1 (Nat.mul sp.lossCap st.lossAcc.2) &&
  Nat.ble (simPtBill i0 i1 i2 i3 st) sp.ptCap &&
  Nat.ble (Nat.add (Nat.add sp.lossCap sp.ptCap) (fastFixedTail sp.stages sp.a sp.s)) sp.fee &&
  Nat.blt st.h0.1 (Nat.mul (Nat.add sp.eStop 1) st.h0.2) &&
  Nat.blt st.h1.1 (Nat.mul (Nat.add sp.vStop 1) st.h1.2)

structure EarlySpec where
  stages : List (P1_7.Bank × ℕ)
  a : ℕ
  s : ℕ
  stop : ℕ
  fee : ℕ
  lossCap : ℕ
  ptCap : ℕ
  c0 : ℕ
  c1 : ℕ
  eStop : ℕ
  vStop : ℕ
  totalCap : ℕ
  τNum : ℕ
  τDen : ℕ
  scaleNum : ℕ
  scaleDen : ℕ

def EarlySpec.ok (sp : EarlySpec) : Bool :=
  let ic := fastInitCap sp.stages sp.a sp.s
  let i0 := ic 0; let i1 := ic 1; let i2 := ic 2; let i3 := ic 3
  let sr := fastSeedRate sp.s
  let orr := fastOrdRate sp.a
  let st := simRun sp.stages sp.a sp.s sr orr false
    (simInit i0 i1 i2 i3 sp.τNum sp.τDen sp.scaleNum sp.scaleDen) sp.stop
  planHeaderOk sp.stages sp.a sp.s &&
  Nat.blt sp.stop sp.stages.length &&
  Nat.blt 0 sp.τDen && Nat.ble sp.τNum sp.τDen && Nat.blt 0 sp.scaleDen &&
  Nat.ble st.lossAcc.1 (Nat.mul sp.lossCap st.lossAcc.2) &&
  Nat.ble (simPtBill i0 i1 i2 i3 st) sp.ptCap &&
  Nat.ble (Nat.add (Nat.add sp.lossCap sp.ptCap) (fastFixedTail sp.stages sp.a sp.s)) sp.fee &&
  Nat.ble (Nat.mul sp.c0 st.r0.2) st.r0.1 &&
  Nat.ble (Nat.mul sp.c1 st.r1.2) st.r1.1 &&
  Nat.blt st.h0.1 (Nat.mul (Nat.add sp.eStop 1) st.h0.2) &&
  Nat.blt st.h1.1 (Nat.mul (Nat.add sp.vStop 1) st.h1.2) &&
  let sw := Nat.add (Nat.div (Nat.sub (Nat.add (Nat.mul 69991923712 sp.s) 179662) 1) 179662) 4
  let ow := Nat.add (Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul 3231037174317056 (Nat.sub sp.a 1)) 23112617990) 8293736906) 1) 8293736906) 4
  Nat.ble (Nat.add (Nat.add sp.fee
    (Nat.mul (Nat.sub (Nat.mul sw sw) sp.c0) sp.eStop))
    (Nat.mul (Nat.sub (Nat.mul (Nat.mul 2 sw) ow) sp.c1) sp.vStop)) sp.totalCap

section Soundness
noncomputable section
open scoped Classical

private theorem getD_eq_get {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD, hi]

private theorem ceil_toNat_le {q : ℚ} {n : ℕ} (h : q ≤ (n : ℚ)) : q.ceil.toNat ≤ n := by
  have h1 : q.ceil ≤ (n : ℤ) := Rat.ceil_le_iff.mpr (by exact_mod_cast h)
  omega

private def mkPlan (stages : List (P1_7.Bank × ℕ)) (a s : ℕ)
    (hpos : 0 < stages.length) (hr0 : stageRes stages 0 = 0)
    (hall : ∀ st ∈ stages, stageValid st = true)
    (ha2 : 2 ≤ a)
    (hinit : ∀ k : Fin 4, fastInitCap stages a s k < K1.p) : RPlan where
  count := stages.length
  positive := hpos
  primeShape := graphShape a s
  bank i := stageBank stages i.val
  reserve i := stageRes stages i.val
  reserve_zero := hr0
  reserve_small i := by
    have hm : stages[i.val]'i.isLt ∈ stages := List.getElem_mem i.isLt
    have hv := hall _ hm
    simp only [stageValid, Bool.and_eq_true] at hv
    have heq : stageRes stages i.val = (stages[i.val]'i.isLt).2 := by
      unfold stageRes; rw [getD_eq_get _ _ i.isLt]
    rw [heq]; exact Nat.blt_eq.mp hv.1.1
  prime_fit := by unfold graphShape; dsimp; omega
  stage_fit i := by
    have hm : stages[i.val]'i.isLt ∈ stages := List.getElem_mem i.isLt
    have hv := hall _ hm
    simp only [stageValid, Bool.and_eq_true] at hv
    have heq : stageBank stages i.val = (stages[i.val]'i.isLt).1 := by
      unfold stageBank; rw [getD_eq_get _ _ i.isLt]
    rw [heq]; exact Nat.le_of_ble_eq_true hv.1.2
  initial_small k := hinit k
  degree := a
  slopeFloor := 1
  physicalFloor := 0
  seedFloor := 1

private theorem mkPlan_history_eq (stages : List (P1_7.Bank × ℕ)) (a s : ℕ)
    (hpos hr0 hall ha2 hinit) :
    (mkPlan stages a s hpos hr0 hall ha2 hinit).history = fastHistory stages a s := by
  funext n
  induction n with
  | zero => rfl
  | succ i ih =>
    funext k
    unfold Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan.history fastHistory
    by_cases h : i + 1 < stages.length
    · have h' : i + 1 < (mkPlan stages a s hpos hr0 hall ha2 hinit).count := h
      rw [dite_eq_left h', ite_eq_left h, ih]; rfl
    · have h' : ¬ i + 1 < (mkPlan stages a s hpos hr0 hall ha2 hinit).count := h
      rw [dite_eq_right h', ite_eq_right h, ih]

private theorem mkPlan_cutShape_eq (stages : List (P1_7.Bank × ℕ)) (a s : ℕ)
    (hpos hr0 hall ha2 hinit) :
    (mkPlan stages a s hpos hr0 hall ha2 hinit).cutShape = fastCutShape stages := by
  funext i
  change (if hi : i + 1 < stages.length then (stageBank stages (i + 1)).shape else ⟨0, 0, 0, 0⟩) =
    (if i + 1 < stages.length then (stageBank stages (i + 1)).shape else ⟨0, 0, 0, 0⟩)
  split_ifs <;> rfl

private theorem mkPlan_normalShape_eq (stages : List (P1_7.Bank × ℕ)) (a s : ℕ)
    (hpos hr0 hall ha2 hinit) :
    (mkPlan stages a s hpos hr0 hall ha2 hinit).normalShape = fastNormalShape stages := by
  funext i
  unfold Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan.normalShape fastNormalShape
  rw [mkPlan_cutShape_eq]
  change (if i + 1 < stages.length then fastCutShape stages i else ⟨3000, 4184, 900, 530820⟩) = _
  rfl

private theorem mkPlan_rankWeight_eq (stages : List (P1_7.Bank × ℕ)) (a s : ℕ)
    (hpos hr0 hall ha2 hinit) (τ scale : ℚ) :
    rankWeight (mkPlan stages a s hpos hr0 hall ha2 hinit) τ scale =
      fastRankWeight stages a s τ scale := by
  unfold rankWeight fastRankWeight pivot rankB rankJ
  simp only [← nearLambda_eq, ← nearMu_eq, mkPlan,
    Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan.initialCap,
    Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan.first, fastInitCap]

private theorem mkPlan_rankRound_eq (stages : List (P1_7.Bank × ℕ)) (a s : ℕ)
    (hpos hr0 hall ha2 hinit) (τ scale : ℚ) :
    rankRound (mkPlan stages a s hpos hr0 hall ha2 hinit) τ scale =
      fastRankRound stages a s τ scale := by
  unfold rankRound fastRankRound
  rw [mkPlan_rankWeight_eq]
  unfold pivot rankB rankJ
  simp only [← nearLambda_eq, mkPlan,
    Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan.initialCap,
    Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan.first, fastInitCap]

private theorem mkPlan_eventLossWeight_eq (shape : ℕ → Shape) {a s : ℕ}
    (ha2 : 2 ≤ a) (ha7 : a ≤ 7) (hs56 : s ≤ 56) :
    eventLossWeight shape a s = fastEventLossWeight shape a s := by
  funext i k
  unfold eventLossWeight fastEventLossWeight eventCut fastEventCut
  rw [fastSeedRate_eq hs56, fastOrdRate_eq ha2 ha7]

private theorem mkPlan_eventRunning_eq (stages : List (P1_7.Bank × ℕ)) (steps : ℕ)
    (shape : ℕ → Shape) {a s : ℕ} (ha2 : 2 ≤ a) (ha7 : a ≤ 7) (hs56 : s ≤ 56)
    (hpos hr0 hall hinit) (τ scale : ℚ) :
    eventRunning (mkPlan stages a s hpos hr0 hall ha2 hinit) steps shape a s τ scale =
      fastEventRunning stages steps shape a s τ scale := by
  unfold eventRunning fastEventRunning
  rw [fastRunning_eq, fastBeforeCuts_eq, mkPlan_rankWeight_eq, mkPlan_eventLossWeight_eq shape ha2 ha7 hs56]

private theorem mkPlan_eventLossLimit_eq (stages : List (P1_7.Bank × ℕ)) (steps : ℕ)
    (shape : ℕ → Shape) {a s : ℕ} (ha2 : 2 ≤ a) (ha7 : a ≤ 7) (hs56 : s ≤ 56)
    (hpos hr0 hall hinit) (τ scale : ℚ) :
    eventLossLimit (mkPlan stages a s hpos hr0 hall ha2 hinit) steps shape
        (mkPlan stages a s hpos hr0 hall ha2 hinit).history a s τ scale =
      fastEventLossLimit stages steps shape a s τ scale := by
  unfold eventLossLimit fastEventLossLimit
  rw [fastWeightedBill_eq, fastWeightedBill_eq, fastBeforeCuts_eq, fastBeforeCuts_eq,
    mkPlan_rankWeight_eq, mkPlan_rankRound_eq, mkPlan_history_eq,
    mkPlan_eventLossWeight_eq shape ha2 ha7 hs56]
  rfl

private def qVal (q : QPos) : ℚ := (q.1 : ℚ) / (q.2 : ℚ)

private theorem qAdd_pos {a b : QPos} (ha : 0 < a.2) (hb : 0 < b.2) : 0 < (qAdd a b).2 := by
  unfold qAdd
  cases Nat.beq a.1 0 <;> cases Nat.beq b.1 0 <;> cases Nat.beq a.2 b.2 <;>
    simp only [Bool.cond_true, Bool.cond_false]
  all_goals first | exact ha | exact hb | exact Nat.mul_pos ha hb

private theorem qAdd_val {a b : QPos} (ha : 0 < a.2) (hb : 0 < b.2) :
    qVal (qAdd a b) = qVal a + qVal b := by
  unfold qAdd qVal
  have ha' : (a.2 : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha
  have hb' : (b.2 : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hb
  cases ea : Nat.beq a.1 0 with
  | true =>
    have h0 : a.1 = 0 := Nat.eq_of_beq_eq_true ea
    simp [h0]
  | false =>
    cases eb : Nat.beq b.1 0 with
    | true =>
      have h0 : b.1 = 0 := Nat.eq_of_beq_eq_true eb
      simp [h0]
    | false =>
      cases ed : Nat.beq a.2 b.2 with
      | true =>
        have hde : a.2 = b.2 := Nat.eq_of_beq_eq_true ed
        simp only [Bool.cond_false, Bool.cond_true, Nat.add_eq]
        rw [hde]; field_simp [hb']; push_cast; ring
      | false =>
        simp only [Bool.cond_false, Nat.add_eq, Nat.mul_eq]
        field_simp [ha', hb']; push_cast; ring

private theorem qMulNat_pos (k : ℕ) {a : QPos} (ha : 0 < a.2) : 0 < (qMulNat k a).2 := by
  unfold qMulNat
  cases (Nat.beq k 0 || Nat.beq a.1 0) <;> simp [ha]

private theorem qMulNat_val (k : ℕ) {a : QPos} (ha : 0 < a.2) :
    qVal (qMulNat k a) = (k : ℚ) * qVal a := by
  unfold qMulNat qVal
  cases e : (Nat.beq k 0 || Nat.beq a.1 0) with
  | true =>
    simp only [Bool.or_eq_true, Nat.beq_eq] at e
    rcases e with h0 | h0 <;> simp [h0]
  | false =>
    simp only [Bool.cond_false, Nat.mul_eq]; push_cast; ring

private theorem qMul_pos {a b : QPos} (ha : 0 < a.2) (hb : 0 < b.2) : 0 < (qMul a b).2 := by
  unfold qMul
  cases (Nat.beq a.1 0 || Nat.beq b.1 0) <;> simp [Nat.mul_pos ha hb]

private theorem qMul_val {a b : QPos} (ha : 0 < a.2) (hb : 0 < b.2) :
    qVal (qMul a b) = qVal a * qVal b := by
  unfold qMul qVal
  cases e : (Nat.beq a.1 0 || Nat.beq b.1 0) with
  | true =>
    simp only [Bool.or_eq_true, Nat.beq_eq] at e
    rcases e with h0 | h0 <;> simp [h0]
  | false =>
    simp only [Bool.cond_false, Nat.mul_eq]; push_cast; ring

private theorem qMin_pos {a b : QPos} (ha : 0 < a.2) (hb : 0 < b.2) : 0 < (qMin a b).2 := by
  unfold qMin
  cases Nat.ble (Nat.mul a.1 b.2) (Nat.mul b.1 a.2) <;> simp [ha, hb]

private theorem qMin_val {a b : QPos} (ha : 0 < a.2) (hb : 0 < b.2) :
    qVal (qMin a b) = min (qVal a) (qVal b) := by
  unfold qMin qVal
  have ha' : (0 : ℚ) < (a.2 : ℚ) := by exact_mod_cast ha
  have hb' : (0 : ℚ) < (b.2 : ℚ) := by exact_mod_cast hb
  cases e : Nat.ble (Nat.mul a.1 b.2) (Nat.mul b.1 a.2) with
  | true =>
    have hle : a.1 * b.2 ≤ b.1 * a.2 := Nat.le_of_ble_eq_true e
    have hq : (a.1 : ℚ) / a.2 ≤ (b.1 : ℚ) / b.2 := by
      rw [div_le_div_iff₀ ha' hb']; exact_mod_cast hle
    simp [min_eq_left hq]
  | false =>
    have hlt : b.1 * a.2 < a.1 * b.2 := by
      by_contra h; push_neg at h
      rw [Nat.ble_eq_true_of_le (show Nat.mul a.1 b.2 ≤ Nat.mul b.1 a.2 from h)] at e
      exact Bool.noConfusion e
    have hq : (b.1 : ℚ) / b.2 ≤ (a.1 : ℚ) / a.2 := by
      rw [div_le_div_iff₀ hb' ha']; exact_mod_cast Nat.le_of_lt hlt
    simp [min_eq_right hq]

private theorem qStepAcc_spec (rOld : QPos) (v : ℕ) (h acc : QPos)
    (hr : 0 < rOld.2) (hh : 0 < h.2) (hacc : 0 < acc.2) :
    let res := qStepAcc rOld v h acc
    0 < res.1.2 ∧ 0 < res.2.2 ∧
    qVal res.1 = max (qVal rOld) (v : ℚ) ∧
    qVal res.2 = qVal acc + (max (qVal rOld) (v : ℚ) - qVal rOld) * qVal h := by
  unfold qStepAcc
  dsimp only
  have hr' : (0 : ℚ) < (rOld.2 : ℚ) := by exact_mod_cast hr
  cases e : Nat.ble (Nat.mul v rOld.2) rOld.1 with
  | true =>
    have hle : v * rOld.2 ≤ rOld.1 := Nat.le_of_ble_eq_true e
    have hq : (v : ℚ) ≤ qVal rOld := by
      unfold qVal; rw [le_div_iff₀ hr']; exact_mod_cast hle
    simp only [Bool.cond_true, hr, hacc, true_and, max_eq_left hq, sub_self, zero_mul, add_zero]
  | false =>
    have hlt : rOld.1 < v * rOld.2 := by
      by_contra h'; push_neg at h'
      rw [Nat.ble_eq_true_of_le (show Nat.mul v rOld.2 ≤ rOld.1 from h')] at e
      exact Bool.noConfusion e
    have hq : qVal rOld ≤ (v : ℚ) := by
      unfold qVal; rw [div_le_iff₀ hr']; exact_mod_cast Nat.le_of_lt hlt
    simp only [Bool.cond_false]
    refine ⟨Nat.zero_lt_one, qAdd_pos hacc (qMul_pos hr hh), ?_, ?_⟩
    · rw [max_eq_right hq]; unfold qVal; simp
    · have hqmul_pos : 0 < (qMul (Nat.sub (Nat.mul v rOld.2) rOld.1, rOld.2) h).2 := qMul_pos hr hh
      have hm : qVal (qAdd acc (qMul (Nat.sub (Nat.mul v rOld.2) rOld.1, rOld.2) h)) =
          qVal acc + qVal (Nat.sub (Nat.mul v rOld.2) rOld.1, rOld.2) * qVal h :=
        (qAdd_val hacc hqmul_pos).trans (congrArg (qVal acc + ·) (qMul_val hr hh))
      rw [hm, max_eq_right hq]
      congr 1; congr 1
      unfold qVal
      have hsub : ((Nat.sub (Nat.mul v rOld.2) rOld.1 : ℕ) : ℚ) = (v : ℚ) * rOld.2 - rOld.1 := by
        simp only [Nat.sub_eq, Nat.mul_eq]
        rw [Nat.cast_sub (Nat.le_of_lt hlt)]; push_cast; ring
      rw [hsub]; field_simp [ne_of_gt hr']

private theorem nStepAcc_spec (cOld w0 : ℕ) (h acc : QPos) (hh : 0 < h.2) (hacc : 0 < acc.2) :
    let res := nStepAcc cOld w0 h acc
    0 < res.2.2 ∧
    (res.1 : ℚ) = max (cOld : ℚ) (w0 : ℚ) ∧
    qVal res.2 = qVal acc + (max (cOld : ℚ) (w0 : ℚ) - (cOld : ℚ)) * qVal h := by
  unfold nStepAcc
  dsimp only
  cases e : Nat.ble w0 cOld with
  | true =>
    have hle : w0 ≤ cOld := Nat.le_of_ble_eq_true e
    have hq : (w0 : ℚ) ≤ (cOld : ℚ) := by exact_mod_cast hle
    simp [hacc, max_eq_left hq]
  | false =>
    have hlt : cOld < w0 := by
      by_contra h'; push_neg at h'
      rw [Nat.ble_eq_true_of_le h'] at e
      exact Bool.noConfusion e
    have hq : (cOld : ℚ) ≤ (w0 : ℚ) := by exact_mod_cast Nat.le_of_lt hlt
    simp only [Bool.cond_false]
    refine ⟨qAdd_pos hacc (qMulNat_pos _ hh), by rw [max_eq_right hq], ?_⟩
    rw [qAdd_val hacc (qMulNat_pos _ hh), qMulNat_val _ hh, max_eq_right hq]
    congr 1; congr 1
    simp only [Nat.sub_eq]; rw [Nat.cast_sub (Nat.le_of_lt hlt)]

private theorem nMax_cast (a b : ℕ) : (nMax a b : ℚ) = max (a : ℚ) (b : ℚ) := by
  unfold nMax
  cases e : Nat.ble a b with
  | true =>
    have hle : (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast Nat.le_of_ble_eq_true e
    simp [max_eq_right hle]
  | false =>
    have hlt : b < a := by
      by_contra h'; push_neg at h'
      rw [Nat.ble_eq_true_of_le h'] at e
      exact Bool.noConfusion e
    have hle : (b : ℚ) ≤ (a : ℚ) := by exact_mod_cast Nat.le_of_lt hlt
    simp [max_eq_left hle]

private structure SimInv (stages : List (P1_7.Bank × ℕ)) (a s τNum τDen scaleNum scaleDen : ℕ)
    (isNormal : Bool) (k : ℕ) (st : SimState) : Prop where
  hh0 : 0 < st.h0.2
  hh1 : 0 < st.h1.2
  hh2 : 0 < st.h2.2
  hh3 : 0 < st.h3.2
  hr0 : 0 < st.r0.2
  hr1 : 0 < st.r1.2
  hr2 : 0 < st.r2.2
  hr3 : 0 < st.r3.2
  hacc : 0 < st.lossAcc.2
  vh0 : qVal st.h0 = fastHistory stages a s k 0
  vh1 : qVal st.h1 = fastHistory stages a s k 1
  vh2 : qVal st.h2 = fastHistory stages a s k 2
  vh3 : qVal st.h3 = fastHistory stages a s k 3
  vr0 : qVal st.r0 = fastEventRunning stages k (if isNormal then fastNormalShape stages else fastCutShape stages)
    a s ((τNum : ℚ) / τDen) ((scaleNum : ℚ) / scaleDen) 0
  vr1 : qVal st.r1 = fastEventRunning stages k (if isNormal then fastNormalShape stages else fastCutShape stages)
    a s ((τNum : ℚ) / τDen) ((scaleNum : ℚ) / scaleDen) 1
  vr2 : qVal st.r2 = fastEventRunning stages k (if isNormal then fastNormalShape stages else fastCutShape stages)
    a s ((τNum : ℚ) / τDen) ((scaleNum : ℚ) / scaleDen) 2
  vr3 : qVal st.r3 = fastEventRunning stages k (if isNormal then fastNormalShape stages else fastCutShape stages)
    a s ((τNum : ℚ) / τDen) ((scaleNum : ℚ) / scaleDen) 3
  vc0 : (st.c0 : ℚ) = fastRunning (fastEventCut (if isNormal then fastNormalShape stages else fastCutShape stages) 0) k 0
  vc1 : (st.c1 : ℚ) = fastRunning (fastEventCut (if isNormal then fastNormalShape stages else fastCutShape stages) 0) k 1
  vc2 : (st.c2 : ℚ) = fastRunning (fastEventCut (if isNormal then fastNormalShape stages else fastCutShape stages) 0) k 2
  vc3 : (st.c3 : ℚ) = fastRunning (fastEventCut (if isNormal then fastNormalShape stages else fastCutShape stages) 0) k 3
  vp0 : (st.p0 : ℚ) = fastRunning (fastEventCut (if isNormal then fastNormalShape stages else fastCutShape stages) 2) k 0
  vp1 : (st.p1 : ℚ) = fastRunning (fastEventCut (if isNormal then fastNormalShape stages else fastCutShape stages) 2) k 1
  vp2 : (st.p2 : ℚ) = fastRunning (fastEventCut (if isNormal then fastNormalShape stages else fastCutShape stages) 2) k 2
  vp3 : (st.p3 : ℚ) = fastRunning (fastEventCut (if isNormal then fastNormalShape stages else fastCutShape stages) 2) k 3
  vacc : qVal st.lossAcc = fastEventLossLimit stages k (if isNormal then fastNormalShape stages else fastCutShape stages)
    a s ((τNum : ℚ) / τDen) ((scaleNum : ℚ) / scaleDen)
  vpt : (simPtBill (fastInitCap stages a s 0) (fastInitCap stages a s 1)
    (fastInitCap stages a s 2) (fastInitCap stages a s 3) st : ℚ) =
    fastPtBill stages k (if isNormal then fastNormalShape stages else fastCutShape stages) a s

private theorem const_4lam_big :
    (6462074348634112 : ℚ) / 8293736906 = 4 * ((262144 : ℚ) / 179662 * 133499) := by norm_num

private theorem const_mu_big :
    (23112617990 : ℚ) / 8293736906 = (262144 - 133499 : ℚ) / (179662 - 133499) := by norm_num

private theorem const_4lam_small :
    (139983847424 : ℚ) / 179662 = 4 * ((262144 : ℚ) / 179662 * 133499) := by norm_num

private theorem const_2lam_small :
    (69991923712 : ℚ) / 179662 = 2 * ((262144 : ℚ) / 179662 * 133499) := by norm_num

private theorem simInit_inv (stages : List (P1_7.Bank × ℕ)) (a s τNum τDen scaleNum scaleDen : ℕ)
    (isNormal : Bool) (htden : 0 < τDen) (htnum : τNum ≤ τDen) (hsden : 0 < scaleDen) :
    SimInv stages a s τNum τDen scaleNum scaleDen isNormal 0
      (simInit (fastInitCap stages a s 0) (fastInitCap stages a s 1)
        (fastInitCap stages a s 2) (fastInitCap stages a s 3) τNum τDen scaleNum scaleDen) := by
  set ic := fastInitCap stages a s
  set τ : ℚ := (τNum : ℚ) / (τDen : ℚ)
  set sc : ℚ := (scaleNum : ℚ) / (scaleDen : ℚ)
  have htd : (0 : ℚ) < (τDen : ℚ) := by exact_mod_cast htden
  have hsd : (0 : ℚ) < (scaleDen : ℚ) := by exact_mod_cast hsden
  have hDp_pos : 0 < Nat.mul scaleDen τDen := Nat.mul_pos hsden htden
  have hDp_ne : ((Nat.mul scaleDen τDen : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hDp_pos
  have htd_ne : (τDen : ℚ) ≠ 0 := ne_of_gt htd
  have hsd_ne : (scaleDen : ℚ) ≠ 0 := ne_of_gt hsd
  set rB := Nat.add (ic 2) 2
  set rJ := Nat.add (ic 1) 1
  set Dp := Nat.mul scaleDen τDen
  set piv1 := Nat.mul (Nat.mul scaleNum rJ) τDen
  set piv2 := Nat.mul (Nat.mul τNum rB) scaleDen
  set pivN := cond (Nat.ble piv1 piv2) piv1 piv2
  have hpivN_le : pivN ≤ piv2 := by
    dsimp only [pivN]
    cases e : Nat.ble piv1 piv2 with
    | true => exact Nat.le_of_ble_eq_true e
    | false => exact le_rfl
  have hpiv2_div : (piv2 : ℚ) / (Dp : ℚ) = τ * (rB : ℚ) := by
    dsimp only [piv2, Dp, τ]; simp only [Nat.mul_eq]; push_cast; field_simp [hsd_ne, htd_ne]
  have hpiv1_div : (piv1 : ℚ) / (Dp : ℚ) = sc * (rJ : ℚ) := by
    dsimp only [piv1, Dp, sc]; simp only [Nat.mul_eq]; push_cast; field_simp [hsd_ne, htd_ne]
  have hpiv_eq : min (sc * (rJ : ℚ)) (τ * (rB : ℚ)) = (pivN : ℚ) / (Dp : ℚ) := by
    rw [← hpiv1_div, ← hpiv2_div]
    have hDp' : (0 : ℚ) < (Dp : ℚ) := by exact_mod_cast hDp_pos
    dsimp only [pivN]
    cases e : Nat.ble piv1 piv2 with
    | true =>
      have hle : piv1 ≤ piv2 := Nat.le_of_ble_eq_true e
      exact min_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast hle) (le_of_lt hDp'))
    | false =>
      have hlt : piv2 < piv1 := by
        by_contra h'; push_neg at h'
        rw [Nat.ble_eq_true_of_le h'] at e; exact Bool.noConfusion e
      exact min_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_of_lt hlt) (le_of_lt hDp'))
  set rw1 : QPos := (Nat.add (Nat.mul 6462074348634112 (Nat.sub piv2 pivN)) (Nat.mul 23112617990 Dp),
      Nat.mul 8293736906 Dp)
  set rw2 : QPos := (Nat.add (Nat.mul (Nat.mul 139983847424 rJ) (Nat.sub τDen τNum))
      (Nat.mul (Nat.mul rB 179662) τDen), Nat.mul 179662 τDen)
  set pivSq : QPos := (Nat.add (Nat.mul 69991923712 (Nat.mul pivN pivN))
      (Nat.mul 179662 (Nat.mul Dp Dp)), Nat.mul 179662 (Nat.mul Dp Dp))
  have hrw1_pos : 0 < rw1.2 := Nat.mul_pos (by decide) hDp_pos
  have hrw2_pos : 0 < rw2.2 := Nat.mul_pos (by decide) htden
  have hpivSq_pos : 0 < pivSq.2 := Nat.mul_pos (by decide) (Nat.mul_pos hDp_pos hDp_pos)
  have hrw1_val : qVal rw1 = fastRankWeight stages a s τ sc 1 := by
    have hsub : ((Nat.sub piv2 pivN : ℕ) : ℚ) = (piv2 : ℚ) - (pivN : ℚ) := by
      simp only [Nat.sub_eq]; exact Nat.cast_sub hpivN_le
    have hq : qVal rw1 = ((6462074348634112 : ℚ) / 8293736906) * (((piv2 : ℚ) - (pivN : ℚ)) / (Dp : ℚ)) +
        (23112617990 : ℚ) / 8293736906 := by
      dsimp only [rw1, qVal]; simp only [Nat.add_eq, Nat.mul_eq]; push_cast [hsub]
      rw [add_div, mul_div_mul_comm, mul_div_mul_right _ _ hDp_ne]
    rw [hq, const_4lam_big, const_mu_big, sub_div, hpiv2_div, ← hpiv_eq]
    unfold fastRankWeight nearLambda nearMu
    change _ = 4 * ((262144 : ℚ) / 179662 * 133499) * (rB : ℚ) * τ +
      (262144 - 133499 : ℚ) / (179662 - 133499) -
      4 * ((262144 : ℚ) / 179662 * 133499) * min (sc * (rJ : ℚ)) (τ * (rB : ℚ))
    ring
  have hrw2_val : qVal rw2 = fastRankWeight stages a s τ sc 2 := by
    have hsub : ((Nat.sub τDen τNum : ℕ) : ℚ) = (τDen : ℚ) - (τNum : ℚ) := by
      simp only [Nat.sub_eq]; exact Nat.cast_sub htnum
    have hq : qVal rw2 = ((139983847424 : ℚ) / 179662) * (rJ : ℚ) * (1 - τ) + (rB : ℚ) := by
      dsimp only [rw2, qVal, τ]; simp only [Nat.add_eq, Nat.mul_eq]; push_cast [hsub]
      rw [add_div, show ((139983847424 : ℚ) * (rJ : ℚ) * ((τDen : ℚ) - (τNum : ℚ))) / (179662 * (τDen : ℚ)) =
          ((139983847424 : ℚ) / 179662) * (rJ : ℚ) * (((τDen : ℚ) - (τNum : ℚ)) / (τDen : ℚ)) by ring,
        sub_div, div_self htd_ne, mul_div_mul_right _ _ htd_ne, mul_div_cancel_right₀ _ (by norm_num : (179662 : ℚ) ≠ 0)]
    rw [hq, const_4lam_small]
    unfold fastRankWeight nearLambda
    change _ = 4 * ((262144 : ℚ) / 179662 * 133499) * (rJ : ℚ) * (1 - τ) + (rB : ℚ)
    ring
  have hpivSq_val : qVal pivSq = 2 * nearLambda * (min (sc * (rJ : ℚ)) (τ * (rB : ℚ))) ^ 2 + 1 := by
    have hDp2_ne : (Dp : ℚ) * (Dp : ℚ) ≠ 0 := mul_ne_zero hDp_ne hDp_ne
    have hq : qVal pivSq = ((69991923712 : ℚ) / 179662) * ((pivN : ℚ) / (Dp : ℚ)) ^ 2 + 1 := by
      dsimp only [pivSq, qVal]; simp only [Nat.add_eq, Nat.mul_eq]; push_cast
      rw [add_div, div_self (mul_ne_zero (by norm_num : (179662 : ℚ) ≠ 0) hDp2_ne)]
      congr 1; ring
    rw [hq, const_2lam_small, ← hpiv_eq]
  have hbill0_pos := qAdd_pos (qMulNat_pos (ic 1) hrw1_pos) (qMulNat_pos (ic 2) hrw2_pos)
  have hrRound_pos := qAdd_pos (qAdd_pos hrw1_pos (qMulNat_pos 2 hrw2_pos)) hpivSq_pos
  have hnn1 : (0 : ℚ) ≤ fastRankWeight stages a s τ sc 1 := by rw [← hrw1_val]; unfold qVal; positivity
  have hnn2 : (0 : ℚ) ≤ fastRankWeight stages a s τ sc 2 := by rw [← hrw2_val]; unfold qVal; positivity
  have hrw0 : fastRankWeight stages a s τ sc 0 = 0 := rfl
  have hrw3 : fastRankWeight stages a s τ sc 3 = 0 := rfl
  have hev0 : ∀ m : Fin 4,
      fastEventRunning stages 0 (if isNormal then fastNormalShape stages else fastCutShape stages) a s τ sc m =
      fastRankWeight stages a s τ sc m := by
    intro m; unfold fastEventRunning fastRunning fastBeforeCuts
    apply max_eq_right
    fin_cases m
    · change (0 : ℚ) ≤ fastRankWeight stages a s τ sc 0; rw [hrw0]
    · exact hnn1
    · exact hnn2
    · change (0 : ℚ) ≤ fastRankWeight stages a s τ sc 3; rw [hrw3]
  refine {
    hh0 := Nat.zero_lt_one, hh1 := Nat.zero_lt_one, hh2 := Nat.zero_lt_one, hh3 := Nat.zero_lt_one,
    hr0 := Nat.zero_lt_one, hr1 := hrw1_pos, hr2 := hrw2_pos, hr3 := Nat.zero_lt_one,
    hacc := qAdd_pos hbill0_pos hrRound_pos,
    vh0 := by simp [simInit, qVal, fastHistory, ic],
    vh1 := by simp [simInit, qVal, fastHistory, ic],
    vh2 := by simp [simInit, qVal, fastHistory, ic],
    vh3 := by simp [simInit, qVal, fastHistory, ic],
    vr0 := by rw [hev0 0, hrw0]; simp [simInit, qVal],
    vr1 := by rw [hev0 1]; exact hrw1_val,
    vr2 := by rw [hev0 2]; exact hrw2_val,
    vr3 := by rw [hev0 3, hrw3]; simp [simInit, qVal],
    vc0 := rfl, vc1 := rfl, vc2 := rfl, vc3 := rfl,
    vp0 := rfl, vp1 := rfl, vp2 := rfl, vp3 := rfl,
    vacc := ?_, vpt := by simp [simPtBill, simInit, fastPtBill, fastWeightedBill, fastSumN] }
  change qVal (qAdd (qAdd (qMulNat (ic 1) rw1) (qMulNat (ic 2) rw2))
    (qAdd (qAdd rw1 (qMulNat 2 rw2)) pivSq)) = _
  rw [qAdd_val hbill0_pos hrRound_pos,
    qAdd_val (qMulNat_pos (ic 1) hrw1_pos) (qMulNat_pos (ic 2) hrw2_pos),
    qMulNat_val (ic 1) hrw1_pos, qMulNat_val (ic 2) hrw2_pos,
    qAdd_val (qAdd_pos hrw1_pos (qMulNat_pos 2 hrw2_pos)) hpivSq_pos,
    qAdd_val hrw1_pos (qMulNat_pos 2 hrw2_pos), qMulNat_val 2 hrw2_pos,
    hrw1_val, hrw2_val, hpivSq_val]
  unfold fastEventLossLimit fastWeightedBill fastSumN fastDot fastRankRound
  simp only [fastBeforeCuts, fastRunning, zero_add, add_zero, sub_zero, hev0 0, hev0 1, hev0 2, hev0 3]
  have h1 : fastRankWeight stages a s ((τNum : ℚ) / τDen) ((scaleNum : ℚ) / scaleDen) 0 = 0 := rfl
  have h4 : fastRankWeight stages a s ((τNum : ℚ) / τDen) ((scaleNum : ℚ) / scaleDen) 3 = 0 := rfl
  dsimp only [τ, sc, ic, rJ, rB] at hnn1 hnn2 ⊢
  simp only [h1, h4, fastSumN, max_eq_right (le_refl (0 : ℚ)), max_eq_right hnn1, max_eq_right hnn2,
    zero_mul, zero_add, add_zero, Nat.add_eq]
  ring

private theorem prod_exists {α β : Type*} (p : α × β) : ∃ x y, p = (x, y) := ⟨p.1, p.2, rfl⟩

private theorem simStepSh_eq (stages : List (P1_7.Bank × ℕ)) (a s sr orr i : ℕ) (sh : Shape)
    (st : SimState) (r0' a1 r1' a2 r2' a3 r3' a4 : QPos)
    (c0' : ℕ) (b1 : QPos) (c1' : ℕ) (b2 : QPos) (c2' : ℕ) (b3 : QPos) (c3' : ℕ) (b4 : QPos)
    (eq0 : qStepAcc st.r0 (Nat.add (Nat.mul sr (weight sh 0 0)) (Nat.mul orr (weight sh 1 0))) st.h0 st.lossAcc = (r0', a1))
    (eq1 : qStepAcc st.r1 (Nat.add (Nat.mul sr (weight sh 0 1)) (Nat.mul orr (weight sh 1 1))) st.h1 a1 = (r1', a2))
    (eq2 : qStepAcc st.r2 (Nat.add (Nat.mul sr (weight sh 0 2)) (Nat.mul orr (weight sh 1 2))) st.h2 a2 = (r2', a3))
    (eq3 : qStepAcc st.r3 (Nat.add (Nat.mul sr (weight sh 0 3)) (Nat.mul orr (weight sh 1 3))) st.h3 a3 = (r3', a4))
    (en0 : nStepAcc st.c0 (weight sh 0 0) st.h0 a4 = (c0', b1))
    (en1 : nStepAcc st.c1 (weight sh 0 1) st.h1 b1 = (c1', b2))
    (en2 : nStepAcc st.c2 (weight sh 0 2) st.h2 b2 = (c2', b3))
    (en3 : nStepAcc st.c3 (weight sh 0 3) st.h3 b3 = (c3', b4)) :
    simStepSh stages a s sr orr i sh st =
      simStepWith stages a s i sh st r0' r1' r2' r3' c0' c1' c2' c3' b4 := by
  unfold simStepSh
  rw [eq0]; dsimp only
  rw [eq1]; dsimp only
  rw [eq2]; dsimp only
  rw [eq3]; dsimp only
  rw [en0]; dsimp only
  rw [en1]; dsimp only
  rw [en2]; dsimp only
  rw [en3]

private theorem simStep_inv (stages : List (P1_7.Bank × ℕ)) (a s τNum τDen scaleNum scaleDen : ℕ)
    (isNormal : Bool) (k : ℕ) (st : SimState)
    (h : SimInv stages a s τNum τDen scaleNum scaleDen isNormal k st) :
    SimInv stages a s τNum τDen scaleNum scaleDen isNormal (k + 1)
      (simStep stages a s (fastSeedRate s) (fastOrdRate a) isNormal k st) := by
  set sh := if isNormal then fastNormalShape stages else fastCutShape stages
  have hsh : (cond (Nat.blt (Nat.add k 1) stages.length)
      (stageBank stages (Nat.add k 1)).shape
      (cond isNormal ⟨3000, 4184, 900, 530820⟩ ⟨0, 0, 0, 0⟩)) = sh k := by
    dsimp only [sh]
    cases isNormal with
    | true =>
      simp only [↓reduceIte, Bool.cond_true, fastNormalShape, fastCutShape]
      by_cases hlt : k + 1 < stages.length
      · rw [Nat.blt_eq.mpr hlt, Bool.cond_true, if_pos hlt, if_pos hlt]
      · have hb : Nat.blt (Nat.add k 1) stages.length = false :=
          Bool.eq_false_iff.mpr (fun h => hlt (Nat.blt_eq.mp h))
        rw [hb, Bool.cond_false, if_neg hlt]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.cond_false, fastCutShape]
      by_cases hlt : k + 1 < stages.length
      · rw [Nat.blt_eq.mpr hlt, Bool.cond_true, if_pos hlt]
      · have hb : Nat.blt (Nat.add k 1) stages.length = false :=
          Bool.eq_false_iff.mpr (fun h => hlt (Nat.blt_eq.mp h))
        rw [hb, Bool.cond_false, if_neg hlt]
  unfold simStep
  rw [hsh]
  let lw0 := Nat.add (Nat.mul (fastSeedRate s) (weight (sh k) 0 0)) (Nat.mul (fastOrdRate a) (weight (sh k) 1 0))
  let lw1 := Nat.add (Nat.mul (fastSeedRate s) (weight (sh k) 0 1)) (Nat.mul (fastOrdRate a) (weight (sh k) 1 1))
  let lw2 := Nat.add (Nat.mul (fastSeedRate s) (weight (sh k) 0 2)) (Nat.mul (fastOrdRate a) (weight (sh k) 1 2))
  let lw3 := Nat.add (Nat.mul (fastSeedRate s) (weight (sh k) 0 3)) (Nat.mul (fastOrdRate a) (weight (sh k) 1 3))
  obtain ⟨r0', a1, eq0⟩ := prod_exists (qStepAcc st.r0 lw0 st.h0 st.lossAcc)
  have hq0 := qStepAcc_spec st.r0 lw0 st.h0 st.lossAcc h.hr0 h.hh0 h.hacc
  rw [eq0] at hq0
  obtain ⟨r1', a2, eq1⟩ := prod_exists (qStepAcc st.r1 lw1 st.h1 a1)
  have hq1 := qStepAcc_spec st.r1 lw1 st.h1 a1 h.hr1 h.hh1 hq0.2.1
  rw [eq1] at hq1
  obtain ⟨r2', a3, eq2⟩ := prod_exists (qStepAcc st.r2 lw2 st.h2 a2)
  have hq2 := qStepAcc_spec st.r2 lw2 st.h2 a2 h.hr2 h.hh2 hq1.2.1
  rw [eq2] at hq2
  obtain ⟨r3', a4, eq3⟩ := prod_exists (qStepAcc st.r3 lw3 st.h3 a3)
  have hq3 := qStepAcc_spec st.r3 lw3 st.h3 a3 h.hr3 h.hh3 hq2.2.1
  rw [eq3] at hq3
  obtain ⟨c0', b1, en0⟩ := prod_exists (nStepAcc st.c0 (weight (sh k) 0 0) st.h0 a4)
  have hn0 := nStepAcc_spec st.c0 (weight (sh k) 0 0) st.h0 a4 h.hh0 hq3.2.1
  rw [en0] at hn0
  obtain ⟨c1', b2, en1⟩ := prod_exists (nStepAcc st.c1 (weight (sh k) 0 1) st.h1 b1)
  have hn1 := nStepAcc_spec st.c1 (weight (sh k) 0 1) st.h1 b1 h.hh1 hn0.1
  rw [en1] at hn1
  obtain ⟨c2', b3, en2⟩ := prod_exists (nStepAcc st.c2 (weight (sh k) 0 2) st.h2 b2)
  have hn2 := nStepAcc_spec st.c2 (weight (sh k) 0 2) st.h2 b2 h.hh2 hn1.1
  rw [en2] at hn2
  obtain ⟨c3', b4, en3⟩ := prod_exists (nStepAcc st.c3 (weight (sh k) 0 3) st.h3 b3)
  have hn3 := nStepAcc_spec st.c3 (weight (sh k) 0 3) st.h3 b3 h.hh3 hn2.1
  rw [en3] at hn3
  rw [simStepSh_eq stages a s (fastSeedRate s) (fastOrdRate a) k (sh k) st
    r0' a1 r1' a2 r2' a3 r3' a4 c0' b1 c1' b2 c2' b3 c3' b4
    eq0 eq1 eq2 eq3 en0 en1 en2 en3]
  dsimp only [simStepWith] at hq0 hq1 hq2 hq3 hn0 hn1 hn2 hn3 ⊢
  have hlw : ∀ m : Fin 4,
      ((Nat.add (Nat.mul (fastSeedRate s) (weight (sh k) 0 m)) (Nat.mul (fastOrdRate a) (weight (sh k) 1 m)) : ℕ) : ℚ) =
      fastEventLossWeight sh a s k m := by
    intro m; unfold fastEventLossWeight fastEventCut; simp only [Nat.add_eq, Nat.mul_eq]; push_cast; rfl
  have hlw0' : (lw0 : ℚ) = fastEventLossWeight sh a s k 0 := hlw 0
  have hlw1' : (lw1 : ℚ) = fastEventLossWeight sh a s k 1 := hlw 1
  have hlw2' : (lw2 : ℚ) = fastEventLossWeight sh a s k 2 := hlw 2
  have hlw3' : (lw3 : ℚ) = fastEventLossWeight sh a s k 3 := hlw 3
  have hhist_next : ∀ (hm : QPos) (m : Fin 4), 0 < hm.2 → qVal hm = fastHistory stages a s k m →
      let hn := cond (Nat.blt (Nat.add k 1) stages.length)
        (qMin hm (pairCap (graphShape a s) (stageBank stages (Nat.add k 1)).shape m,
          Nat.add (stageRes stages (Nat.add k 1)) 1)) hm
      0 < hn.2 ∧ qVal hn = fastHistory stages a s (k + 1) m := by
    intro hm m hmp hmv
    dsimp only
    unfold fastHistory
    by_cases hlt : k + 1 < stages.length
    · rw [Nat.blt_eq.mpr hlt, Bool.cond_true, if_pos hlt]
      have hnd : 0 < Nat.add (stageRes stages (Nat.add k 1)) 1 := Nat.succ_pos _
      refine ⟨qMin_pos hmp hnd, ?_⟩
      rw [qMin_val hmp hnd, hmv]; rfl
    · have hb : Nat.blt (Nat.add k 1) stages.length = false :=
        Bool.eq_false_iff.mpr (fun h => hlt (Nat.blt_eq.mp h))
      rw [hb, Bool.cond_false, if_neg hlt]
      exact ⟨hmp, hmv⟩
  have hh0' := hhist_next st.h0 0 h.hh0 h.vh0
  have hh1' := hhist_next st.h1 1 h.hh1 h.vh1
  have hh2' := hhist_next st.h2 2 h.hh2 h.vh2
  have hh3' := hhist_next st.h3 3 h.hh3 h.vh3
  refine {
    hh0 := hh0'.1, hh1 := hh1'.1, hh2 := hh2'.1, hh3 := hh3'.1,
    hr0 := hq0.1, hr1 := hq1.1, hr2 := hq2.1, hr3 := hq3.1, hacc := hn3.1,
    vh0 := hh0'.2, vh1 := hh1'.2, vh2 := hh2'.2, vh3 := hh3'.2,
    vr0 := by dsimp only; rw [hq0.2.2.1, h.vr0, hlw0']; rfl,
    vr1 := by dsimp only; rw [hq1.2.2.1, h.vr1, hlw1']; rfl,
    vr2 := by dsimp only; rw [hq2.2.2.1, h.vr2, hlw2']; rfl,
    vr3 := by dsimp only; rw [hq3.2.2.1, h.vr3, hlw3']; rfl,
    vc0 := by dsimp only; rw [hn0.2.1, h.vc0]; rfl,
    vc1 := by dsimp only; rw [hn1.2.1, h.vc1]; rfl,
    vc2 := by dsimp only; rw [hn2.2.1, h.vc2]; rfl,
    vc3 := by dsimp only; rw [hn3.2.1, h.vc3]; rfl,
    vp0 := by dsimp only; rw [nMax_cast, h.vp0]; rfl,
    vp1 := by dsimp only; rw [nMax_cast, h.vp1]; rfl,
    vp2 := by dsimp only; rw [nMax_cast, h.vp2]; rfl,
    vp3 := by dsimp only; rw [nMax_cast, h.vp3]; rfl,
    vacc := ?_, vpt := ?_ }
  · dsimp only
    rw [hn3.2.2, hn2.2.2, hn1.2.2, hn0.2.2, hq3.2.2.2, hq2.2.2.2, hq1.2.2.2, hq0.2.2.2,
      h.vacc, h.vh0, h.vh1, h.vh2, h.vh3, h.vr0, h.vr1, h.vr2, h.vr3,
      h.vc0, h.vc1, h.vc2, h.vc3, hlw0', hlw1', hlw2', hlw3']
    unfold fastEventLossLimit fastWeightedBill fastDot fastEventRunning
    simp only [fastSumN, fastBeforeCuts, fastRunning, fastEventCut, sh]
    ring
  · dsimp only [simPtBill]
    simp only [Nat.add_eq, Nat.mul_eq]
    push_cast
    rw [nMax_cast, nMax_cast, nMax_cast, nMax_cast, h.vp0, h.vp1, h.vp2, h.vp3]
    have hvpt := h.vpt
    unfold fastPtBill fastWeightedBill fastDot at hvpt ⊢
    change _ = fastSumN k _ + _
    rw [← hvpt]
    dsimp only [simPtBill]
    simp only [Nat.add_eq, Nat.mul_eq, fastRunning, fastEventCut, sh]
    push_cast
    rw [h.vp0, h.vp1, h.vp2, h.vp3]
    ring

private theorem simRun_sound (stages : List (P1_7.Bank × ℕ)) (a s τNum τDen scaleNum scaleDen : ℕ)
    (isNormal : Bool) (htden : 0 < τDen) (htnum : τNum ≤ τDen) (hsden : 0 < scaleDen) :
    ∀ k : ℕ, SimInv stages a s τNum τDen scaleNum scaleDen isNormal k
      (simRun stages a s (fastSeedRate s) (fastOrdRate a) isNormal
        (simInit (fastInitCap stages a s 0) (fastInitCap stages a s 1)
          (fastInitCap stages a s 2) (fastInitCap stages a s 3) τNum τDen scaleNum scaleDen) k) := by
  intro k
  induction k with
  | zero => exact simInit_inv stages a s τNum τDen scaleNum scaleDen isNormal htden htnum hsden
  | succ k ih => exact simStep_inv stages a s τNum τDen scaleNum scaleDen isNormal k _ ih

private theorem qVal_le_nat {q : QPos} {n : ℕ} (hq : 0 < q.2) (h : Nat.ble q.1 (Nat.mul n q.2) = true) :
    qVal q ≤ (n : ℚ) := by
  unfold qVal
  have hq' : (0 : ℚ) < (q.2 : ℚ) := by exact_mod_cast hq
  rw [div_le_iff₀ hq']
  exact_mod_cast Nat.le_of_ble_eq_true h

private theorem nat_le_qVal {q : QPos} {n : ℕ} (hq : 0 < q.2) (h : Nat.ble (Nat.mul n q.2) q.1 = true) :
    (n : ℚ) ≤ qVal q := by
  unfold qVal
  have hq' : (0 : ℚ) < (q.2 : ℚ) := by exact_mod_cast hq
  rw [le_div_iff₀ hq']
  exact_mod_cast Nat.le_of_ble_eq_true h

private theorem qVal_lt_nat {q : QPos} {n : ℕ} (hq : 0 < q.2) (h : Nat.blt q.1 (Nat.mul n q.2) = true) :
    qVal q < (n : ℚ) := by
  unfold qVal
  have hq' : (0 : ℚ) < (q.2 : ℚ) := by exact_mod_cast hq
  rw [div_lt_iff₀ hq']
  exact_mod_cast Nat.blt_eq.mp h

private theorem fastHistory_len_eq (stages : List (P1_7.Bank × ℕ)) (a s : ℕ) (hpos : 0 < stages.length) :
    fastHistory stages a s stages.length = fastHistory stages a s (stages.length - 1) := by
  obtain ⟨m, hm⟩ : ∃ m, stages.length = m + 1 := ⟨stages.length - 1, by omega⟩
  rw [hm]
  have hm' : m + 1 - 1 = m := by omega
  rw [hm']
  funext k
  change (if m + 1 < stages.length then _ else fastHistory stages a s m) k = fastHistory stages a s m k
  rw [if_neg (by omega)]

/-- **Universal `NormalPiece` constructor from ANY kernel-checked `NormalSpec`!** -/
theorem normal_piece_of_spec {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (sp : NormalSpec) (hok : sp.ok = true)
    (lo : 2371 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (prime : Prime G) (slope : G.natDegree = 1)
    (hjd : jetDegree G ≤ sp.a) (hsd : seedDegree G ≤ sp.s)
    (hrows : ∀ st ∈ sp.stages,
      ∃ Q ∈ evaluated Crt (word M) st.1.shape
        (HelperSource.cutoffCount st.1.shape 179662 M.overhead.toNat st.2 - 1), ¬ G ∣ Q) :
    Nonempty (NormalPiece F Crt
      (Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)) sp.fee sp.eStop sp.vStop) := by
  unfold NormalSpec.ok planHeaderOk at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, List.all_eq_true, and_assoc] at hok
  obtain ⟨hpos, hr0, hall, ha2, ha7, hs0, hs56, hchar,
    hi0, hi1, hi2, hi3, hrb, htden, htnum, hsden, hlossB, hptB, hfeeB, heStopB, hvStopB⟩ := hok
  replace hpos : 0 < sp.stages.length := Nat.blt_eq.mp hpos
  replace hr0 : stageRes sp.stages 0 = 0 := Nat.eq_of_beq_eq_true hr0
  replace ha2 : 2 ≤ sp.a := Nat.le_of_ble_eq_true ha2
  replace ha7 : sp.a ≤ 7 := Nat.le_of_ble_eq_true ha7
  replace hs0 : 0 < sp.s := Nat.blt_eq.mp hs0
  replace hs56 : sp.s ≤ 56 := Nat.le_of_ble_eq_true hs56
  replace hchar : (2 * sp.a - 1) * sp.s < K1.p := Nat.blt_eq.mp hchar
  replace hi0 : fastInitCap sp.stages sp.a sp.s 0 < K1.p := Nat.blt_eq.mp hi0
  replace hi1 : fastInitCap sp.stages sp.a sp.s 1 < K1.p := Nat.blt_eq.mp hi1
  replace hi2 : fastInitCap sp.stages sp.a sp.s 2 < K1.p := Nat.blt_eq.mp hi2
  replace hi3 : fastInitCap sp.stages sp.a sp.s 3 < K1.p := Nat.blt_eq.mp hi3
  replace hrb : fastInitCap sp.stages sp.a sp.s 2 + 2 < K1.p := Nat.blt_eq.mp hrb
  replace htden : 0 < sp.τDen := Nat.blt_eq.mp htden
  replace htnum : sp.τNum ≤ sp.τDen := Nat.le_of_ble_eq_true htnum
  replace hsden : 0 < sp.scaleDen := Nat.blt_eq.mp hsden
  have hfee : sp.lossCap + sp.ptCap + fastFixedTail sp.stages sp.a sp.s ≤ sp.fee :=
    Nat.le_of_ble_eq_true hfeeB
  have hsim := simRun_sound sp.stages sp.a sp.s sp.τNum sp.τDen sp.scaleNum sp.scaleDen true
    htden htnum hsden sp.stages.length
  have hloss : fastEventLossLimit sp.stages sp.stages.length (fastNormalShape sp.stages) sp.a sp.s
      ((sp.τNum : ℚ) / sp.τDen) ((sp.scaleNum : ℚ) / sp.scaleDen) ≤ (sp.lossCap : ℚ) := by
    have hv := hsim.vacc; simp only [↓reduceIte] at hv
    rw [← hv]; exact qVal_le_nat hsim.hacc hlossB
  have hpt : fastPtBill sp.stages sp.stages.length (fastNormalShape sp.stages) sp.a sp.s ≤ (sp.ptCap : ℚ) := by
    have hv := hsim.vpt; simp only [↓reduceIte] at hv
    rw [← hv]; exact_mod_cast Nat.le_of_ble_eq_true hptB
  have heStop : fastHistory sp.stages sp.a sp.s (sp.stages.length - 1) 0 < (sp.eStop + 1 : ℚ) := by
    rw [← congrFun (fastHistory_len_eq sp.stages sp.a sp.s hpos) 0, ← hsim.vh0]
    simpa [Nat.add_eq] using qVal_lt_nat hsim.hh0 heStopB
  have hvStop : fastHistory sp.stages sp.a sp.s (sp.stages.length - 1) 1 < (sp.vStop + 1 : ℚ) := by
    rw [← congrFun (fastHistory_len_eq sp.stages sp.a sp.s hpos) 1, ← hsim.vh1]
    simpa [Nat.add_eq] using qVal_lt_nat hsim.hh1 hvStopB
  have hinit : ∀ k : Fin 4, fastInitCap sp.stages sp.a sp.s k < K1.p := by
    intro k; fin_cases k <;> assumption
  let plan := mkPlan sp.stages sp.a sp.s hpos hr0 hall ha2 hinit
  let τ : ℚ := (sp.τNum : ℚ) / (sp.τDen : ℚ)
  let sc : ℚ := (sp.scaleNum : ℚ) / (sp.scaleDen : ℚ)
  have ht0 : 0 ≤ τ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have ht1 : τ ≤ 1 := (div_le_one (by exact_mod_cast htden)).mpr (by exact_mod_cast htnum)
  have hloss' : (eventLossLimit plan plan.count plan.normalShape plan.history sp.a sp.s τ sc).ceil.toNat ≤
      sp.lossCap := by
    apply ceil_toNat_le
    change eventLossLimit plan sp.stages.length plan.normalShape plan.history sp.a sp.s τ sc ≤ _
    rw [mkPlan_normalShape_eq, mkPlan_eventLossLimit_eq _ _ _ ha2 ha7 hs56]
    exact hloss
  have hpt' : (P1_7_4.weightedBill plan.count (eventCut plan.normalShape 2)
      (fun _ k => (plan.initialCap k : ℚ))).ceil.toNat ≤ sp.ptCap := by
    apply ceil_toNat_le
    change P1_7_4.weightedBill sp.stages.length (eventCut plan.normalShape 2)
      (fun _ k => (fastInitCap sp.stages sp.a sp.s k : ℚ)) ≤ _
    rw [mkPlan_normalShape_eq, ← fastWeightedBill_eq]
    exact hpt
  have hfee' : eventFee plan plan.count plan.normalShape plan.history sp.a sp.s τ sc ≤ sp.fee := by
    unfold eventFee
    have htail : ((p + 1) * plan.initialCap 2 + plan.initialCap 3) + plan.initialCap 0 +
        (2 * sp.a - 1) * ((p + 1) * sp.s) = fastFixedTail sp.stages sp.a sp.s := rfl
    omega
  have hcred : ∀ k : Fin 4, (0 : ℚ) ≤ eventRunning plan plan.count plan.normalShape sp.a sp.s τ sc k := by
    intro k
    change (0 : ℚ) ≤ eventRunning plan sp.stages.length plan.normalShape sp.a sp.s τ sc k
    rw [mkPlan_normalShape_eq, mkPlan_eventRunning_eq _ _ _ ha2 ha7 hs56]
    fin_cases k
    · change (0 : ℚ) ≤ fastEventRunning sp.stages sp.stages.length (fastNormalShape sp.stages) sp.a sp.s τ sc 0
      have hv := hsim.vr0; simp only [↓reduceIte] at hv; rw [← hv]; unfold qVal; positivity
    · change (0 : ℚ) ≤ fastEventRunning sp.stages sp.stages.length (fastNormalShape sp.stages) sp.a sp.s τ sc 1
      have hv := hsim.vr1; simp only [↓reduceIte] at hv; rw [← hv]; unfold qVal; positivity
    · change (0 : ℚ) ≤ fastEventRunning sp.stages sp.stages.length (fastNormalShape sp.stages) sp.a sp.s τ sc 2
      have hv := hsim.vr2; simp only [↓reduceIte] at hv; rw [← hv]; unfold qVal; positivity
    · change (0 : ℚ) ≤ fastEventRunning sp.stages sp.stages.length (fastNormalShape sp.stages) sp.a sp.s τ sc 3
      have hv := hsim.vr3; simp only [↓reduceIte] at hv; rw [← hv]; unfold qVal; positivity
  have he' : plan.history (plan.count - 1) 0 < (sp.eStop + 1 : ℚ) := by
    rw [mkPlan_history_eq]; exact heStop
  have hv' : plan.history (plan.count - 1) 1 < (sp.vStop + 1 : ℚ) := by
    rw [mkPlan_history_eq]; exact hvStop
  have hwide : ∀ i : Fin plan.count,
      HelperSource.WidthGuard (plan.bank i) 179662 M.overhead.toNat (plan.reserve i) := by
    intro i
    have hm : sp.stages[i.val]'i.isLt ∈ sp.stages := List.getElem_mem i.isLt
    have hv := hall _ hm
    simp only [stageValid, Bool.and_eq_true] at hv
    have hwg : (sp.stages[i.val]'i.isLt).1.shape.B * (131071 - 2371) <
        (sp.stages[i.val]'i.isLt).1.shape.m * 179662 - 2 * 2428 * (sp.stages[i.val]'i.isLt).2 := by
      have h' := Nat.blt_eq.mp hv.2
      simp only [Nat.mul_eq, Nat.sub_eq] at h'
      omega
    have hb : plan.bank i = (sp.stages[i.val]'i.isLt).1 := by
      change stageBank sp.stages i.val = _; unfold stageBank; rw [getD_eq_get _ _ i.isLt]
    have hr : plan.reserve i = (sp.stages[i.val]'i.isLt).2 := by
      change stageRes sp.stages i.val = _; unfold stageRes; rw [getD_eq_get _ _ i.isLt]
    rw [hb, hr]
    exact widthGuard_of_endpoints _ _ _ lo hi hwg
  have hrows' : ∀ i : Fin plan.count,
      ∃ Q ∈ evaluated Crt (word M) (plan.bank i).shape (plan.cutoff M.overhead.toNat i), ¬ G ∣ Q := by
    intro i
    have hm : sp.stages[i.val]'i.isLt ∈ sp.stages := List.getElem_mem i.isLt
    have hb : plan.bank i = (sp.stages[i.val]'i.isLt).1 := by
      change stageBank sp.stages i.val = _; unfold stageBank; rw [getD_eq_get _ _ i.isLt]
    have hr : plan.reserve i = (sp.stages[i.val]'i.isLt).2 := by
      change stageRes sp.stages i.val = _; unfold stageRes; rw [getD_eq_get _ _ i.isLt]
    simpa only [Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan.cutoff,
      Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan.top, hb, hr] using hrows _ hm
  exact normal_piece_of_rows F Crt plan sp.a sp.s sp.fee sp.eStop sp.vStop τ sc
    ha2 hs0 hchar rfl ht0 ht1 hrb hfee' hcred he' hv' hi noPole residues
    prime slope hjd hsd hwide hrows'

/-- **Universal `EarlyPrice` cardinality bound from ANY kernel-checked `EarlySpec`!** -/
theorem early_card_of_spec {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (sp : EarlySpec) (hok : sp.ok = true)
    (lo : 2371 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (prime : Prime G) (slope : G.natDegree = 1) (hjd2 : 2 ≤ jetDegree G)
    (hjd : jetDegree G ≤ sp.a) (hsd : seedDegree G ≤ sp.s)
    (hrows : ∀ st ∈ sp.stages,
      ∃ Q ∈ evaluated Crt (word M) st.1.shape
        (HelperSource.cutoffCount st.1.shape 179662 M.overhead.toNat st.2 - 1), ¬ G ∣ Q) :
    (Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)).card ≤ sp.totalCap := by
  unfold EarlySpec.ok planHeaderOk at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, List.all_eq_true, and_assoc] at hok
  obtain ⟨hpos, hr0, hall, ha2, ha7, hs0, hs56, hchar,
    hi0, hi1, hi2, hi3, hrb, hstop, htden, htnum, hsden, hlossB, hptB, hfeeB,
    hc0B, hc1B, heStopB, hvStopB, htotB⟩ := hok
  replace hpos : 0 < sp.stages.length := Nat.blt_eq.mp hpos
  replace hr0 : stageRes sp.stages 0 = 0 := Nat.eq_of_beq_eq_true hr0
  replace ha2 : 2 ≤ sp.a := Nat.le_of_ble_eq_true ha2
  replace ha7 : sp.a ≤ 7 := Nat.le_of_ble_eq_true ha7
  replace hs0 : 0 < sp.s := Nat.blt_eq.mp hs0
  replace hs56 : sp.s ≤ 56 := Nat.le_of_ble_eq_true hs56
  replace hchar : (2 * sp.a - 1) * sp.s < K1.p := Nat.blt_eq.mp hchar
  replace hi0 : fastInitCap sp.stages sp.a sp.s 0 < K1.p := Nat.blt_eq.mp hi0
  replace hi1 : fastInitCap sp.stages sp.a sp.s 1 < K1.p := Nat.blt_eq.mp hi1
  replace hi2 : fastInitCap sp.stages sp.a sp.s 2 < K1.p := Nat.blt_eq.mp hi2
  replace hi3 : fastInitCap sp.stages sp.a sp.s 3 < K1.p := Nat.blt_eq.mp hi3
  replace hrb : fastInitCap sp.stages sp.a sp.s 2 + 2 < K1.p := Nat.blt_eq.mp hrb
  replace hstop : sp.stop < sp.stages.length := Nat.blt_eq.mp hstop
  replace htden : 0 < sp.τDen := Nat.blt_eq.mp htden
  replace htnum : sp.τNum ≤ sp.τDen := Nat.le_of_ble_eq_true htnum
  replace hsden : 0 < sp.scaleDen := Nat.blt_eq.mp hsden
  have hfee : sp.lossCap + sp.ptCap + fastFixedTail sp.stages sp.a sp.s ≤ sp.fee :=
    Nat.le_of_ble_eq_true hfeeB
  let sw := (2 * 262144 * 133499 * sp.s + 179662 - 1) / 179662 + 4
  let ow := ((2 * 262144 * 133499 * (sp.a - 1) * (179662 - 133499) +
      (262144 - 133499) * 179662) + 179662 * (179662 - 133499) - 1) /
      (179662 * (179662 - 133499)) + 4
  have htot : sp.fee + (sw ^ 2 - sp.c0) * sp.eStop + (2 * sw * ow - sp.c1) * sp.vStop ≤ sp.totalCap := by
    have h' := Nat.le_of_ble_eq_true htotB
    have hsw : Nat.add (Nat.div (Nat.sub (Nat.add (Nat.mul 69991923712 sp.s) 179662) 1) 179662) 4 = sw := rfl
    have how : Nat.add (Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul 3231037174317056 (Nat.sub sp.a 1)) 23112617990) 8293736906) 1) 8293736906) 4 = ow := by
      change (3231037174317056 * (sp.a - 1) + 23112617990 + 8293736906 - 1) / 8293736906 + 4 = _
      dsimp only [ow]; congr 2; congr 1; ring
    rw [hsw, how] at h'
    simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, pow_two] at h' ⊢
    exact h'
  have hsim := simRun_sound sp.stages sp.a sp.s sp.τNum sp.τDen sp.scaleNum sp.scaleDen false
    htden htnum hsden sp.stop
  have hloss : fastEventLossLimit sp.stages sp.stop (fastCutShape sp.stages) sp.a sp.s
      ((sp.τNum : ℚ) / sp.τDen) ((sp.scaleNum : ℚ) / sp.scaleDen) ≤ (sp.lossCap : ℚ) := by
    have hv := hsim.vacc; simp only [Bool.false_eq_true, ↓reduceIte] at hv
    rw [← hv]; exact qVal_le_nat hsim.hacc hlossB
  have hpt : fastPtBill sp.stages sp.stop (fastCutShape sp.stages) sp.a sp.s ≤ (sp.ptCap : ℚ) := by
    have hv := hsim.vpt; simp only [Bool.false_eq_true, ↓reduceIte] at hv
    rw [← hv]; exact_mod_cast Nat.le_of_ble_eq_true hptB
  have hr0q : (sp.c0 : ℚ) ≤ fastEventRunning sp.stages sp.stop (fastCutShape sp.stages) sp.a sp.s
      ((sp.τNum : ℚ) / sp.τDen) ((sp.scaleNum : ℚ) / sp.scaleDen) 0 := by
    have hv := hsim.vr0; simp only [Bool.false_eq_true, ↓reduceIte] at hv
    rw [← hv]; exact nat_le_qVal hsim.hr0 hc0B
  have hr1q : (sp.c1 : ℚ) ≤ fastEventRunning sp.stages sp.stop (fastCutShape sp.stages) sp.a sp.s
      ((sp.τNum : ℚ) / sp.τDen) ((sp.scaleNum : ℚ) / sp.scaleDen) 1 := by
    have hv := hsim.vr1; simp only [Bool.false_eq_true, ↓reduceIte] at hv
    rw [← hv]; exact nat_le_qVal hsim.hr1 hc1B
  have heStop : fastHistory sp.stages sp.a sp.s sp.stop 0 < (sp.eStop + 1 : ℚ) := by
    rw [← hsim.vh0]; simpa [Nat.add_eq] using qVal_lt_nat hsim.hh0 heStopB
  have hvStop : fastHistory sp.stages sp.a sp.s sp.stop 1 < (sp.vStop + 1 : ℚ) := by
    rw [← hsim.vh1]; simpa [Nat.add_eq] using qVal_lt_nat hsim.hh1 hvStopB
  have hinit : ∀ k : Fin 4, fastInitCap sp.stages sp.a sp.s k < K1.p := by
    intro k; fin_cases k <;> assumption
  let plan := mkPlan sp.stages sp.a sp.s hpos hr0 hall ha2 hinit
  let τ : ℚ := (sp.τNum : ℚ) / (sp.τDen : ℚ)
  let sc : ℚ := (sp.scaleNum : ℚ) / (sp.scaleDen : ℚ)
  let x : REarlyPrice := ⟨sp.a, sp.s, sp.stop, τ, sc, ![sp.c0, sp.c1, 0, 0], sp.fee⟩
  have ht0 : 0 ≤ τ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have ht1 : τ ≤ 1 := (div_le_one (by exact_mod_cast htden)).mpr (by exact_mod_cast htnum)
  have hloss' : (eventLossLimit plan sp.stop plan.cutShape plan.history sp.a sp.s τ sc).ceil.toNat ≤
      sp.lossCap := by
    apply ceil_toNat_le
    rw [mkPlan_cutShape_eq, mkPlan_eventLossLimit_eq _ _ _ ha2 ha7 hs56]
    exact hloss
  have hpt' : (P1_7_4.weightedBill sp.stop (eventCut plan.cutShape 2)
      (fun _ k => (plan.initialCap k : ℚ))).ceil.toNat ≤ sp.ptCap := by
    apply ceil_toNat_le
    change P1_7_4.weightedBill sp.stop (eventCut plan.cutShape 2)
      (fun _ k => (fastInitCap sp.stages sp.a sp.s k : ℚ)) ≤ _
    rw [mkPlan_cutShape_eq, ← fastWeightedBill_eq]
    exact hpt
  have hfee' : x.calculatedFee plan .near ≤ x.fee := by
    change eventFee plan sp.stop plan.cutShape plan.history sp.a sp.s τ sc ≤ sp.fee
    unfold eventFee
    have htail : ((p + 1) * plan.initialCap 2 + plan.initialCap 3) + plan.initialCap 0 +
        (2 * sp.a - 1) * ((p + 1) * sp.s) = fastFixedTail sp.stages sp.a sp.s := rfl
    omega
  have hret : ∀ k : Fin 4, (x.credit k : ℚ) ≤ x.running plan .near k := by
    intro k
    change ((![sp.c0, sp.c1, 0, 0] k : ℕ) : ℚ) ≤ eventRunning plan sp.stop plan.cutShape sp.a sp.s τ sc k
    rw [mkPlan_cutShape_eq, mkPlan_eventRunning_eq _ _ _ ha2 ha7 hs56]
    fin_cases k
    · simpa using hr0q
    · simpa using hr1q
    · change (0 : ℚ) ≤ fastEventRunning sp.stages sp.stop (fastCutShape sp.stages) sp.a sp.s τ sc 2
      have hv := hsim.vr2; simp only [Bool.false_eq_true, ↓reduceIte] at hv; rw [← hv]; unfold qVal; positivity
    · change (0 : ℚ) ≤ fastEventRunning sp.stages sp.stop (fastCutShape sp.stages) sp.a sp.s τ sc 3
      have hv := hsim.vr3; simp only [Bool.false_eq_true, ↓reduceIte] at hv; rw [← hv]; unfold qVal; positivity
  have hcert : x.Valid plan .near :=
    ⟨hstop, ha2, hs0, hchar, rfl, rfl, ht0, ht1, hrb, hfee', hret⟩
  have he' : plan.history x.stop 0 < (sp.eStop + 1 : ℚ) := by
    rw [mkPlan_history_eq]; exact heStop
  have hv' : plan.history x.stop 1 < (sp.vStop + 1 : ℚ) := by
    rw [mkPlan_history_eq]; exact hvStop
  have hwide : ∀ i : Fin plan.count,
      HelperSource.WidthGuard (plan.bank i) 179662 M.overhead.toNat (plan.reserve i) := by
    intro i
    have hm : sp.stages[i.val]'i.isLt ∈ sp.stages := List.getElem_mem i.isLt
    have hv := hall _ hm
    simp only [stageValid, Bool.and_eq_true] at hv
    have hwg : (sp.stages[i.val]'i.isLt).1.shape.B * (131071 - 2371) <
        (sp.stages[i.val]'i.isLt).1.shape.m * 179662 - 2 * 2428 * (sp.stages[i.val]'i.isLt).2 := by
      have h' := Nat.blt_eq.mp hv.2
      simp only [Nat.mul_eq, Nat.sub_eq] at h'
      omega
    have hb : plan.bank i = (sp.stages[i.val]'i.isLt).1 := by
      change stageBank sp.stages i.val = _; unfold stageBank; rw [getD_eq_get _ _ i.isLt]
    have hr : plan.reserve i = (sp.stages[i.val]'i.isLt).2 := by
      change stageRes sp.stages i.val = _; unfold stageRes; rw [getD_eq_get _ _ i.isLt]
    rw [hb, hr]
    exact widthGuard_of_endpoints _ _ _ lo hi hwg
  have hrows' : ∀ i : Fin plan.count,
      ∃ Q ∈ evaluated Crt (word M) (plan.bank i).shape (plan.cutoff M.overhead.toNat i), ¬ G ∣ Q := by
    intro i
    have hm : sp.stages[i.val]'i.isLt ∈ sp.stages := List.getElem_mem i.isLt
    have hb : plan.bank i = (sp.stages[i.val]'i.isLt).1 := by
      change stageBank sp.stages i.val = _; unfold stageBank; rw [getD_eq_get _ _ i.isLt]
    have hr : plan.reserve i = (sp.stages[i.val]'i.isLt).2 := by
      change stageRes sp.stages i.val = _; unfold stageRes; rw [getD_eq_get _ _ i.isLt]
    simpa only [Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan.cutoff,
      Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan.top, hb, hr] using hrows _ hm
  exact rescue_card_of_rows F Crt plan x hcert sp.eStop sp.vStop sp.totalCap he' hv' htot
    hi noPole residues prime slope hjd2 hjd hsd hwide hrows'

end
end Soundness

end Koala6976.Band2351.RescueSpecsCore
