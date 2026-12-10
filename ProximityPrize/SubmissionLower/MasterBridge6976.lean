import ProximityPrize.SubmissionLower.Protocol6976
import ProximityPrize.SubmissionLower.MasterBridge6977

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

/-!
# Master Closing Reduction for `ProtocolClaim 6976 1277 4059` (`A = 179,672`, `H = 33,911`)

Reuses the verified 69.78 foundation (`ScalarList6978`, `Anchor6978`, `NormalizeThin6978`,
`RankStep6978`, `Far6978Geometry`) and verified 69.77/69.78 transition bands (`Band2371_Count`,
`Band2429_Count`, `Band2581_Count`) verbatim via exact agreement monotonicity
(`179,652 ≤ 179,662 ≤ 179,672`), while preserving full `P1.FamilyAt 179672` agreement into:
- `LowWindow2350` (`[1, 2350]`, budget `274,798,147,300,660,833`),
- `Band2351Window` (`[2351, 2370]`, budget `274,800,650,880,719,608`),
- `Band2371Window` (`[2371, 2428]`, budget `274,800,672,187,783,938`),
- `Band2429Window` (`[2429, 2580]`, budget `274,800,733,978,270,495`),
- `Band2581Window` (`[2581, 2733]`, budget `274,800,895,911,959,403`).
-/

namespace Koala6976.Closing

open Polynomial FrobeniusLocator ProximityPrize.Benchmark
open Koala6978Front (K I Words node k amplitudeDegree heightCap)
open Koala6978Direction (Direction Regular excluded excluded_card_le cross_lift offset_of_anchor)
open Koala6978Normalize (normalize_with_amplitude)

noncomputable section

abbrev agreement76 : ℕ := 179672
abbrev heightCap76 : ℕ := 33871
abbrev countBudget : ℕ := 274980728111395087
abbrev listCap : ℕ := 74200296968640
abbrev mcaCap : ℕ := 274906527814426447
abbrev rankFee : ℕ := 72254385898043
abbrev fullAnchorFee : ℕ := 72254386179431
abbrev farStart : ℕ := 2734

/-- Overhead-dependent anchor exception reserve for models with `M.overhead ≥ w` (`H = 33,911`). -/
def anchorReserve (w : ℕ) : ℕ :=
  2130706433 * ((33911 - w) / 2) + 33911 + 262144 + 1

/-- Exact mark budget available for a window whose minimum overhead is `w`. -/
def windowBudget (w : ℕ) : ℕ :=
  mcaCap - rankFee - anchorReserve w

abbrev lowBudget76 : ℕ := 274798147300660833
abbrev band2351Budget76 : ℕ := 274800650880719608
abbrev band2371Budget76 : ℕ := 274800672187783938
abbrev band2429Budget76 : ℕ := 274800733978270495
abbrev band2581Budget76 : ℕ := 274800895911959403
abbrev farBudget76 : ℕ := 274801059976354744

/-- Monotonicity lift on bad marks (`179,662 ≤ 179,672`). -/
def liftBadMark76_77 {u : Words} {γ : K} (m : P1.BadMarkAt 179672 u γ) :
    P1.BadMarkAt 179662 u γ where
  support := m.support
  decoder := m.decoder
  agreement := (by decide : 179662 ≤ 179672).trans m.agreement
  degree := m.degree
  hits := m.hits
  nonjoint := m.nonjoint

/-- Monotonicity lift on bad marks (`179,652 ≤ 179,672`), preserving `support` and `decoder`
definitionally. -/
def liftBadMark76 {u : Words} {γ : K} (m : P1.BadMarkAt 179672 u γ) :
    P1.BadMarkAt 179652 u γ where
  support := m.support
  decoder := m.decoder
  agreement := (by decide : 179652 ≤ 179672).trans m.agreement
  degree := m.degree
  hits := m.hits
  nonjoint := m.nonjoint

/-- Monotonicity lift on anchored marks (`179,662 ≤ 179,672`) at any height cap `h`. -/
def liftMark76_77 {h : ℕ} {u : Words} {del : Finset I} {M : P1.ModelAt h u del}
    {γ : K} {S : Polynomial K} (m : P1.MarkAt (A := 179672) M γ S) :
    P1.MarkAt (A := 179662) M γ S where
  bad := liftBadMark76_77 m.bad
  avoids_deleted := m.avoids_deleted
  scalar_fixed := m.scalar_fixed
  scalar_degree := m.scalar_degree
  scalar_hits := m.scalar_hits
  pole_unit := m.pole_unit
  identity := m.identity

/-- Monotonicity lift on anchored marks (`179,652 ≤ 179,672`) at any height cap `h`. -/
def liftMark76 {h : ℕ} {u : Words} {del : Finset I} {M : P1.ModelAt h u del}
    {γ : K} {S : Polynomial K} (m : P1.MarkAt (A := 179672) M γ S) :
    P1.MarkAt (A := 179652) M γ S where
  bad := liftBadMark76 m.bad
  avoids_deleted := m.avoids_deleted
  scalar_fixed := m.scalar_fixed
  scalar_degree := m.scalar_degree
  scalar_hits := m.scalar_hits
  pole_unit := m.pole_unit
  identity := m.identity

/-- Monotonicity lift on anchored families (`179,662 ≤ 179,672`). -/
def liftFamily76_77 {h : ℕ} {u : Words} {del : Finset I} {M : P1.ModelAt h u del} {Γ : Finset K}
    (F : P1.FamilyAt 179672 M Γ) : P1.FamilyAt 179662 M Γ where
  scalar := F.scalar
  mark := fun γ hγ => liftMark76_77 (F.mark γ hγ)
  distinct := F.distinct

/-- Monotonicity lift on anchored families (`179,652 ≤ 179,672`). -/
def liftFamily76 {h : ℕ} {u : Words} {del : Finset I} {M : P1.ModelAt h u del} {Γ : Finset K}
    (F : P1.FamilyAt 179672 M Γ) : P1.FamilyAt 179652 M Γ where
  scalar := F.scalar
  mark := fun γ hγ => liftMark76 (F.mark γ hγ)
  distinct := F.distinct

/-- Monotonicity of scalar list bounds (`179,652 ≤ 179,672`). -/
theorem scalar_list_76 : CJ0.ScalarList agreement76 listCap := by
  intro w
  obtain ⟨hfin, hcard⟩ := Koala6978.ProfileList.scalar_list w
  have hsub : CJ0.close 179672 w ⊆ CJ0.close 179652 w :=
    fun f hf => ⟨hf.1, (by decide : 179652 ≤ 179672).trans hf.2⟩
  exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans hcard⟩

/-- Generic anchored family count bound on an overhead window `[lo, hi]` at `A = 179,672`,
`H = 33,911`. -/
def WindowBound (lo hi : ℤ) (cap : ℕ) : Prop :=
  ∀ (u : Words) (D : Finset I) (M : P1.ModelAt 33911 u D) (Γ : Finset K),
    P1.FamilyAt 179672 M Γ → lo ≤ M.overhead → M.overhead ≤ hi → Γ.card ≤ cap

/-- Lift any window bound proved at `A = 179,662` (`Band2371_Count`) directly to `A = 179,672`. -/
theorem windowBound_of_6977 {lo hi : ℤ} {cap : ℕ}
    (h : ∀ (u : Words) (D : Finset I) (M : P1.ModelAt 33911 u D) (Γ : Finset K),
      P1.FamilyAt 179662 M Γ → lo ≤ M.overhead → M.overhead ≤ hi → Γ.card ≤ cap) :
    WindowBound lo hi cap :=
  fun u D M Γ F hlo hhi => h u D M Γ (liftFamily76_77 F) hlo hhi

/-- Lift any window bound proved at `A = 179,652` (`Band2429_Count`, `Band2581_Count`,
`Far6978Geometry`) directly to `A = 179,672`. -/
theorem windowBound_of_6978 {lo hi : ℤ} {cap : ℕ}
    (h : ∀ (u : Words) (D : Finset I) (M : P1.ModelAt 33911 u D) (Γ : Finset K),
      P1.FamilyAt 179652 M Γ → lo ≤ M.overhead → M.overhead ≤ hi → Γ.card ≤ cap) :
    WindowBound lo hi cap :=
  fun u D M Γ F hlo hhi => h u D M Γ (liftFamily76 F) hlo hhi

/-- Window 1: Low height window `1 ≤ M.overhead ≤ 2350` (`w = 1` anchor reserve). -/
def LowWindow2350 : Prop := WindowBound 1 2350 lowBudget76

/-- Window 2A: Hard transition window `2351 ≤ M.overhead ≤ 2370` (`w = 2351` anchor reserve). -/
def Band2351Window : Prop := WindowBound 2351 2428 band2351Budget76

/-- Window 2B: Transition window `2371 ≤ M.overhead ≤ 2428` (`w = 2371` anchor reserve). -/
def Band2371Window : Prop := WindowBound 2371 2428 band2371Budget76

/-- Window 2C: Upper transition window `2429 ≤ M.overhead ≤ 2580` (`w = 2429` anchor reserve). -/
def Band2429Window : Prop := WindowBound 2429 2580 band2429Budget76

/-- Window 3: Upper transition window `2581 ≤ M.overhead ≤ 2733` (`w = 2581` anchor reserve). -/
def Band2581Window : Prop := WindowBound 2581 2733 band2581Budget76

/-- Window 4: Far height window `2734 ≤ M.overhead ≤ 33911` (`w = 2734` anchor reserve). -/
def FarWindow33911 : Prop := WindowBound 2734 33911 farBudget76

private theorem anchorReserve_le (w : ℕ) : anchorReserve w ≤ anchorReserve 0 := by
  unfold anchorReserve
  have hsub : (33911 - w) / 2 ≤ (33911 - 0) / 2 := Nat.div_le_div_right (Nat.sub_le _ _)
  have hmul := Nat.mul_le_mul_left 2130706433 hsub
  omega

private theorem windowBudget_add_le (w : ℕ) :
    windowBudget w + anchorReserve w + rankFee ≤ mcaCap := by
  have h0 : anchorReserve 0 + rankFee ≤ mcaCap := by
    unfold anchorReserve
    decide
  have hw := anchorReserve_le w
  unfold windowBudget
  omega

private theorem far_reserve_budget :
    farBudget76 + anchorReserve 2734 + rankFee ≤ mcaCap := by
  unfold anchorReserve
  decide

private theorem nonpos_reserve_budget :
    listCap + fullAnchorFee + rankFee ≤ mcaCap := by
  decide

private theorem cheap_anchor_budget :
    fullAnchorFee + rankFee ≤ mcaCap := by
  decide

theorem windowBudget_1_eq : windowBudget 1 = lowBudget76 := by
  unfold windowBudget anchorReserve; decide

theorem windowBudget_2351_eq : windowBudget 2351 = band2351Budget76 := by
  unfold windowBudget anchorReserve; decide

theorem windowBudget_2371_eq : windowBudget 2371 = band2371Budget76 := by
  unfold windowBudget anchorReserve; decide

theorem windowBudget_2429_eq : windowBudget 2429 = band2429Budget76 := by
  unfold windowBudget anchorReserve; decide

theorem windowBudget_2581_eq : windowBudget 2581 = band2581Budget76 := by
  unfold windowBudget anchorReserve; decide

theorem windowBudget_2734_eq : windowBudget 2734 = farBudget76 := by
  unfold windowBudget anchorReserve; decide

/-- Verified Rank 1–4 direction step reusing `RankStep6978` verbatim while preserving full
`P1.BadMarkAt 179672` marks avoiding the punctured set `D`. -/
theorem rank_direction_step_76 :
    ∀ (u : Words) (Γ : Finset K),
      (∀ γ ∈ Γ, Nonempty (P1.BadMarkAt 179672 u γ)) →
      Γ.card ≤ mcaCap ∨
        ∃ (D : Finset I) (_F : Direction u D) (N : Finset K),
          N ⊆ Γ ∧ Γ.card ≤ N.card + rankFee ∧
          ∀ γ ∈ N, ∃ m : P1.BadMarkAt 179672 u γ, Disjoint m.support D := by
  intro u Γ hΓ
  have hΓ78 : ∀ γ ∈ Γ, Nonempty (P1.BadMarkAt 179652 u γ) := by
    intro γ hγ
    obtain ⟨m⟩ := hΓ γ hγ
    exact ⟨liftBadMark76 m⟩
  rcases Front6978.rank_step_of_children
      Front6978_1.proof
      Front6978_2.proof
      (Front6978_3.of_children Front6978_3_1.proof Front6978_3_2.proof)
      (Front6978_4.of_children Front6978_4_1.proof Front6978_4_2.proof)
      u Γ hΓ78 with hDone | ⟨T, R, D, B, hu, _, hpar, hnorm, hsub, hcard, _⟩
  · exact Or.inl hDone
  · obtain ⟨F, _⟩ := Front6978_5.direction_of_rankThree hu B hpar hnorm
    refine Or.inr ⟨Front6978.fixedNodes R, F, Front6978.normalSlopes u Γ, hsub, hcard, ?_⟩
    intro γ hγ
    have hγΓ : γ ∈ Γ := hsub hγ
    have hγN : Front6978.Normal u γ := by
      classical
      exact (Finset.mem_filter.mp hγ).2
    obtain ⟨m76⟩ := hΓ γ hγΓ
    refine ⟨m76, Finset.disjoint_left.mpr ?_⟩
    intro i hiS hiD
    exact D.deleted_error γ hγN (liftBadMark76 m76) i hiD (m76.hits i hiS)

private theorem other_hits_76 {u : Words} {deleted : Finset I}
    {M : P1.ModelAt 33911 u deleted} {γ δ : K} {S : Polynomial K}
    (m : P1.MarkAt (A := 179672) M γ S) (n : P1.MarkAt (A := 179672) M δ S)
    (i : I) (hi : i ∈ m.bad.support) :
    n.bad.decoder.eval (node i) = u 0 i + δ * u 1 i := by
  have hd := Finset.disjoint_left.mp m.avoids_deleted hi
  have h0 := M.first_word i hd
  have h1 := M.second_word i hd
  have h := congrArg (eval (node i)) n.identity
  simp only [P1.ModelAt.decoder, P1.ModelAt.amplitude, P1.ModelAt.label, eval_sub,
    eval_mul, eval_C, eval_add, m.scalar_hits i hi] at h
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show M.E.eval (node i) * _ = 0 from ?_)).resolve_left (M.E_nodes i)
  linear_combination h - h0 - (δ - M.shift) * h1

private theorem same_scalar_label_76 {u : Words} {deleted : Finset I}
    {M : P1.ModelAt 33911 u deleted} {γ δ : K} {S : Polynomial K}
    (m : P1.MarkAt (A := 179672) M γ S) (n : P1.MarkAt (A := 179672) M δ S) : γ = δ := by
  by_contra hne
  let V := (δ - γ)⁻¹ • (n.bad.decoder - m.bad.decoder)
  have hd : δ - γ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hV : V.degree < k := Principal.degree_smul_lt _
    (Principal.degree_sub_lt n.bad.degree m.bad.degree)
  have hv (i : I) (hi : i ∈ m.bad.support) : V.eval (node i) = u 1 i := by
    simp only [V, eval_smul, eval_sub, smul_eq_mul, other_hits_76 m n i hi, m.bad.hits i hi]
    field_simp [hd]
    ring
  apply m.bad.nonjoint
  refine ⟨⟨m.bad.decoder - γ • V, Principal.degree_sub_lt m.bad.degree
    (Principal.degree_smul_lt _ hV), ?_⟩, ⟨V, hV, hv⟩⟩
  intro i hi
  simp only [eval_sub, eval_smul, smul_eq_mul, m.bad.hits i hi, hv i hi]
  ring

/-- Normalization from a `69.78` direction reusing `NormalizeThin6978.normalize_with_amplitude`
verbatim while preserving full `P1.FamilyAt 179672` marks. -/
theorem from_direction_76 {u : Words} {D : Finset I} (F : Direction u D)
    (Γ : Finset K) (bad : ∀ γ ∈ Γ, ∃ m : P1.BadMarkAt 179672 u γ, Disjoint m.support D) :
    Γ.card ≤ fullAnchorFee ∨
      ∃ book : Finset K, book ⊆ Γ ∧ book.card ≤ fullAnchorFee ∧
      ∃ M : P1.ModelAt 33911 u D, Nonempty (P1.FamilyAt 179672 M (Γ \ book)) ∧
        ∀ w : ℕ, (w : ℤ) ≤ M.overhead → book.card ≤ anchorReserve w := by
  classical
  by_cases hsmall : Γ.card ≤ fullAnchorFee
  · exact Or.inl hsmall
  right
  have height := F.height
  change F.U.natDegree + F.s + D.card ≤ 33911 at height
  let book := excluded F Γ
  have hbook : book ⊆ Γ := Finset.filter_subset _ _
  have hc := excluded_card_le F Γ
  change book.card ≤ (2130706433 + 1) * F.s + F.U.natDegree + 262144 + 1 at hc
  have hs0 : F.s ≤ 33911 := by omega
  have hp := Nat.mul_le_mul_left 2130706433 hs0
  have hbudget : book.card + 1 ≤ fullAnchorFee := by
    unfold fullAnchorFee
    omega
  let Δ := Γ \ book
  have hbig : 1 < Δ.card := by
    have hpart := Finset.card_sdiff_add_card_eq_card hbook
    change Δ.card + book.card = Γ.card at hpart
    omega
  have regular (δ : K) (hd : δ ∈ Δ) : Regular F δ := by
    obtain ⟨hin, hout⟩ := Finset.mem_sdiff.mp hd
    by_contra h
    exact hout (Finset.mem_filter.mpr ⟨hin, h⟩)
  have hex (g : Δ) : ∃ m : P1.BadMarkAt 179672 u g.val, Disjoint m.support D :=
    bad g.val (Finset.mem_sdiff.mp g.property).1
  choose m76 avoid76 using hex
  let m78 (g : Δ) : P1.BadMarkAt 179652 u g.val := liftBadMark76 (m76 g)
  have avoid78 (g : Δ) : Disjoint (m78 g).support D := avoid76 g
  obtain ⟨η, hη, ζ, hζ, hne⟩ := Finset.one_lt_card.mp hbig
  let a : Δ := ⟨η, hη⟩
  let b : Δ := ⟨ζ, hζ⟩
  obtain ⟨lift⟩ := cross_lift F
  obtain ⟨O⟩ := offset_of_anchor F lift (m78 a) (avoid78 a) (regular η hη)
  obtain ⟨M, S, marks, hbad, hs⟩ :=
    normalize_with_amplitude F height Δ regular m78 avoid78 a b hne.symm O
  have upgrade (g : Δ) : P1.MarkAt (A := 179672) M g.val (S g) := by
    have heq := hbad g
    refine
      { bad := m76 g
        avoids_deleted := avoid76 g
        scalar_fixed := (marks g).scalar_fixed
        scalar_degree := (marks g).scalar_degree
        scalar_hits := by
          intro i hi
          have hi' : i ∈ (marks g).bad.support := by rw [heq]; exact hi
          exact (marks g).scalar_hits i hi'
        pole_unit := (marks g).pole_unit
        identity := by
          have hid := (marks g).identity
          rw [heq] at hid
          exact hid }
  let scalar (γ : K) : Polynomial K := if hg : γ ∈ Δ then S ⟨γ, hg⟩ else 0
  have marked (γ : K) (hg : γ ∈ Δ) : P1.MarkAt (A := 179672) M γ (scalar γ) := by
    simpa only [scalar, dite_eq_left hg] using upgrade ⟨γ, hg⟩
  refine ⟨book, hbook, by omega, M, ⟨⟨scalar, marked, ?_⟩⟩, ?_⟩
  · intro γ hγ δ hδ eq
    exact same_scalar_label_76 (marked γ hγ) (eq ▸ marked δ hδ)
  · intro w hw
    rw [← hs] at hc height
    have hm := M.height_bound
    change (w : ℤ) ≤ (M.E.natDegree : ℤ) - M.factor.natDegree - amplitudeDegree M.A₀ M.A₁ at hw
    change M.E.natDegree + amplitudeDegree M.A₀ M.A₁ ≤ 33911 at hm
    have ha : amplitudeDegree M.A₀ M.A₁ ≤ (33911 - w) / 2 := by omega
    have hpw := Nat.mul_le_mul_left 2130706433 ha
    unfold anchorReserve
    omega

/-- Verified far-height window `2734 ≤ M.overhead ≤ 33911` (`Γ.card ≤ 272e15 ≤ farBudget76`),
reusing `Far6978Geometry` verbatim via `windowBound_of_6978`. -/
theorem far_window_33911 : FarWindow33911 :=
  windowBound_of_6978 fun _ _ M _ hF hlo hhi =>
    (Research6978.Far6978TerminalCount.count M hF hlo hhi).trans (by decide)

/-- Master flexible reduction for `69.76` (`A = 179,672`, `H = 33,911`). -/
theorem mark_bound_of_positive_cover
    (hPos : ∀ (u : Words) (D : Finset I) (M : P1.ModelAt 33911 u D) (Γ : Finset K),
      P1.FamilyAt 179672 M Γ → 1 ≤ M.overhead → M.overhead ≤ 2733 →
      ∃ w : ℕ, (w : ℤ) ≤ M.overhead ∧ Γ.card ≤ windowBudget w) :
    Koala6976.Protocol.MarkBound mcaCap := by
  intro u Γ hΓ
  rcases rank_direction_step_76 u Γ hΓ with hDone | ⟨D, F, N, _, hNcard, hNavoid⟩
  · exact hDone
  · rcases from_direction_76 F N hNavoid with
        hSmall | ⟨book, hbookSub, hbookFull, M, ⟨hFam⟩, hbookOver⟩
    · exact (hNcard.trans (Nat.add_le_add_right hSmall rankFee)).trans cheap_anchor_budget
    · have hpart : (N \ book).card + book.card = N.card :=
        Finset.card_sdiff_add_card_eq_card hbookSub
      have htotal : Γ.card ≤ (N \ book).card + book.card + rankFee := by
        omega
      have hwmax : M.overhead ≤ (heightCap : ℤ) := by
        have hh := M.height_bound
        change (M.E.natDegree : ℤ) - M.factor.natDegree - amplitudeDegree M.A₀ M.A₁ ≤ 33911
        omega
      by_cases hw0 : M.overhead ≤ 0
      · have hList : (N \ book).card ≤ listCap :=
          P1.anchored_list_count scalar_list_76 M (N \ book) hFam hw0
        exact (htotal.trans (Nat.add_le_add_right (Nat.add_le_add hList hbookFull) rankFee)).trans
          nonpos_reserve_budget
      · by_cases hwMid : M.overhead ≤ 2733
        · obtain ⟨w, hw, hCard⟩ := hPos u D M (N \ book) hFam (by omega) hwMid
          have hBook : book.card ≤ anchorReserve w := hbookOver w hw
          exact (htotal.trans (Nat.add_le_add_right (Nat.add_le_add hCard hBook) rankFee)).trans
            (windowBudget_add_le w)
        · have hCard := far_window_33911 u D M (N \ book) hFam (by omega) hwmax
          have hBook : book.card ≤ anchorReserve 2734 := hbookOver 2734 (by omega)
          exact (htotal.trans (Nat.add_le_add_right (Nat.add_le_add hCard hBook) rankFee)).trans
            far_reserve_budget

/-- End-to-end proof of `ProtocolClaim 6976 1277 4059` from any positive-overhead cover of `[1, 2733]`. -/
theorem protocol_of_positive_cover
    (hPos : ∀ (u : Words) (D : Finset I) (M : P1.ModelAt 33911 u D) (Γ : Finset K),
      P1.FamilyAt 179672 M Γ → 1 ≤ M.overhead → M.overhead ≤ 2733 →
      ∃ w : ℕ, (w : ℤ) ≤ M.overhead ∧ Γ.card ≤ windowBudget w) :
    ProtocolClaim 6976 1277 4059 :=
  Koala6976.Protocol.claim_of_frontier_caps scalar_list_76 (mark_bound_of_positive_cover hPos)

/-- Locked 5-window closing theorem for `ProtocolClaim 6976 1277 4059`:
- `LowWindow2350` (`[1, 2350]`, `A = 179,672`),
- `Band2351Window` (`[2351, 2370]`, `A = 179,672`),
- `Band2371Window` (`[2371, 2428]`, pluggable from `Band2371_Count` via `windowBound_of_6977`),
- `Band2429Window` (`[2429, 2580]`, pluggable from `Band2429_Count` via `windowBound_of_6978`),
- `Band2581Window` (`[2581, 2733]`, pluggable from `Band2581_Count` via `windowBound_of_6978`). -/
theorem protocol_of_five_windows
    (hLow : LowWindow2350)
    (hBand2351 : Band2351Window)
    (hBand2371 : Band2371Window)
    (hBand2429 : Band2429Window)
    (hBand2581 : Band2581Window) :
    ProtocolClaim 6976 1277 4059 := by
  apply protocol_of_positive_cover
  intro u D M Γ hFam h1 h2733
  by_cases hA : M.overhead ≤ 2350
  · exact ⟨1, h1, windowBudget_1_eq.symm ▸ hLow u D M Γ hFam h1 hA⟩
  · by_cases hB : M.overhead ≤ 2370
    · exact ⟨2351, by omega, windowBudget_2351_eq.symm ▸ hBand2351 u D M Γ hFam (by omega) (by omega)⟩
    · by_cases hC : M.overhead ≤ 2428
      · exact ⟨2371, by omega, windowBudget_2371_eq.symm ▸ hBand2371 u D M Γ hFam (by omega) hC⟩
      · by_cases hD : M.overhead ≤ 2580
        · exact ⟨2429, by omega, windowBudget_2429_eq.symm ▸ hBand2429 u D M Γ hFam (by omega) hD⟩
        · exact ⟨2581, by omega, windowBudget_2581_eq.symm ▸ hBand2581 u D M Γ hFam (by omega) h2733⟩

/-- Locked 4-window closing theorem for `ProtocolClaim 6976 1277 4059` (drops `Band2371`!):
- `LowWindow2350` (`[1, 2350]`, `A = 179,672`),
- `Band2351Window` (`[2351, 2428]`, `A = 179,672`),
- `Band2429Window` (`[2429, 2580]`, pluggable from `Band2429_Count` via `windowBound_of_6977`),
- `Band2581Window` (`[2581, 2733]`, pluggable from `Band2581_Count` via `windowBound_of_6977`). -/
theorem protocol_of_four_windows_6976
    (hLow : LowWindow2350)
    (hBand2351 : Band2351Window)
    (hBand2429 : Band2429Window)
    (hBand2581 : Band2581Window) :
    ProtocolClaim 6976 1277 4059 := by
  apply protocol_of_positive_cover
  intro u D M Γ hFam h1 h2733
  by_cases hA : M.overhead ≤ 2350
  · exact ⟨1, h1, windowBudget_1_eq.symm ▸ hLow u D M Γ hFam h1 hA⟩
  · by_cases hB : M.overhead ≤ 2428
    · exact ⟨2351, by omega, windowBudget_2351_eq.symm ▸ hBand2351 u D M Γ hFam (by omega) hB⟩
    · by_cases hD : M.overhead ≤ 2580
      · exact ⟨2429, by omega, windowBudget_2429_eq.symm ▸ hBand2429 u D M Γ hFam (by omega) hD⟩
      · exact ⟨2581, by omega, windowBudget_2581_eq.symm ▸ hBand2581 u D M Γ hFam (by omega) h2733⟩

end
end Koala6976.Closing
