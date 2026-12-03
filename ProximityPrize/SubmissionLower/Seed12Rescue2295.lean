import ProximityPrize.SubmissionLower.Order2DegenerateBound
import ProximityPrize.SubmissionLower.Z6969Pack0632

set_option Elab.async false
set_option maxHeartbeats 1000000

/-!
# Order-2 One-Shot Seed 1..18 Rescue on `[2295, 2329]`

Combines Case A (`jacDet G ≠ 0`, `Order2Substitution.caseA_zero_card_le`) and
Case B (`jacDet G = 0`, `Order2DegenerateBound.caseB_zero_card_le`) into a single
uniform one-shot zero-set bound for every prime linear seed `G` with `jetDegree G = 2`,
`seedDegree G ≤ s` (`1 ≤ s ≤ 18`), and `2295 ≤ M.overhead.toNat ≤ 2329`:

- `Koala6971.Order2.seedCap (s : ℕ) : ℕ` — exact integer cap for `s = 1..18`
  (`0.5316 Q` at `s = 1`, `22.2881 Q` at `s = 12`, `75.4676 Q` at `s = 18`).
- `Koala6971.Order2.seed_zero_card_le` — uniform `T.card ≤ seedCap s` theorem.
- `Koala6971.Order2.rescueBook2295 (s : ℕ) : Research6969.JointLedger.Book` — zero-mass
  rescue book `⟨seedCap s, 0, 0, 0⟩`.
- `Koala6971.Order2.pair_of_main_prefix` — drop-in `Research6969.TransitionPacket.Pair`
  builder with `P.rescue = ∅`, `P.bSrc = ∅`, `P.rescueGrade = 0` (eliminating `HighTerminal`).
-/

namespace Koala6971.Order2

noncomputable section

open K1 (K I p)
open K1_14 (L FX Jet jetAt)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (Active mass)
open K1_14_3 (Surface Parent)
open Lower6960.Far6969RescueGeometry (Model Family word OnSurface)
open Research6966
open Research6969
open scoped Classical BigOperators

/-- Exact one-shot integer cap on `{γ ∈ Γ | jetAt G (M.label γ) (F.scalar γ) = 0}.card`
for `s = 1..22` across `[2295, 2329]`, computed from `max (Case A) (tight Case B)` at
`d = 133400, a = 179720, n = 262144` (every `s = 1..22` is now bounded by Case A, with
tight Case B strictly smaller: `10.47 Q`, `12.52 Q`, `14.83 Q` at `s = 16, 17, 18` and
`26.84 Q` at `s = 22`). -/
def seedCap : ℕ → ℕ
  | 1  =>   531582913741972
  | 2  =>  1217641055989678
  | 3  =>  2058174426743117
  | 4  =>  3053183026002289
  | 5  =>  4202666853767195
  | 6  =>  5506625910037834
  | 7  =>  6965060194814206
  | 8  =>  8577969708096312
  | 9  => 10345354449884151
  | 10 => 12267214420177723
  | 11 => 14343549618977029
  | 12 => 16574360046282068
  | 13 => 18959645702092840
  | 14 => 21499406586409345
  | 15 => 24193642699231584
  | 16 => 27042354040559556
  | 17 => 30045540610393261
  | 18 => 33203202408732700
  | 19 => 36515339435577872
  | 20 => 39981951690928777
  | 21 => 43603039174785416
  | 22 => 47378601887147788
  | _  => 0

private theorem cap_nat_of_rat_lt {n k : ℕ} {q : ℚ}
    (hcap : (n : ℚ) ≤ q) (hround : q < (k : ℚ) + 1) : n ≤ k := by
  apply Nat.le_of_lt_succ
  exact_mod_cast hcap.trans_lt hround

private theorem caseA_rat_lt_seedCap_succ {s : ℕ} (hs1 : 1 ≤ s) (hs22 : s ≤ 22) :
    ((3 * ((p + 1) * s) : ℕ) : ℚ) +
      (((318 * s ^ 2 + 2 * (1500 + 96 * s) * s : ℕ) : ℚ)) *
        MarkedAdaptive.price (Fintype.card I) 133400 179720 ^ 2 <
      (seedCap s : ℚ) + 1 := by
  rw [MarkedAdaptive.price, show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]
  change ((3 * ((2130706433 + 1) * s) : ℕ) : ℚ) + _ < _
  interval_cases s <;> norm_num [seedCap]

private theorem caseB_rat_lt_seedCap_succ {s : ℕ} (hs1 : 1 ≤ s) (hs22 : s ≤ 22) :
    ((9 * ((p + 1) * s) + 3 * s : ℕ) : ℚ) +
      (((16 * s ^ 3 + 14 * s ^ 2 + 2 * s : ℕ) : ℚ)) *
        MarkedAdaptive.price (Fintype.card I) 133400 179720 ^ 2 <
      (seedCap s : ℚ) + 1 := by
  rw [MarkedAdaptive.price, show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]
  change ((9 * ((2130706433 + 1) * s) + 3 * s : ℕ) : ℚ) + _ < _
  interval_cases s <;> norm_num [seedCap]

/-- **MAIN ONE-SHOT RESCUE THEOREM (SEEDS 1..22 ON `[2295, 2329]`):**
For any prime linear seed `G` with `jetDegree G = 2`, `seedDegree G ≤ s` (`1 ≤ s ≤ 22`),
and any family `F` at overhead `2295 ≤ M.overhead.toNat ≤ 2329` with CRT pole data `Crt`,
any subset `T ⊆ Γ` on which `jetAt G` vanishes satisfies `T.card ≤ seedCap s`. -/
theorem seed_zero_card_le_22 {u del} {M : P1.ModelAt 33775 u del} {Γ T : Finset K}
    (F : P1.FamilyAt 179720 M Γ) (sub : T ⊆ Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (hlo : 2295 ≤ M.overhead.toNat) (hhi : M.overhead.toNat ≤ 2329)
    (hnoPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (hres : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} {s : ℕ} (hs1 : 1 ≤ s) (hs22 : s ≤ 22)
    (hprime : Prime G) (hslope : G.natDegree = 1) (hjet : jetDegree G = 2)
    (hseed : seedDegree G ≤ s)
    (hzeros : ∀ γ ∈ T, jetAt G (M.label γ) (F.scalar γ) = 0) :
    T.card ≤ seedCap s := by
  by_cases hJ : jacDet G = 0
  · exact cap_nat_of_rat_lt
      (caseB_zero_card_le_22 F sub hhi hs1 hs22 hprime hslope hjet hseed hJ hzeros)
      (caseB_rat_lt_seedCap_succ hs1 hs22)
  · exact cap_nat_of_rat_lt
      (caseA_zero_card_le_22 F sub Crt hlo hhi hnoPole (fun γ hγ => hres γ (sub hγ))
        hs1 hs22 hprime hslope hjet hseed hJ hzeros)
      (caseA_rat_lt_seedCap_succ hs1 hs22)

/-- Backwards-compatible `1 ≤ s ≤ 18` wrapper for `seed_zero_card_le_22`. -/
theorem seed_zero_card_le {u del} {M : P1.ModelAt 33775 u del} {Γ T : Finset K}
    (F : P1.FamilyAt 179720 M Γ) (sub : T ⊆ Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (hlo : 2295 ≤ M.overhead.toNat) (hhi : M.overhead.toNat ≤ 2329)
    (hnoPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (hres : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} {s : ℕ} (hs1 : 1 ≤ s) (hs18 : s ≤ 18)
    (hprime : Prime G) (hslope : G.natDegree = 1) (hjet : jetDegree G = 2)
    (hseed : seedDegree G ≤ s)
    (hzeros : ∀ γ ∈ T, jetAt G (M.label γ) (F.scalar γ) = 0) :
    T.card ≤ seedCap s :=
  seed_zero_card_le_22 F sub Crt hlo hhi hnoPole hres hs1 (by omega) hprime hslope hjet hseed hzeros

/-- Zero-mass one-shot rescue book for seed `s` on `[2295, 2329]`:
pays all zeros of `G` directly in `fee = seedCap s` with zero residual surfaces (`rescue = ∅`). -/
def rescueBook2295 (s : ℕ) : JointLedger.Book :=
  ⟨seedCap s, 0, 0, 0⟩

/-- **DROP-IN `TransitionPacket.Pair` BUILDER FOR SEEDS 1..22 ON `[2295, 2329]`:** -/
theorem pair_of_main_prefix_22 {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (hlo : 2295 ≤ M.overhead.toNat) (hhi : M.overhead.toNat ≤ 2329)
    (hnoPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (hres : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} {s : ℕ} (hs1 : 1 ≤ s) (hs22 : s ≤ 22)
    (hprime : Prime G) (hslope : G.natDegree = 1) (hjet : jetDegree G = 2)
    (hseed : seedDegree G ≤ s)
    {m : JointLedger.Book}
    (mainPaid : Finset K) (mainSurf : Finset Surface) (mainASrc : Finset (Ideal Ambient))
    (mainActive : ∀ Q ∈ mainASrc, Active Q)
    (mainGeo : ∀ q ∈ mainSurf, Parent q ∧
      TerminalBanks.Pass Crt (word M) 179720 SpreadCatalogue.shape q)
    (mainOrigin : ∀ q ∈ mainSurf, ∃ Q ∈ mainASrc, q.asIdeal = Q.comap toJet)
    (wm : Fin 4 → ℕ)
    (mainOrd : m.ordinateCredit = wm 0)
    (mainSeed : m.seedCredit = wm 1 + wm 2)
    (mainBill : mainPaid.card + (∑ k, wm k * mass mainASrc k) ≤ m.fee)
    (mainBounds : mass mainASrc 1 ≤ m.seedMass)
    (mainGrade : ℕ)
    (mainDegreeCap : mass mainASrc 0 ≤ mainGrade)
    (mainCover : ∀ γ ∈ Γ, jetAt G (M.label γ) (F.scalar γ) ≠ 0 →
      γ ∈ mainPaid ∨ ∃ q ∈ mainSurf, OnSurface F q γ) :
    ∃ P : TransitionPacket.Pair F Crt G m (rescueBook2295 s),
      P.mainGrade = mainGrade ∧ P.rescueGrade = 0 ∧ P.rescue = ∅ ∧ P.bSrc = ∅ := by
  classical
  let zeros : Finset K := Γ.filter fun γ => jetAt G (M.label γ) (F.scalar γ) = 0
  have hzeros_card : zeros.card ≤ seedCap s :=
    seed_zero_card_le_22 F (Finset.filter_subset _ Γ) Crt hlo hhi hnoPole hres
      hs1 hs22 hprime hslope hjet hseed (fun γ hγ => (Finset.mem_filter.mp hγ).2)
  let keep : Finset Surface := mainSurf.filter fun q => G ∉ q.asIdeal
  have hmass_empty (k : Fin 4) : mass (∅ : Finset (Ideal Ambient)) k = 0 := by
    simp [mass]
  refine ⟨⟨mainPaid ∪ zeros, keep, ∅, mainASrc, ∅, mainActive, by simp, ?_, by simp,
    fun q hq => mainOrigin q (Finset.mem_filter.mp hq).1, by simp,
    wm, fun _ => 0, mainOrd, mainSeed, rfl, rfl, ?_, mainBounds,
    by rw [hmass_empty]; exact Nat.zero_le _, mainGrade, 0, mainDegreeCap,
    by rw [hmass_empty], ?_⟩, rfl, rfl, rfl, rfl⟩
  · intro q hq
    have hp := mainGeo q (Finset.mem_filter.mp hq).1
    exact ⟨hp.1, hp.2, (Finset.mem_filter.mp hq).2⟩
  · have hunion : (mainPaid ∪ zeros).card ≤ mainPaid.card + zeros.card :=
      Finset.card_union_le mainPaid zeros
    have hzero_sum : (∑ k : Fin 4, (0 : ℕ) * mass (∅ : Finset (Ideal Ambient)) k) = 0 := by
      simp
    rw [hzero_sum, add_zero]
    change (mainPaid ∪ zeros).card + (∑ k, wm k * mass mainASrc k) ≤ m.fee + seedCap s
    omega
  · intro γ hγ
    by_cases hroot : jetAt G (M.label γ) (F.scalar γ) = 0
    · exact Or.inl (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, hroot⟩))
    · rcases mainCover γ hγ hroot with hpaid | ⟨q, hq, hon⟩
      · exact Or.inl (Finset.mem_union_left _ hpaid)
      · exact Or.inr (Or.inl ⟨hroot, q, Finset.mem_filter.mpr ⟨hq, fun owns => hroot (hon G owns)⟩, hon⟩)

/-- Backwards-compatible `1 ≤ s ≤ 18` wrapper for `pair_of_main_prefix_22`. -/
theorem pair_of_main_prefix {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (hlo : 2295 ≤ M.overhead.toNat) (hhi : M.overhead.toNat ≤ 2329)
    (hnoPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (hres : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} {s : ℕ} (hs1 : 1 ≤ s) (hs18 : s ≤ 18)
    (hprime : Prime G) (hslope : G.natDegree = 1) (hjet : jetDegree G = 2)
    (hseed : seedDegree G ≤ s)
    {m : JointLedger.Book}
    (mainPaid : Finset K) (mainSurf : Finset Surface) (mainASrc : Finset (Ideal Ambient))
    (mainActive : ∀ Q ∈ mainASrc, Active Q)
    (mainGeo : ∀ q ∈ mainSurf, Parent q ∧
      TerminalBanks.Pass Crt (word M) 179720 SpreadCatalogue.shape q)
    (mainOrigin : ∀ q ∈ mainSurf, ∃ Q ∈ mainASrc, q.asIdeal = Q.comap toJet)
    (wm : Fin 4 → ℕ)
    (mainOrd : m.ordinateCredit = wm 0)
    (mainSeed : m.seedCredit = wm 1 + wm 2)
    (mainBill : mainPaid.card + (∑ k, wm k * mass mainASrc k) ≤ m.fee)
    (mainBounds : mass mainASrc 1 ≤ m.seedMass)
    (mainGrade : ℕ)
    (mainDegreeCap : mass mainASrc 0 ≤ mainGrade)
    (mainCover : ∀ γ ∈ Γ, jetAt G (M.label γ) (F.scalar γ) ≠ 0 →
      γ ∈ mainPaid ∨ ∃ q ∈ mainSurf, OnSurface F q γ) :
    ∃ P : TransitionPacket.Pair F Crt G m (rescueBook2295 s),
      P.mainGrade = mainGrade ∧ P.rescueGrade = 0 ∧ P.rescue = ∅ ∧ P.bSrc = ∅ :=
  pair_of_main_prefix_22 F Crt hlo hhi hnoPole hres hs1 (by omega) hprime hslope hjet hseed
    mainPaid mainSurf mainASrc mainActive mainGeo mainOrigin wm mainOrd mainSeed mainBill
    mainBounds mainGrade mainDegreeCap mainCover

end

end Koala6971.Order2
