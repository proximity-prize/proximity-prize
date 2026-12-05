import ProximityPrize.SubmissionLower.Order2_6972Degen
import ProximityPrize.SubmissionLower.Z6969Pack0632

set_option Elab.async false
set_option maxHeartbeats 1200000

/-!
# Order-2 One-Shot Seed 1..30 Rescue on `[2283, 2350]` (`69.72`, `A = 179711`)

Combines Case A (`jacDet G ≠ 0`, `Koala6972.Order2.caseA_zero_card_le_30`) and
Case B (`jacDet G = 0`, `Koala6972.Order2.caseB_zero_card_le_30`) into a single
uniform one-shot zero-set bound for every prime linear seed `G` with `jetDegree G = 2`,
`seedDegree G ≤ s` (`1 ≤ s ≤ 30`), and `2283 ≤ M.overhead.toNat ≤ 2350`:

- `Koala6972.Order2.seedCap (s : ℕ) : ℕ` — exact integer cap for `s = 1..30`
  (`0.5318 Q` at `s = 1`, `16.5812 Q` at `s = 12`, `33.2170 Q` at `s = 18`,
  `47.3983 Q` at `s = 22`, `73.3064 Q` at `s = 28`, `83.1787 Q` at `s = 30`).
- `Koala6972.Order2.seed_zero_card_le_30` — uniform `T.card ≤ seedCap s` theorem
  (plus `seed_zero_card_le_28`, `seed_zero_card_le_22`, `seed_zero_card_le` wrappers).
- `Koala6972.Order2.rescueBook6972 (s : ℕ) : Research6969.JointLedger.Book` — zero-mass
  rescue book `⟨seedCap s, 0, 0, 0⟩`.
- `Koala6972.Order2.pair_of_main_prefix_30` — drop-in `Research6969.TransitionPacket.Pair`
  builder with `P.rescue = ∅`, `P.bSrc = ∅`, `P.rescueGrade = 0`
  (plus `pair_of_main_prefix_28`, `pair_of_main_prefix_22`, `pair_of_main_prefix` wrappers).
-/

namespace Koala6972.Order2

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
open Koala6971.Order2 (jacDet)
open scoped Classical BigOperators

/-- Exact one-shot integer cap on `{γ ∈ Γ | jetAt G (M.label γ) (F.scalar γ) = 0}.card`
for `s = 1..30` across `[2283, 2350]`, computed from `max (Case A) (tight Case B)` at
`d = 133421, a = 179711, n = 262144` (Case B < Case A for every `1 ≤ s ≤ 30`). -/
def seedCap : ℕ → ℕ
  | 1  =>   531803551073207
  | 2  =>  1218146447483446
  | 3  =>  2059028689230718
  | 4  =>  3054450276315022
  | 5  =>  4204411208736358
  | 6  =>  5508911486494726
  | 7  =>  6967951109590127
  | 8  =>  8581530078022560
  | 9  => 10349648391792025
  | 10 => 12272306050898523
  | 11 => 14349503055342053
  | 12 => 16581239405122615
  | 13 => 18967515100240209
  | 14 => 21508330140694836
  | 15 => 24203684526486495
  | 16 => 27053578257615186
  | 17 => 30058011334080909
  | 18 => 33216983755883665
  | 19 => 36530495523023453
  | 20 => 39998546635500273
  | 21 => 43621137093314126
  | 22 => 47398266896465010
  | 23 => 51329936044952927
  | 24 => 55416144538777877
  | 25 => 59656892377939858
  | 26 => 64052179562438872
  | 27 => 68602006092274918
  | 28 => 73306371967447996
  | 29 => 78165277187958107
  | 30 => 83178721753805250
  | _  => 0

private theorem cap_nat_of_rat_lt {n k : ℕ} {q : ℚ}
    (hcap : (n : ℚ) ≤ q) (hround : q < (k : ℚ) + 1) : n ≤ k := by
  apply Nat.le_of_lt_succ
  exact_mod_cast hcap.trans_lt hround

private theorem caseA_rat_lt_seedCap_succ {s : ℕ} (hs1 : 1 ≤ s) (hs30 : s ≤ 30) :
    ((3 * ((p + 1) * s) : ℕ) : ℚ) +
      (((318 * s ^ 2 + 2 * (1500 + 96 * s) * s : ℕ) : ℚ)) *
        MarkedAdaptive.price (Fintype.card I) 133421 179711 ^ 2 <
      (seedCap s : ℚ) + 1 := by
  rw [MarkedAdaptive.price, show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]
  change ((3 * ((2130706433 + 1) * s) : ℕ) : ℚ) + _ < _
  interval_cases s <;> norm_num [seedCap]

private theorem caseB_rat_lt_seedCap_succ {s : ℕ} (hs1 : 1 ≤ s) (hs30 : s ≤ 30) :
    ((9 * ((p + 1) * s) + 3 * s : ℕ) : ℚ) +
      (((16 * s ^ 3 + 14 * s ^ 2 + 2 * s : ℕ) : ℚ)) *
        MarkedAdaptive.price (Fintype.card I) 133421 179711 ^ 2 <
      (seedCap s : ℚ) + 1 := by
  rw [MarkedAdaptive.price, show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]
  change ((9 * ((2130706433 + 1) * s) + 3 * s : ℕ) : ℚ) + _ < _
  interval_cases s <;> norm_num [seedCap]

/-- **MAIN ONE-SHOT RESCUE THEOREM (SEEDS 1..30 ON `[2283, 2350]`):**
For any prime linear seed `G` with `jetDegree G = 2`, `seedDegree G ≤ s` (`1 ≤ s ≤ 30`),
and any family `F` at overhead `2283 ≤ M.overhead.toNat ≤ 2350` with CRT pole data `Crt`,
any subset `T ⊆ Γ` on which `jetAt G` vanishes satisfies `T.card ≤ seedCap s`. -/
theorem seed_zero_card_le_30 {u del} {M : P1.ModelAt 33793 u del} {Γ T : Finset K}
    (F : P1.FamilyAt 179711 M Γ) (sub : T ⊆ Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (hlo : 2283 ≤ M.overhead.toNat) (hhi : M.overhead.toNat ≤ 2350)
    (hnoPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (hres : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} {s : ℕ} (hs1 : 1 ≤ s) (hs30 : s ≤ 30)
    (hprime : Prime G) (hslope : G.natDegree = 1) (hjet : jetDegree G = 2)
    (hseed : seedDegree G ≤ s)
    (hzeros : ∀ γ ∈ T, jetAt G (M.label γ) (F.scalar γ) = 0) :
    T.card ≤ seedCap s := by
  by_cases hJ : jacDet G = 0
  · exact cap_nat_of_rat_lt
      (caseB_zero_card_le_30 F sub hhi hs1 hs30 hprime hslope hjet hseed hJ hzeros)
      (caseB_rat_lt_seedCap_succ hs1 hs30)
  · exact cap_nat_of_rat_lt
      (caseA_zero_card_le_30 F sub Crt hlo hhi hnoPole (fun γ hγ => hres γ (sub hγ))
        hs1 hs30 hprime hslope hjet hseed hJ hzeros)
      (caseA_rat_lt_seedCap_succ hs1 hs30)

/-- Convenience `1 ≤ s ≤ 28` wrapper for `seed_zero_card_le_30`. -/
theorem seed_zero_card_le_28 {u del} {M : P1.ModelAt 33793 u del} {Γ T : Finset K}
    (F : P1.FamilyAt 179711 M Γ) (sub : T ⊆ Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (hlo : 2283 ≤ M.overhead.toNat) (hhi : M.overhead.toNat ≤ 2350)
    (hnoPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (hres : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} {s : ℕ} (hs1 : 1 ≤ s) (hs28 : s ≤ 28)
    (hprime : Prime G) (hslope : G.natDegree = 1) (hjet : jetDegree G = 2)
    (hseed : seedDegree G ≤ s)
    (hzeros : ∀ γ ∈ T, jetAt G (M.label γ) (F.scalar γ) = 0) :
    T.card ≤ seedCap s :=
  seed_zero_card_le_30 F sub Crt hlo hhi hnoPole hres hs1 (by omega) hprime hslope hjet hseed hzeros

/-- Convenience `1 ≤ s ≤ 22` wrapper for `seed_zero_card_le_30`. -/
theorem seed_zero_card_le_22 {u del} {M : P1.ModelAt 33793 u del} {Γ T : Finset K}
    (F : P1.FamilyAt 179711 M Γ) (sub : T ⊆ Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (hlo : 2283 ≤ M.overhead.toNat) (hhi : M.overhead.toNat ≤ 2350)
    (hnoPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (hres : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} {s : ℕ} (hs1 : 1 ≤ s) (hs22 : s ≤ 22)
    (hprime : Prime G) (hslope : G.natDegree = 1) (hjet : jetDegree G = 2)
    (hseed : seedDegree G ≤ s)
    (hzeros : ∀ γ ∈ T, jetAt G (M.label γ) (F.scalar γ) = 0) :
    T.card ≤ seedCap s :=
  seed_zero_card_le_30 F sub Crt hlo hhi hnoPole hres hs1 (by omega) hprime hslope hjet hseed hzeros

/-- Convenience `1 ≤ s ≤ 18` wrapper for `seed_zero_card_le_30`. -/
theorem seed_zero_card_le {u del} {M : P1.ModelAt 33793 u del} {Γ T : Finset K}
    (F : P1.FamilyAt 179711 M Γ) (sub : T ⊆ Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (hlo : 2283 ≤ M.overhead.toNat) (hhi : M.overhead.toNat ≤ 2350)
    (hnoPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (hres : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} {s : ℕ} (hs1 : 1 ≤ s) (hs18 : s ≤ 18)
    (hprime : Prime G) (hslope : G.natDegree = 1) (hjet : jetDegree G = 2)
    (hseed : seedDegree G ≤ s)
    (hzeros : ∀ γ ∈ T, jetAt G (M.label γ) (F.scalar γ) = 0) :
    T.card ≤ seedCap s :=
  seed_zero_card_le_30 F sub Crt hlo hhi hnoPole hres hs1 (by omega) hprime hslope hjet hseed hzeros

/-- Zero-mass one-shot rescue book for seed `s` on `[2283, 2350]`:
pays all zeros of `G` directly in `fee = seedCap s` with zero residual surfaces (`rescue = ∅`). -/
def rescueBook6972 (s : ℕ) : JointLedger.Book :=
  ⟨seedCap s, 0, 0, 0⟩

/-- **DROP-IN `TransitionPacket.Pair` BUILDER FOR SEEDS 1..30 ON `[2283, 2350]`:** -/
theorem pair_of_main_prefix_30 {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (hlo : 2283 ≤ M.overhead.toNat) (hhi : M.overhead.toNat ≤ 2350)
    (hnoPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (hres : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} {s : ℕ} (hs1 : 1 ≤ s) (hs30 : s ≤ 30)
    (hprime : Prime G) (hslope : G.natDegree = 1) (hjet : jetDegree G = 2)
    (hseed : seedDegree G ≤ s)
    {m : JointLedger.Book}
    (mainPaid : Finset K) (mainSurf : Finset Surface) (mainASrc : Finset (Ideal Ambient))
    (mainActive : ∀ Q ∈ mainASrc, Active Q)
    (mainGeo : ∀ q ∈ mainSurf, Parent q ∧
      TerminalBanks.Pass Crt (word M) 179711 SpreadCatalogue.shape q)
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
    ∃ P : TransitionPacket.Pair F Crt G m (rescueBook6972 s),
      P.mainGrade = mainGrade ∧ P.rescueGrade = 0 ∧ P.rescue = ∅ ∧ P.bSrc = ∅ := by
  classical
  let zeros : Finset K := Γ.filter fun γ => jetAt G (M.label γ) (F.scalar γ) = 0
  have hzeros_card : zeros.card ≤ seedCap s :=
    seed_zero_card_le_30 F (Finset.filter_subset _ Γ) Crt hlo hhi hnoPole hres
      hs1 hs30 hprime hslope hjet hseed (fun γ hγ => (Finset.mem_filter.mp hγ).2)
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

/-- Convenience `1 ≤ s ≤ 22` wrapper for `pair_of_main_prefix_30`. -/
theorem pair_of_main_prefix_22 {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (hlo : 2283 ≤ M.overhead.toNat) (hhi : M.overhead.toNat ≤ 2350)
    (hnoPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (hres : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} {s : ℕ} (hs1 : 1 ≤ s) (hs22 : s ≤ 22)
    (hprime : Prime G) (hslope : G.natDegree = 1) (hjet : jetDegree G = 2)
    (hseed : seedDegree G ≤ s)
    {m : JointLedger.Book}
    (mainPaid : Finset K) (mainSurf : Finset Surface) (mainASrc : Finset (Ideal Ambient))
    (mainActive : ∀ Q ∈ mainASrc, Active Q)
    (mainGeo : ∀ q ∈ mainSurf, Parent q ∧
      TerminalBanks.Pass Crt (word M) 179711 SpreadCatalogue.shape q)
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
    ∃ P : TransitionPacket.Pair F Crt G m (rescueBook6972 s),
      P.mainGrade = mainGrade ∧ P.rescueGrade = 0 ∧ P.rescue = ∅ ∧ P.bSrc = ∅ :=
  pair_of_main_prefix_30 F Crt hlo hhi hnoPole hres hs1 (by omega) hprime hslope hjet hseed
    mainPaid mainSurf mainASrc mainActive mainGeo mainOrigin wm mainOrd mainSeed mainBill
    mainBounds mainGrade mainDegreeCap mainCover

/-- Convenience `1 ≤ s ≤ 18` wrapper for `pair_of_main_prefix_30`. -/
theorem pair_of_main_prefix {u del} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (hlo : 2283 ≤ M.overhead.toNat) (hhi : M.overhead.toNat ≤ 2350)
    (hnoPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (hres : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} {s : ℕ} (hs1 : 1 ≤ s) (hs18 : s ≤ 18)
    (hprime : Prime G) (hslope : G.natDegree = 1) (hjet : jetDegree G = 2)
    (hseed : seedDegree G ≤ s)
    {m : JointLedger.Book}
    (mainPaid : Finset K) (mainSurf : Finset Surface) (mainASrc : Finset (Ideal Ambient))
    (mainActive : ∀ Q ∈ mainASrc, Active Q)
    (mainGeo : ∀ q ∈ mainSurf, Parent q ∧
      TerminalBanks.Pass Crt (word M) 179711 SpreadCatalogue.shape q)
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
    ∃ P : TransitionPacket.Pair F Crt G m (rescueBook6972 s),
      P.mainGrade = mainGrade ∧ P.rescueGrade = 0 ∧ P.rescue = ∅ ∧ P.bSrc = ∅ :=
  pair_of_main_prefix_30 F Crt hlo hhi hnoPole hres hs1 (by omega) hprime hslope hjet hseed
    mainPaid mainSurf mainASrc mainActive mainGeo mainOrigin wm mainOrd mainSeed mainBill
    mainBounds mainGrade mainDegreeCap mainCover

end

end Koala6972.Order2
