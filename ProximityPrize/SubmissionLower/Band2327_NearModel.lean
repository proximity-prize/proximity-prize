import ProximityPrize.SubmissionLower.Band2327_OrdinaryClaim
import ProximityPrize.SubmissionLower.Band2327_OrdChoose
import ProximityPrize.SubmissionLower.Band2327_NativeLight
import ProximityPrize.SubmissionLower.Band2327_ExactPrimary
import ProximityPrize.SubmissionLower.Band2327_Outer
import ProximityPrize.SubmissionLower.R6970Height2312Wide7

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 22000
set_option maxHeartbeats 4000000

namespace Koala6971.Band2327.NearModel
noncomputable section

open Finset Polynomial
open K1 (K I p)
open K1_14 (Jet Equation jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL evaluated)
open K1_14_2 (toJet UsesSeed)
open K1_14_2_2 (Active RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_3 (Surface Parent)
open _root_.Lower6960.Far6969RescueGeometry (Model Family OnSurface word)
open _root_.Lower6960.Prefix6969Early (Packet threshold seed)
open Research6970.Height2313.Lower6960.Prefix6969Main (Pricing Band)
open Research6970.Height2313.Lower6960.Prefix6969Main.RankBill (Pointwise)
open Research6970.Height2313.Lower6960.Prefix6969Early (UniformAllowed)
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank helperCutoff)
open _root_.Lower6960 _root_.Research6969 Research6966
open scoped Classical BigOperators

/-- Exact maximum allowed zero-locus cardinality `|Γ_zero(G)|` for each seed `s ∈ [1, 18]`
so that `ExactPrimary.Seed_s + Γ_zero` reprices directly into `OrdinaryBooks.near` (`237.50 Q`)
with `P.rescue = ∅` (ZERO `HighTerminal` tables!).
Compared against `Order2 (160, 222, 64, U = 1500)` one-shot fees (`0.53 Q .. 33.20 Q`),
every seed `1..18` has `+20.11 Q` to `+34.16 Q` of surplus margin! -/
def seedZeroBudget : ℕ → ℕ
  |  1 => 28933301358780063
  |  2 => 31415267441180191
  |  3 => 32866259337164476
  |  4 => 34979177656914390
  |  5 => 36263123538984555
  |  6 => 37781003424283636
  |  7 => 39758709224145717
  |  8 => 39812483910193921
  |  9 => 42407054266411189
  | 10 => 43644502686503497
  | 11 => 43601316981842427
  | 12 => 45226311539907265
  | 13 => 45994401400273362
  | 14 => 48619010410985418
  | 15 => 48327955882055298
  | 16 => 49413613358156784
  | 17 => 51918996042112624
  | 18 => 52110382715262057
  | _  => 0

/-- One-shot zero-locus bound for `Seed 1..18` (`deg_z = 1, jetDeg = 2, 1 ≤ seedDeg ≤ 18`),
discharged by the Order-2 Jet CRT Pole Bank (`Order2BankExists` / `Seed12Rescue2295`). -/
abbrev SeedZeroRescue (lo hi : ℕ) : Prop :=
  ∀ {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (_Crt : CRTLift D),
    lo ≤ M.overhead.toNat → M.overhead.toNat ≤ hi →
    (∀ j i, (D.block j).eval (nodeL i) ≠ 0) →
    (∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ)) →
    ∀ {G : Jet}, Prime G → G.natDegree = 1 →
      jetDegree G = 2 → 1 ≤ seedDegree G → seedDegree G ≤ 18 →
      (Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)).card ≤
        seedZeroBudget (seedDegree G)

/-- Only 3 ordinary books are needed on `[2326, 2329]` — `RepricedHelperCases0` and ALL 18
seeds `S1..S18` route straight into `OrdinaryBooks.near`, eliminating `cubicWide` and 100% of
`HighTerminal`! -/
inductive Outcome {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D) : Type where
  | ordinary : Packet F Crt _root_.Research6970.Height2313.OrdinaryBooks.near.fee
      _root_.Research6970.Height2313.OrdinaryBooks.near.ordinateCredit
      _root_.Research6970.Height2313.OrdinaryBooks.near.seedCredit 351
      _root_.Research6970.Height2313.OrdinaryBooks.near.seedMass → Outcome F Crt
  | quadratic19 : Packet F Crt Koala6971.Band2327.Books.nearQuadratic19_2326.fee
      Koala6971.Band2327.Books.nearQuadratic19_2326.ordinateCredit
      Koala6971.Band2327.Books.nearQuadratic19_2326.seedCredit 337
      Koala6971.Band2327.Books.nearQuadratic19_2326.seedMass → Outcome F Crt

private theorem cap_nat {n k : ℕ} {q : ℚ}
    (cap : (n : ℚ) ≤ q) (rounded : q < (k : ℚ) + 1) : n ≤ k := by
  apply Nat.le_of_lt_succ
  exact_mod_cast cap.trans_lt rounded

/-- Fold a `Prefix6969Main` ExactRank primary packet together with a one-shot bound on
`|Γ_zero(G)|` directly into a `Prefix6969Early.Packet` (`P.rescue = ∅`) and reprice into
`OrdinaryBooks.near`. -/
private theorem settle_seed_near
    {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    {main : Research6970.Height2313.Lower6960.Prefix6969Main.Plan} {mp : Pricing}
    (mainValid : main.Valid) (mainPrice : mp.Valid main Band.near)
    {a low floor lossCap mainFee : ℕ} (mDeg mWid zeroCap : ℕ)
    (mainSource : main.Sources 2326 (Band.near).last helperBank 128637 a low floor)
    (checked : Pointwise main mp Band.near lossCap)
    (hFeeEq : Research6970.Height2313.Lower6960.Prefix6969Main.RankBill.fee main Band.near lossCap = mainFee)
    (hmDeg : main.history main.last 0 < (mDeg : ℚ) + 1)
    (hmWid : main.history main.last 1 < (mWid : ℚ) + 1)
    (hmDegLe : mDeg ≤ 351) (hmWidLe : mWid ≤ 6143)
    (hBudget : mainFee + zeroCap +
      (_root_.Research6970.Height2313.OrdinaryBooks.near.ordinateCredit - mp.retainedCredit 0) * mDeg +
      (_root_.Research6970.Height2313.OrdinaryBooks.near.seedCredit -
        (mp.retainedCredit 1 + mp.retainedCredit 2)) * mWid ≤
      _root_.Research6970.Height2313.OrdinaryBooks.near.fee)
    (lo : 2326 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2329)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (known : PrefixRows.Common (evaluated Crt (word M) helperBank.shape
      (helperCutoff M.overhead.toNat)) G)
    (mainDegree : a ≤ jetDegree G) (mainSeed : low ≤ seedDegree G)
    (mainFloor : floor ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat)
      (131071 - M.overhead.toNat - 1) phys.raw)
    (hZero : (Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)).card ≤ zeroCap) :
    Nonempty (Outcome F Crt) := by
  obtain ⟨R, I, C, A, identity, mainCount, mainMass, mainGeom, mainOrigin, mainCover⟩ :=
    Research6970.Height2313.Lower6960.Prefix6969Main.main_prefix_rank_pointwise
      F Crt main mainValid Band.near mp mainPrice mainSource checked (by decide)
      lo (hi.trans (by decide)) noPole residues phys known mainDegree mainSeed mainFloor
  have ma (P) (mem : P ∈ I.final) : Active P := (I.kept_geom (mem_filter.mp mem).1).1
  obtain ⟨f, project⟩ := JointProjection.exists_product A (fun q h => (mainGeom q h).1)
  have measures := JointProjection.measures project I.final ma mainOrigin
  have credit := JointProjection.credit project I.final ma mainOrigin mp.retainedCredit
    (e := f.natDegree) (v := K1_14_4.seedDegree f) le_rfl le_rfl
  change _ ≤ mp.charge I.final at credit
  let zeroSet := Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)
  have raw : Packet F Crt (mainFee + zeroCap) (mp.retainedCredit 0)
      (mp.retainedCredit 1 + mp.retainedCredit 2) mDeg mWid :=
    ⟨C.paid ∪ zeroSet, A, f, project,
      fun q h => (mainGeom q h).1, fun q h => (mainGeom q h).2,
      measures.1.trans (cap_nat (mainMass 0) hmDeg),
      measures.2.trans (cap_nat (mainMass 1) hmWid),
      by
        have hu := card_union_le C.paid zeroSet
        have hZ' : zeroSet.card ≤ zeroCap := hZero
        rw [hFeeEq] at mainCount
        omega,
      by
        intro γ hγ
        by_cases hroot : jetAt G (M.label γ) (F.scalar γ) = 0
        · exact Or.inl (mem_union_right _ (mem_filter.mpr ⟨hγ, hroot⟩))
        · have inMain : γ ∈ R.marks := mem_filter.mpr ⟨hγ, by simpa only [identity] using hroot⟩
          rcases mainCover γ inMain with hpaid | hon
          · exact Or.inl (mem_union_left _ hpaid)
          · exact Or.inr hon⟩
  obtain ⟨P⟩ := raw.reprice
    (fee' := _root_.Research6970.Height2313.OrdinaryBooks.near.fee)
    (ord' := _root_.Research6970.Height2313.OrdinaryBooks.near.ordinateCredit)
    (seed' := _root_.Research6970.Height2313.OrdinaryBooks.near.seedCredit)
    (e' := 351) (v' := _root_.Research6970.Height2313.OrdinaryBooks.near.seedMass)
    hmDegLe hmWidLe hBudget
  exact ⟨.ordinary P⟩

private theorem helperBank_eq :
    helperBank = _root_.Research6969.TransitionBanks.bank154 10281 := rfl

private theorem route_seed18
    (hRescue : SeedZeroRescue 2326 2329)
    {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2326 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2329)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (known : PrefixRows.Common (evaluated Crt (word M) helperBank.shape
      (helperCutoff M.overhead.toNat)) G)
    (prime : Prime G) (slope : G.natDegree = 1) (quad : jetDegree G = 2)
    (sd : 1 ≤ seedDegree G) (sm18 : seedDegree G ≤ 18)
    (enough : threshold ⟨seedDegree G - 1, by omega⟩ ≤
      RawPhysicalDegree.weight (131071 - M.overhead.toNat)
        (131071 - M.overhead.toNat - 1) phys.raw) :
    Nonempty (Outcome F Crt) := by
  have hZero := hRescue F Crt lo hi noPole residues prime slope quad sd sm18
  have hDisj :
      seedDegree G = 1 ∨ seedDegree G = 2 ∨ seedDegree G = 3 ∨ seedDegree G = 4 ∨
      seedDegree G = 5 ∨ seedDegree G = 6 ∨ seedDegree G = 7 ∨ seedDegree G = 8 ∨
      seedDegree G = 9 ∨ seedDegree G = 10 ∨ seedDegree G = 11 ∨ seedDegree G = 12 ∨
      seedDegree G = 13 ∨ seedDegree G = 14 ∨ seedDegree G = 15 ∨ seedDegree G = 16 ∨
      seedDegree G = 17 ∨ seedDegree G = 18 := by omega
  rcases hDisj with
    hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs
  · have hIdx : (⟨seedDegree G - 1, by omega⟩ : Fin 56) = ⟨0, by decide⟩ := Fin.ext (by dsimp; omega)
    have hF : 308341 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw :=
      (by decide : 308341 ≤ threshold ⟨0, by decide⟩).trans (hIdx ▸ enough)
    have hZ : (Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)).card ≤ 28933301358780063 := by
      simpa only [hs, seedZeroBudget] using hZero
    exact settle_seed_near F Crt SeedOnePrimary.valid SeedOnePrimary.priced 286 5009 28933301358780063
      (helperBank_eq ▸ SeedOnePrimary.sources 10281 (by decide)) ExactPrimary.Seed01.pointwise ExactPrimary.Seed01.fee_eq
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      lo hi noPole residues phys known quad.ge (by omega) hF hZ
  · have hIdx : (⟨seedDegree G - 1, by omega⟩ : Fin 56) = ⟨1, by decide⟩ := Fin.ext (by dsimp; omega)
    have hF : 308334 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw :=
      (by decide : 308334 ≤ threshold ⟨1, by decide⟩).trans (hIdx ▸ enough)
    have hZ : (Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)).card ≤ 31415267441180191 := by
      simpa only [hs, seedZeroBudget] using hZero
    exact settle_seed_near F Crt SeedTwoPrimary.valid SeedTwoPrimary.priced 286 4934 31415267441180191
      (helperBank_eq ▸ SeedTwoPrimary.sources 10281 (by decide)) ExactPrimary.Seed02.pointwise ExactPrimary.Seed02.fee_eq
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      lo hi noPole residues phys known quad.ge (by omega) hF hZ
  · have hIdx : (⟨seedDegree G - 1, by omega⟩ : Fin 56) = ⟨2, by decide⟩ := Fin.ext (by dsimp; omega)
    have hF : 308320 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw :=
      (by decide : 308320 ≤ threshold ⟨2, by decide⟩).trans (hIdx ▸ enough)
    have hZ : (Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)).card ≤ 32866259337164476 := by
      simpa only [hs, seedZeroBudget] using hZero
    exact settle_seed_near F Crt SeedThreePrimary.valid SeedThreePrimary.priced 286 4899 32866259337164476
      (helperBank_eq ▸ SeedThreePrimary.sources 10281 (by decide)) ExactPrimary.Seed03.pointwise ExactPrimary.Seed03.fee_eq
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      lo hi noPole residues phys known quad.ge (by omega) hF hZ
  · have hIdx : (⟨seedDegree G - 1, by omega⟩ : Fin 56) = ⟨3, by decide⟩ := Fin.ext (by dsimp; omega)
    have hF : 308300 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw :=
      (by decide : 308300 ≤ threshold ⟨3, by decide⟩).trans (hIdx ▸ enough)
    have hZ : (Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)).card ≤ 34979177656914390 := by
      simpa only [hs, seedZeroBudget] using hZero
    exact settle_seed_near F Crt MainCases.HighQuadraticFinal2.valid MainCases.HighQuadraticFinal2.priced 335 5475 34979177656914390
      MainCases.HighQuadraticFinal2.sources ExactPrimary.Seed04.pointwise ExactPrimary.Seed04.fee_eq
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      lo hi noPole residues phys known quad.ge (by omega) hF hZ
  · have hIdx : (⟨seedDegree G - 1, by omega⟩ : Fin 56) = ⟨4, by decide⟩ := Fin.ext (by dsimp; omega)
    have hF : 308275 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw :=
      (by decide : 308275 ≤ threshold ⟨4, by decide⟩).trans (hIdx ▸ enough)
    have hZ : (Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)).card ≤ 36263123538984555 := by
      simpa only [hs, seedZeroBudget] using hZero
    exact settle_seed_near F Crt MainCases.HighQuadraticFinal3.valid MainCases.HighQuadraticFinal3.priced 335 5436 36263123538984555
      MainCases.HighQuadraticFinal3.sources ExactPrimary.Seed05.pointwise ExactPrimary.Seed05.fee_eq
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      lo hi noPole residues phys known quad.ge (by omega) hF hZ
  · have hIdx : (⟨seedDegree G - 1, by omega⟩ : Fin 56) = ⟨5, by decide⟩ := Fin.ext (by dsimp; omega)
    have hF : 308244 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw :=
      (by decide : 308244 ≤ threshold ⟨5, by decide⟩).trans (hIdx ▸ enough)
    have hZ : (Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)).card ≤ 37781003424283636 := by
      simpa only [hs, seedZeroBudget] using hZero
    exact settle_seed_near F Crt MainCases.HighQuadraticFinal4.valid MainCases.HighQuadraticFinal4.priced 335 5397 37781003424283636
      MainCases.HighQuadraticFinal4.sources ExactPrimary.Seed06.pointwise ExactPrimary.Seed06.fee_eq
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      lo hi noPole residues phys known quad.ge (by omega) hF hZ
  · have hIdx : (⟨seedDegree G - 1, by omega⟩ : Fin 56) = ⟨6, by decide⟩ := Fin.ext (by dsimp; omega)
    have hF : 308207 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw :=
      (by decide : 308207 ≤ threshold ⟨6, by decide⟩).trans (hIdx ▸ enough)
    have hZ : (Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)).card ≤ 39758709224145717 := by
      simpa only [hs, seedZeroBudget] using hZero
    exact settle_seed_near F Crt MainCases.HighQuadraticFinal5.valid MainCases.HighQuadraticFinal5.priced 335 5359 39758709224145717
      MainCases.HighQuadraticFinal5.sources ExactPrimary.Seed07.pointwise ExactPrimary.Seed07.fee_eq
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      lo hi noPole residues phys known quad.ge (by omega) hF hZ
  · have hIdx : (⟨seedDegree G - 1, by omega⟩ : Fin 56) = ⟨7, by decide⟩ := Fin.ext (by dsimp; omega)
    have hF : 308165 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw :=
      (by decide : 308165 ≤ threshold ⟨7, by decide⟩).trans (hIdx ▸ enough)
    have hZ : (Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)).card ≤ 39812483910193921 := by
      simpa only [hs, seedZeroBudget] using hZero
    exact settle_seed_near F Crt MainCases.HighQuadraticFinal6.valid MainCases.HighQuadraticFinal6.priced 335 5321 39812483910193921
      MainCases.HighQuadraticFinal6.sources ExactPrimary.Seed08.pointwise ExactPrimary.Seed08.fee_eq
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      lo hi noPole residues phys known quad.ge (by omega) hF hZ
  · have hIdx : (⟨seedDegree G - 1, by omega⟩ : Fin 56) = ⟨8, by decide⟩ := Fin.ext (by dsimp; omega)
    have hF : 308117 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw :=
      (by decide : 308117 ≤ threshold ⟨8, by decide⟩).trans (hIdx ▸ enough)
    have hZ : (Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)).card ≤ 42407054266411189 := by
      simpa only [hs, seedZeroBudget] using hZero
    exact settle_seed_near F Crt MainCases.HighQuadraticFinal7.valid MainCases.HighQuadraticFinal7.priced 335 5283 42407054266411189
      MainCases.HighQuadraticFinal7.sources ExactPrimary.Seed09.pointwise ExactPrimary.Seed09.fee_eq
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      lo hi noPole residues phys known quad.ge (by omega) hF hZ
  · have hIdx : (⟨seedDegree G - 1, by omega⟩ : Fin 56) = ⟨9, by decide⟩ := Fin.ext (by dsimp; omega)
    have hF : 308063 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw :=
      (by decide : 308063 ≤ threshold ⟨9, by decide⟩).trans (hIdx ▸ enough)
    have hZ : (Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)).card ≤ 43644502686503497 := by
      simpa only [hs, seedZeroBudget] using hZero
    exact settle_seed_near F Crt MainCases.HighQuadraticFinal8.valid MainCases.HighQuadraticFinal8.priced 335 5246 43644502686503497
      MainCases.HighQuadraticFinal8.sources ExactPrimary.Seed10.pointwise ExactPrimary.Seed10.fee_eq
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      lo hi noPole residues phys known quad.ge (by omega) hF hZ
  · have hIdx : (⟨seedDegree G - 1, by omega⟩ : Fin 56) = ⟨10, by decide⟩ := Fin.ext (by dsimp; omega)
    have hF : 308004 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw :=
      (by decide : 308004 ≤ threshold ⟨10, by decide⟩).trans (hIdx ▸ enough)
    have hZ : (Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)).card ≤ 43601316981842427 := by
      simpa only [hs, seedZeroBudget] using hZero
    exact settle_seed_near F Crt MainCases.HighQuadraticFinal9.valid MainCases.HighQuadraticFinal9.priced 335 5208 43601316981842427
      MainCases.HighQuadraticFinal9.sources ExactPrimary.Seed11.pointwise ExactPrimary.Seed11.fee_eq
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      lo hi noPole residues phys known quad.ge (by omega) hF hZ
  · have hIdx : (⟨seedDegree G - 1, by omega⟩ : Fin 56) = ⟨11, by decide⟩ := Fin.ext (by dsimp; omega)
    have hF : 307939 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw :=
      (by decide : 307939 ≤ threshold ⟨11, by decide⟩).trans (hIdx ▸ enough)
    have hZ : (Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)).card ≤ 45226311539907265 := by
      simpa only [hs, seedZeroBudget] using hZero
    exact settle_seed_near F Crt MainCases.HighQuadraticFinal10.valid MainCases.HighQuadraticFinal10.priced 335 5172 45226311539907265
      MainCases.HighQuadraticFinal10.sources ExactPrimary.Seed12.pointwise ExactPrimary.Seed12.fee_eq
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      lo hi noPole residues phys known quad.ge (by omega) hF hZ
  · have hIdx : (⟨seedDegree G - 1, by omega⟩ : Fin 56) = ⟨12, by decide⟩ := Fin.ext (by dsimp; omega)
    have hF : 307868 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw :=
      (by decide : 307868 ≤ threshold ⟨12, by decide⟩).trans (hIdx ▸ enough)
    have hZ : (Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)).card ≤ 45994401400273362 := by
      simpa only [hs, seedZeroBudget] using hZero
    exact settle_seed_near F Crt MainCases.HighQuadraticFinal11.valid MainCases.HighQuadraticFinal11.priced 335 5135 45994401400273362
      MainCases.HighQuadraticFinal11.sources ExactPrimary.Seed13.pointwise ExactPrimary.Seed13.fee_eq
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      lo hi noPole residues phys known quad.ge (by omega) hF hZ
  · have hIdx : (⟨seedDegree G - 1, by omega⟩ : Fin 56) = ⟨13, by decide⟩ := Fin.ext (by dsimp; omega)
    have hF : 307792 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw :=
      (by decide : 307792 ≤ threshold ⟨13, by decide⟩).trans (hIdx ▸ enough)
    have hZ : (Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)).card ≤ 48619010410985418 := by
      simpa only [hs, seedZeroBudget] using hZero
    exact settle_seed_near F Crt MainCases.HighQuadraticFinal12.valid MainCases.HighQuadraticFinal12.priced 335 5106 48619010410985418
      MainCases.HighQuadraticFinal12.sources ExactPrimary.Seed14.pointwise ExactPrimary.Seed14.fee_eq
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      lo hi noPole residues phys known quad.ge (by omega) hF hZ
  · have hIdx : (⟨seedDegree G - 1, by omega⟩ : Fin 56) = ⟨14, by decide⟩ := Fin.ext (by dsimp; omega)
    have hF : 307710 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw :=
      (by decide : 307710 ≤ threshold ⟨14, by decide⟩).trans (hIdx ▸ enough)
    have hZ : (Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)).card ≤ 48327955882055298 := by
      simpa only [hs, seedZeroBudget] using hZero
    exact settle_seed_near F Crt MainCases.HighQuadraticFinal13.valid MainCases.HighQuadraticFinal13.priced 335 5069 48327955882055298
      MainCases.HighQuadraticFinal13.sources ExactPrimary.Seed15.pointwise ExactPrimary.Seed15.fee_eq
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      lo hi noPole residues phys known quad.ge (by omega) hF hZ
  · have hIdx : (⟨seedDegree G - 1, by omega⟩ : Fin 56) = ⟨15, by decide⟩ := Fin.ext (by dsimp; omega)
    have hF : 307620 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw :=
      (by decide : 307620 ≤ threshold ⟨15, by decide⟩).trans (hIdx ▸ enough)
    have hZ : (Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)).card ≤ 49413613358156784 := by
      simpa only [hs, seedZeroBudget] using hZero
    exact settle_seed_near F Crt MainCases.HighQuadraticFinal14.valid MainCases.HighQuadraticFinal14.priced 335 5033 49413613358156784
      MainCases.HighQuadraticFinal14.sources ExactPrimary.Seed16.pointwise ExactPrimary.Seed16.fee_eq
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      lo hi noPole residues phys known quad.ge (by omega) hF hZ
  · have hIdx : (⟨seedDegree G - 1, by omega⟩ : Fin 56) = ⟨16, by decide⟩ := Fin.ext (by dsimp; omega)
    have hF : 307522 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw :=
      (by decide : 307522 ≤ threshold ⟨16, by decide⟩).trans (hIdx ▸ enough)
    have hZ : (Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)).card ≤ 51918996042112624 := by
      simpa only [hs, seedZeroBudget] using hZero
    exact settle_seed_near F Crt MainCases.HighQuadraticFinal15.valid MainCases.HighQuadraticFinal15.priced 335 4997 51918996042112624
      MainCases.HighQuadraticFinal15.sources ExactPrimary.Seed17.pointwise ExactPrimary.Seed17.fee_eq
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      lo hi noPole residues phys known quad.ge (by omega) hF hZ
  · have hIdx : (⟨seedDegree G - 1, by omega⟩ : Fin 56) = ⟨17, by decide⟩ := Fin.ext (by dsimp; omega)
    have hF : 307418 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw :=
      (by decide : 307418 ≤ threshold ⟨17, by decide⟩).trans (hIdx ▸ enough)
    have hZ : (Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)).card ≤ 52110382715262057 := by
      simpa only [hs, seedZeroBudget] using hZero
    exact settle_seed_near F Crt MainCases.HighQuadraticFinal16.valid MainCases.HighQuadraticFinal16.priced 335 4961 52110382715262057
      MainCases.HighQuadraticFinal16.sources ExactPrimary.Seed18.pointwise ExactPrimary.Seed18.fee_eq
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      lo hi noPole residues phys known quad.ge (by omega) hF hZ

theorem route
    (hRescue : SeedZeroRescue 2326 2329)
    {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2326 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2329)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ)) :
    Nonempty (Outcome F Crt) := by
  have hi5 : M.overhead.toNat ≤ 2335 := hi.trans (by decide)
  obtain ⟨R, unit | ⟨phys, common, slope, jd, jmax, sd, smax, jbound, floor⟩⟩ :=
    Koala6971.Band2327.Outer.split F Crt lo hi5 noPole residues
  · obtain ⟨raw⟩ := Research6970.Height2313.Lower6960.Prefix6969NearOuter.ordinary R
      (hi5.trans (by decide)) noPole residues (Or.inl unit)
    obtain ⟨P⟩ := raw.reprice
      (fee' := _root_.Research6970.Height2313.OrdinaryBooks.near.fee)
      (ord' := _root_.Research6970.Height2313.OrdinaryBooks.near.ordinateCredit)
      (seed' := _root_.Research6970.Height2313.OrdinaryBooks.near.seedCredit)
      (e' := 351) (v' := 6143) (by decide) (by decide) (by decide)
    exact ⟨.ordinary P⟩
  let G := R.out.exception
  have prime : Prime G := Prefix6969MiddleTransfer.prime_of_irred common.1
  by_cases affine : jetDegree G = 1
  · obtain ⟨raw⟩ := Research6970.Height2313.Lower6960.Prefix6969NearOuter.ordinary R
      (hi5.trans (by decide)) noPole residues (Or.inr ⟨prime, slope, affine, smax⟩)
    obtain ⟨P⟩ := raw.reprice
      (fee' := _root_.Research6970.Height2313.OrdinaryBooks.near.fee)
      (ord' := _root_.Research6970.Height2313.OrdinaryBooks.near.ordinateCredit)
      (seed' := _root_.Research6970.Height2313.OrdinaryBooks.near.seedCredit)
      (e' := 351) (v' := 6143) (by decide) (by decide) (by decide)
    exact ⟨.ordinary P⟩
  change 1 ≤ jetDegree G at jd
  change jetDegree G ≤ 7 at jmax
  change 1 ≤ seedDegree G at sd
  have nonlin : 2 ≤ jetDegree G := by omega
  have sm : seedDegree G ≤ 56 := jbound nonlin
  let a : Fin 6 := ⟨jetDegree G - 2, by omega⟩
  let j : Fin 56 := ⟨seedDegree G - 1, by omega⟩
  have ae : a.val + 2 = jetDegree G := by dsimp [a]; omega
  have se : seed j = seedDegree G := by dsimp [seed, j]; omega
  let W := RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw
  have high : jetDegree G = 2 → threshold j ≤ W → Nonempty (Outcome F Crt) := by
    intro quad enough
    by_cases sm18 : seedDegree G ≤ 18
    · exact route_seed18 hRescue F Crt lo hi noPole residues phys common prime slope quad sd sm18 enough
    by_cases seed19 : seedDegree G = 19
    · have j19 : j = (18 : Fin 56) := by apply Fin.ext; dsimp [j]; omega
      have physical : 307309 ≤ W := by rw [j19] at enough; exact enough
      obtain ⟨P⟩ := Early.NearSavedQuadraticSingletons0.data.run F Crt lo hi5 noPole residues
        phys common slope quad (by decide) seed19.ge seed19.le physical
      obtain ⟨Q⟩ := P.reprice
        (fee' := Koala6971.Band2327.Books.nearQuadratic19_2326.fee)
        (ord' := Koala6971.Band2327.Books.nearQuadratic19_2326.ordinateCredit)
        (seed' := Koala6971.Band2327.Books.nearQuadratic19_2326.seedCredit)
        (e' := 337) (v' := Koala6971.Band2327.Books.nearQuadratic19_2326.seedMass)
        (by decide) (by decide) (by rw [Early.NearSavedQuadraticSingletons0.fee_exact]; decide +kernel)
      exact ⟨.quadratic19 Q⟩
    by_cases seed20 : seedDegree G = 20
    · have j20 : j = (19 : Fin 56) := by apply Fin.ext; dsimp [j]; omega
      have physical : 307193 ≤ W := by rw [j20] at enough; exact enough
      obtain ⟨P⟩ := Early.NearSavedQuadraticSingletons1.data.run F Crt lo hi5 noPole residues
        phys common slope quad (by decide) seed20.ge seed20.le physical
      obtain ⟨Q⟩ := P.reprice
        (fee' := Koala6971.Band2327.Books.nearQuadratic19_2326.fee)
        (ord' := Koala6971.Band2327.Books.nearQuadratic19_2326.ordinateCredit)
        (seed' := Koala6971.Band2327.Books.nearQuadratic19_2326.seedCredit)
        (e' := 337) (v' := Koala6971.Band2327.Books.nearQuadratic19_2326.seedMass)
        (by decide) (by decide) (by rw [Early.NearSavedQuadraticSingletons1.fee_exact]; decide +kernel)
      exact ⟨.quadratic19 Q⟩
    have allowed : UniformAllowed (a.val + 2) (seed j) := by
      rw [ae, se, quad]; unfold UniformAllowed; omega
    obtain ⟨l, h, w, lower, upper, physfit, c, pay⟩ := Early.choose a j allowed (fun _ => by rw [se]; exact seed20)
    have first : a.val = 0 := by omega
    have physical : w ≤ W := (by simpa only [ite_eq_left first] using physfit : w ≤ threshold j).trans enough
    obtain ⟨P⟩ := c.run F Crt lo hi5 noPole residues phys common slope ae.symm
      (by omega) (se ▸ lower) (se ▸ upper) physical
    obtain ⟨Q⟩ := P.reprice pay.1 pay.2.1 pay.2.2
    exact ⟨.ordinary Q⟩
  by_cases quad : jetDegree G = 2
  · by_cases low : W < threshold j
    · obtain ⟨raw⟩ := NativeLight.native_light_packet F Crt lo hi5 noPole residues phys common slope quad j sd se.ge low
      obtain ⟨P⟩ := raw.reprice
        (fee' := _root_.Research6970.Height2313.OrdinaryBooks.near.fee)
        (ord' := _root_.Research6970.Height2313.OrdinaryBooks.near.ordinateCredit)
        (seed' := _root_.Research6970.Height2313.OrdinaryBooks.near.seedCredit)
        (e' := 351) (v' := 6143) (by decide) (by decide) (by decide)
      exact ⟨.ordinary P⟩
    · exact high quad (Nat.le_of_not_gt low)
  by_cases cubic : jetDegree G = 3 ∧ 41 ≤ seedDegree G
  · have fw : 385913 ≤ W := by
      have t := floor; change jetDegree G * 128736 - 1 ≤ W at t; rw [cubic.1] at t; omega
    obtain ⟨P⟩ := Early.NearSavedRepricedHelperCases0.data.run F Crt lo hi5 noPole residues phys common slope
      cubic.1 (by decide) cubic.2 sm fw
    obtain ⟨Q⟩ := P.reprice
      (fee' := _root_.Research6970.Height2313.OrdinaryBooks.near.fee)
      (ord' := _root_.Research6970.Height2313.OrdinaryBooks.near.ordinateCredit)
      (seed' := _root_.Research6970.Height2313.OrdinaryBooks.near.seedCredit)
      (e' := 351) (v' := _root_.Research6970.Height2313.OrdinaryBooks.near.seedMass)
      (by decide) (by decide) (by rw [Early.NearSavedRepricedHelperCases0.fee_exact]; decide +kernel)
    exact ⟨.ordinary Q⟩
  by_cases quintic : jetDegree G = 5 ∧ 26 ≤ seedDegree G ∧ seedDegree G ≤ 40
  · have fw : 643189 ≤ W := by
      have t := floor; change jetDegree G * 128736 - 1 ≤ W at t; rw [quintic.1] at t; omega
    obtain ⟨P⟩ := Early.NearSavedRepricedHelperCases1.data.run F Crt lo hi5 noPole residues phys common slope
      quintic.1 (by decide) quintic.2.1 quintic.2.2 fw
    obtain ⟨Q⟩ := P.reprice
      (fee' := _root_.Research6970.Height2313.OrdinaryBooks.near.fee)
      (ord' := _root_.Research6970.Height2313.OrdinaryBooks.near.ordinateCredit)
      (seed' := _root_.Research6970.Height2313.OrdinaryBooks.near.seedCredit)
      (e' := 351) (v' := _root_.Research6970.Height2313.OrdinaryBooks.near.seedMass)
      (by decide) (by decide) (by rw [Early.NearSavedRepricedHelperCases1.fee_exact]; decide +kernel)
    exact ⟨.ordinary Q⟩
  have allowed : UniformAllowed (a.val + 2) (seed j) := by
    rw [ae, se]; unfold UniformAllowed; omega
  have nz : a.val ≠ 0 := by omega
  obtain ⟨l, h, w, lower, upper, physfit, c, pay⟩ := Early.choose a j allowed (fun h0 => (nz h0).elim)
  have physical : w ≤ W := by
    simp only [ite_eq_right nz, ae] at physfit
    exact physfit.trans floor
  obtain ⟨P⟩ := c.run F Crt lo hi5 noPole residues phys common slope ae.symm
    (by omega) (se ▸ lower) (se ▸ upper) physical
  obtain ⟨Q⟩ := P.reprice pay.1 pay.2.1 pay.2.2
  exact ⟨.ordinary Q⟩

end
end Koala6971.Band2327.NearModel
