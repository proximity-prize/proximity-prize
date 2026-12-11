import ProximityPrize.SubmissionLower.Band2351_BankRealAxis
import ProximityPrize.SubmissionLower.Band2351_PairBanks
import ProximityPrize.SubmissionLower.Band2351_SpreadWide

set_option Elab.async true
-- merged module: Band2351_OrdCore
section
set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-!
# `Band2351_OrdCore` — Parametric Ordinary-Claim Engine for `[2351, 2428]`

Supports BOTH triangular (`Research6969.OrdinaryBounds.Source`) and oriented rectangular
(`Band2351_BankRealAxis.BankRealAxis.avoiding`) avoiding sources, plus oriented rectangular
`RectPower` exclusion (`Band2351_BankRealAxis.RectPower.prohibit_on`), wired to
`Band2351.Classification` (`e ≥ 23` in 5 bands, with `SmallCertificates` covering `e ≤ 22`).
-/

namespace Koala6976.Band2351.OrdinaryBounds
open B2351
noncomputable section
open Research6966 B2351.Research6969 Finset Polynomial
open K1_14 (L FX Equation SeedBound)
open K1_14_1 (PoleData CRTLift evaluated evaluated_shape)
open K1_14_2_2_2_1 (seedDegree)
open K1_14_3 (Surface Parent SeedField)
open K1_14_4 (seedView seedDegree_pow)
open PadeNativeQuotient (Native)
open PhysicalWindow (Request Triangular Rectangle Cover)
open Koala6976.Band2351.BankNumbers (side)
open _root_.Research6966.HelperWindowIntervals (box axis)
open _root_.Research6966.HelperAvoidance (debitAt rectSlots)
open scoped Classical
set_option maxRecDepth 14000
set_option maxHeartbeats 0

/-- A unified avoiding source on `[first, last]`: either stock `Triangular` or oriented
`Rectangle` (`Band2351_BankRealAxis`). -/
inductive Source (first last : ℕ) where
  | tri (row : Request)
      (fits : TerminalWitness.Fits row first last SpreadWide.shape)
      (cover : ∃ ends, Cover (Triangular row) last first ends)
  | rect (row : Request) (short : ℕ)
      (fits : TerminalWitness.Fits row first last SpreadWide.shape)
      (shortLe : short ≤ row.shape.U)
      (cover : ∃ ends, Cover (Rectangle row short) last first ends)

def Source.req {first last} : Source first last → Request
  | .tri r _ _ => r
  | .rect r _ _ _ _ => r

/-- Effective seed lower bound required on `seedDegree G` for this source to apply.
For `.tri`, `row.seed ≤ seedDegree G`; for `.rect`, `2 * row.seed - 1 ≤ seedDegree G`. -/
def Source.seedFloor {first last} : Source first last → ℕ
  | .tri r _ _ => r.seed
  | .rect r _ _ _ _ => 2 * r.seed - 1

def step {first last} (c : Research6969.OrdinaryBounds.Cap) (t : Source first last)
    (a l wt : ℕ) (high : Option ℕ) : Research6969.OrdinaryBounds.Cap :=
  let r := t.req
  if r.jet = a ∧ 0 < t.seedFloor ∧ t.seedFloor ≤ l ∧ r.weight ≤ wt then
    ⟨min c.grade ((r.shape.B + (a - 1) * r.shape.J) / (r.reserve + 1)),
     match high with
     | some v => min c.seed ((r.shape.U + r.shape.J * v) / (r.reserve + 1))
     | none => c.seed⟩
  else c

def run {first last : ℕ} (a l wt : ℕ) (high : Option ℕ) :
    List (Source first last) → Research6969.OrdinaryBounds.Cap → Research6969.OrdinaryBounds.Cap
  | [], c => c
  | t :: ts, c => run a l wt high ts (step c t a l wt high)

private theorem box_eq_side (U short : ℕ) : box U short = side (U - short) short := by
  funext i; fin_cases i <;> rfl

private theorem axis_eq_side (seed : ℕ) : axis seed = side 0 seed := by
  funext i; fin_cases i <;> rfl

private theorem rectSlots_mono_seed (long short s1 s2 : ℕ) (h : s1 ≤ s2) (k : ℕ) :
    rectSlots (side long short) (side 0 s2) k ≤ rectSlots (side long short) (side 0 s1) k := by
  have one : (1 : Fin 2) ≠ 0 := by decide
  unfold rectSlots
  split
  · rename_i h2
    have h1 : ∀ i, k * side 0 s1 i ≤ side long short i := fun i =>
      (Nat.mul_le_mul_left k (by fin_cases i <;> simp [side, h])).trans (h2 i)
    rw [ite_eq_left h1]
    simp only [KoalaRect.area, side, one, ite_true, ite_false, Nat.mul_zero, Nat.sub_zero]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.sub_le_sub_left (Nat.mul_le_mul_left k h) _) _)
  · exact Nat.zero_le _

private theorem rect_bounds {row : Request} {short first last h u : ℕ} {ends : List ℕ}
    (fits : TerminalWitness.Fits row first last SpreadWide.shape)
    (shortLe : short ≤ row.shape.U)
    (cert : Cover (Rectangle row short) last first ends)
    (lo : first ≤ h) (hi : h ≤ last) (hp : 0 < h) (hl : h ≤ 131070)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Pade.Row SeedField} (N : Native G) (gp : G.primitive)
    (phys : HelperPhysicalModel.Model Crt N.poly)
    {S : Finset Surface} {H : Equation} (chosen : NativeWitnessBank.witnessed N S H)
    (deg : G.graphDegree = row.jet) (seeded : K1_14_2.UsesSeed N.poly)
    (physical : row.weight ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (lower : 2 * row.seed - 1 ≤ seedDegree N.poly)
    (uhi : ∀ j, SeedBound (N.poly.coeff j) u)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179672 SpreadWide.shape q) :
    (row.reserve + 1) * H.natDegree ≤ row.shape.B + (G.graphDegree - 1) * row.shape.J ∧
    (row.reserve + 1) * K1_14_4.seedDegree H ≤ row.shape.U + row.shape.J * u := by
  obtain ⟨l, r, lh, hr, rlast, ok⟩ := PhysicalWindow.covered cert lo hi
  have narrow_r : row.shape.J < 131071 - r := fits.narrow.trans_le (Nat.sub_le_sub_left rlast _)
  have hpos := PhysicalWindow.rectangle_positive row short hp lh hr narrow_r
    (fits.slope ▸ Nat.zero_lt_one) ok
  have hw := _root_.Lower6960.HelperSource.width_at_height row.bank 179672 first h row.reserve lo (by omega)
    fits.push fits.wide
  change row.shape.B * (131071 - h) < row.top h at hw
  have nz_h : 0 < row.top h := (Nat.zero_le _).trans_lt hw
  have cut : row.top h - 1 + 2 * h * row.reserve < row.shape.m * 179672 := by
    change 0 < row.shape.m * 179672 - 2 * h * row.reserve at nz_h
    change row.shape.m * 179672 - 2 * h * row.reserve - 1 + 2 * h * row.reserve < row.shape.m * 179672
    omega
  have half : row.seed ≤ ((2 * row.seed - 1) + 1) / 2 := by omega
  have sum_mono :
      (∑ W ∈ range (row.top h), debitAt row.shape h (row.top h) W row.jet row.slope row.weight
        (rectSlots (side (row.shape.U - short) short) (side 0 (((2 * row.seed - 1) + 1) / 2)))) ≤
      (∑ W ∈ range (row.top h), debitAt row.shape h (row.top h) W row.jet row.slope row.weight
        (rectSlots (box row.shape.U short) (axis row.seed))) := by
    apply sum_le_sum
    intro W _
    rw [box_eq_side, axis_eq_side]
    unfold debitAt
    exact Nat.mul_le_mul_left _ (rectSlots_mono_seed (row.shape.U - short) short row.seed _ half _)
  have one : (1 : Fin 2) ≠ 0 := by decide
  have area_eq : KoalaRect.area (box row.shape.U short) = (row.shape.U - short + 1) * (short + 1) := by
    simp [KoalaRect.area, box_eq_side, side, one]
  have deb_eq : KoalaRect.rectDebit h row.bank.nodeRows row.bank.poleMoment (box row.shape.U short) =
      (row.shape.U - short + 1) * (short + 1) * row.bank.nodeRows +
      h * (row.shape.U - short + short + 2) * row.bank.poleMoment := by
    simp [KoalaRect.rectDebit, KoalaRect.area, box_eq_side, side, one]
  have margin :
      (row.shape.U - short + 1) * (short + 1) * row.bank.nodeRows +
      h * (row.shape.U - short + short + 2) * row.bank.poleMoment +
      (∑ W ∈ range (row.top h), debitAt row.shape h (row.top h) W row.jet row.slope row.weight
        (rectSlots (side (row.shape.U - short) short) (side 0 (((2 * row.seed - 1) + 1) / 2)))) <
      (row.shape.U - short + 1) * (short + 1) *
        K1_14.shapeSum row.shape (fun q j => row.top h + j - q * (131071 - h)) := by
    rw [← deb_eq, ← area_eq]
    exact (Nat.add_le_add_left sum_mono _).trans_lt hpos
  have nd := NativeGraphMarks.slope_degree N gp
  have aCap : row.jet ≤ K1_14_2_2_2_1.jetDegree N.poly := by
    rw [← deg]; exact (HelperWeightCap.native_degree N gp).ge
  have bCap : row.slope ≤ N.poly.natDegree := by rw [fits.slope, nd]
  obtain ⟨Q, mem, avoid⟩ := Koala6976.Band2351.BankRealAxis.avoiding hp hl Crt word row.shape
    (row.shape.U - short) short phys (NativeWitnessBank.irreducible N gp) (by omega) seeded
    fits.seedChar aCap bCap physical lower (by omega) fits.rank.moment.2 nz_h hw.le
    fits.rank.nodes.le fits.rank.moment.1 margin
  have hdeg : (row.reserve + 1) * H.natDegree ≤ row.shape.B + (G.graphDegree - 1) * row.shape.J := by
    have hax : row.seed ≤ PadeNativeQuotient.axis N.poly 0 ∨ row.seed ≤ PadeNativeQuotient.axis N.poly 1 := by
      have hc := Koala6976.Band2351.BankNumbers.choose_axis (K1_14_2_2_2_1.seedVariables N.poly) lower
      have hhalf : row.seed ≤ ((2 * row.seed - 1) + 1) / 2 := by omega
      rcases hc with h0 | h1
      · exact Or.inl (hhalf.trans h0)
      · exact Or.inr (hhalf.trans h1)
    have axisHigh (j i : ℕ) (z : Fin 2) : ((N.poly.coeff j).coeff i).degreeOf z ≤ u :=
      (MvPolynomial.degreeOf_le_totalDegree _ _).trans (uhi j i)
    rcases hax with h0 | h1
    · exact (TerminalWitness.rectangle fits cert shortLe lo hi hp hl Crt word N gp phys chosen deg seeded
        physical 0 h0 (fun _ => u) axisHigh geo pass).1
    · exact (TerminalWitness.rectangle fits cert shortLe lo hi hp hl Crt word N gp phys chosen deg seeded
        physical 1 h1 (fun _ => u) axisHigh geo pass).1
  refine ⟨hdeg, ?_⟩
  have qn : Q ≠ 0 := fun eq => avoid (eq ▸ dvd_zero _)
  have coeff (j i : ℕ) (nz : (Q.coeff j).coeff i ≠ 0) := evaluated_shape Crt word mem j i nz
  have cap : Q.natDegree ≤ row.shape.J := by
    have z : (Q.coeff Q.natDegree).coeff Q.leadingCoeff.natDegree ≠ 0 := by
      rw [Polynomial.coeff_natDegree, Polynomial.coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr qn)
    exact (coeff _ _ z).2.1
  have qs (j : ℕ) : SeedBound (Q.coeff j) row.shape.U := by
    intro i
    by_cases nz : (Q.coeff j).coeff i = 0
    · simp [nz]
    · exact (coeff j i nz).2.2
  let _ := UniqueFactorizationMonoid.strongNormalizationMonoid (α := Equation)
  let _ := UniqueFactorizationMonoid.toNormalizedGCDMonoid Equation
  have eq := NativeProjectedWitness.graph_eq N gp
  have nz := TerminalProjection.integral_nonzero_of_avoids (NativeGraphExceptional.den N) (NativeGraphExceptional.rhs N) Q
    row.shape.J cap (NativeGraphExceptional.den_ne N gp) (eq ▸ N.primitive) (eq ▸ avoid)
  have div := chosen.2 Q row.shape.J (row.reserve + 1) cap (fun q hq =>
    TerminalBanks.retained_order Crt word (geo q hq) (pass q hq) fits.shape fits.order cut mem)
  have le := MvPolynomial.totalDegree_le_of_dvd_of_isDomain (map_dvd seedView div)
    ((map_ne_zero_iff _ seedView.injective).mpr nz)
  change K1_14_4.seedDegree (H ^ (row.reserve + 1)) ≤
    K1_14_4.seedDegree (TerminalProjection.cleared _ _ Q _) at le
  rw [seedDegree_pow chosen.1.primitive.ne_zero] at le
  exact le.trans (TotalSeedWitness.cleared_bound (NativeGraphExceptional.den N) (NativeGraphExceptional.rhs N) Q _ _ _
    (uhi 1) (fun i => by simpa [NativeGraphExceptional.rhs, Polynomial.coeff_neg] using uhi 0 i) cap qs)

theorem sound {first last : ℕ} (ts : List (Source first last)) {a lo wt h : ℕ} {high : Option ℕ}
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (hp : 0 < h) (hl : h ≤ 131070)
    (earlier : first ≤ h) (later : h ≤ last)
    {S : Finset Surface} (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179672 SpreadWide.shape q)
    {G : Pade.Row SeedField} (N : Native G) (gp : G.primitive) (deg : G.graphDegree = a)
    {H : Equation} (on : NativeWitnessBank.witnessed N S H) (low : lo ≤ seedDegree N.poly)
    (up : ∀ v, high = some v → seedDegree N.poly ≤ v)
    (phys : HelperPhysicalModel.Model Crt N.poly)
    (physical : wt ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (c : Research6969.OrdinaryBounds.Cap) (grade : H.natDegree ≤ c.grade)
    (seed : K1_14_4.seedDegree H ≤ c.seed) :
    H.natDegree ≤ (run a lo wt high ts c).grade ∧
    K1_14_4.seedDegree H ≤ (run a lo wt high ts c).seed := by
  induction ts generalizing c with
  | nil => exact ⟨grade, seed⟩
  | cons t ts ih =>
    have all (fitsH : t.req.jet = a ∧ 0 < t.seedFloor ∧ t.seedFloor ≤ lo ∧ t.req.weight ≤ wt)
        (v : ℕ) (cap : seedDegree N.poly ≤ v) :
        H.natDegree ≤ (t.req.shape.B + (a - 1) * t.req.shape.J) / (t.req.reserve + 1) ∧
        K1_14_4.seedDegree H ≤ (t.req.shape.U + t.req.shape.J * v) / (t.req.reserve + 1) := by
      obtain ⟨same, pos, floor, weight⟩ := fitsH
      have lower := floor.trans low
      have use := NearTerminal.seeded_of_positive (pos.trans_le lower)
      cases t with
      | tri row fits cov =>
        dsimp only [Source.req] at same weight ⊢
        obtain ⟨ends, cert⟩ := cov
        obtain ⟨g, sd⟩ := TerminalWitness.triangular fits cert earlier later hp hl Crt word N gp phys on
          (deg.trans same.symm) use (weight.trans physical) lower
          (fun j i => (K1_14_2_2_2_1.seedDegree_le ..).mp cap j i) geo pass
        rw [deg] at g
        exact ⟨(Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by simpa only [Nat.mul_comm H.natDegree] using g),
          (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by simpa only [Nat.mul_comm (K1_14_4.seedDegree H)] using sd)⟩
      | rect row short fits shortLe cov =>
        dsimp only [Source.req] at same weight ⊢
        obtain ⟨ends, cert⟩ := cov
        obtain ⟨g, sd⟩ := rect_bounds fits shortLe cert earlier later hp hl Crt word N gp phys on
          (deg.trans same.symm) use (weight.trans physical) lower
          (fun j i => (K1_14_2_2_2_1.seedDegree_le ..).mp cap j i) geo pass
        rw [deg] at g
        exact ⟨(Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by simpa only [Nat.mul_comm H.natDegree] using g),
          (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by simpa only [Nat.mul_comm (K1_14_4.seedDegree H)] using sd)⟩
    apply ih
    · dsimp only [step]; split
      · rename_i hfit; exact le_min grade (all hfit _ le_rfl).1
      · exact grade
    · dsimp only [step]; split
      · rename_i hfit
        cases hh : high with
        | none => exact seed
        | some v => exact le_min seed (all hfit v (up v hh)).2
      · exact seed

end
end Koala6976.Band2351.OrdinaryBounds

namespace Koala6976.Band2351.OrdinaryCell
open B2351
noncomputable section
open K1 (K I p)
open K1_14 (Jet Equation L FX atX jetAt)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open K1_14_2_2_2_1 (seedDegree)
open K1_14_3 (Parent Surface SeedField ProjectedProduct)
open _root_.Lower6960
open B2351.Research6969
open B2351.Lower6960.Far6969RescueGeometry (Model Family OnSurface word)
open Research6966
open PadeNativeQuotient (Native)
open JointLedger (Book)
open Finset Polynomial
open scoped Classical Differential
set_option maxRecDepth 14000
set_option maxHeartbeats 0

abbrev Method := Research6969.OrdinaryCell.Method
abbrev target : ℕ := 274800650880719608
abbrev lowBranch := Research6969.OrdinaryCell.lowBranch

structure Row (first last : ℕ) where
  lowerGrade : ℕ
  upperGrade : ℕ
  content : ℕ
  graph : ℕ
  lowerSeed : ℕ
  upperSeed : Option ℕ
  weight : ℕ
  sources : List (Koala6976.Band2351.OrdinaryBounds.Source first last)
  method : Method

def Row.off {l h} (b : Row l h) := b.content - b.graph
def Row.cap {l h} (b : Row l h) (m : Book) :=
  Koala6976.Band2351.OrdinaryBounds.run b.graph b.lowerSeed b.weight b.upperSeed b.sources
    ⟨b.upperGrade, m.seedMass⟩
def Row.width {l h} (b : Row l h) := b.upperSeed.getD 0
def Row.x {l h} (b : Row l h) := FastHeight.side (131071 + h) b.width
def Row.y {l h} (b : Row l h) := FastHeight.ordinate (131071 + h) (b.graph - 1)
def Row.bad {l h} (b : Row l h) := (2 * b.graph - 1) * ((p + 1) * b.width)

def Row.check {l h} (b : Row l h) (m : Book) (G : ℕ) : Prop :=
  let c := b.cap m
  let pay := OrdinaryLedger.due m G b.off b.lowerGrade c.grade c.seed
  b.content < b.lowerGrade ∧ 3 ≤ G ∧ b.off < 64 ∧ (2 * b.off - 1) * m.seedMass < p ∧
  match b.method with
  | .excluded => c.grade < b.lowerGrade - b.off
  | .marked => c.grade < 64 ∧ (2 * c.grade - 1) * c.seed < p ∧
      pay true (c.grade ^ 2 : ℕ) 0 (JointLedger.coefficient c.grade) ≤ target
  | .affine => b.graph = 1 ∧ b.upperSeed.isSome = true ∧ max 1 b.width < p ∧
      pay true (WholeAffine.fee (131071 + h) (max 1 b.width)) 0 0 ≤ target
  | .surface => 2 ≤ b.graph ∧ b.upperSeed.isSome = true ∧ (2 * b.graph - 1) * b.width < p ∧
      pay false b.bad (b.x ^ 2 : ℕ) (2 * b.x * b.y : ℕ) ≤ target
  | .ambient => 2 ≤ b.graph ∧ b.upperSeed.isSome = true ∧ (2 * b.graph - 1) * b.width < p ∧
      pay true (b.bad + 3 * b.y * b.x ^ 2 : ℕ) 0 0 ≤ target
  | .node fee cutoff => b.graph = 2 ∧ b.upperSeed.isSome = true ∧ 3 * b.width < p ∧
      NodeBudget.Valid h b.width cutoff fee ∧ pay true fee 0 0 ≤ target

instance {l h} (b : Row l h) (m : Book) (G : ℕ) : Decidable (b.check m G) := by
  unfold Row.check; cases b.method <;> infer_instance


def remaining391 {u del} {M : Model u del} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {fee ord seed e v : ℕ}
    (P : Koala6976.Band2351.Packet530k.Packet F Crt fee ord seed e v) : Finset K := Γ \ P.paid

theorem remaining_marks530 {u del} {M : Model u del} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {fee ord seed e v : ℕ}
    (P : Koala6976.Band2351.Packet530k.Packet F Crt fee ord seed e v) :
    ∀ z ∈ remaining391 P, ∃ q ∈ P.parents, OnSurface F q z :=
  fun z hz => (P.cover z (mem_sdiff.mp hz).1).resolve_left (mem_sdiff.mp hz).2

theorem owners530 {u del} {M : Model u del} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {fee ord seed e v : ℕ}
    (P : Koala6976.Band2351.Packet530k.Packet F Crt fee ord seed e v)
    {G : Pade.Row SeedField} (N : Native G) {H J : Equation}
    (S : OffFirst.Parts F (remaining391 P) P.parents N.poly P.projected H J) :
    NativeAffineRows.Owned F S.onLabels (NearBook.owning N.poly P.parents) N := by
  intro z hz
  obtain ⟨q, hq, atQ⟩ := S.onSurface z hz
  exact ⟨q, hq, (mem_filter.mp hq).2, atQ⟩

theorem laws391 {u del} {M : Model u del} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {fee ord seed e v : ℕ}
    (P : Koala6976.Band2351.Packet530k.Packet F Crt fee ord seed e v)
    {G : Pade.Row SeedField} (N : Native G) {H J : Equation}
    (S : OffFirst.Parts F (remaining391 P) P.parents N.poly P.projected H J)
    (gp : G.primitive) : ∀ z ∈ S.onLabels, WordRates.law F N z :=
  fun z hz => by obtain ⟨_, _, hit, atQ⟩ := owners530 P N S z hz; exact NativeGraphMarks.mark_law N gp hit atQ

theorem invoice530 {u del} {M : Model u del} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {m : Book} {gc : ℕ}
    (P : Koala6976.Band2351.Packet530k.Packet F Crt m.fee m.ordinateCredit m.seedCredit gc m.seedMass)
    {G : Pade.Row SeedField} (N : Native G) {H J : Equation}
    (S : OffFirst.Parts F (remaining391 P) P.parents N.poly P.projected H J)
    (hi : M.overhead.toNat ≤ 2733) (degreeCap : 3 ≤ gc)
    (moff : JointProjection.Product (NearBook.outside N.poly P.parents) J)
    {off minG maxOn maxSeed : ℕ} (offDeg : J.natDegree ≤ off) (tiny : off < 64)
    (safe : (2 * off - 1) * m.seedMass < p) (lower : minG ≤ P.projected.natDegree)
    (gd : S.onEq.natDegree ≤ maxOn) (seed : K1_14_4.seedDegree S.onEq ≤ maxSeed)
    (mode : Bool) (fixed y z : ℤ)
    (onCost : (S.onLabels.card : ℤ) ≤ (gc : ℤ) ^ 2 + fixed + y * S.onEq.natDegree + z * K1_14_4.seedDegree S.onEq) :
    (Γ.card : ℤ) ≤ OrdinaryLedger.due m gc off minG maxOn maxSeed mode fixed y z := by
  let v := K1_14_4.seedDegree J
  have cap : v ≤ m.seedMass := ((Nat.le_add_right ..).trans_eq S.seed).trans P.seed_cap
  have pay := JointMarked.owned_count F (S.offSub.trans sdiff_subset) hi J moff.primitive moff.separable
    (offDeg.trans_lt tiny) le_rfl ((Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 offDeg) _) cap).trans_lt safe)
    S.offRoots
  have tail := pay.trans (GraphLedger.marked_fee offDeg ((Nat.le_add_right ..).trans (S.degree.le.trans P.degree_cap)) degreeCap)
  have total : Γ.card ≤ P.paid.card + (S.onLabels.card + S.offLabels.card) := by
    rw [S.partition, Nat.add_comm]
    exact card_le_card_sdiff_add_card
  have prefixPaid : P.paid.card + m.ordinateCredit * (S.onEq.natDegree + J.natDegree) +
      m.seedCredit * (K1_14_4.seedDegree S.onEq + v) ≤ m.fee := by
    rw [Nat.add_comm S.onEq.natDegree, S.degree]
    change _ + m.seedCredit * (K1_14_4.seedDegree S.onEq + K1_14_4.seedDegree J) ≤ m.fee
    rw [Nat.add_comm (K1_14_4.seedDegree S.onEq), S.seed]
    exact P.bill
  have ground : minG ≤ S.onEq.natDegree + J.natDegree := by rw [Nat.add_comm, S.degree]; exact lower
  have seedCap : K1_14_4.seedDegree S.onEq + v ≤ m.seedMass := by
    rw [Nat.add_comm]; exact S.seed.le.trans P.seed_cap
  exact OrdinaryLedger.counts m gc off minG maxOn maxSeed mode fixed y z total prefixPaid offDeg ground gd seed seedCap
    onCost (by exact_mod_cast tail)

theorem proves {first last} (b : Row first last) {m : Book} {GCap : ℕ} (ok : b.check m GCap)
    {u del} {M : Model u del} {Γ} (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6976.Band2351.Packet530k.Packet F Crt m.fee m.ordinateCredit m.seedCredit GCap m.seedMass)
    (start : 0 < first) (stop : last ≤ 2733) (lo : first ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ last)
    (pr : ProjectedProduct P.parents P.projected) (e : b.lowerGrade ≤ P.projected.natDegree)
    (E : P.projected.natDegree ≤ b.upperGrade)
    {G : Pade.Row SeedField} (N : Native G) (gp : G.primitive) (a : G.graphDegree = b.graph)
    (ctrl : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) b.content)
    (lower : b.lowerSeed ≤ seedDegree N.poly) (upper : ∀ v, b.upperSeed = some v → seedDegree N.poly ≤ v)
    (phys : HelperPhysicalModel.Model Crt N.poly)
    (weight : b.weight ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw)
    (branch : lowBranch b.method (RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw))
    (nodes : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) : Γ.card ≤ target := by
  classical
  obtain ⟨thresh, gc, offSmall, offChar, pay⟩ := ok
  obtain ⟨onEq, J, seen, off, offBound, total⟩ := NearTerminal.partition P.geo pr b.content (thresh.trans_le e) N gp ctrl
  obtain ⟨S⟩ := OffFirst.parts F P.parents N.poly (Or.inl pr) (Or.inl seen.1) off (remaining_marks530 P)
  let d := 131071 + last
  let c := b.cap m
  have safe : M.overhead.toNat ≤ 2733 := hi.trans stop
  have age : 0 < M.overhead.toNat := by omega
  have gcop : ∀ q ∈ NearBook.owning N.poly P.parents, Parent q := fun q h => P.geo q (mem_filter.mp h).1
  have passes := fun q (h : q ∈ NearBook.owning N.poly P.parents) => P.terminal q (mem_filter.mp h).1
  have ytop : onEq.natDegree ≤ P.projected.natDegree := NearTerminal.subset_degree (filter_subset ..) seen.1 pr
  have topDiv : onEq ∣ P.projected := NativeOrdinateMass.divides_of_member seen.1 (fun q h => pr.vanishes q (mem_filter.mp h).1)
  have topSeed : K1_14_4.seedDegree onEq ≤ m.seedMass := ((JointProjection.remainder (Or.inl pr) topDiv).2).trans P.seed_cap
  obtain ⟨gcap, vcap⟩ := Koala6976.Band2351.OrdinaryBounds.sound b.sources Crt (word M) age (by omega) lo hi
    gcop passes N gp a seen lower upper phys weight
    (⟨b.upperGrade, m.seedMass⟩ : Research6969.OrdinaryBounds.Cap) (ytop.trans E) topSeed
  change onEq.natDegree ≤ c.grade at gcap
  change K1_14_4.seedDegree onEq ≤ c.seed at vcap
  have yg : S.onEq.natDegree ≤ c.grade := (natDegree_le_of_dvd S.divides seen.1.primitive.ne_zero).trans gcap
  have vz : K1_14_4.seedDegree S.onEq ≤ c.seed := ((JointProjection.remainder (Or.inl seen.1) S.divides).2).trans vcap
  rw [a] at offBound
  have endD : 131071 + M.overhead ≤ (d : ℤ) := by dsimp [d]; omega
  have dp : 0 < d := by dsimp [d]; omega
  have gap : d < 179672 := by dsimp [d]; omega
  have tame : d < p := by change 131071 + last < 2130706433; omega
  have within : S.onLabels ⊆ Γ := S.onSub.trans sdiff_subset
  have laws := laws391 P N S gp
  have cover := owners530 P N S
  have value (yes : b.upperSeed.isSome = true) : seedDegree N.poly ≤ b.width :=
    upper _ (by cases hs : b.upperSeed <;> simp_all [Row.width])
  have spend (mode : Bool) (K₀ y z : ℤ)
      (on : (S.onLabels.card : ℤ) ≤ K₀ + y * S.onEq.natDegree + z * K1_14_4.seedDegree S.onEq)
      (paid : OrdinaryLedger.due m GCap b.off b.lowerGrade c.grade c.seed mode K₀ y z ≤ target) :
      Γ.card ≤ target := by
    have fee := invoice530 P N S safe gc off offBound offSmall offChar e yg vz mode K₀ y z (by
      have pos : (0 : ℤ) ≤ (GCap : ℤ) ^ 2 := sq_nonneg _
      linarith only [on, pos])
    exact_mod_cast fee.trans paid
  cases tag : b.method with
  | excluded =>
    rw [tag] at pay
    change c.grade < b.lowerGrade - (b.content - b.graph) at pay
    omega
  | marked =>
    rw [tag] at pay
    obtain ⟨legal, char, paid⟩ := pay
    have counted := JointMarked.owned_count F within safe S.onEq S.primitive S.separable (yg.trans_lt legal) le_rfl
      ((Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 yg) _) vz).trans_lt char) S.onRoots
    have degreeCap : S.onEq.natDegree ≤ GCap := ((Nat.le_add_left ..).trans_eq S.degree).trans P.degree_cap
    have marked := counted.trans (GraphLedger.marked_fee yg degreeCap gc)
    have cost := invoice530 P N S safe gc off offBound offSmall offChar e yg vz true (c.grade ^ 2 : ℕ) 0
      (JointLedger.coefficient c.grade) (by
        by_cases zero : c.grade = 0
        · have no : S.onEq.natDegree = 0 := by omega
          have cnt : S.onLabels.card = 0 := Nat.eq_zero_of_le_zero (by simpa [no, JointMarked.price] using counted)
          rw [cnt]; positivity
        · rw [ite_eq_right zero] at marked
          have ma : (S.onLabels.card : ℤ) ≤ JointLedger.coefficient c.grade * (K1_14_4.seedDegree S.onEq : ℤ) + (GCap : ℤ) ^ 2 := by exact_mod_cast marked
          have sq : (0 : ℤ) ≤ (c.grade : ℤ) ^ 2 := sq_nonneg _
          push_cast
          linarith only [ma, sq])
    exact_mod_cast cost.trans paid
  | affine =>
    rw [tag] at pay
    obtain ⟨lin, yes, char, paid⟩ := pay
    have cap := (K1_14_2_2_2_1.seedDegree_le ..).mp ((value yes).trans (le_max_right 1 b.width))
    have bound : ∀ j i, (N.poly.coeff j).coeff i ∈ MvPolynomial.restrictWeightAtMost (fun _ => 1) (max 1 b.width) := by
      intro j i; apply MvPolynomial.mem_restrictWeightAtMost.mpr; intro v hv
      rw [← Finsupp.degree_eq_weight_one]; exact (MvPolynomial.le_totalDegree hv).trans (cap j i)
    have all := NativeAffineTariff.price_floor F within N gp (a.trans lin) _ (by omega) bound char d endD tame dp gap (by decide) cover
    apply spend _ _ _ _ _ paid
    simpa only [d, Int.zero_mul, Int.add_zero] using (show (S.onLabels.card : ℤ) ≤ (WholeAffine.fee d (max 1 b.width) : ℤ) by exact_mod_cast all)
  | surface =>
    rw [tag] at pay
    obtain ⟨nl, yes, char, paid⟩ := pay
    have bound := (K1_14_2_2_2_1.seedDegree_le ..).mp (value yes)
    have root z (hz : z ∈ S.onLabels) : WordRates.ev F z S.onEq = 0 := by
      simpa [WordRates.ev, _root_.Research6966.NonlinearMarkRows.evaluate, NativeSurfaceCount.label, K1_14.graphEval, Polynomial.eval_map] using S.onRoots z hz
    have all := WordRates.on_surface F N gp (nl.trans_eq a.symm) bound (a ▸ char) within endD dp gap tame S.nz laws root
    rw [a, FastHeight.side_eq, FastHeight.ordinate_eq d _ gap] at all
    apply spend _ _ _ _ _ paid
    exact_mod_cast all.trans_eq (by dsimp [Row.bad, Row.x, Row.y, d]; ring)
  | ambient =>
    rw [tag] at pay
    obtain ⟨nl, yes, char, paid⟩ := pay
    have all := WordRates.ambient F N gp (nl.trans_eq a.symm) ((K1_14_2_2_2_1.seedDegree_le ..).mp (value yes))
      (a ▸ char) within endD dp gap tame laws
    rw [a, FastHeight.side_eq, FastHeight.ordinate_eq d _ gap] at all
    apply spend _ _ _ _ _ paid
    simpa [Row.bad, Row.x, Row.y, d] using (show (S.onLabels.card : ℤ) ≤ ((b.bad + 3 * b.y * b.x ^ 2 : ℕ) : ℤ) by exact_mod_cast all)
  | node fee cutoff =>
    rw [tag] at pay branch
    obtain ⟨q, yes, char, ok, paid⟩ := pay
    have source := NodeBudget.family F within rfl age hi stop phys (Research6969.OrdinaryCell.native_prime N gp)
      (NativeGraphMarks.slope_degree N gp) ((HelperWeightCap.native_degree N gp).trans (a.trans q)) char
      ((K1_14_2_2_2_1.seedDegree_le ..).mp (value yes)) nodes (fun z hz => res z (within hz))
      (by intro z hz; obtain ⟨p, hp, hit, atQ⟩ := cover z hz; exact atQ N.poly hit) branch ok
    apply spend _ _ _ _ _ paid
    simpa using (show (S.onLabels.card : ℤ) ≤ fee by exact_mod_cast source)

end
end Koala6976.Band2351.OrdinaryCell

namespace Koala6976.Band2351.OrdinaryRoute
open B2351
noncomputable section
open K1 (K I p)
open K1_14 (Jet Equation FX L)
open K1_14_1 (CRTLift PoleData MarkResidues poleProduct)
open K1_14_2_2_2_1 (seedDegree)
open K1_14_3 (Surface SeedField ProjectedProduct)
open _root_.Lower6960
open B2351.Research6969
open B2351.Lower6960.Far6969RescueGeometry (Model Family word)
open Research6966
open JointLedger (Book)
open Finset Polynomial
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

structure Context (first last : ℕ) (m : Book) (g : ℕ) where
  words : P1.Words
  del : Finset I
  model : Model words del
  labels : Finset K
  family : Family model labels
  poles : PoleData model.overhead.toNat
  crt : CRTLift poles
  packet : Koala6976.Band2351.Packet530k.Packet family crt m.fee m.ordinateCredit m.seedCredit g m.seedMass
  projected : ProjectedProduct packet.parents packet.projected
  nonempty : packet.parents.Nonempty
  graph : Pade.Row SeedField
  native : PadeNativeQuotient.Native graph
  primitive : graph.primitive
  physical : HelperPhysicalModel.Model crt native.poly
  content : ℕ
  control : Pade.Controls (graph.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets packet.parents) content
  starts : 2351 ≤ first
  stops : last ≤ 2733
  lowHeight : first ≤ model.overhead.toNat
  highHeight : model.overhead.toNat ≤ last
  nodes : ∀ i : I, (poleProduct poles).eval (algebraMap K L (K1.node i)) ≠ 0
  residues : ∀ z ∈ labels, MarkResidues poles (model.label z) (family.scalar z)

structure Region where
  gradeLo : ℕ
  gradeHi : ℕ
  content : ℕ
  graph : ℕ
  lowSeed : ℕ
  highSeed : Option ℕ
deriving DecidableEq

def region {first last} (x : OrdinaryCell.Row first last) : Region :=
  ⟨x.lowerGrade, x.upperGrade, x.content, x.graph, x.lowerSeed, x.upperSeed⟩

def Matches {first last m g} (x : Context first last m g) (r : Region) : Prop :=
  r.gradeLo ≤ x.packet.projected.natDegree ∧ x.packet.projected.natDegree ≤ r.gradeHi ∧ x.content = r.content ∧
  x.graph.graphDegree = r.graph ∧ r.lowSeed ≤ seedDegree x.native.poly ∧
  ∀ v, r.highSeed = some v → seedDegree x.native.poly ≤ v

abbrev Done (first last : ℕ) (m : Book) (g : ℕ) (r : Region) : Prop :=
  ∀ x : Context first last m g, Matches x r → x.labels.card ≤ OrdinaryCell.target

def baseline (last degree : ℕ) : ℕ := degree * (131071 - last) - 1
def actualWeight {first last m g} (x : Context first last m g) :=
  RawPhysicalDegree.weight (131071 - x.model.overhead.toNat) (131071 - x.model.overhead.toNat - 1) x.physical.raw

theorem base {first last m g} (x : Context first last m g) : baseline last x.graph.graphDegree ≤ actualWeight x := by
  have step : x.model.overhead.toNat < 131071 := x.highHeight.trans_lt (x.stops.trans_lt (by decide))
  have raw := HelperWeightCap.weight_lower x.physical x.native.primitive.ne_zero (131071 - x.model.overhead.toNat) (by omega)
  rw [HelperWeightCap.native_degree x.native x.primitive, NativeGraphMarks.slope_degree x.native x.primitive] at raw
  have mul := Nat.mul_le_mul_right x.graph.graphDegree (Nat.sub_le_sub_left x.highHeight 131071)
  unfold baseline actualWeight
  rw [Nat.mul_comm x.graph.graphDegree]
  omega

def Free (m : OrdinaryCell.Method) : Prop := match m with | .node _ _ => False | _ => True
def Below (m : OrdinaryCell.Method) (cut : ℕ) : Prop := match m with | .node _ c => cut ≤ c | _ => True
instance (m : OrdinaryCell.Method) : Decidable (Free m) := by cases m <;> unfold Free <;> infer_instance
instance (m : OrdinaryCell.Method) (cut : ℕ) : Decidable (Below m cut) := by cases m <;> unfold Below <;> infer_instance
private theorem free_at {m w} (f : Free m) : OrdinaryCell.lowBranch m w := by
  cases m <;> simp_all [Free, OrdinaryCell.lowBranch, Research6969.OrdinaryCell.lowBranch]
private theorem below_at {m cut w} (f : Below m cut) (lt : w < cut) : OrdinaryCell.lowBranch m w := by
  cases m <;> (simp_all [Below, OrdinaryCell.lowBranch, Research6969.OrdinaryCell.lowBranch]; try omega)

theorem apply_row {first last m g} (x : Context first last m g) (b : OrdinaryCell.Row first last)
    (ok : b.check m g) (facts : Matches x (region b)) (w : b.weight ≤ actualWeight x)
    (allowed : OrdinaryCell.lowBranch b.method (actualWeight x)) : x.labels.card ≤ OrdinaryCell.target := by
  obtain ⟨lo, hi, ct, a, low, upper⟩ := facts
  change x.content = b.content at ct
  exact OrdinaryCell.proves b ok x.family x.crt x.packet (by have := x.starts; omega) x.stops
    x.lowHeight x.highHeight x.projected lo hi x.native x.primitive a (by rw [← ct]; exact x.control)
    low upper x.physical w allowed x.nodes x.residues

theorem plain {first last m g} (b : OrdinaryCell.Row first last) (ok : b.check m g)
    (weight : b.weight ≤ baseline last b.graph) (free : Free b.method) : Done first last m g (region b) := by
  intro x h
  have deg : x.graph.graphDegree = b.graph := h.2.2.2.1
  exact apply_row x b ok h (weight.trans (deg ▸ base x)) (free_at free)

theorem physical {first last m g} (b c : OrdinaryCell.Row first last) (ok : b.check m g) (more : c.check m g)
    (eq : region b = region c) (cut : ℕ) (weight : b.weight ≤ baseline last b.graph) (above : c.weight ≤ cut)
    (less : Below b.method cut) (free : Free c.method) : Done first last m g (region b) := by
  intro x h
  have deg : x.graph.graphDegree = b.graph := h.2.2.2.1
  by_cases low : actualWeight x < cut
  · exact apply_row x b ok h (weight.trans (deg ▸ base x)) (below_at less low)
  · exact apply_row x c more (eq ▸ h) (above.trans (by omega)) (free_at free)

theorem power_rect {first last m g} (r : Region) (wt long short : ℕ) {ends : List ℕ}
    (floor : wt ≤ baseline last r.graph)
    (within : long + short ≤ 502000)
    (cert : PhysicalWindow.Cover (Koala6976.Band2351.RectPower.Positive
      (Koala6976.Band2351.RectPower.entry530k r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt long short))
      last first ends)
    (large : 0 < r.gradeLo) (many : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph))
    (fits : r.graph ≤ r.content) :
    Done first last m g r := by
  intro x h
  obtain ⟨lo, _, ct, a, seed, _⟩ := h
  have weights : wt ≤ actualWeight x := floor.trans (a ▸ base x)
  have eq : r.content - r.graph + r.graph = x.content := (Nat.sub_add_cancel fits).trans ct.symm
  exact (Koala6976.Band2351.RectPower.prohibit_on_391k cert x.starts x.stops within large many x.crt
    (word x.model) x.lowHeight x.highHeight x.packet.parents x.nonempty x.packet.geo x.packet.terminal
    x.projected lo x.native x.primitive a x.physical weights seed (eq ▸ x.control)).elim

def Tail (first last : ℕ) (m : Book) (g e top c a lo : ℕ) : Prop :=
  Done first last m g ⟨e, top, c, a, lo, none⟩

theorem join {first last m g e top c a lo hi} (left : Done first last m g ⟨e, top, c, a, lo, some hi⟩)
    (tail : Tail first last m g e top c a (hi + 1)) : Tail first last m g e top c a lo := by
  intro x h
  obtain ⟨l, t, ct, graph, seed, _⟩ := h
  by_cases atLeft : seedDegree x.native.poly ≤ hi
  · exact left x ⟨l, t, ct, graph, seed, fun v eq => by have same : hi = v := Option.some.inj eq; simpa [← same] using atLeft⟩
  · exact tail x ⟨l, t, ct, graph, by change hi + 1 ≤ seedDegree x.native.poly; omega, by simp⟩

theorem seed_split {first last m g e top c a lo hi middle}
    (left : Done first last m g ⟨e, top, c, a, lo, some (middle - 1)⟩)
    (right : Done first last m g ⟨e, top, c, a, middle, hi⟩) :
    Done first last m g ⟨e, top, c, a, lo, hi⟩ := by
  intro x h
  obtain ⟨l, t, ct, graph, seed, upper⟩ := h
  by_cases small : seedDegree x.native.poly < middle
  · exact left x ⟨l, t, ct, graph, seed, fun v eq => by have same : middle - 1 = v := Option.some.inj eq; omega⟩
  · exact right x ⟨l, t, ct, graph, Nat.le_of_not_lt small, upper⟩

theorem grade_split {first last m g lo hi c a low high middle}
    (left : Done first last m g ⟨lo, middle - 1, c, a, low, high⟩)
    (right : Done first last m g ⟨middle, hi, c, a, low, high⟩) :
    Done first last m g ⟨lo, hi, c, a, low, high⟩ := by
  intro x h
  obtain ⟨l, t, ct, graph, seed, upper⟩ := h
  by_cases small : x.packet.projected.natDegree < middle
  · exact left x ⟨l, by change x.packet.projected.natDegree ≤ middle - 1; omega, ct, graph, seed, upper⟩
  · exact right x ⟨Nat.le_of_not_lt small, t, ct, graph, seed, upper⟩

end
end Koala6976.Band2351.OrdinaryRoute

namespace Koala6976.Band2351.OrdinaryComplete
open B2351
noncomputable section
open K1 (K I p)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open K1_14_3 (SeedField)
open _root_.Lower6960
open B2351.Research6969
open B2351.Lower6960.Far6969RescueGeometry (Model Family)
open Research6966
open Finset Polynomial
open JointLedger (Book)
open Koala6976.Band2351.OrdinaryRoute
open Koala6976.Band2351.Classification (grade content maxGraph band lower_bound)
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 13000

def upper (cap : ℕ) : Fin 6 → ℕ
  | ⟨0, _⟩ => 25
  | ⟨1, _⟩ => 26
  | ⟨2, _⟩ => 29
  | ⟨3, _⟩ => 37
  | ⟨4, _⟩ => 59
  | ⟨5, _⟩ => cap

theorem upper_band {e cap : ℕ} (room : e ≤ cap) : e ≤ upper cap (band e) := by
  unfold band
  split_ifs <;> (simp only [upper]; omega)

def Catalogue (first last : ℕ) (m : Book) (g : ℕ) : Prop :=
  ∀ (b : Fin 6) (a : ℕ), 0 < a → a ≤ maxGraph b →
    Tail first last m g (grade b) (upper g b) (content b) a 0

/-- Fast `Nat.ble`-based price check against `Band2351` budget `274,812,220,161,490,044` for all `i ≤ e`. -/

private theorem ordinary_small {u del} {M : B2351.Lower6960.Far6969RescueGeometry.Model u del} {Γ : Finset K1.K}
    (F : B2351.Lower6960.Far6969RescueGeometry.Family M Γ) (hi : M.overhead.toNat ≤ 2733) (paid : Finset K1.K)
    {parents : Finset K1_14_3.Surface} {f : K1_14.Equation} (pr : B2351.Research6969.JointProjection.Product parents f)
    (cover : ∀ z ∈ Γ, z ∈ paid ∨ ∃ q ∈ parents, B2351.Lower6960.Far6969RescueGeometry.OnSurface F q z)
    (m : B2351.Research6969.JointLedger.Book)
    (bill : paid.card + m.ordinateCredit * f.natDegree + m.seedCredit * K1_14_4.seedDegree f ≤ m.fee)
    (vCap : K1_14_4.seedDegree f ≤ m.seedMass) {e limit : ℕ} (grade : f.natDegree ≤ e) (small : e < 64)
    (guard : (2 * e - 1) * m.seedMass < K1.p)
    (table : ∀ i : Fin (e + 1), m.fee + B2351.Research6969.JointLedger.markedDebit m i.val ≤ limit + m.ordinateCredit * i.val) :
    Γ.card ≤ limit := by
  classical
  let S := Γ \ paid
  have sub : S ⊆ Γ := Finset.sdiff_subset
  have words := B2351.Research6969.JointMarked.owned_count F sub hi f pr.primitive pr.separable (grade.trans_lt small) le_rfl
    ((Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 grade) _) vCap).trans_lt guard) (by
      intro z hz
      obtain ⟨q, hq, on⟩ := (cover z (sub hz)).resolve_left (Finset.mem_sdiff.mp hz).2
      simpa [K1_14.jetAt, Polynomial.eval_map] using on (Polynomial.C f) (pr.vanishes hq))
  have count := words.trans (B2351.Research6969.JointLedger.marked_le m f.natDegree _ vCap)
  have pay := table ⟨f.natDegree, by omega⟩
  change m.fee + B2351.Research6969.JointLedger.markedDebit m f.natDegree ≤ limit + m.ordinateCredit * f.natDegree at pay
  have total : Γ.card ≤ S.card + paid.card := Finset.card_le_card_sdiff_add_card
  omega

def prices2351 (m : Book) : ℕ → Bool
  | 0 => Nat.ble (m.fee + JointLedger.markedDebit m 0) OrdinaryCell.target
  | n + 1 =>
      and (prices2351 m n)
        (Nat.ble (m.fee + JointLedger.markedDebit m (n + 1))
          (OrdinaryCell.target + m.ordinateCredit * (n + 1)))

private theorem prices2351_spec {m : Book} {e : ℕ} (h : prices2351 m e = true) :
    ∀ i : Fin (e + 1), m.fee + JointLedger.markedDebit m i.val ≤ OrdinaryCell.target + m.ordinateCredit * i.val := by
  induction e with
  | zero =>
    intro i
    have hi : i.val = 0 := by omega
    rw [hi, Nat.mul_zero, Nat.add_zero]
    exact Nat.le_of_ble_eq_true h
  | succ n ih =>
    simp only [prices2351, Bool.and_eq_true] at h
    intro i
    by_cases hlt : i.val < n + 1
    · exact ih h.1 ⟨i.val, hlt⟩
    · have heq : i.val = n + 1 := by omega
      rw [heq]
      exact Nat.le_of_ble_eq_true h.2

theorem count {m : Book} {g : ℕ} (valid : Catalogue 2351 2428 m g)
    (small : prices2351 m 24 = true) (char : 47 * m.seedMass < p)
    {u del} {M : Model u del} {Γ} (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6976.Band2351.Packet530k.Packet F Crt m.fee m.ordinateCredit m.seedCredit g m.seedMass)
    (lo : 2351 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) : Γ.card ≤ OrdinaryCell.target := by
  have hiAll : M.overhead.toNat ≤ 2733 := by omega
  by_cases tiny : P.projected.natDegree ≤ 24
  · exact ordinary_small F hiAll P.paid P.project P.cover m P.bill P.seed_cap tiny
      (by decide) char (prices2351_spec small)
  have large : 25 ≤ P.projected.natDegree := by omega
  have project : K1_14_3.ProjectedProduct P.parents P.projected := by
    rcases P.project with actual | ⟨_, zero⟩
    · exact actual
    · rw [zero, natDegree_one] at large
      omega
  have nonempty : P.parents.Nonempty := by
    by_contra empty
    have dvd := NativeOrdinateMass.divides_of_member (D := 1) project (fun q h => False.elim (empty ⟨q, h⟩))
    have zero := natDegree_le_of_dvd dvd (one_ne_zero : (1 : K1_14.Equation) ≠ 0)
    simp only [natDegree_one] at zero; omega
  obtain ⟨G, gp, cap, ctrl⟩ :=
    Koala6976.Band2351.Classification.graph_above_twenty_four Crt (B2351.Lower6960.Far6969RescueGeometry.word M)
      lo hi P.parents nonempty P.geo P.terminal project large
  obtain ⟨N⟩ := PadeNativeQuotient.exists_native gp
  obtain ⟨physical⟩ := HelperPhysicalModel.exists_model Crt (NativeWitnessBank.irreducible N gp)
    (by rw [NativeGraphMarks.slope_degree N gp]; decide)
  let b := band P.projected.natDegree
  let x : Context 2351 2428 m g := ⟨u, del, M, Γ, F, D, Crt, P, project, nonempty, G, N, gp, physical,
    content b, ctrl, le_rfl, by decide, lo, hi, noPole, res⟩
  have positive : 0 < G.graphDegree := by
    unfold Pade.Row.graphDegree
    exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
  exact valid b G.graphDegree positive cap x ⟨lower_bound large, upper_band P.degree_cap,
    rfl, rfl, Nat.zero_le _, by simp⟩

end
end Koala6976.Band2351.OrdinaryComplete

end

-- merged module: Band2351_L1RP3
section
set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6976.Band2351.L1RP3
open B2351
open B2351.Research6969 PhysicalWindow Koala6976.Band2351.RectPower

theorem rp_17 : Cover (Positive (entry530k 30 5 6 179 643214 472000 30000)) 2428 2351 [2428] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_18 : Cover (Positive (entry530k 38 1 11 67 128642 492000 10000)) 2428 2351 [2428] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_19 : Cover (Positive (entry530k 38 2 10 71 257285 487000 15000)) 2428 2351 [2428] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_20 : Cover (Positive (entry530k 38 3 9 73 385928 487000 15000)) 2428 2351 [2428] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_21 : Cover (Positive (entry530k 38 4 8 77 514571 482000 20000)) 2428 2351 [2428] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_22 : Cover (Positive (entry530k 60 1 14 43 128642 492000 10000)) 2428 2351 [2428] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_23 : Cover (Positive (entry530k 60 2 13 43 257285 492000 10000)) 2428 2351 [2428] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_24 : Cover (Positive (entry530k 60 3 12 43 385928 492000 10000)) 2428 2351 [2428] := ⟨by decide, by decide, by decide +kernel, rfl⟩

end Koala6976.Band2351.L1RP3

end

-- merged module: Band2351_L1RP2
section
set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6976.Band2351.L1RP2
open B2351
open B2351.Research6969 PhysicalWindow Koala6976.Band2351.RectPower

theorem rp_9 : Cover (Positive (entry530k 27 3 8 217 385928 477000 25000)) 2428 2351 [2428] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_10 : Cover (Positive (entry530k 27 4 7 285 514571 472000 30000)) 2428 2351 [2428] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_11 : Cover (Positive (entry530k 27 5 6 387 643214 462000 40000)) 2428 2351 [2428] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_12 : Cover (Positive (entry530k 27 6 5 561 771857 442000 60000)) 2428 2351 [2379, 2428] := ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, rfl⟩⟩
theorem rp_13 : Cover (Positive (entry530k 30 1 10 99 128642 487000 15000)) 2428 2351 [2428] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_14 : Cover (Positive (entry530k 30 2 9 115 257285 487000 15000)) 2428 2351 [2428] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_15 : Cover (Positive (entry530k 30 3 8 131 385928 482000 20000)) 2428 2351 [2428] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_16 : Cover (Positive (entry530k 30 4 7 153 514571 477000 25000)) 2428 2351 [2428] := ⟨by decide, by decide, by decide +kernel, rfl⟩

end Koala6976.Band2351.L1RP2

end

-- merged module: Band2351_L1RP1
section
set_option Elab.async true
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6976.Band2351.L1RP1
open B2351
open B2351.Research6969 PhysicalWindow Koala6976.Band2351.RectPower

theorem rp_0 : Cover (Positive (entry530k 26 1 10 163 128642 482000 20000)) 2428 2351 [2428] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_1 : Cover (Positive (entry530k 26 2 9 209 257285 477000 25000)) 2428 2351 [2428] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_2 : Cover (Positive (entry530k 26 3 8 277 385928 472000 30000)) 2428 2351 [2428] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_3 : Cover (Positive (entry530k 26 4 7 387 514571 462000 40000)) 2428 2351 [2428] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_4 : Cover (Positive (entry530k 26 5 6 585 643214 452000 50000)) 2428 2351 [2428] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_5 : Cover (Positive (entry530k 26 6 5 995 771857 422000 80000)) 2428 2351 [2358, 2428] := ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, rfl⟩⟩
theorem rp_6 : Cover (Positive (entry530k 26 7 4 2159 900500 382000 120000)) 2428 2351 [2357, 2428] := ⟨by decide, by decide, by decide +kernel, ⟨by decide, by decide, by decide +kernel, rfl⟩⟩
theorem rp_7 : Cover (Positive (entry530k 27 1 10 141 128642 487000 15000)) 2428 2351 [2428] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_8 : Cover (Positive (entry530k 27 2 9 171 257285 482000 20000)) 2428 2351 [2428] := ⟨by decide, by decide, by decide +kernel, rfl⟩

end Koala6976.Band2351.L1RP1

end
