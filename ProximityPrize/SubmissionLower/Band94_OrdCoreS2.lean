import ProximityPrize.SubmissionLower.Band78_OrdCoreS2
import ProximityPrize.SubmissionLower.Band94_TerminalWitness

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 24000

/-! # Agreement-generic ordinary sources (Band94 fork)

A copy of `Koala6978.Band78.OrdinaryBoundsS2` (Band78_OrdCoreS2): `Source`, `step`, `run`, `sound`.
The literal `179604` is replaced by a parameter `A`. Covers are over `PhysicalWindowA.Triangular/Rectangle A`
and fits are `TerminalWitnessA.Fits A`. `run` and `step` are the same arithmetic on `Source.req`,
so `run`-values computed for the old sources carry over verbatim. -/

namespace Koala6978.Band78.OrdinaryBoundsS2A
noncomputable section

open Research6966 _root_.Research6969 Finset Polynomial
open K1_14 (L FX Equation SeedBound Shape)
open K1_14_1 (PoleData CRTLift evaluated evaluated_shape)
open K1_14_2_2_2_1 (seedDegree)
open K1_14_3 (Surface Parent SeedField)
open K1_14_4 (seedView seedDegree_pow)
open PadeNativeQuotient (Native)
open PhysicalWindow (Request Cover)
open Koala6978.Band2429.BankNumbers (side)
open Research6966.HelperWindowIntervals (box axis)
open Research6966.HelperAvoidance (debitAt rectSlots)
open scoped Classical

/-- Unified avoiding source on `[first, last]` inside envelope `env`:
either triangular or oriented rectangular (`Band2429_BankRealAxis`). -/
inductive Source (A : ℕ) (env : Shape) (first last : ℕ) where
  | tri (row : Request)
      (fits : TerminalWitnessA.Fits A row first last env)
      (cover : ∃ ends, Cover (PhysicalWindowA.Triangular A row) last first ends)
  | rect (row : Request) (short : ℕ)
      (fits : TerminalWitnessA.Fits A row first last env)
      (shortLe : short ≤ row.shape.U)
      (cover : ∃ ends, Cover (PhysicalWindowA.Rectangle A row short) last first ends)

def Source.req {A env first last} : Source A env first last → Request
  | .tri r _ _ => r
  | .rect r _ _ _ _ => r

/-- Effective seed lower bound on `seedDegree G`: `row.seed` for `.tri`, `2 * row.seed - 1` for `.rect`. -/
def Source.seedFloor {A env first last} : Source A env first last → ℕ
  | .tri r _ _ => r.seed
  | .rect r _ _ _ _ => 2 * r.seed - 1

def step {A env first last} (c : Research6969.OrdinaryBounds.Cap) (t : Source A env first last)
    (a l wt : ℕ) (high : Option ℕ) : Research6969.OrdinaryBounds.Cap :=
  let r := t.req
  if r.jet = a ∧ 0 < t.seedFloor ∧ t.seedFloor ≤ l ∧ r.weight ≤ wt then
    ⟨min c.grade ((r.shape.B + (a - 1) * r.shape.J) / (r.reserve + 1)),
     match high with
     | some v => min c.seed ((r.shape.U + r.shape.J * v) / (r.reserve + 1))
     | none => c.seed⟩
  else c

def run {A env first last : ℕ} {e : Shape} (a l wt : ℕ) (high : Option ℕ) :
    List (Source A e first last) → Research6969.OrdinaryBounds.Cap → Research6969.OrdinaryBounds.Cap
  | [], c => c
  | t :: ts, c => run (A := A) (env := env) a l wt high ts (step c t a l wt high)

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

private theorem rect_bounds {A : ℕ} {env : Shape} {row : Request} {short first last h u : ℕ} {ends : List ℕ}
    (fits : TerminalWitnessA.Fits A row first last env)
    (shortLe : short ≤ row.shape.U)
    (cert : Cover (PhysicalWindowA.Rectangle A row short) last first ends)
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
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word A env q) :
    (row.reserve + 1) * H.natDegree ≤ row.shape.B + (G.graphDegree - 1) * row.shape.J ∧
    (row.reserve + 1) * K1_14_4.seedDegree H ≤ row.shape.U + row.shape.J * u := by
  obtain ⟨l, r, lh, hr, rlast, ok⟩ := PhysicalWindow.covered cert lo hi
  have narrow_r : row.shape.J < 131071 - r := fits.narrow.trans_le (Nat.sub_le_sub_left rlast _)
  have hpos := PhysicalWindowA.rectangle_positive A row short hp lh hr narrow_r
    (fits.slope ▸ Nat.zero_lt_one) ok
  have hw := Lower6960.HelperSource.width_at_height row.bank A first h row.reserve lo (by omega)
    fits.push fits.wide
  change row.shape.B * (131071 - h) < PhysicalWindowA.top A row h at hw
  have nz_h : 0 < PhysicalWindowA.top A row h := (Nat.zero_le _).trans_lt hw
  have cut : PhysicalWindowA.top A row h - 1 + 2 * h * row.reserve < row.shape.m * A := by
    change 0 < row.shape.m * A - 2 * h * row.reserve at nz_h
    change row.shape.m * A - 2 * h * row.reserve - 1 + 2 * h * row.reserve < row.shape.m * A
    omega
  have half : row.seed ≤ ((2 * row.seed - 1) + 1) / 2 := by omega
  have sum_mono :
      (∑ W ∈ range (PhysicalWindowA.top A row h), debitAt row.shape h (PhysicalWindowA.top A row h) W row.jet row.slope row.weight
        (rectSlots (side (row.shape.U - short) short) (side 0 (((2 * row.seed - 1) + 1) / 2)))) ≤
      (∑ W ∈ range (PhysicalWindowA.top A row h), debitAt row.shape h (PhysicalWindowA.top A row h) W row.jet row.slope row.weight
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
      (∑ W ∈ range (PhysicalWindowA.top A row h), debitAt row.shape h (PhysicalWindowA.top A row h) W row.jet row.slope row.weight
        (rectSlots (side (row.shape.U - short) short) (side 0 (((2 * row.seed - 1) + 1) / 2)))) <
      (row.shape.U - short + 1) * (short + 1) *
        K1_14.shapeSum row.shape (fun q j => PhysicalWindowA.top A row h + j - q * (131071 - h)) := by
    rw [← deb_eq, ← area_eq]
    exact (Nat.add_le_add_left sum_mono _).trans_lt hpos
  have nd := NativeGraphMarks.slope_degree N gp
  have aCap : row.jet ≤ K1_14_2_2_2_1.jetDegree N.poly := by
    rw [← deg]; exact (HelperWeightCap.native_degree N gp).ge
  have bCap : row.slope ≤ N.poly.natDegree := by rw [fits.slope, nd]
  obtain ⟨Q, mem, avoid⟩ := Koala6978.Band2429.BankRealAxis.avoiding hp hl Crt word row.shape
    (row.shape.U - short) short phys (NativeWitnessBank.irreducible N gp) (by omega) seeded
    fits.seedChar aCap bCap physical lower (by omega) fits.rank.moment.2 nz_h hw.le
    fits.rank.nodes.le fits.rank.moment.1 margin
  have hdeg : (row.reserve + 1) * H.natDegree ≤ row.shape.B + (G.graphDegree - 1) * row.shape.J := by
    have hax : row.seed ≤ PadeNativeQuotient.axis N.poly 0 ∨ row.seed ≤ PadeNativeQuotient.axis N.poly 1 := by
      have hc := Koala6978.Band2429.BankNumbers.choose_axis (K1_14_2_2_2_1.seedVariables N.poly) lower
      have hhalf : row.seed ≤ ((2 * row.seed - 1) + 1) / 2 := by omega
      rcases hc with h0 | h1
      · exact Or.inl (hhalf.trans h0)
      · exact Or.inr (hhalf.trans h1)
    have axisHigh (j i : ℕ) (z : Fin 2) : ((N.poly.coeff j).coeff i).degreeOf z ≤ u :=
      (MvPolynomial.degreeOf_le_totalDegree _ _).trans (uhi j i)
    rcases hax with h0 | h1
    · exact (TerminalWitnessA.rectangle fits cert shortLe lo hi hp hl Crt word N gp phys chosen deg seeded
        physical 0 h0 (fun _ => u) axisHigh geo pass).1
    · exact (TerminalWitnessA.rectangle fits cert shortLe lo hi hp hl Crt word N gp phys chosen deg seeded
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

theorem sound {A : ℕ} {env : Shape} {first last : ℕ} (ts : List (Source A env first last)) {a lo wt h : ℕ}
    {high : Option ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (hp : 0 < h) (hl : h ≤ 131070) (earlier : first ≤ h) (later : h ≤ last)
    {S : Finset Surface} (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word A env q)
    {G : Pade.Row SeedField} (N : Native G) (gp : G.primitive) (deg : G.graphDegree = a)
    {H : Equation} (on : NativeWitnessBank.witnessed N S H) (low : lo ≤ seedDegree N.poly)
    (up : ∀ v, high = some v → seedDegree N.poly ≤ v)
    (phys : HelperPhysicalModel.Model Crt N.poly)
    (physical : wt ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (c : Research6969.OrdinaryBounds.Cap) (grade : H.natDegree ≤ c.grade)
    (seed : K1_14_4.seedDegree H ≤ c.seed) :
    H.natDegree ≤ (run (A := A) (env := 0) a lo wt high ts c).grade ∧
    K1_14_4.seedDegree H ≤ (run (A := A) (env := 0) a lo wt high ts c).seed := by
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
        obtain ⟨g, sd⟩ := TerminalWitnessA.triangular fits cert earlier later hp hl Crt word N gp phys on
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
end Koala6978.Band78.OrdinaryBoundsS2A
