import ProximityPrize.SubmissionLower.AxisCuts90
import ProximityPrize.SubmissionLower.Jet88Charge
import ProximityPrize.SubmissionLower.Leaf86Volume
import ProximityPrize.SubmissionLower.Leaf86Select
import ProximityPrize.SubmissionLower.Oct86Cover
import ProximityPrize.SubmissionLower.Band78_PacketS2
import ProximityPrize.SubmissionLower.NativeAffineShave6978
import ProximityPrize.SubmissionLower.Band2429_BankRealAxis
import ProximityPrize.SubmissionLower.Z6969Pack0641

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 24000

/-!
# Shared Parametric Shave-S2 Ordinary-Claim Engine (`Band78_OrdCoreS2`)

Shared across all near-band windows `[2397, 2659]` at `A = 179516`.
Parameterizes over `(env : Shape)`, `(first last : ℕ)`, `(target : ℕ)`, and `(mWidY : ℕ)`.
Exports:
1. `OrdinaryBoundsS2`: unified triangular + oriented-rectangular avoiding sources for any `env`.
2. `RectPowerS2.prohibit_on_bank_env`: arbitrary-bank, arbitrary-envelope rectangular power exclusion.
3. `OrdinaryCellS2`: Shave-S2 cell checker (`dueS2_zero_seed`, `dueS2_marked`, `dueS2_surface_vc`)
   + `NativeAffineShave.price_floor_tight` + `proves`.
4. `OrdinaryRouteS2`: `plain`, `physical`, `order2_small`, `power_rect_bank`, `join`,
   `seed_split`, `grade_split`.
5. `OrdinaryCompleteS2`: `pricesS2` (`markedDebitS2`) + generic `count_small_or_route`.
-/

namespace Koala6978.Band78.OrdinaryBoundsS2
noncomputable section

open Research6966 _root_.Research6969 Finset Polynomial
open K1_14 (L FX Equation SeedBound Shape)
open K1_14_1 (PoleData CRTLift evaluated evaluated_shape)
open K1_14_2_2_2_1 (seedDegree)
open K1_14_3 (Surface Parent SeedField)
open K1_14_4 (seedView seedDegree_pow)
open PadeNativeQuotient (Native)
open PhysicalWindow (Request Triangular Rectangle Cover)
open Koala6978.Band2429.BankNumbers (side)
open Research6966.HelperWindowIntervals (box axis)
open Research6966.HelperAvoidance (debitAt rectSlots)
open scoped Classical

/-- Unified avoiding source on `[first, last]` inside envelope `env`:
either triangular or oriented rectangular (`Band2429_BankRealAxis`). -/
inductive Source (env : Shape) (first last : ℕ) where
  | tri (row : Request)
      (fits : TerminalWitness.Fits row first last env)
      (cover : ∃ ends, Cover (Triangular row) last first ends)
  | oct (row : Request) (x y : ℕ)
      (fits : TerminalWitness.Fits row first last env)
      (xy : x ≤ y) (yu : y ≤ row.shape.U)
      (cover : ∃ ends, Cover (Oct86.Check row x y) last first ends)
  | rect (row : Request) (short : ℕ)
      (fits : TerminalWitness.Fits row first last env)
      (shortLe : short ≤ row.shape.U)
      (cover : ∃ ends, Cover (Rectangle row short) last first ends)

def Source.req {env first last} : Source env first last → Request
  | .oct r _ _ _ _ _ _ => r
  | .tri r _ _ => r
  | .rect r _ _ _ _ => r

/-- Effective seed lower bound on `seedDegree G`: `row.seed` for `.tri`, `2 * row.seed - 1` for `.rect`. -/
def Source.seedFloor {env first last} : Source env first last → ℕ
  | .oct r _ _ _ _ _ _ => r.seed
  | .tri r _ _ => r.seed
  | .rect r _ _ _ _ => 2 * r.seed - 1

def step {env first last} (c : Research6969.OrdinaryBounds.Cap) (t : Source env first last)
    (a l wt : ℕ) (high : Option ℕ) : Research6969.OrdinaryBounds.Cap :=
  let r := t.req
  if r.jet = a ∧ 0 < t.seedFloor ∧ t.seedFloor ≤ l ∧ r.weight ≤ wt then
    ⟨min c.grade ((r.shape.B + (a - 1) * r.shape.J) / (r.reserve + 1)),
     match high with
     | some v => min c.seed ((r.shape.U + r.shape.J * v) / (r.reserve + 1))
     | none => c.seed⟩
  else c

def run {env first last : ℕ} {e : Shape} (a l wt : ℕ) (high : Option ℕ) :
    List (Source e first last) → Research6969.OrdinaryBounds.Cap → Research6969.OrdinaryBounds.Cap
  | [], c => c
  | t :: ts, c => run (env := env) a l wt high ts (step c t a l wt high)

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

private theorem oct_bounds {env : Shape} {row : Request} {x y first last h u : ℕ} {ends : List ℕ}
    (fits : TerminalWitness.Fits row first last env)
    (xy : x ≤ y) (yu : y ≤ row.shape.U)
    (cert : Cover (Oct86.Check row x y) last first ends)
    (lo : first ≤ h) (hi : h ≤ last) (hp : 0 < h) (hl : h ≤ 131070)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Pade.Row SeedField} (N : Native G) (gp : G.primitive)
    (phys : HelperPhysicalModel.Model Crt N.poly)
    {S : Finset Surface} {H : Equation} (chosen : NativeWitnessBank.witnessed N S H)
    (deg : G.graphDegree = row.jet) (seeded : K1_14_2.UsesSeed N.poly)
    (physical : row.weight ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (lower : row.seed ≤ seedDegree N.poly)
    (uhi : ∀ j, SeedBound (N.poly.coeff j) u)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179516 env q) :
    (row.reserve + 1) * H.natDegree ≤ row.shape.B + (G.graphDegree - 1) * row.shape.J ∧
    (row.reserve + 1) * K1_14_4.seedDegree H ≤ row.shape.U + row.shape.J * u := by
  have hw := Lower6960.HelperSource.width_at_height row.bank 179516 first h row.reserve lo (by omega)
    fits.push fits.wide
  change row.shape.B * (131071 - h) < row.top h at hw
  have nz_h : 0 < row.top h := (Nat.zero_le _).trans_lt hw
  have cut : row.top h - 1 + 2 * h * row.reserve < row.shape.m * 179516 := by
    change 0 < row.shape.m * 179516 - 2 * h * row.reserve at nz_h
    change row.shape.m * 179516 - 2 * h * row.reserve - 1 + 2 * h * row.reserve < row.shape.m * 179516
    omega
  have nd := NativeGraphMarks.slope_degree N gp
  have aCap : row.jet ≤ K1_14_2_2_2_1.jetDegree N.poly := by
    rw [← deg]; exact (HelperWeightCap.native_degree N gp).ge
  have bCap : row.slope ≤ N.poly.natDegree := by rw [fits.slope, nd]
  obtain ⟨Q, mem, avoid⟩ := Oct86.avoiding row x y first last ends xy yu cert fits.rank fits.narrow
    fits.seedChar fits.push fits.wide (by rw [fits.slope];decide) lo hi hp hl Crt word phys
    (NativeWitnessBank.irreducible N gp) (by omega) seeded aCap bCap physical lower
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
  have joint (j:ℕ) (h: j ∈ Q.support) : (Q.coeff j).natDegree + j ≤ row.shape.B := by
    have t:(Q.coeff j).coeff (Q.coeff j).natDegree≠0:=by
      rw [coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (mem_support_iff.mp h)
    exact (coeff _ _ t).1
  have div := chosen.2 Q row.shape.J (row.reserve + 1) cap (fun q hq =>
    TerminalBanks.retained_order Crt word (geo q hq) (pass q hq) fits.shape fits.order cut mem)
  have gr := NativeProjectedWitness.avoiding_widths N gp chosen.1.primitive.ne_zero Q (row.reserve+1)
    row.shape.J row.shape.B (fun _=>row.shape.U) (fun _=>u) avoid cap joint
    (fun j i _=>(MvPolynomial.degreeOf_le_totalDegree _ _).trans (qs j i))
    (fun j i _=>(MvPolynomial.degreeOf_le_totalDegree _ _).trans (uhi j i)) div
  refine ⟨gr.1, ?_⟩
  let _ := UniqueFactorizationMonoid.strongNormalizationMonoid (α := Equation)
  let _ := UniqueFactorizationMonoid.toNormalizedGCDMonoid Equation
  have eq := NativeProjectedWitness.graph_eq N gp
  have nz := TerminalProjection.integral_nonzero_of_avoids (NativeGraphExceptional.den N) (NativeGraphExceptional.rhs N) Q
    row.shape.J cap (NativeGraphExceptional.den_ne N gp) (eq ▸ N.primitive) (eq ▸ avoid)
  have le := MvPolynomial.totalDegree_le_of_dvd_of_isDomain (map_dvd seedView div)
    ((map_ne_zero_iff _ seedView.injective).mpr nz)
  change K1_14_4.seedDegree (H ^ (row.reserve + 1)) ≤
    K1_14_4.seedDegree (TerminalProjection.cleared _ _ Q _) at le
  rw [seedDegree_pow chosen.1.primitive.ne_zero] at le
  exact le.trans (TotalSeedWitness.cleared_bound (NativeGraphExceptional.den N) (NativeGraphExceptional.rhs N) Q _ _ _
    (uhi 1) (fun i => by simpa [NativeGraphExceptional.rhs, Polynomial.coeff_neg] using uhi 0 i) cap qs)

private theorem rect_bounds {env : Shape} {row : Request} {short first last h u : ℕ} {ends : List ℕ}
    (fits : TerminalWitness.Fits row first last env)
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
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179516 env q) :
    (row.reserve + 1) * H.natDegree ≤ row.shape.B + (G.graphDegree - 1) * row.shape.J ∧
    (row.reserve + 1) * K1_14_4.seedDegree H ≤ row.shape.U + row.shape.J * u := by
  obtain ⟨l, r, lh, hr, rlast, ok⟩ := PhysicalWindow.covered cert lo hi
  have narrow_r : row.shape.J < 131071 - r := fits.narrow.trans_le (Nat.sub_le_sub_left rlast _)
  have hpos := PhysicalWindow.rectangle_positive row short hp lh hr narrow_r
    (fits.slope ▸ Nat.zero_lt_one) ok
  have hw := Lower6960.HelperSource.width_at_height row.bank 179516 first h row.reserve lo (by omega)
    fits.push fits.wide
  change row.shape.B * (131071 - h) < row.top h at hw
  have nz_h : 0 < row.top h := (Nat.zero_le _).trans_lt hw
  have cut : row.top h - 1 + 2 * h * row.reserve < row.shape.m * 179516 := by
    change 0 < row.shape.m * 179516 - 2 * h * row.reserve at nz_h
    change row.shape.m * 179516 - 2 * h * row.reserve - 1 + 2 * h * row.reserve < row.shape.m * 179516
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

theorem sound {env : Shape} {first last : ℕ} (ts : List (Source env first last)) {a lo wt h : ℕ}
    {high : Option ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (hp : 0 < h) (hl : h ≤ 131070) (earlier : first ≤ h) (later : h ≤ last)
    {S : Finset Surface} (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179516 env q)
    {G : Pade.Row SeedField} (N : Native G) (gp : G.primitive) (deg : G.graphDegree = a)
    {H : Equation} (on : NativeWitnessBank.witnessed N S H) (low : lo ≤ seedDegree N.poly)
    (up : ∀ v, high = some v → seedDegree N.poly ≤ v)
    (phys : HelperPhysicalModel.Model Crt N.poly)
    (physical : wt ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (c : Research6969.OrdinaryBounds.Cap) (grade : H.natDegree ≤ c.grade)
    (seed : K1_14_4.seedDegree H ≤ c.seed) :
    H.natDegree ≤ (run (env := 0) a lo wt high ts c).grade ∧
    K1_14_4.seedDegree H ≤ (run (env := 0) a lo wt high ts c).seed := by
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
      | oct row x y fits xy yu cov =>
        dsimp only [Source.req] at same weight ⊢
        obtain ⟨ends, cert⟩ := cov
        obtain ⟨g, sd⟩ := oct_bounds fits xy yu cert earlier later hp hl Crt word N gp phys on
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
end Koala6978.Band78.OrdinaryBoundsS2

namespace Koala6978.Band78.RectPowerS2
noncomputable section

open Finset Polynomial
open K1 (I K p)
open K1_14 (L Shape Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent SeedField SeedClosure ProjectedProduct)
open _root_.Research6966
open _root_.Research6969
open Koala6978.Band2429.RectPower (Case)
open _root_.Research6966.Leaf86 (Positive excluded)
open scoped Classical

def entryOfBank (bk : P1_7.Bank) (e a off lower wt long short : ℕ) : Case :=
  ⟨bk, e, a, e - off, wt, lower, long, short⟩

/-- Arbitrary-bank, arbitrary-envelope rectangular power exclusion on `[firstHeight, lastHeight]`. -/
theorem prohibit_on_bank_env {env : Shape} {bk : P1_7.Bank}
    {firstHeight lastHeight e a off lower wt long short : ℕ} {ends : List ℕ}
    (rank : P3_7_1.BankOK bk)
    (fits : TerminalBanks.inside bk.shape env)
    (checked : PhysicalWindow.Cover (Positive (entryOfBank bk e a off lower wt long short))
      lastHeight firstHeight ends)
    (startPos : 0 < firstHeight) (finishHi : lastHeight ≤ 131070)
    (within : long + short ≤ bk.shape.U)
    (ep : 0 < e) (many : 2 * a - 1 < e - off)
    (hwide0 : bk.shape.B * (131071 - firstHeight) ≤ bk.shape.m * 179516)
    (hJsmall : bk.shape.J < 131071 - lastHeight)
    (hNsmall : bk.shape.m * 179516 < K1.p)
    (hNpos : 0 < bk.shape.m * 179516)
    {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (lo : firstHeight ≤ h) (hi : h ≤ lastHeight) (S : Finset Surface) (has : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179516 env q)
    {f : Equation} (whole : ProjectedProduct S f) (degree : e ≤ f.natDegree)
    {G : Pade.Row SeedField} (native : PadeNativeQuotient.Native G) (gp : G.primitive)
    (grade : G.graphDegree = a)
    (physical : HelperPhysicalModel.Model Crt native.poly)
    (weight : wt ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) physical.raw)
    (seed : lower ≤ K1_14_2_2_2_1.seedDegree native.poly)
    (control : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) (off + a)) :
    False := by
  classical
  obtain ⟨n, low, high, take⟩ := Leaf86Select.select S has geo whole degree grade control
  let b := entryOfBank bk e a off lower wt long short
  obtain ⟨l, r, first, lh, hr, rhi, pos⟩ := PhysicalWindow.covered_from checked lo hi
  have wide : b.shape.B * (131071 - l) ≤ b.N :=
    (Nat.mul_le_mul_left bk.shape.B (Nat.sub_le_sub_left first _)).trans hwide0
  have narrow : b.shape.J < 131071 - r := hJsmall.trans_le (Nat.sub_le_sub_left rhi _)
  obtain ⟨x,y,hits,xn,yn,good⟩:=pos n low high
  obtain ⟨s,o,v,sn,on,dis,hit,away⟩:=take x y xn yn
  exact excluded b (by omega) lh hr (by omega) narrow wide hNsmall hNpos
    rank within ep good Crt word fits geo pass whole degree gp grade native
    physical weight seed s o v sn on dis (many.trans_le hits) hit away

end
end Koala6978.Band78.RectPowerS2

namespace Koala6978.Band78.OrdinaryCellS2
noncomputable section

open K1 (K I p)
open K1_14 (Jet Equation L FX Shape atX jetAt)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open K1_14_2_2_2_1 (seedDegree)
open K1_14_3 (Parent Surface SeedField ProjectedProduct)
open _root_.Lower6960
open _root_.Research6969
open Far6969RescueGeometry (Model Family OnSurface word)
open Research6966
open PadeNativeQuotient (Native)
open JointLedger (Book)
open Koala6978.ShaveS2Core
open Koala6978.Band78.PacketS2 (Packet)
open Finset Polynomial
open scoped Classical Differential

abbrev Method := Research6969.OrdinaryCell.Method
abbrev lowBranch := Research6969.OrdinaryCell.lowBranch

structure Row (env : Shape) (first last : ℕ) where
  lowerGrade : ℕ
  upperGrade : ℕ
  content : ℕ
  graph : ℕ
  lowerSeed : ℕ
  upperSeed : Option ℕ
  weight : ℕ
  sources : List (Koala6978.Band78.OrdinaryBoundsS2.Source env first last)
  method : Method

def Row.off {env l h} (b : Row env l h) : ℕ := b.content - b.graph
def Row.rawcap {env l h} (b : Row env l h) (m : Book) : Research6969.OrdinaryBounds.Cap :=
  Koala6978.Band78.OrdinaryBoundsS2.run (env := 0) b.graph b.lowerSeed b.weight b.upperSeed b.sources
    ⟨b.upperGrade, m.seedMass⟩
def Row.cap {env l h} (b : Row env l h) (m : Book) : Research6969.OrdinaryBounds.Cap :=
  Research6966.AxisWitness89.limit91 env l h b.graph b.lowerSeed (b.lowerGrade-b.off) (b.rawcap m) b.upperSeed
def Row.width {env l h} (b : Row env l h) : ℕ := b.upperSeed.getD 0
def Row.x {env l h} (b : Row env l h) : ℕ := FastHeight.side (131071 + h) b.width
def Row.y {env l h} (b : Row env l h) : ℕ := FastHeight.ordinate (131071 + h) (b.graph - 1)
def Row.ordi {env l h} (b : Row env l h) : ℕ := Jet88.ordin (131071+h) b.width
def Row.slo {env l h} (b : Row env l h) : ℕ := Jet88.slope (131071+h) (b.graph-1) b.width
def Row.bad {env l h} (b : Row env l h) : ℕ := (2 * b.graph - 1) * ((p + 1) * b.width)

/-- Computable Shave-S2 row checker matching `Band78_ShaveS2Core` verbatim. -/
def Row.check {env l h} (target : ℕ) (b : Row env l h) (m : Book) (mWidY G : ℕ) : Prop :=
  let c := b.cap m
  b.content < b.lowerGrade ∧ 3 ≤ G ∧ b.off < 64 ∧ (2 * b.off - 1) * m.seedMass < p ∧
  m.seedMass ≤ 2 * mWidY ∧
  match b.method with
  | .excluded => c.grade < b.lowerGrade - b.off
  | .marked => c.grade < 64 ∧ (2 * c.grade - 1) * c.seed < p ∧
      dueS2_marked m mWidY G b.off b.lowerGrade c.grade c.seed c.grade (c.grade ^ 2 : ℕ) ≤ target
  | .affine => b.graph = 1 ∧ b.upperSeed.isSome = true ∧ max 1 b.width < p ∧
      dueS2_zero_seed m mWidY G b.off b.lowerGrade c.grade true
        (Koala6978.NativeAffineShave.tightAffineFee 179516 (131071 + h) (max 1 b.width)) 0 ≤ target
  | .surface => 2 ≤ b.graph ∧ 0 < b.width ∧ b.upperSeed.isSome = true ∧ (2 * b.graph - 1) * b.width < p ∧
      dueS2_surface_vc m mWidY G b.off b.lowerGrade c.grade c.seed
        b.bad b.ordi b.slo ≤ target
  | .ambient => 2 ≤ b.graph ∧ b.upperSeed.isSome = true ∧ (2 * b.graph - 1) * b.width < p ∧
      dueS2_zero_seed m mWidY G b.off b.lowerGrade c.grade true
        (b.bad + 3 * b.y * b.x ^ 2 : ℕ) 0 ≤ target
  | .node fee cutoff => b.graph = 2 ∧ b.upperSeed.isSome = true ∧ 3 * b.width < p ∧
      NodeBudget.Valid h b.width cutoff fee ∧
      dueS2_zero_seed m mWidY G b.off b.lowerGrade c.grade true fee 0 ≤ target

instance {env l h} (target : ℕ) (b : Row env l h) (m : Book) (mWidY G : ℕ) :
    Decidable (b.check target m mWidY G) := by
  unfold Row.check; cases b.method <;> infer_instance

def remaining {u del} {M : Model u del} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {env : Shape}
    {fee ord seed e v vy : ℕ}
    (P : Packet F Crt env fee ord seed e v vy) : Finset K := Γ \ P.paid

theorem remaining_marks {u del} {M : Model u del} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {env : Shape}
    {fee ord seed e v vy : ℕ}
    (P : Packet F Crt env fee ord seed e v vy) :
    ∀ z ∈ remaining P, ∃ q ∈ P.parents, OnSurface F q z :=
  fun z hz => (P.cover z (mem_sdiff.mp hz).1).resolve_left (mem_sdiff.mp hz).2

theorem owners {u del} {M : Model u del} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {env : Shape}
    {fee ord seed e v vy : ℕ}
    (P : Packet F Crt env fee ord seed e v vy)
    {G : Pade.Row SeedField} (N : Native G) {H J : Equation}
    (S : OffFirst.Parts F (remaining P) P.parents N.poly P.projected H J) :
    NativeAffineRows.Owned F S.onLabels (NearBook.owning N.poly P.parents) N := by
  intro z hz
  obtain ⟨q, hq, atQ⟩ := S.onSurface z hz
  exact ⟨q, hq, (mem_filter.mp hq).2, atQ⟩

theorem laws {u del} {M : Model u del} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {env : Shape}
    {fee ord seed e v vy : ℕ}
    (P : Packet F Crt env fee ord seed e v vy)
    {G : Pade.Row SeedField} (N : Native G) {H J : Equation}
    (S : OffFirst.Parts F (remaining P) P.parents N.poly P.projected H J)
    (gp : G.primitive) : ∀ z ∈ S.onLabels, WordRates.law F N z :=
  fun z hz => by obtain ⟨_, _, hit, atQ⟩ := owners P N S z hz; exact NativeGraphMarks.mark_law N gp hit atQ

private theorem axis_sum_of_parts {u del} {M : Model u del} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {env : Shape}
    {fee ord seed e v vy : ℕ}
    (P : Packet F Crt env fee ord seed e v vy)
    {G : Pade.Row SeedField} (N : Native G) {H J : Equation}
    (S : OffFirst.Parts F (remaining P) P.parents N.poly P.projected H J)
    (moff : JointProjection.Product (NearBook.outside N.poly P.parents) J) (ax : Fin 2) :
    KoalaRect.axisDegree S.onEq ax + KoalaRect.axisDegree J ax ≤ vy := by
  have hmul : KoalaRect.axisDegree (J * S.onEq) ax =
      KoalaRect.axisDegree J ax + KoalaRect.axisDegree S.onEq ax :=
    KoalaRect.axisDegree_mul moff.primitive.ne_zero S.nz ax
  have hcap := P.axis_cap ax
  rw [S.full_eq, hmul] at hcap
  omega

private theorem off_fee_s2_axis {u del} {M : Model u del} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {env : Shape}
    {m : Book} {gc mWidY : ℕ}
    (P : Packet F Crt env m.fee m.ordinateCredit m.seedCredit gc m.seedMass mWidY)
    {G : Pade.Row SeedField} (N : Native G) {H J : Equation}
    (S : OffFirst.Parts F (remaining P) P.parents N.poly P.projected H J)
    (hi : M.overhead.toNat ≤ 2823) (degreeCap : 3 ≤ gc)
    (moff : JointProjection.Product (NearBook.outside N.poly P.parents) J)
    {off : ℕ} (offDeg : J.natDegree ≤ off) (tiny : off < 64)
    (safe : (2 * off - 1) * m.seedMass < p) :
    (S.offLabels.card : ℤ) ≤
      (rawCoeffP off : ℤ) * ((KoalaRect.axisDegree J 0 : ℤ) + (p : ℤ) * KoalaRect.axisDegree J 1) +
        (gc : ℤ) ^ 2 ∧
    (S.offLabels.card : ℤ) ≤
      (rawCoeffP off : ℤ) * ((K1_14_4.seedDegree J : ℤ) + (p : ℤ) * KoalaRect.axisDegree J 1) +
        (gc : ℤ) ^ 2 ∧
    (S.offLabels.card : ℤ) ≤
      (rawCoeffP off : ℤ) * (p : ℤ) * (K1_14_4.seedDegree J : ℤ) + (gc : ℤ) ^ 2 := by
  have vcap : K1_14_4.seedDegree J ≤ m.seedMass :=
    ((Nat.le_add_right ..).trans_eq S.seed).trans P.seed_cap
  have hax0 : KoalaRect.axisDegree J 0 ≤ K1_14_4.seedDegree J := axisDegree_le_seedDegree J 0
  have hsmall0 : (2 * J.natDegree - 1) * KoalaRect.axisDegree J 0 < p :=
    (Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 offDeg) _)
      (hax0.trans vcap)).trans_lt safe
  have hJdeg_gc : J.natDegree ≤ gc :=
    ((Nat.le_add_right ..).trans_eq S.degree).trans P.degree_cap
  have hcnt := owned_count_s2_axis_6978 F (S.offSub.trans sdiff_subset) hi J
    moff.primitive moff.separable (offDeg.trans_lt tiny) le_rfl le_rfl le_rfl hsmall0 S.offRoots
  have hfee := hcnt.trans (marked_fee_s2 offDeg hJdeg_gc degreeCap)
  have h1 : (S.offLabels.card : ℤ) ≤
      (rawCoeffP off : ℤ) * ((KoalaRect.axisDegree J 0 : ℤ) + (p : ℤ) * KoalaRect.axisDegree J 1) +
        (gc : ℤ) ^ 2 := by
    exact_mod_cast hfee
  have h2 : (S.offLabels.card : ℤ) ≤
      (rawCoeffP off : ℤ) * ((K1_14_4.seedDegree J : ℤ) + (p : ℤ) * KoalaRect.axisDegree J 1) +
        (gc : ℤ) ^ 2 := by
    have hmul : (rawCoeffP off : ℤ) * ((KoalaRect.axisDegree J 0 : ℤ) + (p : ℤ) * KoalaRect.axisDegree J 1) ≤
        (rawCoeffP off : ℤ) * ((K1_14_4.seedDegree J : ℤ) + (p : ℤ) * KoalaRect.axisDegree J 1) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (by exact_mod_cast hax0 : (KoalaRect.axisDegree J 0 : ℤ) ≤ K1_14_4.seedDegree J)
          (le_refl ((p : ℤ) * KoalaRect.axisDegree J 1)))
        (Nat.cast_nonneg (rawCoeffP off))
    linarith
  have hstd_cnt := JointMarked.owned_count F (S.offSub.trans sdiff_subset) hi J
    moff.primitive moff.separable (offDeg.trans_lt tiny) le_rfl
    ((Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 offDeg) _) vcap).trans_lt safe)
    S.offRoots
  have hstd_fee := hstd_cnt.trans (GraphLedger.marked_fee offDeg hJdeg_gc degreeCap)
  have h3 : (S.offLabels.card : ℤ) ≤
      (rawCoeffP off : ℤ) * (p : ℤ) * (K1_14_4.seedDegree J : ℤ) + (gc : ℤ) ^ 2 := by
    by_cases hoff0 : off = 0
    · have hJ0 : J.natDegree = 0 := by omega
      have hcard0 : S.offLabels.card = 0 :=
        Nat.eq_zero_of_le_zero (by simpa [hJ0, JointMarked.price] using hstd_cnt)
      rw [hcard0]; positivity
    · rw [ite_eq_right hoff0] at hstd_fee
      rw [show rawCoeffP off = coeffP off from rfl]
      have hcp : coeffP off * p = JointLedger.coefficient off := coeffP_mul_p_eq hoff0
      have hstdZ : (S.offLabels.card : ℤ) ≤
          (JointLedger.coefficient off : ℤ) * (K1_14_4.seedDegree J : ℤ) + (gc : ℤ) ^ 2 := by
        exact_mod_cast hstd_fee
      rw [← hcp, Nat.cast_mul] at hstdZ
      exact hstdZ
  exact ⟨h1, h2, h3⟩

theorem invoice_zero_seed {u del} {M : Model u del} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {env : Shape}
    {m : Book} {gc mWidY : ℕ}
    (P : Packet F Crt env m.fee m.ordinateCredit m.seedCredit gc m.seedMass mWidY)
    {G : Pade.Row SeedField} (N : Native G) {H J : Equation}
    (S : OffFirst.Parts F (remaining P) P.parents N.poly P.projected H J)
    (hi : M.overhead.toNat ≤ 2823) (degreeCap : 3 ≤ gc)
    (moff : JointProjection.Product (NearBook.outside N.poly P.parents) J)
    {off minG maxOn : ℕ} (offDeg : J.natDegree ≤ off) (tiny : off < 64)
    (safe : (2 * off - 1) * m.seedMass < p) (lower : minG ≤ P.projected.natDegree)
    (gd : S.onEq.natDegree ≤ maxOn)
    (whole : Bool) (fixed y : ℤ)
    (onCost : (S.onLabels.card : ℤ) ≤ (gc : ℤ) ^ 2 + fixed + y * S.onEq.natDegree) :
    (Γ.card : ℤ) ≤ dueS2_zero_seed m mWidY gc off minG maxOn whole fixed y := by
  have hax := axis_sum_of_parts P N S moff 1
  have hoff := (off_fee_s2_axis P N S hi degreeCap moff offDeg tiny safe).2.1
  have total : Γ.card ≤ P.paid.card + (S.onLabels.card + S.offLabels.card) := by
    rw [S.partition, Nat.add_comm]; exact card_le_card_sdiff_add_card
  have prefixPaid : P.paid.card + m.ordinateCredit * (S.onEq.natDegree + J.natDegree) +
      m.seedCredit * (K1_14_4.seedDegree S.onEq + K1_14_4.seedDegree J) ≤ m.fee := by
    rw [Nat.add_comm S.onEq.natDegree, S.degree, Nat.add_comm (K1_14_4.seedDegree S.onEq), S.seed]
    exact P.bill
  have ground : minG ≤ S.onEq.natDegree + J.natDegree := by rw [Nat.add_comm, S.degree]; exact lower
  have seedCap : K1_14_4.seedDegree S.onEq + K1_14_4.seedDegree J ≤ m.seedMass := by
    rw [Nat.add_comm]; exact S.seed.le.trans P.seed_cap
  exact counts_s2_zero_seed m mWidY gc off minG maxOn whole fixed y
    total prefixPaid offDeg ground gd seedCap (axisDegree_le_seedDegree J 1)
    (by omega : KoalaRect.axisDegree J 1 ≤ mWidY) onCost hoff

theorem proves {env : Shape} {first last target : ℕ} (b : Row env first last)
    {m : Book} {mWidY GCap : ℕ} (ok : b.check target m mWidY GCap)
    {u del} {M : Model u del} {Γ} (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env m.fee m.ordinateCredit m.seedCredit GCap m.seedMass mWidY)
    (start : 0 < first) (stop : last ≤ 2659) (lo : first ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ last)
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
  obtain ⟨thresh, gc, offSmall, offChar, hMass2, pay⟩ := ok
  obtain ⟨onEq, J, seen, off, offBound, total⟩ := NearTerminal.partition P.geo pr b.content (thresh.trans_le e) N gp ctrl
  obtain ⟨S⟩ := OffFirst.parts F P.parents N.poly (Or.inl pr) (Or.inl seen.1) off (remaining_marks P)
  let d := 131071 + last
  let c := b.cap m
  have safe : M.overhead.toNat ≤ 2823 := (hi.trans stop).trans (by decide)
  have age : 0 < M.overhead.toNat := by omega
  have gcop : ∀ q ∈ NearBook.owning N.poly P.parents, Parent q := fun q h => P.geo q (mem_filter.mp h).1
  have passes := fun q (h : q ∈ NearBook.owning N.poly P.parents) => P.terminal q (mem_filter.mp h).1
  have ytop : onEq.natDegree ≤ P.projected.natDegree := NearTerminal.subset_degree (filter_subset ..) seen.1 pr
  have topDiv : onEq ∣ P.projected := NativeOrdinateMass.divides_of_member seen.1 (fun q h => pr.vanishes q (mem_filter.mp h).1)
  have topSeed : K1_14_4.seedDegree onEq ≤ m.seedMass := ((JointProjection.remainder (Or.inl pr) topDiv).2).trans P.seed_cap
  obtain ⟨gc₀, vc₀⟩ := Koala6978.Band78.OrdinaryBoundsS2.sound b.sources Crt (word M) age (by omega) lo hi
    gcop passes N gp a seen lower upper phys weight
    (⟨b.upperGrade, m.seedMass⟩ : Research6969.OrdinaryBounds.Cap) (ytop.trans E) topSeed
  have jbound : J.natDegree ≤ b.off := by rw [a] at offBound; exact offBound
  have ybottom : b.lowerGrade - b.off ≤ onEq.natDegree := by
    have eq := S.degree
    have on := natDegree_le_of_dvd S.divides seen.1.primitive.ne_zero
    omega
  obtain ⟨gcap,vcap⟩ := Research6966.AxisWitness89.limit91_ok lo hi Crt (word M)
    gcop passes gp N seen a lower ybottom (b.rawcap m) b.upperSeed upper gc₀ vc₀
  change onEq.natDegree ≤ c.grade at gcap
  change K1_14_4.seedDegree onEq ≤ c.seed at vcap
  have yg : S.onEq.natDegree ≤ c.grade := (natDegree_le_of_dvd S.divides seen.1.primitive.ne_zero).trans gcap
  have vz : K1_14_4.seedDegree S.onEq ≤ c.seed := ((JointProjection.remainder (Or.inl seen.1) S.divides).2).trans vcap
  rw [a] at offBound
  have endD : 131071 + M.overhead ≤ (d : ℤ) := by dsimp [d]; omega
  have dp : 0 < d := by dsimp [d]; omega
  have gap : d < 179516 := by dsimp [d]; omega
  have tame : d < p := by change 131071 + last < 2130706433; omega
  have within : S.onLabels ⊆ Γ := S.onSub.trans sdiff_subset
  have hlaws := laws P N S gp
  have cover := owners P N S
  have value (yes : b.upperSeed.isSome = true) : seedDegree N.poly ≤ b.width :=
    upper _ (by cases hs : b.upperSeed <;> simp_all [Row.width])
  have htotal : Γ.card ≤ P.paid.card + (S.onLabels.card + S.offLabels.card) := by
    rw [S.partition, Nat.add_comm]; exact card_le_card_sdiff_add_card
  have hbill : P.paid.card + m.ordinateCredit * (S.onEq.natDegree + J.natDegree) +
      m.seedCredit * (K1_14_4.seedDegree S.onEq + K1_14_4.seedDegree J) ≤ m.fee := by
    rw [Nat.add_comm S.onEq.natDegree, S.degree, Nat.add_comm (K1_14_4.seedDegree S.onEq), S.seed]
    exact P.bill
  have hground : b.lowerGrade ≤ S.onEq.natDegree + J.natDegree := by rw [Nat.add_comm, S.degree]; exact e
  have hseedCap : K1_14_4.seedDegree S.onEq + K1_14_4.seedDegree J ≤ m.seedMass := by
    rw [Nat.add_comm]; exact S.seed.le.trans P.seed_cap
  have haxSum0 := axis_sum_of_parts P N S off 0
  have haxSum1 := axis_sum_of_parts P N S off 1
  have hoffAll := off_fee_s2_axis P N S safe gc off offBound offSmall offChar
  cases tag : b.method with
  | excluded =>
    rw [tag] at pay
    change c.grade < b.lowerGrade - (b.content - b.graph) at pay
    omega
  | marked =>
    rw [tag] at pay
    obtain ⟨legal, char, paid⟩ := pay
    have hOnAx0 : KoalaRect.axisDegree S.onEq 0 ≤ K1_14_4.seedDegree S.onEq :=
      axisDegree_le_seedDegree S.onEq 0
    have hOnCnt := owned_count_s2_6978 F within safe S.onEq S.primitive S.separable
      (yg.trans_lt legal) le_rfl le_rfl
      ((Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 yg) _) vz).trans_lt char) S.onRoots
    have hdegCap : S.onEq.natDegree ≤ GCap := ((Nat.le_add_left ..).trans_eq S.degree).trans P.degree_cap
    have hOnFee : (S.onLabels.card : ℤ) ≤
        (GCap : ℤ) ^ 2 + (c.grade ^ 2 : ℕ) +
          (rawCoeffP c.grade : ℤ) * ((K1_14_4.seedDegree S.onEq : ℤ) + (p : ℤ) * KoalaRect.axisDegree S.onEq 1) := by
      have hmf := hOnCnt.trans (marked_fee_s2 yg hdegCap gc)
      have hmfZ : (S.onLabels.card : ℤ) ≤
          (rawCoeffP c.grade : ℤ) * ((K1_14_4.seedDegree S.onEq : ℤ) + (p : ℤ) * KoalaRect.axisDegree S.onEq 1) +
            (GCap : ℤ) ^ 2 := by
        exact_mod_cast hmf
      have hsq : (0 : ℤ) ≤ ((c.grade ^ 2 : ℕ) : ℤ) := Nat.cast_nonneg _
      linarith
    have hres := counts_s2_marked m mWidY GCap b.off b.lowerGrade c.grade c.seed c.grade
      (c.grade ^ 2 : ℕ) htotal hbill hground vz hseedCap
      (axisDegree_le_seedDegree S.onEq 1) (axisDegree_le_seedDegree J 1) haxSum1 hOnFee hoffAll.2.1
    exact_mod_cast hres.trans paid
  | affine =>
    rw [tag] at pay
    obtain ⟨lin, yes, char, paid⟩ := pay
    have cap := (K1_14_2_2_2_1.seedDegree_le ..).mp ((value yes).trans (le_max_right 1 b.width))
    have bound : ∀ j i, (N.poly.coeff j).coeff i ∈ MvPolynomial.restrictWeightAtMost (fun _ => 1) (max 1 b.width) := by
      intro j i; apply MvPolynomial.mem_restrictWeightAtMost.mpr; intro v hv
      rw [← Finsupp.degree_eq_weight_one]; exact (MvPolynomial.le_totalDegree hv).trans (cap j i)
    have all := Koala6978.NativeAffineShave.price_floor_tight F within N gp (a.trans lin) _ bound char d endD tame gap (by decide) cover
    have hres := invoice_zero_seed P N S safe gc off offBound offSmall offChar e yg true
      (Koala6978.NativeAffineShave.tightAffineFee 179516 d (max 1 b.width)) 0 (by
        have hpos : (0 : ℤ) ≤ (GCap : ℤ) ^ 2 := sq_nonneg _
        have hallZ : (S.onLabels.card : ℤ) ≤ (Koala6978.NativeAffineShave.tightAffineFee 179516 d (max 1 b.width) : ℤ) := by
          exact_mod_cast all
        linarith)
    exact_mod_cast hres.trans paid
  | surface =>
    rw [tag] at pay
    obtain ⟨nl, wp, yes, char, paid⟩ := pay
    have bound := (K1_14_2_2_2_1.seedDegree_le ..).mp (value yes)
    have root z (hz : z ∈ S.onLabels) : WordRates.ev F z S.onEq = 0 := by
      simpa [WordRates.ev, Research6966.NonlinearMarkRows.evaluate, NativeSurfaceCount.label, K1_14.graphEval, Polynomial.eval_map] using S.onRoots z hz
    have all := Jet88.on_surface F N gp (nl.trans_eq a.symm) wp bound (a ▸ char) within endD dp gap tame S.nz hlaws root
    rw [a] at all
    have hOnFee : (S.onLabels.card : ℤ) ≤
        (GCap : ℤ) ^ 2 + (b.bad : ℤ) + (b.ordi : ℤ) * S.onEq.natDegree +
          (b.slo : ℤ) * K1_14_4.seedDegree S.onEq := by
      have hallZ : (S.onLabels.card : ℤ) ≤
          (b.bad : ℤ) + (b.ordi : ℤ) * S.onEq.natDegree +
            (b.slo : ℤ) * K1_14_4.seedDegree S.onEq := by
        exact_mod_cast all.trans_eq (by dsimp [Row.bad, Row.ordi, Row.slo, d]; ring)
      have hpos : (0 : ℤ) ≤ (GCap : ℤ) ^ 2 := sq_nonneg _
      linarith
    have hres := counts_s2_surface_vc m mWidY GCap b.off b.lowerGrade c.grade c.seed
      b.bad b.ordi b.slo
      htotal hbill offBound hground yg vz hseedCap hMass2
      (axisDegree_le_seedDegree J 1) (by omega : KoalaRect.axisDegree J 0 ≤ mWidY)
      (by omega : KoalaRect.axisDegree J 1 ≤ mWidY) hOnFee hoffAll.1 hoffAll.2.2
    exact_mod_cast hres.trans paid
  | ambient =>
    rw [tag] at pay
    obtain ⟨nl, yes, char, paid⟩ := pay
    have all := WordRates.ambient F N gp (nl.trans_eq a.symm) ((K1_14_2_2_2_1.seedDegree_le ..).mp (value yes))
      (a ▸ char) within endD dp gap tame hlaws
    rw [a, FastHeight.side_eq, FastHeight.ordinate_eq d _ gap] at all
    have hres := invoice_zero_seed P N S safe gc off offBound offSmall offChar e yg true
      (b.bad + 3 * b.y * b.x ^ 2 : ℕ) 0 (by
        have hallZ : (S.onLabels.card : ℤ) ≤ ((b.bad + 3 * b.y * b.x ^ 2 : ℕ) : ℤ) := by
          exact_mod_cast all.trans_eq (by dsimp [Row.bad, Row.x, Row.y, d])
        have hpos : (0 : ℤ) ≤ (GCap : ℤ) ^ 2 := sq_nonneg _
        linarith)
    exact_mod_cast hres.trans paid
  | node fee cutoff =>
    rw [tag] at pay branch
    obtain ⟨q, yes, char, okN, paid⟩ := pay
    have source := NodeBudget.family F within rfl age hi (stop.trans (by decide)) phys
      (Research6969.OrdinaryCell.native_prime N gp)
      (NativeGraphMarks.slope_degree N gp) ((HelperWeightCap.native_degree N gp).trans (a.trans q)) char
      ((K1_14_2_2_2_1.seedDegree_le ..).mp (value yes)) nodes (fun z hz => res z (within hz))
      (by intro z hz; obtain ⟨q0, hq0, hit, atQ⟩ := cover z hz; exact atQ N.poly hit) branch okN
    have hres := invoice_zero_seed P N S safe gc off offBound offSmall offChar e yg true fee 0 (by
      have hpos : (0 : ℤ) ≤ (GCap : ℤ) ^ 2 := sq_nonneg _
      have hsZ : (S.onLabels.card : ℤ) ≤ (fee : ℤ) := by exact_mod_cast source
      linarith)
    exact_mod_cast hres.trans paid

end
end Koala6978.Band78.OrdinaryCellS2

namespace Koala6978.Band78.OrdinaryRouteS2
noncomputable section

open K1 (K I p)
open K1_14 (Jet Equation FX L Shape)
open K1_14_1 (CRTLift PoleData MarkResidues poleProduct)
open K1_14_2_2_2_1 (seedDegree)
open K1_14_3 (Surface SeedField ProjectedProduct)
open _root_.Lower6960
open _root_.Research6969
open Far6969RescueGeometry (Model Family word)
open Research6966
open JointLedger (Book)
open Koala6978.ShaveS2Core
open Koala6978.Band78.PacketS2 (Packet)
open Koala6978.Band78.OrdinaryCellS2 (Row remaining remaining_marks owners invoice_zero_seed)
open Finset Polynomial
open scoped Classical

structure Context (env : Shape) (first last : ℕ) (m : Book) (mWidY g : ℕ) where
  words : P1.Words
  del : Finset I
  model : Model words del
  labels : Finset K
  family : Family model labels
  poles : PoleData model.overhead.toNat
  crt : CRTLift poles
  packet : Packet family crt env m.fee m.ordinateCredit m.seedCredit g m.seedMass mWidY
  projected : ProjectedProduct packet.parents packet.projected
  nonempty : packet.parents.Nonempty
  graph : Pade.Row SeedField
  native : PadeNativeQuotient.Native graph
  primitive : graph.primitive
  physical : HelperPhysicalModel.Model crt native.poly
  content : ℕ
  control : Pade.Controls (graph.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets packet.parents) content
  starts : 0 < first
  stops : last ≤ 2659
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

def region {env first last} (x : Row env first last) : Region :=
  ⟨x.lowerGrade, x.upperGrade, x.content, x.graph, x.lowerSeed, x.upperSeed⟩

def Matches {env first last m mWidY g} (x : Context env first last m mWidY g) (r : Region) : Prop :=
  r.gradeLo ≤ x.packet.projected.natDegree ∧ x.packet.projected.natDegree ≤ r.gradeHi ∧
  x.content = r.content ∧ x.graph.graphDegree = r.graph ∧
  r.lowSeed ≤ seedDegree x.native.poly ∧
  ∀ v, r.highSeed = some v → seedDegree x.native.poly ≤ v

abbrev Done (env : Shape) (first last target : ℕ) (m : Book) (mWidY g : ℕ) (r : Region) : Prop :=
  ∀ x : Context env first last m mWidY g, Matches x r → x.labels.card ≤ target

def baseline (last degree : ℕ) : ℕ := degree * (131071 - last) - 1
def actualWeight {env first last m mWidY g} (x : Context env first last m mWidY g) : ℕ :=
  RawPhysicalDegree.weight (131071 - x.model.overhead.toNat) (131071 - x.model.overhead.toNat - 1) x.physical.raw

theorem base {env first last m mWidY g} (x : Context env first last m mWidY g) :
    baseline last x.graph.graphDegree ≤ actualWeight x := by
  have step : x.model.overhead.toNat < 131071 := x.highHeight.trans_lt (x.stops.trans_lt (by decide))
  have raw := HelperWeightCap.weight_lower x.physical x.native.primitive.ne_zero (131071 - x.model.overhead.toNat) (by omega)
  rw [HelperWeightCap.native_degree x.native x.primitive, NativeGraphMarks.slope_degree x.native x.primitive] at raw
  have mul := Nat.mul_le_mul_right x.graph.graphDegree (Nat.sub_le_sub_left x.highHeight 131071)
  unfold baseline actualWeight
  rw [Nat.mul_comm x.graph.graphDegree]
  omega

def Free (m : OrdinaryCellS2.Method) : Prop := match m with | .node _ _ => False | _ => True
def Below (m : OrdinaryCellS2.Method) (cut : ℕ) : Prop := match m with | .node _ c => cut ≤ c | _ => True
instance (m : OrdinaryCellS2.Method) : Decidable (Free m) := by cases m <;> unfold Free <;> infer_instance
instance (m : OrdinaryCellS2.Method) (cut : ℕ) : Decidable (Below m cut) := by cases m <;> unfold Below <;> infer_instance
private theorem free_at {m w} (f : Free m) : OrdinaryCellS2.lowBranch m w := by
  cases m <;> simp_all [Free, OrdinaryCellS2.lowBranch, Research6969.OrdinaryCell.lowBranch]
private theorem below_at {m cut w} (f : Below m cut) (lt : w < cut) : OrdinaryCellS2.lowBranch m w := by
  cases m <;> simp_all [Below, OrdinaryCellS2.lowBranch, Research6969.OrdinaryCell.lowBranch]
  omega

theorem apply_row {env first last target m mWidY g} (x : Context env first last m mWidY g)
    (b : Row env first last) (ok : b.check target m mWidY g) (facts : Matches x (region b))
    (w : b.weight ≤ actualWeight x) (allowed : OrdinaryCellS2.lowBranch b.method (actualWeight x)) :
    x.labels.card ≤ target := by
  obtain ⟨lo, hi, ct, a, low, upper⟩ := facts
  change x.content = b.content at ct
  exact OrdinaryCellS2.proves b ok x.family x.crt x.packet x.starts x.stops
    x.lowHeight x.highHeight x.projected lo hi x.native x.primitive a (by rw [← ct]; exact x.control)
    low upper x.physical w allowed x.nodes x.residues

theorem plain {env first last target m mWidY g} (b : Row env first last)
    (ok : b.check target m mWidY g) (weight : b.weight ≤ baseline last b.graph) (free : Free b.method) :
    Done env first last target m mWidY g (region b) := by
  intro x h
  have deg : x.graph.graphDegree = b.graph := h.2.2.2.1
  exact apply_row x b ok h (weight.trans (deg ▸ base x)) (free_at free)

theorem physical {env first last target m mWidY g} (b c : Row env first last)
    (ok : b.check target m mWidY g) (more : c.check target m mWidY g)
    (eq : region b = region c) (cut : ℕ) (weight : b.weight ≤ baseline last b.graph) (above : c.weight ≤ cut)
    (less : Below b.method cut) (free : Free c.method) :
    Done env first last target m mWidY g (region b) := by
  intro x h
  have deg : x.graph.graphDegree = b.graph := h.2.2.2.1
  by_cases low : actualWeight x < cut
  · exact apply_row x b ok h (weight.trans (deg ▸ base x)) (below_at less low)
  · exact apply_row x c more (eq ▸ h) (above.trans (by omega)) (free_at free)

/-- Shave-S2 Order-2 small-seed segment closure from any verified `onLabels.card ≤ sc` bound. -/
theorem order2_small {env : Shape} {first last target : ℕ} {m : Book} {mWidY g eLo eHi ct a sLo sHi sc : ℕ}
    (thresh : ct < eLo) (gc : 3 ≤ g) (offSmall : ct - a < 64)
    (offChar : (2 * (ct - a) - 1) * m.seedMass < p)
    (paid : dueS2_zero_seed m mWidY g (ct - a) eLo g true sc 0 ≤ target)
    (o2Bound : ∀ (x : Context env first last m mWidY g),
      Matches x ⟨eLo, eHi, ct, a, sLo, some sHi⟩ →
      ∀ (T : Finset K), T ⊆ x.labels →
        (∀ z ∈ T, K1_14.jetAt x.native.poly (x.model.label z) (x.family.scalar z) = 0) →
        T.card ≤ sc) :
    Done env first last target m mWidY g ⟨eLo, eHi, ct, a, sLo, some sHi⟩ := by
  intro x h
  have hMatch := h
  obtain ⟨e, _, ctEq, aEq, _, _⟩ := h
  change eLo ≤ x.packet.projected.natDegree at e
  change x.content = ct at ctEq
  change x.graph.graphDegree = a at aEq
  rw [← ctEq] at thresh
  obtain ⟨onEq, J, seen, off, offBound, _⟩ :=
    NearTerminal.partition x.packet.geo x.projected x.content (thresh.trans_le e) x.native x.primitive x.control
  obtain ⟨S⟩ := OffFirst.parts x.family x.packet.parents x.native.poly (Or.inl x.projected) (Or.inl seen.1) off
    (remaining_marks x.packet)
  have hwithin : S.onLabels ⊆ x.labels := S.onSub.trans sdiff_subset
  have hroots : ∀ z ∈ S.onLabels, K1_14.jetAt x.native.poly (x.model.label z) (x.family.scalar z) = 0 := by
    intro z hz
    obtain ⟨_, _, hit, atQ⟩ := owners x.packet x.native S z hz
    exact atQ x.native.poly hit
  have hsc : S.onLabels.card ≤ sc := o2Bound x hMatch S.onLabels hwithin hroots
  have safe : x.model.overhead.toNat ≤ 2823 := (x.highHeight.trans x.stops).trans (by decide)
  have yg : S.onEq.natDegree ≤ g := ((Nat.le_add_left ..).trans_eq S.degree).trans x.packet.degree_cap
  rw [ctEq, aEq] at offBound
  have hres := invoice_zero_seed x.packet x.native S safe gc off offBound offSmall offChar e yg true sc 0 (by
    have hpos : (0 : ℤ) ≤ (g : ℤ) ^ 2 := sq_nonneg _
    have hscZ : (S.onLabels.card : ℤ) ≤ (sc : ℤ) := by exact_mod_cast hsc
    linarith)
  exact_mod_cast hres.trans paid

theorem power_rect_bank {env first last target m mWidY g} (r : Region) (bk : P1_7.Bank)
    (rank : P3_7_1.BankOK bk) (fitsB : TerminalBanks.inside bk.shape env)
    (wt long short : ℕ) {ends : List ℕ}
    (floor : wt ≤ baseline last r.graph)
    (within : long + short ≤ bk.shape.U)
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive
      (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt long short))
      last first ends)
    (large : 0 < r.gradeLo) (many : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph))
    (fits : r.graph ≤ r.content)
    (hwide0 : bk.shape.B * (131071 - first) ≤ bk.shape.m * 179516)
    (hJsmall : bk.shape.J < 131071 - last)
    (hNsmall : bk.shape.m * 179516 < K1.p)
    (hNpos : 0 < bk.shape.m * 179516) :
    Done env first last target m mWidY g r := by
  intro x h
  obtain ⟨lo, _, ct, a, seed, _⟩ := h
  have weights : wt ≤ actualWeight x := floor.trans (a ▸ base x)
  have eq : r.content - r.graph + r.graph = x.content := (Nat.sub_add_cancel fits).trans ct.symm
  exact (Koala6978.Band78.RectPowerS2.prohibit_on_bank_env rank fitsB cert x.starts
    (x.stops.trans (by decide)) within large many hwide0 hJsmall hNsmall hNpos x.crt
    (word x.model) x.lowHeight x.highHeight x.packet.parents x.nonempty
    x.packet.geo x.packet.terminal x.projected lo x.native x.primitive a x.physical weights seed
    (eq ▸ x.control)).elim

def Tail (env : Shape) (first last target : ℕ) (m : Book) (mWidY g e top c a lo : ℕ) : Prop :=
  Done env first last target m mWidY g ⟨e, top, c, a, lo, none⟩

theorem join {env first last target m mWidY g e top c a lo hi}
    (left : Done env first last target m mWidY g ⟨e, top, c, a, lo, some hi⟩)
    (tail : Tail env first last target m mWidY g e top c a (hi + 1)) :
    Tail env first last target m mWidY g e top c a lo := by
  intro x h
  obtain ⟨l, t, ct, graph, seed, _⟩ := h
  by_cases atLeft : seedDegree x.native.poly ≤ hi
  · exact left x ⟨l, t, ct, graph, seed, fun v eq => by have same : hi = v := Option.some.inj eq; simpa [← same] using atLeft⟩
  · exact tail x ⟨l, t, ct, graph, by change hi + 1 ≤ seedDegree x.native.poly; omega, by simp⟩

theorem seed_split {env first last target m mWidY g e top c a lo hi middle}
    (left : Done env first last target m mWidY g ⟨e, top, c, a, lo, some (middle - 1)⟩)
    (right : Done env first last target m mWidY g ⟨e, top, c, a, middle, hi⟩) :
    Done env first last target m mWidY g ⟨e, top, c, a, lo, hi⟩ := by
  intro x h
  obtain ⟨l, t, ct, graph, seed, upper⟩ := h
  by_cases small : seedDegree x.native.poly < middle
  · exact left x ⟨l, t, ct, graph, seed, fun v eq => by have same : middle - 1 = v := Option.some.inj eq; omega⟩
  · exact right x ⟨l, t, ct, graph, Nat.le_of_not_lt small, upper⟩

theorem grade_split {env first last target m mWidY g lo hi c a low high middle}
    (left : Done env first last target m mWidY g ⟨lo, middle - 1, c, a, low, high⟩)
    (right : Done env first last target m mWidY g ⟨middle, hi, c, a, low, high⟩) :
    Done env first last target m mWidY g ⟨lo, hi, c, a, low, high⟩ := by
  intro x h
  obtain ⟨l, t, ct, graph, seed, upper⟩ := h
  by_cases small : x.packet.projected.natDegree < middle
  · exact left x ⟨l, by change x.packet.projected.natDegree ≤ middle - 1; omega, ct, graph, seed, upper⟩
  · exact right x ⟨Nat.le_of_not_lt small, t, ct, graph, seed, upper⟩

end
end Koala6978.Band78.OrdinaryRouteS2

namespace Koala6978.Band78.OrdinaryCompleteS2
noncomputable section

open K1 (K I p)
open K1_14 (L Shape)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open K1_14_3 (SeedField ProjectedProduct)
open _root_.Lower6960
open _root_.Research6969
open Far6969RescueGeometry (Model Family)
open Research6966
open Finset Polynomial
open JointLedger (Book)
open Koala6978.ShaveS2Core
open Koala6978.Band78.PacketS2 (Packet)
open Koala6978.Band78.OrdinaryRouteS2 (Context)
open scoped Classical

/-- Computable Shave-S2 small-degree (`e ≤ n`) tariff check using `markedDebitS2`. -/
def pricesS2 (target : ℕ) (m : Book) (mWidY : ℕ) : ℕ → Bool
  | 0 => Nat.ble (m.fee + markedDebitS2 m.seedMass mWidY m.seedCredit 0) target
  | n + 1 =>
      and (pricesS2 target m mWidY n)
        (Nat.ble (m.fee + markedDebitS2 m.seedMass mWidY m.seedCredit (n + 1))
          (target + m.ordinateCredit * (n + 1)))

theorem pricesS2_spec {target : ℕ} {m : Book} {mWidY e : ℕ} (h : pricesS2 target m mWidY e = true) :
    ∀ i ≤ e, m.fee + markedDebitS2 m.seedMass mWidY m.seedCredit i ≤ target + m.ordinateCredit * i := by
  induction e with
  | zero =>
    intro i hi
    have hi0 : i = 0 := by omega
    rw [hi0, Nat.mul_zero, Nat.add_zero]
    exact Nat.le_of_ble_eq_true h
  | succ n ih =>
    simp only [pricesS2, Bool.and_eq_true] at h
    intro i hi
    by_cases hlt : i ≤ n
    · exact ih h.1 i hlt
    · have heq : i = n + 1 := by omega
      rw [heq]
      exact Nat.le_of_ble_eq_true h.2

/-- Small-degree (`P.projected.natDegree ≤ eMax`) Shave-S2 closure via `owned_count_s2_6978`
and `marked_debit_s2_bound`. -/
theorem count_small_s2 {env : Shape} {target eMax : ℕ} {m : Book} {mWidY g : ℕ}
    (small : pricesS2 target m mWidY eMax = true)
    (he64 : eMax < 64)
    (char : (2 * eMax - 1) * m.seedMass < p)
    {u del} {M : Model u del} {Γ} (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env m.fee m.ordinateCredit m.seedCredit g m.seedMass mWidY)
    (hi : M.overhead.toNat ≤ 2823)
    (tiny : P.projected.natDegree ≤ eMax) : Γ.card ≤ target := by
  classical
  have hspec := pricesS2_spec small P.projected.natDegree tiny
  rcases P.project with pr | ⟨hempty, h1⟩
  · let rem := Γ \ P.paid
    have hroots : ∀ z ∈ rem,
        (P.projected.map (K1_14.graphEval (M.label z))).eval (K1_14.atX (F.scalar z)) = 0 := by
      intro z hz
      obtain ⟨q, hq, hat⟩ := (P.cover z (mem_sdiff.mp hz).1).resolve_left (mem_sdiff.mp hz).2
      have h0 := hat (Polynomial.C P.projected) (pr.vanishes q hq)
      simpa [K1_14.jetAt, Polynomial.eval₂_C, Polynomial.eval_map] using h0
    have hsm : (2 * P.projected.natDegree - 1) * K1_14_4.seedDegree P.projected < p :=
      (Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 tiny) _) P.seed_cap).trans_lt char
    have hcnt := owned_count_s2_6978 F (sdiff_subset : rem ⊆ Γ) hi P.projected
      pr.primitive pr.separable (tiny.trans_lt he64) le_rfl le_rfl hsm hroots
    have hcov : Γ.card ≤ P.paid.card + priceS2 P.projected.natDegree
        (K1_14_4.seedDegree P.projected) (KoalaRect.axisDegree P.projected 1) := by
      have hcard : Γ.card ≤ P.paid.card + rem.card := by
        rw [Nat.add_comm]; exact card_le_card_sdiff_add_card
      exact hcard.trans (Nat.add_le_add_left hcnt _)
    have hdb := marked_debit_s2_bound hcov P.bill (axisDegree_le_seedDegree P.projected 1)
      P.seed_cap (P.axis_cap 1)
    omega
  · have hsub : Γ ⊆ P.paid := by
      intro z hz
      rcases P.cover z hz with hp | ⟨q, hq, _⟩
      · exact hp
      · rw [hempty] at hq; exact (notMem_empty q hq).elim
    have h0 : P.projected.natDegree = 0 := by rw [h1, natDegree_one]
    have hcard : Γ.card ≤ P.paid.card := card_le_card hsub
    have hbill := P.bill
    rw [h0] at hspec hbill
    simp only [markedDebitS2, ite_true, Nat.mul_zero, add_zero] at hspec
    omega

end
end Koala6978.Band78.OrdinaryCompleteS2
