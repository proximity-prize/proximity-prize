import ProximityPrize.SubmissionLower.Band78_OrdCoreS2

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 25000

/-!
The ordinary marked tariff uses the degree in the second seed coordinate.
An octagonal witness controls this degree through its larger side, even if only
a total seed-degree bound was used to choose the orientation.
-/

namespace Oct86
open Finset Polynomial Module
open K1_14 (Shape FX L Jet shapeSum triangle)
open K1_14_1 (CRTLift PoleData centerEval evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open KoalaRect (rectEvaluated rectComplete)
open Research6966
open HelperBankRank (cells)
open HelperAvoidance (debitAt triSlots power)
open HelperWindowIntervals (bound cutoff slotLimit)
open HelperWindowPrefix (volume)
open Research6969.PhysicalWindow (Request agreement Cover covered)
open scoped Polynomial

noncomputable section
theorem avoiding_rect_2394 (row:Request) (x y first last:ℕ) (ends:List ℕ)
    (xy:x≤y) (yu:y≤row.shape.U) (cert:Cover (Check row x y) last first ends)
    (rank:P3_7_1.BankOK row.bank) (narrow:row.shape.J<131071-last)
    (seedChar:row.shape.U<K1.p) (push:2*row.reserve≤row.shape.B)
    (wide:Lower6960.HelperSource.WidthGuard row.bank 179516 first row.reserve)
    (slp:0<row.slope) {h:ℕ} (lo:first≤h) (hi:h≤last) (hp:0<h) (hl:h≤131070)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L) {G:Jet} (M:HelperPhysicalModel.Model Crt G)
    (irr:Irreducible G) (sl:0<G.natDegree) (us:UsesSeed G) (jd:row.jet≤jetDegree G)
    (sd:row.slope≤G.natDegree)
    (wd:row.weight≤RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw)
    (td:row.seed≤seedDegree G) :
    ∃ i, ∃ Q ∈ rectEvaluated Crt word row.shape (row.top h-1) (byAxis i x y), ¬G∣Q := by
  classical
  obtain ⟨l,r,lh,hr,rl,ck⟩ := covered cert lo hi
  have margin := positive row x y hp lh hr (narrow.trans_le (Nat.sub_le_sub_left rl _)) slp ck
  have hw := Lower6960.HelperSource.width_at_height row.bank 179516 first h row.reserve lo (by omega) push wide
  have nz : 0 < row.top h := (Nat.zero_le _).trans_lt hw
  by_contra! common
  apply contradiction row x y xy yu hp hl Crt word M irr.ne_zero td jd sd wd rank.moment.2 nz hw.le
    rank.nodes.le rank.moment.1 margin
  intro i W hW
  exact RectangularHelperShift.common_power hp hW Crt word row.shape (byAxis i x y) irr sl us seedChar
    (fun P mem => common i P mem)
end
end Oct86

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

private theorem oct_axis_2394 {env : Shape} {row : Request} {x y first last h u : ℕ} {ends : List ℕ}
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
    (row.reserve + 1) * KoalaRect.axisDegree H 1 ≤ y + row.shape.J * u := by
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
  obtain ⟨ori, Q, rmem, avoid⟩ := Oct86.avoiding_rect_2394 row x y first last ends xy yu cert fits.rank fits.narrow
    fits.seedChar fits.push fits.wide (by rw [fits.slope];decide) lo hi hp hl Crt word phys
    (NativeWitnessBank.irreducible N gp) (by omega) seeded aCap bCap physical lower
  have mem := KoalaRect.rectEvaluated_le Crt word _ _ _ rmem
  have qn : Q ≠ 0 := fun eq => avoid (eq ▸ dvd_zero _)
  have coeff (j i : ℕ) (nz : (Q.coeff j).coeff i ≠ 0) := evaluated_shape Crt word mem j i nz
  have cap : Q.natDegree ≤ row.shape.J := by
    have z : (Q.coeff Q.natDegree).coeff Q.leadingCoeff.natDegree ≠ 0 := by
      rw [Polynomial.coeff_natDegree, Polynomial.coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr qn)
    exact (coeff _ _ z).2.1
  have joint (j:ℕ) (h: j ∈ Q.support) : (Q.coeff j).natDegree + j ≤ row.shape.B := by
    have t:(Q.coeff j).coeff (Q.coeff j).natDegree≠0:=by
      rw [coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (mem_support_iff.mp h)
    exact (coeff _ _ t).1
  have div := chosen.2 Q row.shape.J (row.reserve + 1) cap (fun q hq =>
    TerminalBanks.retained_order Crt word (geo q hq) (pass q hq) fits.shape fits.order cut mem)
  have gr := NativeProjectedWitness.avoiding_widths N gp chosen.1.primitive.ne_zero Q (row.reserve+1)
    row.shape.J row.shape.B (Oct86.byAxis ori x y) (fun _=>u) avoid cap joint
    (KoalaRect.rectEvaluated_axis Crt word rmem)
    (fun j i _=>(MvPolynomial.degreeOf_le_totalDegree _ _).trans (uhi j i)) div
  have capY : Oct86.byAxis ori x y 1 ≤ y := by
    unfold Oct86.byAxis
    split <;> omega
  exact (gr.2 1).trans (Nat.add_le_add_right capY _)

private theorem oct_axis_adapt {env : Shape} {row : Request} {x y first last h : ℕ} {ends : List ℕ}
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
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179516 env q) :
    (row.reserve + 1) * KoalaRect.axisDegree H 1 ≤ y + row.shape.J * PadeNativeQuotient.axis N.poly 1 := by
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
  obtain ⟨ori, Q, rmem, avoid⟩ := Oct86.avoiding_rect_2394 row x y first last ends xy yu cert fits.rank fits.narrow
    fits.seedChar fits.push fits.wide (by rw [fits.slope];decide) lo hi hp hl Crt word phys
    (NativeWitnessBank.irreducible N gp) (by omega) seeded aCap bCap physical lower
  have mem := KoalaRect.rectEvaluated_le Crt word _ _ _ rmem
  have qn : Q ≠ 0 := fun eq => avoid (eq ▸ dvd_zero _)
  have coeff (j i : ℕ) (nz : (Q.coeff j).coeff i ≠ 0) := evaluated_shape Crt word mem j i nz
  have cap : Q.natDegree ≤ row.shape.J := by
    have z : (Q.coeff Q.natDegree).coeff Q.leadingCoeff.natDegree ≠ 0 := by
      rw [Polynomial.coeff_natDegree, Polynomial.coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr qn)
    exact (coeff _ _ z).2.1
  have joint (j:ℕ) (h: j ∈ Q.support) : (Q.coeff j).natDegree + j ≤ row.shape.B := by
    have t:(Q.coeff j).coeff (Q.coeff j).natDegree≠0:=by
      rw [coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (mem_support_iff.mp h)
    exact (coeff _ _ t).1
  have div := chosen.2 Q row.shape.J (row.reserve + 1) cap (fun q hq =>
    TerminalBanks.retained_order Crt word (geo q hq) (pass q hq) fits.shape fits.order cut mem)
  have gr := NativeProjectedWitness.avoiding_widths N gp chosen.1.primitive.ne_zero Q (row.reserve+1)
    row.shape.J row.shape.B (Oct86.byAxis ori x y) (PadeNativeQuotient.axis N.poly) avoid cap joint
    (KoalaRect.rectEvaluated_axis Crt word rmem)
    (fun j i z => (PadeNativeQuotient.axis_le N.poly z _).mp le_rfl j i) div
  have capY : Oct86.byAxis ori x y 1 ≤ y := by
    unfold Oct86.byAxis
    split <;> omega
  exact (gr.2 1).trans (Nat.add_le_add_right capY _)

private theorem rect_axis_adapt {env : Shape} {row : Request} {short first last h : ℕ} {ends : List ℕ}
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
    (lower : row.seed ≤ PadeNativeQuotient.axis N.poly 1)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179516 env q) :
    (row.reserve + 1) * KoalaRect.axisDegree H 1 ≤ short + row.shape.J * PadeNativeQuotient.axis N.poly 1 := by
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
  obtain ⟨l, r, lh, hr, rlast, ok⟩ := PhysicalWindow.covered cert lo hi
  have narrow_r : row.shape.J < 131071 - r := fits.narrow.trans_le (Nat.sub_le_sub_left rlast _)
  have hpos := PhysicalWindow.rectangle_positive row short hp lh hr narrow_r
    (fits.slope ▸ Nat.zero_lt_one) ok
  have axes : ∀ z, axis row.seed z ≤ PadeNativeQuotient.axis N.poly z := by
    intro z
    fin_cases z
    · exact Nat.zero_le _
    · exact lower
  have room : box row.shape.U short 0 + box row.shape.U short 1 ≤ row.shape.U := by
    change row.shape.U - short + short ≤ row.shape.U
    omega
  obtain ⟨Q, rmem, avoid⟩ := HelperAvoidance.rect_avoiding hp hl Crt word row.shape
    (box row.shape.U short) (axis row.seed) phys (NativeWitnessBank.irreducible N gp)
    (by omega) seeded fits.seedChar aCap bCap physical axes room fits.rank.moment.2 nz_h hw.le
    fits.rank.nodes.le fits.rank.moment.1 hpos
  have mem := KoalaRect.rectEvaluated_le Crt word _ _ _ rmem
  have qn : Q ≠ 0 := fun eq => avoid (eq ▸ dvd_zero _)
  have coeff (j i : ℕ) (nz : (Q.coeff j).coeff i ≠ 0) := evaluated_shape Crt word mem j i nz
  have cap : Q.natDegree ≤ row.shape.J := by
    have z : (Q.coeff Q.natDegree).coeff Q.leadingCoeff.natDegree ≠ 0 := by
      rw [Polynomial.coeff_natDegree, Polynomial.coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr qn)
    exact (coeff _ _ z).2.1
  have joint (j:ℕ) (h: j ∈ Q.support) : (Q.coeff j).natDegree + j ≤ row.shape.B := by
    have t:(Q.coeff j).coeff (Q.coeff j).natDegree≠0:=by
      rw [coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (mem_support_iff.mp h)
    exact (coeff _ _ t).1
  have div := chosen.2 Q row.shape.J (row.reserve + 1) cap (fun q hq =>
    TerminalBanks.retained_order Crt word (geo q hq) (pass q hq) fits.shape fits.order cut mem)
  have gr := NativeProjectedWitness.avoiding_widths N gp chosen.1.primitive.ne_zero Q (row.reserve+1)
    row.shape.J row.shape.B (box row.shape.U short) (PadeNativeQuotient.axis N.poly) avoid cap joint
    (KoalaRect.rectEvaluated_axis Crt word rmem)
    (fun j i z => (PadeNativeQuotient.axis_le N.poly z _).mp le_rfl j i) div
  exact gr.2 1

theorem pair_axis {env : Shape} {first last : ℕ} {a lo wt h : ℕ}
    {high : Option ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (hp : 0 < h) (hl : h ≤ 131070) (earlier : first ≤ h) (later : h ≤ last)
    {S : Finset Surface} (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179516 env q)
    {G : Pade.Row SeedField} (N : Native G) (gp : G.primitive) (deg : G.graphDegree = a)
    {H : Equation} (on : NativeWitnessBank.witnessed N S H) (low : lo ≤ seedDegree N.poly)
    (up : ∀ v, high = some v → seedDegree N.poly ≤ v)
    (phys : HelperPhysicalModel.Model Crt N.poly)
    (physical : wt ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)

    {o b : Request} {x y short : ℕ}
    (fo : TerminalWitness.Fits o first last env) (fb : TerminalWitness.Fits b first last env)
    (xy : x ≤ y) (yu : y ≤ o.shape.U) (sb : short ≤ b.shape.U)
    (co : ∃ ends, Cover (Oct86.Check o x y) last first ends)
    (cb : ∃ ends, Cover (Rectangle b short) last first ends)
    (og : o.jet = a) (bg : b.jet = a)
    (op : 0 < o.seed) (ol : o.seed ≤ lo) (ow : o.weight ≤ wt) (bw : b.weight ≤ wt)
    {v : ℕ} (hv : high = some v) :
    KoalaRect.axisDegree H 1 ≤ max ((y + o.shape.J * (b.seed-1)) / (o.reserve+1))
      ((short + b.shape.J * v) / (b.reserve+1)) := by
  have lower := ol.trans low
  have use := NearTerminal.seeded_of_positive (op.trans_le lower)
  by_cases hx : b.seed ≤ PadeNativeQuotient.axis N.poly 1
  · obtain ⟨ends, cert⟩ := cb
    have axis := rect_axis_adapt fb sb cert earlier later hp hl Crt word N gp phys on
      (deg.trans bg.symm) use (bw.trans physical) hx geo pass
    have hu : PadeNativeQuotient.axis N.poly 1 ≤ v := by
      apply (PadeNativeQuotient.axis_le N.poly 1 v).mpr
      intro j i
      exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans
        ((K1_14_2_2_2_1.seedDegree_le ..).mp (up v hv) j i)
    apply le_trans _ (le_max_right _ _)
    exact (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by
      rw [Nat.mul_comm (KoalaRect.axisDegree H 1)]
      exact axis.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hu) _))
  · obtain ⟨ends, cert⟩ := co
    have axis := oct_axis_adapt fo xy yu cert earlier later hp hl Crt word N gp phys on
      (deg.trans og.symm) use (ow.trans physical) lower geo pass
    have hu : PadeNativeQuotient.axis N.poly 1 ≤ b.seed-1 := by omega
    apply le_trans _ (le_max_left _ _)
    exact (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by
      rw [Nat.mul_comm (KoalaRect.axisDegree H 1)]
      exact axis.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hu) _))

def axis2394 {env : Shape} {first last : ℕ} (a lo wt : ℕ) (high : Option ℕ) (fallback : ℕ) :
    List (Source env first last) → ℕ
  | .oct row _ y _ _ _ _ :: _ =>
      if row.jet = a ∧ 0 < row.seed ∧ row.seed ≤ lo ∧ row.weight ≤ wt then
        match high with
        | some v => (y + row.shape.J * v) / (row.reserve + 1)
        | none => fallback
      else fallback
  | _ => fallback

theorem sound_axis2394 {env : Shape} {first last : ℕ} (ts : List (Source env first last)) {a lo wt h : ℕ}
    {high : Option ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (hp : 0 < h) (hl : h ≤ 131070) (earlier : first ≤ h) (later : h ≤ last)
    {S : Finset Surface} (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179516 env q)
    {G : Pade.Row SeedField} (N : Native G) (gp : G.primitive) (deg : G.graphDegree = a)
    {H : Equation} (on : NativeWitnessBank.witnessed N S H) (low : lo ≤ seedDegree N.poly)
    (up : ∀ v, high = some v → seedDegree N.poly ≤ v)
    (phys : HelperPhysicalModel.Model Crt N.poly)
    (physical : wt ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (fallback : ℕ) (bound : KoalaRect.axisDegree H 1 ≤ fallback) :
    KoalaRect.axisDegree H 1 ≤ axis2394 a lo wt high fallback ts := by
  cases ts with
  | nil => exact bound
  | cons t ts =>
    cases t with
    | tri => exact bound
    | rect => exact bound
    | oct row x y fits xy yu cov =>
      simp only [axis2394]
      split
      · rename_i active
        obtain ⟨same, pos, floor, weight⟩ := active
        cases high with
        | none => exact bound
        | some v =>
          have lower := floor.trans low
          have use := NearTerminal.seeded_of_positive (pos.trans_le lower)
          obtain ⟨ends, cert⟩ := cov
          have axis := oct_axis_2394 fits xy yu cert earlier later hp hl Crt word N gp phys on
            (deg.trans same.symm) use (weight.trans physical) lower
            (fun j i => (K1_14_2_2_2_1.seedDegree_le ..).mp (up v rfl) j i) geo pass
          exact (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by
            simpa only [Nat.mul_comm (KoalaRect.axisDegree H 1)] using axis)
      · exact bound

def pair2394 {env : Shape} {first last : ℕ} (a lo wt : ℕ) (high : Option ℕ) (fallback : ℕ)
    (ts : List (Source env first last)) : ℕ :=
  match ts, high with
  | .oct o _ y _ _ _ _ :: .rect b short _ _ _ :: _, some v =>
      if o.jet = a ∧ b.jet = a ∧ 0 < o.seed ∧ o.seed ≤ lo ∧ o.weight ≤ wt ∧ b.weight ≤ wt then
        max ((y + o.shape.J * (b.seed-1)) / (o.reserve+1))
            ((short + b.shape.J * v) / (b.reserve+1))
      else axis2394 a lo wt high fallback ts
  | _, _ => axis2394 a lo wt high fallback ts

theorem sound_pair2394 {env : Shape} {first last : ℕ} (ts : List (Source env first last)) {a lo wt h : ℕ}
    {high : Option ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (hp : 0 < h) (hl : h ≤ 131070) (earlier : first ≤ h) (later : h ≤ last)
    {S : Finset Surface} (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179516 env q)
    {G : Pade.Row SeedField} (N : Native G) (gp : G.primitive) (deg : G.graphDegree = a)
    {H : Equation} (on : NativeWitnessBank.witnessed N S H) (low : lo ≤ seedDegree N.poly)
    (up : ∀ v, high = some v → seedDegree N.poly ≤ v)
    (phys : HelperPhysicalModel.Model Crt N.poly)
    (physical : wt ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (fallback : ℕ) (bound : KoalaRect.axisDegree H 1 ≤ fallback) :
    KoalaRect.axisDegree H 1 ≤ pair2394 a lo wt high fallback ts := by

  have prev := sound_axis2394 ts Crt word hp hl earlier later geo pass N gp deg on low up phys physical fallback bound
  unfold pair2394
  split
  · rename_i o x y fo xy yu co b short fb sb cb tail v
    split
    · rename_i active
      obtain ⟨og,bg,op,ol,ow,bw⟩ := active
      exact pair_axis Crt word hp hl earlier later geo pass N gp deg on low up phys physical
        fo fb xy yu sb co cb og bg op ol ow bw rfl
    · exact prev
  · exact prev

end
end Koala6978.Band78.OrdinaryBoundsS2

namespace Koala6978.ShaveS2Core
open K1 (p)

def dueS2_axis2394 (m : _root_.Research6969.JointLedger.Book) (mWidY gradeCap off minDegree _maxOn maxSeed onCap maxAxis : ℕ)
    (fixed : ℤ) : ℤ :=
  let offCp : ℤ := (rawCoeffP off : ℤ)
  let offNet : ℤ := max 0 (offCp * (p : ℤ) - m.seedCredit)
  let onCp : ℤ := (rawCoeffP onCap : ℤ)
  let onSeed : ℤ := onCp * (p : ℤ)
  let cSeedEff : ℤ := (min maxAxis mWidY : ℕ)
  let full : ℤ := (m.ordinateCredit : ℤ) * minDegree
  (m.fee : ℤ) + 2 * (gradeCap : ℤ) ^ 2 + offNet * mWidY + offCp * m.seedMass +
    onCp * maxSeed + max 0 (onSeed - m.seedCredit - offNet) * cSeedEff + fixed - full

private theorem off_axis2394_net_le (offCp seedCredit : ℤ) {offSeed offAxis0 offAxis1 : ℕ}
    (hSC : 0 ≤ seedCredit) (hax_le : offAxis1 ≤ offSeed) :
    offCp * ((offAxis0 : ℤ) + (p : ℤ) * offAxis1) - seedCredit * offSeed ≤
      max 0 (offCp * (p : ℤ) - seedCredit) * offAxis1 + offCp * offAxis0 := by
  have h1 : seedCredit * (offAxis1 : ℤ) ≤ seedCredit * (offSeed : ℤ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hax_le) hSC
  have h2 : (offCp * (p : ℤ) - seedCredit) * (offAxis1 : ℤ) ≤
      max 0 (offCp * (p : ℤ) - seedCredit) * (offAxis1 : ℤ) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  linarith

theorem counts_s2_axis2394 (m : _root_.Research6969.JointLedger.Book) (mWidY gradeCap off minDegree maxOn maxSeed onCap maxAxis : ℕ)
    (fixed : ℤ)
    {total paid onMarks offMarks onDegree offDegree onSeed offSeed onAxis1 offAxis1 : ℕ}
    (hCov : total ≤ paid + (onMarks + offMarks))
    (hBill : paid + m.ordinateCredit * (onDegree + offDegree) +
      m.seedCredit * (onSeed + offSeed) ≤ m.fee)
    (hLarge : minDegree ≤ onDegree + offDegree)
    (hOnSeedCap : onSeed ≤ maxSeed) (hSeed : onSeed + offSeed ≤ m.seedMass)
    (hAxis : onAxis1 ≤ maxAxis) (hOnAxLe : onAxis1 ≤ onSeed) (hOffAxLe : offAxis1 ≤ offSeed)
    (hAxSum : onAxis1 + offAxis1 ≤ mWidY)
    (hOnFee : (onMarks : ℤ) ≤
      (gradeCap : ℤ) ^ 2 + fixed + (rawCoeffP onCap : ℤ) * ((onSeed : ℤ) + (p : ℤ) * onAxis1))
    (hOffFee : (offMarks : ℤ) ≤
      (rawCoeffP off : ℤ) * ((offSeed : ℤ) + (p : ℤ) * offAxis1) + (gradeCap : ℤ) ^ 2) :
    (total : ℤ) ≤ dueS2_axis2394 m mWidY gradeCap off minDegree maxOn maxSeed onCap maxAxis fixed := by
  unfold dueS2_axis2394
  dsimp only
  set offCp : ℤ := (rawCoeffP off : ℤ)
  set offNet : ℤ := max 0 (offCp * (p : ℤ) - m.seedCredit)
  set onCp : ℤ := (rawCoeffP onCap : ℤ)
  set onSeedR : ℤ := onCp * (p : ℤ)
  have hBillZ : (paid : ℤ) + m.ordinateCredit * ((onDegree : ℤ) + offDegree) +
      m.seedCredit * ((onSeed : ℤ) + offSeed) ≤ m.fee := by exact_mod_cast hBill
  have hMin : (m.ordinateCredit : ℤ) * minDegree ≤
      m.ordinateCredit * ((onDegree : ℤ) + offDegree) := by
    exact_mod_cast Nat.mul_le_mul_left m.ordinateCredit hLarge
  have hOffNet := off_axis2394_net_le offCp m.seedCredit (offAxis0 := offSeed) (by positivity) hOffAxLe
  have hOnSC : (m.seedCredit : ℤ) * onAxis1 ≤ (m.seedCredit : ℤ) * onSeed :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hOnAxLe) (by positivity)
  have hOnAxBound : onAxis1 ≤ min maxAxis mWidY :=
    le_min hAxis ((Nat.le_add_right onAxis1 offAxis1).trans hAxSum)
  have hOnExcess : (onSeedR - m.seedCredit - offNet) * (onAxis1 : ℤ) ≤
      max 0 (onSeedR - m.seedCredit - offNet) * ((min maxAxis mWidY : ℕ) : ℤ) :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hOnAxBound) (le_max_left _ _))
  have hAxM : offNet * ((onAxis1 : ℤ) + offAxis1) ≤ offNet * (mWidY : ℤ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hAxSum) (le_max_left _ _)
  have hOffSM : offCp * (offSeed : ℤ) ≤ offCp * (m.seedMass : ℤ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.le_add_left offSeed onSeed).trans hSeed)
      (by positivity)
  have hOnSM : onCp * (onSeed : ℤ) ≤ onCp * (maxSeed : ℤ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hOnSeedCap) (by positivity)
  have hCovZ : (total : ℤ) ≤ paid + ((onMarks : ℤ) + offMarks) := by exact_mod_cast hCov
  linarith

end Koala6978.ShaveS2Core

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

def Row.axisCheck2394 {env l h} (target : ℕ) (b : Row env l h) (m : Book) (mWidY G : ℕ) : Prop :=
  let c := b.cap m
  let maxAxis := OrdinaryBoundsS2.pair2394 b.graph b.lowerSeed b.weight b.upperSeed c.seed b.sources
  b.content < b.lowerGrade ∧ 3 ≤ G ∧ b.off < 64 ∧ (2 * b.off - 1) * m.seedMass < p ∧
  m.seedMass ≤ 2 * mWidY ∧ c.grade < 64 ∧ (2 * c.grade - 1) * c.seed < p ∧
  dueS2_axis2394 m mWidY G b.off b.lowerGrade c.grade c.seed c.grade maxAxis (c.grade ^ 2 : ℕ) ≤ target

instance {env l h} (target : ℕ) (b : Row env l h) (m : Book) (mWidY G : ℕ) :
    Decidable (b.axisCheck2394 target m mWidY G) := by
  unfold Row.axisCheck2394; infer_instance

private theorem axis2394_sum_of_parts {u del} {M : Model u del} {Γ} {F : Family M Γ}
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

private theorem off_fee_s2_axis2394 {u del} {M : Model u del} {Γ} {F : Family M Γ}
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

theorem proves_axis2394 {env : Shape} {first last target : ℕ} (b : Row env first last)
    {m : Book} {mWidY GCap : ℕ} (ok : b.axisCheck2394 target m mWidY GCap)
    {u del} {M : Model u del} {Γ} (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env m.fee m.ordinateCredit m.seedCredit GCap m.seedMass mWidY)
    (start : 0 < first) (stop : last ≤ 2619) (lo : first ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ last)
    (pr : ProjectedProduct P.parents P.projected) (e : b.lowerGrade ≤ P.projected.natDegree)
    (E : P.projected.natDegree ≤ b.upperGrade)
    {G : Pade.Row SeedField} (N : Native G) (gp : G.primitive) (a : G.graphDegree = b.graph)
    (ctrl : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets P.parents) b.content)
    (lower : b.lowerSeed ≤ seedDegree N.poly) (upper : ∀ v, b.upperSeed = some v → seedDegree N.poly ≤ v)
    (phys : HelperPhysicalModel.Model Crt N.poly)
    (weight : b.weight ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw)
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
  obtain ⟨gcap,vcap⟩ := Research6966.AxisWitness89.limit90_ok lo hi Crt (word M)
    gcop passes gp N seen a lower ybottom (b.rawcap m) gc₀ vc₀
  change onEq.natDegree ≤ c.grade at gcap
  change K1_14_4.seedDegree onEq ≤ c.seed at vcap
  have yg : S.onEq.natDegree ≤ c.grade := (natDegree_le_of_dvd S.divides seen.1.primitive.ne_zero).trans gcap
  have vz : K1_14_4.seedDegree S.onEq ≤ c.seed := ((JointProjection.remainder (Or.inl seen.1) S.divides).2).trans vcap
  rw [a] at offBound
  have within : S.onLabels ⊆ Γ := S.onSub.trans sdiff_subset
  have htotal : Γ.card ≤ P.paid.card + (S.onLabels.card + S.offLabels.card) := by
    rw [S.partition, Nat.add_comm]; exact card_le_card_sdiff_add_card
  have hbill : P.paid.card + m.ordinateCredit * (S.onEq.natDegree + J.natDegree) +
      m.seedCredit * (K1_14_4.seedDegree S.onEq + K1_14_4.seedDegree J) ≤ m.fee := by
    rw [Nat.add_comm S.onEq.natDegree, S.degree, Nat.add_comm (K1_14_4.seedDegree S.onEq), S.seed]
    exact P.bill
  have hground : b.lowerGrade ≤ S.onEq.natDegree + J.natDegree := by rw [Nat.add_comm, S.degree]; exact e
  have hseedCap : K1_14_4.seedDegree S.onEq + K1_14_4.seedDegree J ≤ m.seedMass := by
    rw [Nat.add_comm]; exact S.seed.le.trans P.seed_cap
  have haxSum0 := axis2394_sum_of_parts P N S off 0
  have haxSum1 := axis2394_sum_of_parts P N S off 1
  have hoffAll := off_fee_s2_axis2394 P N S safe gc off offBound offSmall offChar
  have axis := OrdinaryBoundsS2.sound_pair2394 b.sources Crt (word M) age (by omega) lo hi
    gcop passes N gp a seen lower upper phys weight c.seed
    ((axisDegree_le_seedDegree onEq 1).trans vcap)
  have axisS := (axisDegree_le_of_dvd S.divides seen.1.primitive.ne_zero 1).trans axis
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
  have hres := counts_s2_axis2394 m mWidY GCap b.off b.lowerGrade c.grade c.seed c.grade _
    (c.grade ^ 2 : ℕ) htotal hbill hground vz hseedCap axisS
    (axisDegree_le_seedDegree S.onEq 1) (axisDegree_le_seedDegree J 1) haxSum1 hOnFee hoffAll.2.1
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

theorem apply_axis2394 {env first last target m mWidY g} (x : Context env first last m mWidY g)
    (b : Row env first last) (ok : b.axisCheck2394 target m mWidY g) (facts : Matches x (region b))
    (w : b.weight ≤ actualWeight x) :
    x.labels.card ≤ target := by
  obtain ⟨lo, hi, ct, a, low, upper⟩ := facts
  change x.content = b.content at ct
  exact OrdinaryCellS2.proves_axis2394 b ok x.family x.crt x.packet x.starts x.stops
    x.lowHeight x.highHeight x.projected lo hi x.native x.primitive a (by rw [← ct]; exact x.control)
    low upper x.physical w x.nodes x.residues

theorem plain_axis2394 {env first last target m mWidY g} (b : Row env first last)
    (ok : b.axisCheck2394 target m mWidY g) (weight : b.weight ≤ baseline last b.graph) :
    Done env first last target m mWidY g (region b) := by
  intro x h
  have deg : x.graph.graphDegree = b.graph := h.2.2.2.1
  exact apply_axis2394 x b ok h (weight.trans (deg ▸ base x))

end
end Koala6978.Band78.OrdinaryRouteS2
