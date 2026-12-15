import ProximityPrize.SubmissionLower.Band94_PhysicalWindow
import ProximityPrize.SubmissionLower.R6966ProofNearTerminalGeometry

set_option Elab.async false
set_option autoImplicit false

/-! # Agreement-generic terminal witnesses (Band94 fork)

A copy of `Research6969.TerminalWitness` (R6966ProofNearTerminalGeometry, section
Z6969Source0850): `Fits`, `triangular`, `rectangle`, with `PhysicalWindow.agreement = 179604`
replaced by a parameter `A`. The tests are `PhysicalWindowA.Triangular/Rectangle A`.
The underlying `NativeWitnessBank.triangular/rectangle`, `TotalSeedWitness.triangular` and
`TerminalBanks.Pass` already take the agreement as an argument. At `A = 179604` the statements
coincide with the originals. -/

namespace Research6969.TerminalWitnessA
noncomputable section
open Research6966
open Finset
open K1_14 (L Shape Equation SeedBound)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent SeedField)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (seedDegree)
open PhysicalWindow (Request Cover)
open PadeNativeQuotient (Native)
open HelperAvoidance (debitAt rectSlots)
open HelperWindowIntervals (box axis)
open HelperWindowNative (orient)
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000

structure Fits (A:ℕ) (b:Request) (first last:ℕ) (env:Shape):Prop where
  rank:P3_7_1.BankOK b.bank
  shape:TerminalBanks.inside b.shape env
  narrow:b.shape.J<131071-last
  slope:b.slope=1
  seedChar:b.shape.U<K1.p
  order:b.reserve+1<K1.p
  push:2*b.reserve≤b.shape.B
  wide:Lower6960.HelperSource.WidthGuard b.bank A first b.reserve

private theorem room {A:ℕ} {b:Request} {first last h:ℕ} {env:Shape} (fit:Fits A b first last env)
    (lo:first≤h) (hi:h≤131070) :
    b.shape.B*(131071-h)≤PhysicalWindowA.top A b h ∧ 0<PhysicalWindowA.top A b h ∧ PhysicalWindowA.top A b h-1+2*h*b.reserve<b.shape.m*A := by
  have v:=Lower6960.HelperSource.width_at_height b.bank A first h b.reserve lo (by omega) fit.push fit.wide
  change b.shape.B*(131071-h)<PhysicalWindowA.top A b h at v
  have nt:0<PhysicalWindowA.top A b h:=(Nat.zero_le _).trans_lt v
  refine ⟨v.le,nt,?_⟩
  change 0<b.shape.m*A-2*h*b.reserve at nt
  change b.shape.m*A-2*h*b.reserve-1+2*h*b.reserve<b.shape.m*A
  omega

theorem triangular {A:ℕ} {b:Request} {first last h:ℕ} {env:Shape} (fits:Fits A b first last env) {ends:List ℕ}
    (checked:Cover (PhysicalWindowA.Triangular A b) last first ends) (lo:first≤h) (hi:h≤last) (pos:0<h) (legal:h≤131070)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L) {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive)
    (phys:HelperPhysicalModel.Model Crt N.poly) {S:Finset Surface} {H:Equation} (project:NativeWitnessBank.witnessed N S H)
    (degree:G.graphDegree=b.jet) (seeded:UsesSeed N.poly)
    (physical:b.weight≤RawPhysicalDegree.weight (131071-h) (131071-h-1) phys.raw)
    (low:b.seed≤seedDegree N.poly) {u:ℕ} (high:∀j,SeedBound (N.poly.coeff j) u)
    (geo:∀q∈S,Parent q) (pass:∀q∈S,TerminalBanks.Pass Crt word A env q) :
    (b.reserve+1)*H.natDegree≤b.shape.B+(G.graphDegree-1)*b.shape.J ∧
    (b.reserve+1)*K1_14_4.seedDegree H≤b.shape.U+b.shape.J*u := by
  obtain ⟨l,r,lh,hr,rt,cert⟩:=PhysicalWindow.covered checked lo hi
  have s:=PhysicalWindowA.triangle_positive A b pos lh hr (fits.narrow.trans_le (Nat.sub_le_sub_left rt _))
    (fits.slope ▸ Nat.zero_lt_one) cert
  rw [←degree,fits.slope] at s
  obtain ⟨wide,nt,cut⟩:=room fits lo legal
  have axisHigh (j i:ℕ) (z:Fin 2):((N.poly.coeff j).coeff i).degreeOf z≤u:=
    (MvPolynomial.degreeOf_le_totalDegree _ _).trans (high j i)
  have d:=NativeWitnessBank.triangular pos legal Crt word N gp phys project b.bank (fun _=>u) seeded
    fits.seedChar fits.rank.moment.2 physical low axisHigh wide nt fits.rank.nodes fits.rank.moment.1
    s cut fits.shape fits.order geo pass
  exact ⟨d.1,TotalSeedWitness.triangular pos legal Crt word N gp phys project b.bank u seeded fits.seedChar
    fits.rank.moment.2 physical low high wide nt fits.rank.nodes fits.rank.moment.1 s cut fits.shape fits.order geo pass⟩

private theorem area_orient (narrow : Fin 2) (U : Fin 2 → ℕ) :
    KoalaRect.area (orient narrow U) = KoalaRect.area U := by
  fin_cases narrow
  · change (U 1+1)*(U 0+1) = (U 0+1)*(U 1+1)
    exact Nat.mul_comm _ _
  · rfl

private theorem sum_orient (narrow : Fin 2) (U : Fin 2 → ℕ) :
    orient narrow U 0+orient narrow U 1 = U 0+U 1 := by
  fin_cases narrow
  · change U 1+U 0=U 0+U 1
    exact Nat.add_comm _ _
  · rfl

private theorem slots_orient (narrow : Fin 2) (U d : Fin 2 → ℕ) :
    rectSlots (orient narrow U) (orient narrow d) = rectSlots U d := by
  funext k
  have fit : (∀ z,k*orient narrow d z ≤ orient narrow U z) ↔ (∀ z,k*d z ≤ U z) := by
    fin_cases narrow
    · constructor <;> intro h z <;> fin_cases z
      · exact h 1
      · exact h 0
      · exact h 1
      · exact h 0
    · constructor <;> intro h z <;> fin_cases z
      · exact h 0
      · exact h 1
      · exact h 0
      · exact h 1
  unfold rectSlots
  by_cases room : ∀ z,k*d z ≤ U z
  · rw [ite_eq_left (fit.mpr room),ite_eq_left room]
    have eq : (fun z => orient narrow U z-k*orient narrow d z) =
        orient narrow (fun z => U z-k*d z) := by
      funext z
      by_cases same : z=narrow <;> simp only [orient,same,ite_true,ite_false]
    rw [eq,area_orient]
  · rw [ite_eq_right (fun h => room (fit.mp h)),ite_eq_right room]


theorem rectangle {A:ℕ} {b:Request} {first last h v:ℕ} {env:Shape} (fits:Fits A b first last env) {ends:List ℕ}
    (checked:Cover (PhysicalWindowA.Rectangle A b v) last first ends) (vfit:v≤b.shape.U)
    (lo:first≤h) (hi:h≤last) (pos:0<h) (legal:h≤131070) {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) (phys:HelperPhysicalModel.Model Crt N.poly)
    {S:Finset Surface} {H:Equation} (project:NativeWitnessBank.witnessed N S H)
    (degree:G.graphDegree=b.jet) (seeded:UsesSeed N.poly)
    (physical:b.weight≤RawPhysicalDegree.weight (131071-h) (131071-h-1) phys.raw)
    (j:Fin 2) (low:b.seed≤PadeNativeQuotient.axis N.poly j) (width:Fin 2→ℕ)
    (high:∀ k i z,((N.poly.coeff k).coeff i).degreeOf z≤width z)
    (geo:∀q∈S,Parent q) (pass:∀q∈S,TerminalBanks.Pass Crt word A env q) :
    (b.reserve+1)*H.natDegree≤b.shape.B+(G.graphDegree-1)*b.shape.J ∧
    (b.reserve+1)*KoalaRect.axisDegree H j≤v+b.shape.J*width j := by
  obtain ⟨l,r,lh,hr,rt,cert⟩:=PhysicalWindow.covered checked lo hi
  have s:=PhysicalWindowA.rectangle_positive A b v pos lh hr (fits.narrow.trans_le (Nat.sub_le_sub_left rt _))
    (fits.slope ▸ Nat.zero_lt_one) cert
  rw [←degree,fits.slope] at s
  obtain ⟨wide,nt,cut⟩:=room fits lo legal
  let U:=orient j (box b.shape.U v)
  let lower:=orient j (axis b.seed)
  have slots:U 0+U 1≤b.shape.U:=by
    dsimp only [U];rw [sum_orient];change b.shape.U-v+v≤b.shape.U;rw [Nat.sub_add_cancel vfit]
  have low' z:lower z≤PadeNativeQuotient.axis N.poly z:=by
    by_cases eq:z=j
    · subst z;simpa [lower,orient,axis] using low
    · simp [lower,orient,axis,eq]
  have cost:KoalaRect.rectDebit h b.bank.nodeRows b.bank.poleMoment U+
      (∑ W∈range (PhysicalWindowA.top A b h),debitAt b.shape h (PhysicalWindowA.top A b h) W G.graphDegree 1 b.weight (rectSlots U lower)) <
      KoalaRect.area U*K1_14.shapeSum b.shape (fun q k=>PhysicalWindowA.top A b h+k-q*(131071-h)):=by
    dsimp only [U,lower]
    rw [KoalaRect.rectDebit,area_orient,sum_orient,slots_orient]
    exact s
  have d:=NativeWitnessBank.rectangle pos legal Crt word N gp phys project U lower width seeded
    fits.seedChar fits.rank.moment.2 physical low' high slots wide nt fits.rank.nodes.le fits.rank.moment.1
    cost cut fits.shape fits.order geo pass
  exact ⟨d.1,by simpa [U,orient,box] using d.2 j⟩

/-- The old `179604` fits are fits at `A = 179604`. -/
theorem Fits.of_old {b:Request} {first last:ℕ} {env:Shape}
    (f:Research6969.TerminalWitness.Fits b first last env) : Fits 179604 b first last env :=
  ⟨f.rank,f.shape,f.narrow,f.slope,f.seedChar,f.order,f.push,f.wide⟩

end
end Research6969.TerminalWitnessA
