/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window proof (Codex GPT-6 math lane) and gunjoh001's Apache-2.0
   sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.DebitSelect93
import ProximityPrize.SubmissionLower.SurfacePay93

/- Close the entire on/off packet at agreement 179506. Small seed source
   and prices by the Close lane via SurfacePay92 and Table92. See the
   retained gunjoh001 license notices. Codex GPT-6 math lane. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 7000000
namespace Koala6993.Middle93
noncomputable section
open K1 (K I)
open K1_14 (Equation Jet L)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField Surface Parent ProjectedProduct)
open K1_14_4 (seedDegree)
open Research6966 Research6969
open Finset Polynomial
open scoped Classical

theorem finish93 {u:P1.Words} {del:Finset I} {M:P1.ModelAt 34203 u del}
    {Γ:Finset K} {F:P1.FamilyAt 179506 M Γ}
    {D:PoleData M.overhead.toNat} (Crt:CRTLift D) (word:I→L)
    (lo:2412≤M.overhead.toNat) (hi:M.overhead.toNat≤2669)
    {parents:Finset Surface} (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word 179506 Research6966.AxisNarrow93.envelope q)
    {w:ℕ} (width:w≤4193) (localW:LocalAxis w parents)
    {f:Equation} (pr:ProjectedProduct parents f)
    (sc:seedDegree f≤60000) {T:Finset K} (sub:T⊆Γ)
    (book:Γ.card≤T.card+152700000000000000)
    (marks:∀ z∈T,∃ q∈parents,Research6969.Off93.OnSurface F q z) :
    Γ.card≤274740684965377448 := by
  apply combine93 (F:=F) Crt word lo hi geo pass width localW pr sc sub book marks
  intro G N H J S gp cap dg ctl seen off
  have live : parents.Nonempty := by
    by_contra empty
    have dvd := NativeOrdinateMass.divides_of_member (D:=1) pr (fun q h => False.elim (empty ⟨q,h⟩))
    have zero := natDegree_le_of_dvd dvd (one_ne_zero : (1:Equation) ≠ 0)
    simp only [natDegree_one] at zero
    omega
  have slope:=NativeGraphMarks.slope_degree N gp
  obtain ⟨phys⟩:=HelperPhysicalModel.exists_model Crt (NativeWitnessBank.irreducible N gp)
    (show 0<N.poly.natDegree by omega)
  have top:=Research6966.Leaf93.cap_all lo hi Crt word live geo pass pr dg gp cap ctl N phys
  have ap:1≤G.graphDegree:=(Nat.succ_le_succ (Nat.zero_le _)).trans (le_max_left ..)
  by_cases one:G.graphDegree=1
  · have upper:Research6966.Five93.limit (min f.natDegree 55) G.graphDegree ≤ 24 := by
      rw [one]
      have h:∀ i:Fin 56, Research6966.Five93.limit i.val 1≤24 := by decide +kernel
      exact h ⟨min f.natDegree 55,by omega⟩
    rw [one] at top
    exact affine93 sub hi N S gp one top (by omega) width
  have nl:2≤G.graphDegree:=by omega
  by_cases seed:K1_14_2_2_2_1.seedDegree N.poly ≤
      Koala6993.SurfacePay93.seedCap G.graphDegree (min f.natDegree 55)
  · exact Koala6993.SurfacePay93.price_of_small_seed sub lo hi N gp S nl cap dg width off seed
  have big:Research6966.Debit93.smallSeed G.graphDegree (min f.natDegree 55) <
      K1_14_2_2_2_1.seedDegree N.poly := lt_of_not_ge seed
  have short:f.natDegree≤222:=by
    by_contra! large
    have cuts:=Research6966.Leaf93.cap200 lo hi Crt word live geo pass pr large gp nl cap ctl N phys
    have maxSeed:=(Oct86.seedDegree_le_axis_sum N.poly).trans (Nat.add_le_add (cuts 0) (cuts 1))
    apply seed
    refine maxSeed.trans ?_
    rw [min_eq_right (by omega : 55≤f.natDegree)]
    generalize G.graphDegree=a at nl cap ⊢
    interval_cases a <;> decide
  have uses:K1_14_2.UsesSeed N.poly:=by
    by_contra un
    unfold K1_14_2.UsesSeed at un
    push Not at un
    have small:K1_14_2_2_2_1.seedDegree N.poly≤0:=(K1_14_2_2_2_1.seedDegree_le ..).mpr un
    omega
  have ctx:Research6966.Debit93.Context Crt word N (NearBook.owning N.poly parents) H Research6966.AxisNarrow93.envelope :=
    ⟨lo,hi,gp,seen,uses,by unfold TerminalBanks.inside;decide,
      fun q hq=>geo q (mem_filter.mp hq).1,fun q hq=>pass q (mem_filter.mp hq).1⟩
  refine Research6966.Debit93.dispatch ctx phys rfl nl cap dg short big off top ?_ ?_
  · intro q r t y left good room deep side test
    exact Research6966.Leaf93.boundAt lo hi Crt word live geo pass pr left good room deep gp rfl cap ctl N phys side test
  · intro l t b o c ts cert fair floor high grade away small
    exact Research6966.Debit93.priceBand S sub sc hi gp nl seen.1.primitive.ne_zero width floor high cert grade away fair small

#print axioms finish93
end
end Koala6993.Middle93
