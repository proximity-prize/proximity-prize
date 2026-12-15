import ProximityPrize.SubmissionLower.Band94_Rates558
import ProximityPrize.SubmissionLower.Z6969Pack0559

/-! # Prefix6969Wide at agreement 179594 (Band94 fork)

A verbatim copy of Z6969Pack0559 lines 106–171. Namespaces `Lower6960.Prefix6969*` and `Far6969RescueGeometry` get the
suffix `594`, and the agreement literal `179604` becomes `179594`. Physical-window tests use
`PhysicalWindowA … 179594`. The originals stay in place. PR 814 lineage credit: gunjoh001, SinatrasC,
Meganpark980320, tianhanz. -/

namespace Lower6960.Prefix6969Wide594
noncomputable section
open K1_14 (Shape)
def terminalShape:Shape:= ⟨3000,4184,900,530820⟩
open Finset Polynomial
open K1 (K I)
open K1_14 (L Shape Jet jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues evaluated evaluated_shape nodeL)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (RowCaps Active dual mass mass_mono sectionDegree CutCover weight dot
  emptyCut joinCuts joinCuts_cost sum_dot)
open K1_14_3 (Surface Parent)
open P0_10R.Bridge (surfaceOf parent_of_dual)
open P1_7_4 (Mass massQ massQ_mono pairedCap)
open Far6969RescueGeometry594 (Model Family OnMark OnSurface word contact_at_mark zero_of_contact)
open HighCore82258_3 (envelope_caps)
open Lower6960.Far6969RescueGeometry594 (proper_cut)
open scoped Classical BigOperators

def terminalCutoff:ℕ:=terminalShape.m*179594-1
def TerminalFits (s:Shape):Prop:=
  0<s.m ∧ s.B≤terminalShape.B ∧ s.J≤terminalShape.J ∧ s.U≤terminalShape.U
def TerminalPass {h:ℕ} {D:PoleData h} (Crt:CRTLift D) (w:I→L) (J:Ideal Ambient):Prop:=
  ∀ s,TerminalFits s → ∀ P∈evaluated Crt w s (s.m*179594-1),toJet P∈J

/-- A parent that fails any terminal bank provides a proper row inside
the single envelope used by the geometric cut bill. -/
theorem terminal_failure {h:ℕ} {D:PoleData h} (Crt:CRTLift D) (w:I→L)
    {J:Ideal Ambient} (failed: ¬ TerminalPass Crt w J) :
    ∃ (s:Shape) (P:Jet),0<s.m ∧ P∈evaluated Crt w s (s.m*179594-1) ∧
      RowCaps P terminalShape ∧ toJet P∉J:=by
  classical
  unfold TerminalPass at failed
  push Not at failed
  obtain ⟨s,⟨sm,sb,sj,su⟩,P,inside,proper⟩:=failed
  refine ⟨s,P,sm,inside,?_,proper⟩
  intro j i nz
  obtain ⟨b,v,u⟩:=evaluated_shape Crt w inside j i nz
  exact ⟨b.trans sb,v.trans sj,u.trans su⟩

def SurfacePass {h:ℕ} {D:PoleData h} (Crt:CRTLift D) (w:I→L) (q:Surface):Prop:=
  ∀ s,TerminalFits s → ∀ P∈evaluated Crt w s (s.m*179594-1),P∈q.asIdeal

theorem SurfacePass.original {h:ℕ} {D:PoleData h} {Crt:CRTLift D} {w:I→L}
    {q:Surface} (pass:SurfacePass Crt w q) :
    ∀ P∈evaluated Crt w terminalShape terminalCutoff,P∈q.asIdeal:=
  pass terminalShape ⟨by decide,le_rfl,le_rfl,le_rfl⟩

open Prefix6969Rates594 (endpointDegree)
def lambda:ℚ:= ((262144:ℚ) / 179594) * endpointDegree
def mu:ℚ:= ((262144 - endpointDegree:ℕ):ℚ) / (179594 - endpointDegree:ℕ)
open Prefix6969Rates594 (curveMarks mem_curveMarks curve_tariff rated_curve_count fixedFee fixed_count
  persistentTotal persistentTop siteRatio density endpointDegree)
open P1_7_4_3 (mix)
open scoped Classical BigOperators
theorem fixedFee_eq (B J:ℕ) :
    fixedFee B J = (mix B J (mu+2*lambda*(B-1:ℕ))
      (min (mu+2*lambda*(B-1:ℕ)) (lambda*(2*J-1:ℕ)))).ceil.toNat+B^2:=by
  have he:2*density*(endpointDegree:ℚ)=2*lambda:=by unfold lambda density; ring
  have hl:density*(endpointDegree:ℚ)=lambda:=rfl
  have hm:siteRatio endpointDegree=mu:=rfl
  unfold fixedFee persistentTop persistentTotal
  rw [he,hl,hm]

end
end Lower6960.Prefix6969Wide594
