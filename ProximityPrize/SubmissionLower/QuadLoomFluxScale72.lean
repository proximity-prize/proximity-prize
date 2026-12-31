import ProximityPrize.SubmissionLower.QuadLoomFluxScale51
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
noncomputable section
namespace Aster71.Plane.Cramer.Flux
open Polynomial Filter
open scoped Classical
open Finset
variable {ι : Type} {I : Finset ι} {μ : ι→ℕ} {h m : ℕ}
private def u : Frame := ⟨65,59,10522,46,140,18⟩
private def v : Frame := ⟨232,226,10265,168,289,0⟩
private def b : Wage := ⟨999999740149894894,109901815664300144,146535754219066880,0,48845251406355626⟩
private def r (i:ℕ) := [0, 0, 146535754219066880, 305282821289722650, 525086452618322938, 964693715275523514, 1404300977932724154, 2245553651011963278, 2904964544997764142].getD i 0

private theorem test : Inspect b 4 2 r := by decide +kernel

private theorem check (i:ℕ) (hi:i≤8) :
    612648*u.right 7 i + 325618*v.right 7 i ≤
    612648*u.left 7 i + 325618*v.left 7 i + r i + 629300640288892784022 := by
  interval_cases i <;> decide +kernel

theorem Waged.scale72 (z : Waged I μ 4 2 132162 h m)
    (hu : ∀i∈I,μ i≤8) (hl : 178305≤I.card) (hs : I.card≤262144)
    (h₁ : Frame.draw ⟨65,59,10522,46,140,18⟩ I μ 7 h m)
    (h₂ : Frame.draw ⟨232,226,10265,168,289,0⟩ I μ 7 h m) : False := by
  have ht := z.dual (u:=u) (v:=v) hu h₁ h₂ (by decide : b.valid 4 2) test check
  norm_num [Frame.start,Frame.finish,slice,cells,degrees,toll,tri,sq,price,b,Wage.cap,u,v] at ht
  omega
end Aster71.Plane.Cramer.Flux
end
