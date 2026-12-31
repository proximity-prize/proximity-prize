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
private def b : Wage := ⟨999999740149894894,0,48845251406355696,0,48845251406355696⟩
private def r (i:ℕ) := [0, 48845251406355696, 146535754219067088, 293071508438134176, 537297765469912656, 879214525314402528, 1318821787971603792, 2221131025308787294, 2758428790778699950].getD i 0

private theorem test : Inspect b 0 6 r := by decide +kernel

private theorem check (i:ℕ) (hi:i≤8) :
    612648*u.right 7 i + 325618*v.right 7 i ≤
    612648*u.left 7 i + 325618*v.left 7 i + r i + 629386119478853905008 := by
  interval_cases i <;> decide +kernel

theorem Waged.scale76 (z : Waged I μ 0 6 132162 h m)
    (hu : ∀i∈I,μ i≤8) (hl : 178305≤I.card) (hs : I.card≤262144)
    (h₁ : Frame.draw ⟨65,59,10522,46,140,18⟩ I μ 7 h m)
    (h₂ : Frame.draw ⟨232,226,10265,168,289,0⟩ I μ 7 h m) : False := by
  have ht := z.dual (u:=u) (v:=v) hu h₁ h₂ (by decide : b.valid 0 6) test check
  norm_num [Frame.start,Frame.finish,slice,cells,degrees,toll,tri,sq,price,b,Wage.cap,u,v] at ht
  omega
end Aster71.Plane.Cramer.Flux
end
