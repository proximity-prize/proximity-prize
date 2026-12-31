import ProximityPrize.SubmissionLower.QuadLoomFluxDuty51W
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
private def b : Wage := ⟨1000001050312920500,74155653450807664,444933920704845824,0,0⟩
private def r (i:ℕ) := [0, 0, 74155653450807664, 222466960352422992, 519089574155653648, 964023494860499472, 1408957415565345456, 2334802812427458292, 2928048040033919604].getD i 0

private theorem test : InspectD b markNone 5 1 r := by decide +kernel

private theorem check (i:ℕ) (hi:i≤8) :
    0*u.right 7 i + 369980*v.right 7 i ≤
    0*u.left 7 i + 369980*v.left 7 i + r i + 629697432315180486044 := by
  interval_cases i <;> decide +kernel

theorem Award.duty71J (z : Award markNone I μ 5 1 132162 h m)
    (hu : ∀i∈I,μ i≤8) (hl : 178305≤I.card) (hs : I.card≤262144)
    (h₁ : Frame.draw ⟨65,59,10522,46,140,18⟩ I μ 7 h m)
    (h₂ : Frame.draw ⟨232,226,10265,168,289,0⟩ I μ 7 h m) : False := by
  have ht := z.dual (u:=u) (v:=v) hu h₁ h₂ (by decide : b.soundD markNone 5 1) test check
  norm_num [Frame.start,Frame.finish,slice,cells,degrees,toll,tri,sq,price,b,Wage.top,markNone,u,v] at ht
  omega
end Aster71.Plane.Cramer.Flux
end
