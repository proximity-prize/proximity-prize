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
private def u : Frame := ⟨790,302,11804,604,1098,0⟩
private def v : Frame := ⟨98,53,12297,71,157,21⟩
private def b : Wage := ⟨999996926113992240,313154714781930176,156577357390965088,0,156577357390965088⟩
private def r (i:ℕ) := [0, 0, 156577357390965088, 469732072172895264, 939464144345790528, 1565773573909650880, 2252615785241712944, 3035502572196538384].getD i 0

private theorem test : InspectD b markNone 2 3 r := by decide +kernel

private theorem check (i:ℕ) (hi:i≤7) :
    5485*u.right 6 i + 1590300*v.right 6 i ≤
    5485*u.left 6 i + 1590300*v.left 6 i + r i + 545295066943121071092 := by
  interval_cases i <;> decide +kernel

theorem Award.duty63J (z : Award markNone I μ 2 3 132162 h m)
    (hu : ∀i∈I,μ i≤7) (hl : 178305≤I.card) (hs : I.card≤262144)
    (h₁ : Frame.draw ⟨790,302,11804,604,1098,0⟩ I μ 6 h m)
    (h₂ : Frame.draw ⟨98,53,12297,71,157,21⟩ I μ 6 h m) : False := by
  have ht := z.dual (u:=u) (v:=v) hu h₁ h₂ (by decide : b.soundD markNone 2 3) test check
  norm_num [Frame.start,Frame.finish,slice,cells,degrees,toll,tri,sq,price,b,Wage.top,markNone,u,v] at ht
  omega
end Aster71.Plane.Cramer.Flux
end
