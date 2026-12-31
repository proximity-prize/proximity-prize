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
private def u : Frame := ⟨1016,302,14211,740,1323,0⟩
private def v : Frame := ⟨141,74,14737,100,154,25⟩
private def b : Wage := ⟨1000013185678975560,314829645286196352,209886430190797600,0,104943313747108800⟩
private def r (i:ℕ) := [0, 0, 209886430190797600, 524716075476993952, 1154375366049386752, 1839558906442165864, 2469218197014558664].getD i 0

private theorem test : InspectD b markNone 2 2 r := by decide +kernel

private theorem check (i:ℕ) (hi:i≤6) :
    6659*u.right 5 i + 402621*v.right 5 i ≤
    6659*u.left 5 i + 402621*v.left 5 i + r i + 766689095163325238840 := by
  interval_cases i <;> decide +kernel

theorem Award.duty52J (z : Award markNone I μ 2 2 132162 h m)
    (hu : ∀i∈I,μ i≤6) (hl : 178305≤I.card) (hs : I.card≤262144)
    (h₁ : Frame.draw ⟨1016,302,14211,740,1323,0⟩ I μ 5 h m)
    (h₂ : Frame.draw ⟨141,74,14737,100,154,25⟩ I μ 5 h m) : False := by
  have ht := z.dual (u:=u) (v:=v) hu h₁ h₂ (by decide : b.soundD markNone 2 2) test check
  norm_num [Frame.start,Frame.finish,slice,cells,degrees,toll,tri,sq,price,b,Wage.top,markNone,u,v] at ht
  omega
end Aster71.Plane.Cramer.Flux
end
