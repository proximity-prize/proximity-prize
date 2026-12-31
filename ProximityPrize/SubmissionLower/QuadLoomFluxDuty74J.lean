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
private def b : Wage := ⟨1000000443270592992,224681577832732064,89872631133092832,0,89872631133092832⟩
private def r (i:ℕ) := [0, 0, 89872631133092832, 269617893399278496, 539235786798556992, 988598942464021120, 1437962098129485280, 2258217279133892608, 2887325697065542432].getD i 0

private theorem test : InspectD b markNone 2 4 r := by decide +kernel

private theorem check (i:ℕ) (hi:i≤8) :
    1127239*u.right 7 i + 288357*v.right 7 i ≤
    1127239*u.left 7 i + 288357*v.left 7 i + r i + 628945152132334102428 := by
  interval_cases i <;> decide +kernel

theorem Award.duty74J (z : Award markNone I μ 2 4 132162 h m)
    (hu : ∀i∈I,μ i≤8) (hl : 178305≤I.card) (hs : I.card≤262144)
    (h₁ : Frame.draw ⟨65,59,10522,46,140,18⟩ I μ 7 h m)
    (h₂ : Frame.draw ⟨232,226,10265,168,289,0⟩ I μ 7 h m) : False := by
  have ht := z.dual (u:=u) (v:=v) hu h₁ h₂ (by decide : b.soundD markNone 2 4) test check
  norm_num [Frame.start,Frame.finish,slice,cells,degrees,toll,tri,sq,price,b,Wage.top,markNone,u,v] at ht
  omega
end Aster71.Plane.Cramer.Flux
end
