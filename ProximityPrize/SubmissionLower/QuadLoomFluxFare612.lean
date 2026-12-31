import ProximityPrize.SubmissionLower.QuadLoomFluxFare611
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
private def u : Frame := ⟨669,302,11824,414,977,0⟩
private def v : Frame := ⟨790,302,11804,510,1098,0⟩
private def b : Wage := ⟨1000007360144718848,0,500000000000000000,252677702044790624,0⟩
private def r (i:ℕ) := [0, 0, 0, 252677702044790624, 752677702044790624, 1258033106134371872, 2005362764234300096, 2510718168323881344].getD i 0

private theorem test : InspectD b quad 4 1 r := by decide +kernel

private theorem check (i:ℕ) (hi:i≤7) :
    46124*u.right 6 i + 0*v.right 6 i ≤
    46124*u.left 6 i + 0*v.left 6 i + r i + 1755304067696620573152 := by
  interval_cases i <;> decide +kernel

theorem Award.fare612 (z : Award quad I μ 4 1 132162 h m)
    (hu : ∀i∈I,μ i≤7) (hl : 178305≤I.card) (hs : I.card≤262144)
    (h₁ : Frame.draw ⟨669,302,11824,414,977,0⟩ I μ 6 h m)
    (h₂ : Frame.draw ⟨790,302,11804,510,1098,0⟩ I μ 6 h m) : False := by
  have ht := z.dual (u:=u) (v:=v) hu h₁ h₂ (by decide : b.soundD quad 4 1) test check
  norm_num [Frame.start,Frame.finish,slice,cells,degrees,toll,tri,sq,price,b,Wage.top,quad,u,v] at ht
  omega
end Aster71.Plane.Cramer.Flux
end
