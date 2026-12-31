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
private def u : Frame := ⟨249,243,10223,187,499,0⟩
private def v : Frame := ⟨92,68,10512,69,94,14⟩
private def b : Wage := ⟨1000001515847107827,0,182905612503366688,274358418755050016,91452828776733466⟩
private def r (i:ℕ) := [0, 0, 0, 182905612503366688, 457264031258416704, 1005980868768516736, 1554697706278616800, 2280340803370674579, 2829057640880774643].getD i 0

private theorem test : InspectD b quad 4 2 r := by decide +kernel

private theorem check (i:ℕ) (hi:i≤8) :
    180854*u.right 7 i + 1115167*v.right 7 i ≤
    180854*u.left 7 i + 1115167*v.left 7 i + r i + 1139401110787733500934 := by
  interval_cases i <;> decide +kernel

theorem Award.fare722 (z : Award quad I μ 4 2 132162 h m)
    (hu : ∀i∈I,μ i≤8) (hl : 178305≤I.card) (hs : I.card≤262144)
    (h₁ : Frame.draw ⟨249,243,10223,187,499,0⟩ I μ 7 h m)
    (h₂ : Frame.draw ⟨92,68,10512,69,94,14⟩ I μ 7 h m) : False := by
  have ht := z.dual (u:=u) (v:=v) hu h₁ h₂ (by decide : b.soundD quad 4 2) test check
  norm_num [Frame.start,Frame.finish,slice,cells,degrees,toll,tri,sq,price,b,Wage.top,quad,u,v] at ht
  omega
end Aster71.Plane.Cramer.Flux
end
