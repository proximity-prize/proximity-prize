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
private def b : Wage := ⟨916666301750272644,0,138888888888888864,11904761904761904,0⟩
private def r (i:ℕ) := [0, 0, 95238095238095232, 234126984126984096, 424603174603174560, 841269841269841152, 1341269841269841120, 2043650428734399492, 2710317095401066116].getD i 0

private theorem test : InspectD b (lin 4 7 7 8) 4 2 r := by decide +kernel

private theorem check (i:ℕ) (hi:i≤8) :
    322758*u.right 7 i + 0*v.right 7 i ≤
    322758*u.left 7 i + 0*v.left 7 i + r i + 1923816497764656762198 := by
  interval_cases i <;> decide +kernel

theorem Award.fare721 (z : Award (lin 4 7 7 8) I μ 4 2 132162 h m)
    (hu : ∀i∈I,μ i≤8) (hl : 178305≤I.card) (hs : I.card≤262144)
    (h₁ : Frame.draw ⟨249,243,10223,187,499,0⟩ I μ 7 h m)
    (h₂ : Frame.draw ⟨92,68,10512,69,94,14⟩ I μ 7 h m) : False := by
  have ht := z.dual (u:=u) (v:=v) hu h₁ h₂ (by decide : b.soundD (lin 4 7 7 8) 4 2) test check
  norm_num [Frame.start,Frame.finish,slice,cells,degrees,toll,tri,sq,price,b,Wage.top,lin,u,v] at ht
  omega
end Aster71.Plane.Cramer.Flux
end
