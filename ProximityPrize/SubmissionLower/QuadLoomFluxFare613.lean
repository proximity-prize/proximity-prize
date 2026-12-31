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
private def b : Wage := ⟨1000007360144718848,2921129503407990,500000000000000000,164556962025316448,0⟩
private def r (i:ℕ) := [0, 0, 2921129503407990, 8763388510223970, 508763388510223970, 1014118792599805274, 1517534137165166788, 2193288762286880520].getD i 0

private theorem test : InspectD b up4 4 1 r := by decide +kernel

private theorem check (i:ℕ) (hi:i≤7) :
    46124*u.right 6 i + 0*v.right 6 i ≤
    46124*u.left 6 i + 0*v.left 6 i + r i + 1755547982010155139750 := by
  interval_cases i <;> decide +kernel

theorem Award.fare613 (z : Award up4 I μ 4 1 132162 h m)
    (hu : ∀i∈I,μ i≤7) (hl : 178305≤I.card) (hs : I.card≤262144)
    (h₁ : Frame.draw ⟨669,302,11824,414,977,0⟩ I μ 6 h m)
    (h₂ : Frame.draw ⟨790,302,11804,510,1098,0⟩ I μ 6 h m) : False := by
  have ht := z.dual (u:=u) (v:=v) hu h₁ h₂ (by decide : b.soundD up4 4 1) test check
  norm_num [Frame.start,Frame.finish,slice,cells,degrees,toll,tri,sq,price,b,Wage.top,up4,u,v] at ht
  omega
end Aster71.Plane.Cramer.Flux
end
