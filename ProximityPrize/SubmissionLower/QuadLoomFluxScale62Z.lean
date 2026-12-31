import ProximityPrize.SubmissionLower.QuadLoomFluxScale62W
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
private def b : Wage := ⟨999999967921197408,132425671216799152,220709452027998464,44141890405599640,88283780811199385⟩
private def r (i:ℕ) := [0, 0, 220709452027998464, 441418904055997001, 794554027300794585, 1456682383384789977, 2147689118466789568, 2809817474550785096].getD i 0

private theorem test : Verify b mark3 3 2 r := by decide +kernel

private theorem check (i:ℕ) (hi:i≤7) :
    19429*u.right 6 i + 896667*v.right 6 i ≤
    19429*u.left 6 i + 896667*v.left 6 i + r i + 1053282944944417314540 := by
  interval_cases i <;> decide +kernel

theorem Bonus.scale62Z (z : Bonus mark3 I μ 3 2 132162 h m)
    (hu : ∀i∈I,μ i≤7) (hl : 178305≤I.card) (hs : I.card≤262144)
    (h₁ : Frame.draw ⟨790,302,11804,604,1098,0⟩ I μ 6 h m)
    (h₂ : Frame.draw ⟨98,53,12297,71,157,21⟩ I μ 6 h m) : False := by
  have ht := z.dual (u:=u) (v:=v) hu h₁ h₂ (by decide : b.sound mark3 3 2) test check
  norm_num [Frame.start,Frame.finish,slice,cells,degrees,toll,tri,sq,price,b,Wage.top,mark3,u,v] at ht
  omega
end Aster71.Plane.Cramer.Flux
end
