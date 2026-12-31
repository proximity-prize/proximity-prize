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
private def b : Wage := ⟨910738981805135056,196424143745204128,151787928127397952,44636215617806176,91072741944356172⟩
private def r (i:ℕ) := [0, 44636215617806176, 241060359363010304, 528557245052570604, 1028557245052570636, 1689222826249815948, 2446373569218809232, 3294585641091411344].getD i 0

private theorem test : Verify b mark2 2 3 r := by decide +kernel

private theorem check (i:ℕ) (hi:i≤7) :
    18860*u.right 6 i + 924993*v.right 6 i ≤
    18860*u.left 6 i + 924993*v.left 6 i + r i + 1032329876710355098096 := by
  interval_cases i <;> decide +kernel

theorem Bonus.scale63O (z : Bonus mark2 I μ 2 3 132162 h m)
    (hu : ∀i∈I,μ i≤7) (hl : 178305≤I.card) (hs : I.card≤262144)
    (h₁ : Frame.draw ⟨790,302,11804,604,1098,0⟩ I μ 6 h m)
    (h₂ : Frame.draw ⟨98,53,12297,71,157,21⟩ I μ 6 h m) : False := by
  have ht := z.dual (u:=u) (v:=v) hu h₁ h₂ (by decide : b.sound mark2 2 3) test check
  norm_num [Frame.start,Frame.finish,slice,cells,degrees,toll,tri,sq,price,b,Wage.top,mark2,u,v] at ht
  omega
end Aster71.Plane.Cramer.Flux
end
