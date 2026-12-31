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
private def b : Wage := ⟨869282220349316368,0,104573540574181936,130716925717727360,104573540574181936⟩
private def r (i:ℕ) := [0, 104573540574181936, 313720621722545808, 627441243445091616, 1150308946316001056, 1803893574904638096, 2542458869536227344, 3411741089885543712].getD i 0

private theorem test : InspectD b (markOne 6) 1 4 r := by decide +kernel

private theorem check (i:ℕ) (hi:i≤7) :
    16103*u.right 6 i + 1062116*v.right 6 i ≤
    16103*u.left 6 i + 1062116*v.left 6 i + r i + 931793643234404292076 := by
  interval_cases i <;> decide +kernel

theorem Award.duty64V (z : Award (markOne 6) I μ 1 4 132162 h m)
    (hu : ∀i∈I,μ i≤7) (hl : 178305≤I.card) (hs : I.card≤262144)
    (h₁ : Frame.draw ⟨790,302,11804,604,1098,0⟩ I μ 6 h m)
    (h₂ : Frame.draw ⟨98,53,12297,71,157,21⟩ I μ 6 h m) : False := by
  have ht := z.dual (u:=u) (v:=v) hu h₁ h₂ (by decide : b.soundD (markOne 6) 1 4) test check
  norm_num [Frame.start,Frame.finish,slice,cells,degrees,toll,tri,sq,price,b,Wage.top,markOne,u,v] at ht
  omega
end Aster71.Plane.Cramer.Flux
end
