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
private def b : Wage := ⟨857117955510204332,0,142852992585034055,142857142857142912,142852992585034055⟩
private def r (i:ℕ) := [0, 142852992585034055, 428558977755102165, 857117955510204330, 1428529925850340552, 2142794888775510827, 2999912844285715159].getD i 0

private theorem test : InspectD b (markOne 5) 1 3 r := by decide +kernel

private theorem check (i:ℕ) (hi:i≤6) :
    2188*u.right 5 i + 548080*v.right 5 i ≤
    2188*u.left 5 i + 548080*v.left 5 i + r i + 389694524584601054316 := by
  interval_cases i <;> decide +kernel

theorem Award.duty53V (z : Award (markOne 5) I μ 1 3 132162 h m)
    (hu : ∀i∈I,μ i≤6) (hl : 178305≤I.card) (hs : I.card≤262144)
    (h₁ : Frame.draw ⟨1016,302,14211,740,1323,0⟩ I μ 5 h m)
    (h₂ : Frame.draw ⟨141,74,14737,100,154,25⟩ I μ 5 h m) : False := by
  have ht := z.dual (u:=u) (v:=v) hu h₁ h₂ (by decide : b.soundD (markOne 5) 1 3) test check
  norm_num [Frame.start,Frame.finish,slice,cells,degrees,toll,tri,sq,price,b,Wage.top,markOne,u,v] at ht
  omega
end Aster71.Plane.Cramer.Flux
end
