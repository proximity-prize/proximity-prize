import ProximityPrize.SubmissionLower.QuadLoomFluxScale51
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
private def v : Frame := ⟨103,55,12295,66,173,20⟩
private def b : Wage := ⟨999988190468418591,125000000000000000,499994095234209295,0,99998819046841859⟩
private def r (i:ℕ) := [0, 0, 224998819046841859, 474998819046841859, 974992914281051154, 1474992914281051154, 2249982285702627886, 2999982285702627886].getD i 0

private theorem test : Inspect b 4 1 r := by decide +kernel

private theorem check (i:ℕ) (hi:i≤7) :
    1189*u.right 6 i + 1640921*v.right 6 i ≤
    1189*u.left 6 i + 1640921*v.left 6 i + r i + 444456290369571255089 := by
  interval_cases i <;> decide +kernel

theorem Waged.scale61 (z : Waged I μ 4 1 132162 h m)
    (hu : ∀i∈I,μ i≤7) (hl : 178305≤I.card) (hs : I.card≤262144)
    (h₁ : Frame.draw ⟨790,302,11804,604,1098,0⟩ I μ 6 h m)
    (h₂ : Frame.draw ⟨103,55,12295,66,173,20⟩ I μ 6 h m) : False := by
  have ht := z.dual (u:=u) (v:=v) hu h₁ h₂ (by decide : b.valid 4 1) test check
  norm_num [Frame.start,Frame.finish,slice,cells,degrees,toll,tri,sq,price,b,Wage.cap,u,v] at ht
  omega
end Aster71.Plane.Cramer.Flux
end
