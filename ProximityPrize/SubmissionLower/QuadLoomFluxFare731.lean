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
private def b : Wage := ⟨885699819153413264,0,142875151005912144,57150060402364808,142875151005912144⟩
private def r (i:ℕ) := [0, 0, 142875151005912144, 428625453017736184, 857250906035472616, 1428751510059120696, 2028701027200709920, 2743076782230270640, 3628776601383683904].getD i 0

private theorem test : InspectD b (lin 3 7 2 5) 3 3 r := by decide +kernel

private theorem check (i:ℕ) (hi:i≤8) :
    101063*u.right 7 i + 1742206*v.right 7 i ≤
    101063*u.left 7 i + 1742206*v.left 7 i + r i + 698002762769561476049 := by
  interval_cases i <;> decide +kernel

theorem Award.fare731 (z : Award (lin 3 7 2 5) I μ 3 3 132162 h m)
    (hu : ∀i∈I,μ i≤8) (hl : 178305≤I.card) (hs : I.card≤262144)
    (h₁ : Frame.draw ⟨249,243,10223,187,499,0⟩ I μ 7 h m)
    (h₂ : Frame.draw ⟨92,68,10512,69,94,14⟩ I μ 7 h m) : False := by
  have ht := z.dual (u:=u) (v:=v) hu h₁ h₂ (by decide : b.soundD (lin 3 7 2 5) 3 3) test check
  norm_num [Frame.start,Frame.finish,slice,cells,degrees,toll,tri,sq,price,b,Wage.top,lin,u,v] at ht
  omega
end Aster71.Plane.Cramer.Flux
end
