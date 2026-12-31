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
private def u : Frame := ⟨540,243,11939,374,789,0⟩
private def v : Frame := ⟨103,55,12295,66,173,20⟩
private def b : Wage := ⟨888916687817334542,0,148113132470070528,111084849352552960,74056520109839360⟩
private def r (i:ℕ) := [0, 0, 148113132470070528, 370282785049980416, 814622182460192256, 1370046429222957056, 1925708615107828494, 2703302560575699214].getD i 0

private theorem test : InspectD b (lin 3 6 1 2) 3 2 r := by decide +kernel

private theorem check (i:ℕ) (hi:i≤7) :
    40096*u.right 6 i + 720322*v.right 6 i ≤
    40096*u.left 6 i + 720322*v.left 6 i + r i + 975133632798164381824 := by
  interval_cases i <;> decide +kernel

theorem Award.fare621 (z : Award (lin 3 6 1 2) I μ 3 2 132162 h m)
    (hu : ∀i∈I,μ i≤7) (hl : 178305≤I.card) (hs : I.card≤262144)
    (h₁ : Frame.draw ⟨540,243,11939,374,789,0⟩ I μ 6 h m)
    (h₂ : Frame.draw ⟨103,55,12295,66,173,20⟩ I μ 6 h m) : False := by
  have ht := z.dual (u:=u) (v:=v) hu h₁ h₂ (by decide : b.soundD (lin 3 6 1 2) 3 2) test check
  norm_num [Frame.start,Frame.finish,slice,cells,degrees,toll,tri,sq,price,b,Wage.top,lin,u,v] at ht
  omega
end Aster71.Plane.Cramer.Flux
end
