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
private def u : Frame := ⟨65,59,10522,46,140,18⟩
private def v : Frame := ⟨232,226,10265,168,289,0⟩
private def b : Wage := ⟨1000000033634121238,219278599604604128,87711439841841680,0,58474292812350480⟩
private def r (i:ℕ) := [0, 0, 87711439841841680, 233897172496033840, 497031492021558880, 935588691230767136, 1374145890439975536, 2227960191419904614, 2841940270312796374].getD i 0

private theorem test : Inspect b 2 4 r := by decide +kernel

private theorem check (i:ℕ) (hi:i≤8) :
    733421*u.right 7 i + 316873*v.right 7 i ≤
    733421*u.left 7 i + 316873*v.left 7 i + r i + 629252004803048263473 := by
  interval_cases i <;> decide +kernel

theorem Waged.scale74 (z : Waged I μ 2 4 132162 h m)
    (hu : ∀i∈I,μ i≤8) (hl : 178305≤I.card) (hs : I.card≤262144)
    (h₁ : Frame.draw ⟨65,59,10522,46,140,18⟩ I μ 7 h m)
    (h₂ : Frame.draw ⟨232,226,10265,168,289,0⟩ I μ 7 h m) : False := by
  have ht := z.dual (u:=u) (v:=v) hu h₁ h₂ (by decide : b.valid 2 4) test check
  norm_num [Frame.start,Frame.finish,slice,cells,degrees,toll,tri,sq,price,b,Wage.cap,u,v] at ht
  omega
end Aster71.Plane.Cramer.Flux
end
