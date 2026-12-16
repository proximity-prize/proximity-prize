import ProximityPrize.SubmissionBinaryLower.FourthNatEscape48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000

local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀

open B6407Prefix B6430Wall1R B6401QuotInterp N47 B6402HardFactor B6402MixedDegree B6407NativeLabelAssembly
open Family47 Projective47 Pole48
namespace Motion48
noncomputable section
set_option maxHeartbeats 850000
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
open AlphaTerminalLog6430
open B6407H16Total (nativeExceptional)
open B6407GateOrdinary
open B6407MixedTotal (regular three)
open B6407HybridP64 (linePow)
open B6430StrongFourthGates.Motion48 (Pressure Toll effective workload gate2Weight pay A48)
open Family47.LinearJet.Pencil.Reduced
open Family47.LinearJet.Pencil.Reduced.Equiv
open B6407Prefix.Sphere47 (Tloss47)


open Tangent47 (fit_unit)
set_option maxHeartbeats 3200000
variable (u:v.Equiv w) (x:Pin f w g P Az)
variable {U₀:K[X]} {ix:ℕ} {B:K→ K[X]} {U V:Finset K}
variable (led:Ledger48 (x.d u.z u.hz.mem).D v.t (p.r u.z).natDegree U₀.natDegree ix (p.r u.z) U₀)

include led in
theorem slice (hq:q=1∨q=2) (win:ResidualWindow g) (wh:g.WF≤5551000)
    (size:(x.d u.z u.hz.mem).D.n0+(x.d u.z u.hz.mem).D.n1+(x.d u.z u.hz.mem).D.n3≤11400)
    (small:(x.d u.z u.hz.mem).D.n0+(x.d u.z u.hz.mem).D.n1+(x.d u.z u.hz.mem).D.n3+
      nativeExceptional (x.d u.z u.hz.mem).D≤90000)
    (ok:∀y∈U,u.Admit B g y)
    : ∃E⊆U,∃V⊆U\E,U.card≤ V.card+E.card+31000000 ∧
        FamilyPayment u₀ u₁ q E P Az (1650000000000000000*q) ∧ ∀y∈V,Bill u x U₀ ix y := by
  by_cases large:110000000000≤ U.card
  case neg =>
    exact ⟨U,Finset.Subset.refl U,∅,Finset.empty_subset _,by simp,
      small_payment47 (by rcases hq with rfl|rfl <;> omega),by simp⟩
  obtain ⟨V,sv,av,o,d,tax,plan⟩:=prepare u x hq wh ok
  have td:v.t.natDegree≤2000:=(Nat.le_add_left _ _).trans led.small
  obtain ⟨ys,sy,ay,good⟩:=batch u x hq win (V:=V) (fun y hy=>(ok _ (sv hy)).mem)
    (fun y hy=>(ok _ (sv hy)).st) td (by omega)
  let H:=ys.filter (Bill u x U₀ ix)
  let E:=ys\H
  have es:E⊆ys:=Finset.sdiff_subset
  have hs:H⊆ys:=Finset.filter_subset _ _
  have sub:ys⊆U:=sy.trans sv
  refine ⟨E,es.trans sub,H,?_,?_,?_,fun y hy=>(Finset.mem_filter.mp hy).2⟩
  · intro y hy
    exact Finset.mem_sdiff.mpr ⟨sub (hs hy),fun m=>(Finset.mem_sdiff.mp m).2 hy⟩
  · have c:E.card+H.card=ys.card:=Finset.card_sdiff_add_card_eq_card hs
    omega
  by_cases big:100000000000≤ E.card
  case neg => exact small_payment47 (by rcases hq with rfl|rfl <;> omega)
  obtain ⟨p0,ed,dd⟩:=good E es (by omega)
  refine escape u x led hq win wh size small (fun y h=>ok _ (sub (es h))) big p0 ed dd plan (es.trans sy) ?_
  intro y h b
  exact (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mpr ⟨es h,b⟩)

end
end Motion48


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
