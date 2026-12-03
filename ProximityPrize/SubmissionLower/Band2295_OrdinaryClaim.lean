import ProximityPrize.SubmissionLower.Band2295_OrdRoutes

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 1200000

namespace Koala6971.Band2295.OrdinaryClaim
noncomputable section

open K1 (K I p)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open _root_.Lower6960
open _root_.Research6969
open Far6969RescueGeometry (Model Family)
open Koala6971.Band2295.OrdRoutes (book2242 book2295 book2320)
open scoped Classical

private theorem small_2242 : OrdinaryPackets.prices book2242 22 = true := by decide +kernel
private theorem small_2295 : OrdinaryPackets.prices book2295 22 = true := by decide +kernel
private theorem small_2320 : OrdinaryPackets.prices book2320 22 = true := by decide +kernel

/-- Complete Ordinary-Claim count theorem on `[2295, 2325]` for `book2242` (`224.2 Q, mWid = 4682, gcap = 292`). -/
theorem count_2242 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Prefix6969Early.Packet F Crt book2242.fee book2242.ordinateCredit
      book2242.seedCredit 292 book2242.seedMass)
    (lo : 2295 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2325)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274817704529640950 :=
  Koala6971.Band2295.OrdinaryComplete.count
    Koala6971.Band2295.OrdRoutes.Book2242.catalogue small_2242 (by decide) F Crt P lo hi noPole res

/-- Complete Ordinary-Claim count theorem on `[2295, 2325]` for `book2295` (`229.5 Q, mWid = 3601, gcap = 292`). -/
theorem count_2295 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Prefix6969Early.Packet F Crt book2295.fee book2295.ordinateCredit
      book2295.seedCredit 292 book2295.seedMass)
    (lo : 2295 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2325)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274817704529640950 :=
  Koala6971.Band2295.OrdinaryComplete.count
    Koala6971.Band2295.OrdRoutes.Book2295.catalogue small_2295 (by decide) F Crt P lo hi noPole res

/-- Complete Ordinary-Claim count theorem on `[2295, 2325]` for `book2320` (`232.0 Q, mWid = 3222, gcap = 292`). -/
theorem count_2320 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Prefix6969Early.Packet F Crt book2320.fee book2320.ordinateCredit
      book2320.seedCredit 292 book2320.seedMass)
    (lo : 2295 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2325)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274817704529640950 :=
  Koala6971.Band2295.OrdinaryComplete.count
    Koala6971.Band2295.OrdRoutes.Book2320.catalogue small_2320 (by decide) F Crt P lo hi noPole res

end
end Koala6971.Band2295.OrdinaryClaim
