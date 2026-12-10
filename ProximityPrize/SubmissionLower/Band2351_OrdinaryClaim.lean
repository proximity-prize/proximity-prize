import ProximityPrize.SubmissionLower.Band2351_OrdRoutes

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 1200000

namespace Koala6976.Band2351.OrdinaryClaim
open B2351
noncomputable section

open K1 (K I p)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open _root_.Lower6960
open B2351.Research6969
open B2351.Lower6960.Far6969RescueGeometry (Model Family)
open Koala6976.Band2351.OrdRoutes
open scoped Classical

private theorem small_ord_m0 : Koala6976.Band2351.OrdinaryComplete.prices2351 book_ord_m0 24 = true := by decide +kernel

theorem count_ord_m0 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6976.Band2351.Packet530k.Packet F Crt book_ord_m0.fee book_ord_m0.ordinateCredit
      book_ord_m0.seedCredit 259 book_ord_m0.seedMass)
    (lo : 2351 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274800650880719608 :=
  Koala6976.Band2351.OrdinaryComplete.count
    Koala6976.Band2351.OrdRoutes.Book_ord_m0.catalogue small_ord_m0 (by decide) F Crt P lo hi noPole res

end
end Koala6976.Band2351.OrdinaryClaim
