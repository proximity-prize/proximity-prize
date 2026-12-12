import ProximityPrize.SubmissionLower.Band2371_OrdRoutes

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 1200000

namespace Koala6977.Band2371.OrdinaryClaim
noncomputable section

open K1 (K I p)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open _root_.Lower6960
open _root_.Research6969
open Far6969RescueGeometry (Model Family)
open Koala6977.Band2371.OrdRoutes
open scoped Classical

private theorem small_ord_m0_o0 : Koala6977.Band2371.OrdinaryComplete.prices2371 book_ord_m0_o0 24 = true := by decide +kernel

theorem count_ord_m0_o0 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6977.Band2371.Packet530k.Packet F Crt book_ord_m0_o0.fee book_ord_m0_o0.ordinateCredit
      book_ord_m0_o0.seedCredit 268 book_ord_m0_o0.seedMass)
    (lo : 2371 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274800672187783938 :=
  Koala6977.Band2371.OrdinaryComplete.count
    Koala6977.Band2371.OrdRoutes.Book_ord_m0_o0.catalogue small_ord_m0_o0 (by decide) F Crt P lo hi noPole res

end
end Koala6977.Band2371.OrdinaryClaim
