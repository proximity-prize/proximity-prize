import ProximityPrize.SubmissionLower.Band2283_OrdRoutes

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 1200000

namespace Koala6972.Band2283.OrdinaryClaim
noncomputable section

open K1 (K I p)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open _root_.Lower6960
open _root_.Research6969
open Far6969RescueGeometry (Model Family)
open Koala6972.Band2283.OrdRoutes
open scoped Classical

private theorem small_ord_m3970_o65 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_ord_m3970_o65 24 = true := by decide +kernel
private theorem small_ord_m4310_o66 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_ord_m4310_o66 24 = true := by decide +kernel
private theorem small_ord_m4840_o68 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_ord_m4840_o68 24 = true := by decide +kernel
private theorem small_ord_m5130_o69 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_ord_m5130_o69 24 = true := by decide +kernel

theorem count_ord_m3970_o65 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_ord_m3970_o65.fee book_ord_m3970_o65.ordinateCredit
      book_ord_m3970_o65.seedCredit 302 book_ord_m3970_o65.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.OrdRoutes.Book_ord_m3970_o65.catalogue small_ord_m3970_o65 (by decide) F Crt P lo hi noPole res

theorem count_ord_m4310_o66 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_ord_m4310_o66.fee book_ord_m4310_o66.ordinateCredit
      book_ord_m4310_o66.seedCredit 302 book_ord_m4310_o66.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.OrdRoutes.Book_ord_m4310_o66.catalogue small_ord_m4310_o66 (by decide) F Crt P lo hi noPole res

theorem count_ord_m4840_o68 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_ord_m4840_o68.fee book_ord_m4840_o68.ordinateCredit
      book_ord_m4840_o68.seedCredit 302 book_ord_m4840_o68.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.OrdRoutes.Book_ord_m4840_o68.catalogue small_ord_m4840_o68 (by decide) F Crt P lo hi noPole res

theorem count_ord_m5130_o69 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_ord_m5130_o69.fee book_ord_m5130_o69.ordinateCredit
      book_ord_m5130_o69.seedCredit 302 book_ord_m5130_o69.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.OrdRoutes.Book_ord_m5130_o69.catalogue small_ord_m5130_o69 (by decide) F Crt P lo hi noPole res

end
end Koala6972.Band2283.OrdinaryClaim
