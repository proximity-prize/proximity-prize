import ProximityPrize.SubmissionLower.Band2351_MergeBookRoutes

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 1200000

namespace Koala6976.Band2351.MergeBook
open B2351
noncomputable section

open K1 (K I p)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open _root_.Lower6960
open B2351.Research6969
open B2351.Lower6960.Far6969RescueGeometry (Model Family)
open Koala6976.Band2351.MergeBookRoutes
open scoped Classical

private theorem small_m5800 : Koala6976.Band2351.OrdinaryComplete.prices2351 book_m5800 24 = true := by decide +kernel
private theorem small_m6600 : Koala6976.Band2351.OrdinaryComplete.prices2351 book_m6600 24 = true := by decide +kernel
private theorem small_m7200 : Koala6976.Band2351.OrdinaryComplete.prices2351 book_m7200 24 = true := by decide +kernel
private theorem small_m7550 : Koala6976.Band2351.OrdinaryComplete.prices2351 book_m7550 24 = true := by decide +kernel
private theorem small_m7850 : Koala6976.Band2351.OrdinaryComplete.prices2351 book_m7850 24 = true := by decide +kernel
private theorem small_m8150 : Koala6976.Band2351.OrdinaryComplete.prices2351 book_m8150 24 = true := by decide +kernel
private theorem small_m8450 : Koala6976.Band2351.OrdinaryComplete.prices2351 book_m8450 24 = true := by decide +kernel
private theorem small_m8800 : Koala6976.Band2351.OrdinaryComplete.prices2351 book_m8800 24 = true := by decide +kernel

theorem count_m5800 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6976.Band2351.Packet530k.Packet F Crt book_m5800.fee book_m5800.ordinateCredit
      book_m5800.seedCredit 950 book_m5800.seedMass)
    (lo : 2371 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274800650880719608 :=
  Koala6976.Band2351.OrdinaryComplete.count
    Koala6976.Band2351.MergeBookRoutes.Book_m5800.catalogue small_m5800 (by decide) F Crt P lo hi noPole res

theorem count_m6600 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6976.Band2351.Packet530k.Packet F Crt book_m6600.fee book_m6600.ordinateCredit
      book_m6600.seedCredit 950 book_m6600.seedMass)
    (lo : 2371 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274800650880719608 :=
  Koala6976.Band2351.OrdinaryComplete.count
    Koala6976.Band2351.MergeBookRoutes.Book_m6600.catalogue small_m6600 (by decide) F Crt P lo hi noPole res

theorem count_m7200 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6976.Band2351.Packet530k.Packet F Crt book_m7200.fee book_m7200.ordinateCredit
      book_m7200.seedCredit 950 book_m7200.seedMass)
    (lo : 2371 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274800650880719608 :=
  Koala6976.Band2351.OrdinaryComplete.count
    Koala6976.Band2351.MergeBookRoutes.Book_m7200.catalogue small_m7200 (by decide) F Crt P lo hi noPole res

theorem count_m7550 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6976.Band2351.Packet530k.Packet F Crt book_m7550.fee book_m7550.ordinateCredit
      book_m7550.seedCredit 950 book_m7550.seedMass)
    (lo : 2371 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274800650880719608 :=
  Koala6976.Band2351.OrdinaryComplete.count
    Koala6976.Band2351.MergeBookRoutes.Book_m7550.catalogue small_m7550 (by decide) F Crt P lo hi noPole res

theorem count_m7850 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6976.Band2351.Packet530k.Packet F Crt book_m7850.fee book_m7850.ordinateCredit
      book_m7850.seedCredit 950 book_m7850.seedMass)
    (lo : 2371 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274800650880719608 :=
  Koala6976.Band2351.OrdinaryComplete.count
    Koala6976.Band2351.MergeBookRoutes.Book_m7850.catalogue small_m7850 (by decide) F Crt P lo hi noPole res

theorem count_m8150 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6976.Band2351.Packet530k.Packet F Crt book_m8150.fee book_m8150.ordinateCredit
      book_m8150.seedCredit 950 book_m8150.seedMass)
    (lo : 2371 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274800650880719608 :=
  Koala6976.Band2351.OrdinaryComplete.count
    Koala6976.Band2351.MergeBookRoutes.Book_m8150.catalogue small_m8150 (by decide) F Crt P lo hi noPole res

theorem count_m8450 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6976.Band2351.Packet530k.Packet F Crt book_m8450.fee book_m8450.ordinateCredit
      book_m8450.seedCredit 950 book_m8450.seedMass)
    (lo : 2371 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274800650880719608 :=
  Koala6976.Band2351.OrdinaryComplete.count
    Koala6976.Band2351.MergeBookRoutes.Book_m8450.catalogue small_m8450 (by decide) F Crt P lo hi noPole res

theorem count_m8800 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6976.Band2351.Packet530k.Packet F Crt book_m8800.fee book_m8800.ordinateCredit
      book_m8800.seedCredit 950 book_m8800.seedMass)
    (lo : 2371 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274800650880719608 :=
  Koala6976.Band2351.OrdinaryComplete.count
    Koala6976.Band2351.MergeBookRoutes.Book_m8800.catalogue small_m8800 (by decide) F Crt P lo hi noPole res

end
end Koala6976.Band2351.MergeBook
