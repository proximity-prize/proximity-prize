import ProximityPrize.SubmissionLower.Band2283_MergeBookRoutesA
import ProximityPrize.SubmissionLower.Band2283_MergeBookRoutesB

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 1200000

namespace Koala6972.Band2283.MergeBook
noncomputable section

open K1 (K I p)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open _root_.Lower6960
open _root_.Research6969
open Far6969RescueGeometry (Model Family)
open Koala6972.Band2283.MergeBookRoutesA
open Koala6972.Band2283.MergeBookRoutesB
open scoped Classical

private theorem small_m5800_o66 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_m5800_o66 24 = true := by decide +kernel
private theorem small_m6650_o66 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_m6650_o66 24 = true := by decide +kernel
private theorem small_m6890_o66 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_m6890_o66 24 = true := by decide +kernel
private theorem small_m6960_o66 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_m6960_o66 24 = true := by decide +kernel
private theorem small_m7050_o66 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_m7050_o66 24 = true := by decide +kernel
private theorem small_m7170_o66 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_m7170_o66 24 = true := by decide +kernel
private theorem small_m7250_o66 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_m7250_o66 24 = true := by decide +kernel
private theorem small_m7650_o66 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_m7650_o66 24 = true := by decide +kernel
private theorem small_m7770_o66 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_m7770_o66 24 = true := by decide +kernel
private theorem small_m5830_o676 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_m5830_o676 24 = true := by decide +kernel
private theorem small_m6440_o68 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_m6440_o68 24 = true := by decide +kernel
private theorem small_m6660_o68 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_m6660_o68 24 = true := by decide +kernel
private theorem small_m6800_o68 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_m6800_o68 24 = true := by decide +kernel
private theorem small_m6820_o68 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_m6820_o68 24 = true := by decide +kernel
private theorem small_m7100_o68 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_m7100_o68 24 = true := by decide +kernel
private theorem small_m7600_o68 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_m7600_o68 24 = true := by decide +kernel
private theorem small_m6500_o69 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_m6500_o69 24 = true := by decide +kernel

theorem count_m5800_o66 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_m5800_o66.fee book_m5800_o66.ordinateCredit
      book_m5800_o66.seedCredit 950 book_m5800_o66.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.MergeBookRoutesA.Book_m5800_o66.catalogue small_m5800_o66 (by decide) F Crt P lo hi noPole res

theorem count_m6650_o66 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_m6650_o66.fee book_m6650_o66.ordinateCredit
      book_m6650_o66.seedCredit 950 book_m6650_o66.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.MergeBookRoutesA.Book_m6650_o66.catalogue small_m6650_o66 (by decide) F Crt P lo hi noPole res

theorem count_m6890_o66 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_m6890_o66.fee book_m6890_o66.ordinateCredit
      book_m6890_o66.seedCredit 950 book_m6890_o66.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.MergeBookRoutesA.Book_m6890_o66.catalogue small_m6890_o66 (by decide) F Crt P lo hi noPole res

theorem count_m6960_o66 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_m6960_o66.fee book_m6960_o66.ordinateCredit
      book_m6960_o66.seedCredit 950 book_m6960_o66.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.MergeBookRoutesA.Book_m6960_o66.catalogue small_m6960_o66 (by decide) F Crt P lo hi noPole res

theorem count_m7050_o66 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_m7050_o66.fee book_m7050_o66.ordinateCredit
      book_m7050_o66.seedCredit 950 book_m7050_o66.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.MergeBookRoutesA.Book_m7050_o66.catalogue small_m7050_o66 (by decide) F Crt P lo hi noPole res

theorem count_m7170_o66 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_m7170_o66.fee book_m7170_o66.ordinateCredit
      book_m7170_o66.seedCredit 950 book_m7170_o66.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.MergeBookRoutesA.Book_m7170_o66.catalogue small_m7170_o66 (by decide) F Crt P lo hi noPole res

theorem count_m7250_o66 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_m7250_o66.fee book_m7250_o66.ordinateCredit
      book_m7250_o66.seedCredit 950 book_m7250_o66.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.MergeBookRoutesA.Book_m7250_o66.catalogue small_m7250_o66 (by decide) F Crt P lo hi noPole res

theorem count_m7650_o66 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_m7650_o66.fee book_m7650_o66.ordinateCredit
      book_m7650_o66.seedCredit 950 book_m7650_o66.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.MergeBookRoutesA.Book_m7650_o66.catalogue small_m7650_o66 (by decide) F Crt P lo hi noPole res

theorem count_m7770_o66 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_m7770_o66.fee book_m7770_o66.ordinateCredit
      book_m7770_o66.seedCredit 950 book_m7770_o66.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.MergeBookRoutesA.Book_m7770_o66.catalogue small_m7770_o66 (by decide) F Crt P lo hi noPole res

theorem count_m5830_o676 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_m5830_o676.fee book_m5830_o676.ordinateCredit
      book_m5830_o676.seedCredit 950 book_m5830_o676.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.MergeBookRoutesA.Book_m5830_o676.catalogue small_m5830_o676 (by decide) F Crt P lo hi noPole res

theorem count_m6440_o68 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_m6440_o68.fee book_m6440_o68.ordinateCredit
      book_m6440_o68.seedCredit 950 book_m6440_o68.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.MergeBookRoutesA.Book_m6440_o68.catalogue small_m6440_o68 (by decide) F Crt P lo hi noPole res

theorem count_m6660_o68 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_m6660_o68.fee book_m6660_o68.ordinateCredit
      book_m6660_o68.seedCredit 950 book_m6660_o68.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.MergeBookRoutesA.Book_m6660_o68.catalogue small_m6660_o68 (by decide) F Crt P lo hi noPole res

theorem count_m6800_o68 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_m6800_o68.fee book_m6800_o68.ordinateCredit
      book_m6800_o68.seedCredit 950 book_m6800_o68.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.MergeBookRoutesA.Book_m6800_o68.catalogue small_m6800_o68 (by decide) F Crt P lo hi noPole res

theorem count_m6820_o68 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_m6820_o68.fee book_m6820_o68.ordinateCredit
      book_m6820_o68.seedCredit 950 book_m6820_o68.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.MergeBookRoutesA.Book_m6820_o68.catalogue small_m6820_o68 (by decide) F Crt P lo hi noPole res

theorem count_m7100_o68 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_m7100_o68.fee book_m7100_o68.ordinateCredit
      book_m7100_o68.seedCredit 950 book_m7100_o68.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.MergeBookRoutesA.Book_m7100_o68.catalogue small_m7100_o68 (by decide) F Crt P lo hi noPole res

theorem count_m7600_o68 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_m7600_o68.fee book_m7600_o68.ordinateCredit
      book_m7600_o68.seedCredit 950 book_m7600_o68.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.MergeBookRoutesA.Book_m7600_o68.catalogue small_m7600_o68 (by decide) F Crt P lo hi noPole res

theorem count_m6500_o69 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_m6500_o69.fee book_m6500_o69.ordinateCredit
      book_m6500_o69.seedCredit 950 book_m6500_o69.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.MergeBookRoutesA.Book_m6500_o69.catalogue small_m6500_o69 (by decide) F Crt P lo hi noPole res

private theorem small_m6800_o69 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_m6800_o69 24 = true := by decide +kernel
private theorem small_m6930_o69 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_m6930_o69 24 = true := by decide +kernel
private theorem small_m6960_o69 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_m6960_o69 24 = true := by decide +kernel
private theorem small_m6990_o69 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_m6990_o69 24 = true := by decide +kernel
private theorem small_m7050_o69 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_m7050_o69 24 = true := by decide +kernel
private theorem small_m7100_o69 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_m7100_o69 24 = true := by decide +kernel
private theorem small_m7150_o69 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_m7150_o69 24 = true := by decide +kernel
private theorem small_m7200_o69 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_m7200_o69 24 = true := by decide +kernel
private theorem small_m7250_o69 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_m7250_o69 24 = true := by decide +kernel
private theorem small_m7400_o69 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_m7400_o69 24 = true := by decide +kernel
private theorem small_m7510_o69 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_m7510_o69 24 = true := by decide +kernel
private theorem small_m7550_o69 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_m7550_o69 24 = true := by decide +kernel
private theorem small_m7640_o69 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_m7640_o69 24 = true := by decide +kernel
private theorem small_m7700_o69 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_m7700_o69 24 = true := by decide +kernel
private theorem small_m7740_o69 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_m7740_o69 24 = true := by decide +kernel
private theorem small_m7850_o69 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_m7850_o69 24 = true := by decide +kernel
private theorem small_m8000_o69 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_m8000_o69 24 = true := by decide +kernel
private theorem small_m8600_o69 : Koala6972.Band2283.OrdinaryComplete.prices2283 book_m8600_o69 24 = true := by decide +kernel

theorem count_m6800_o69 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_m6800_o69.fee book_m6800_o69.ordinateCredit
      book_m6800_o69.seedCredit 950 book_m6800_o69.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.MergeBookRoutesB.Book_m6800_o69.catalogue small_m6800_o69 (by decide) F Crt P lo hi noPole res

theorem count_m6930_o69 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_m6930_o69.fee book_m6930_o69.ordinateCredit
      book_m6930_o69.seedCredit 950 book_m6930_o69.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.MergeBookRoutesB.Book_m6930_o69.catalogue small_m6930_o69 (by decide) F Crt P lo hi noPole res

theorem count_m6960_o69 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_m6960_o69.fee book_m6960_o69.ordinateCredit
      book_m6960_o69.seedCredit 950 book_m6960_o69.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.MergeBookRoutesB.Book_m6960_o69.catalogue small_m6960_o69 (by decide) F Crt P lo hi noPole res

theorem count_m6990_o69 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_m6990_o69.fee book_m6990_o69.ordinateCredit
      book_m6990_o69.seedCredit 950 book_m6990_o69.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.MergeBookRoutesB.Book_m6990_o69.catalogue small_m6990_o69 (by decide) F Crt P lo hi noPole res

theorem count_m7050_o69 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_m7050_o69.fee book_m7050_o69.ordinateCredit
      book_m7050_o69.seedCredit 950 book_m7050_o69.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.MergeBookRoutesB.Book_m7050_o69.catalogue small_m7050_o69 (by decide) F Crt P lo hi noPole res

theorem count_m7100_o69 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_m7100_o69.fee book_m7100_o69.ordinateCredit
      book_m7100_o69.seedCredit 950 book_m7100_o69.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.MergeBookRoutesB.Book_m7100_o69.catalogue small_m7100_o69 (by decide) F Crt P lo hi noPole res

theorem count_m7150_o69 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_m7150_o69.fee book_m7150_o69.ordinateCredit
      book_m7150_o69.seedCredit 950 book_m7150_o69.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.MergeBookRoutesB.Book_m7150_o69.catalogue small_m7150_o69 (by decide) F Crt P lo hi noPole res

theorem count_m7200_o69 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_m7200_o69.fee book_m7200_o69.ordinateCredit
      book_m7200_o69.seedCredit 950 book_m7200_o69.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.MergeBookRoutesB.Book_m7200_o69.catalogue small_m7200_o69 (by decide) F Crt P lo hi noPole res

theorem count_m7250_o69 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_m7250_o69.fee book_m7250_o69.ordinateCredit
      book_m7250_o69.seedCredit 950 book_m7250_o69.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.MergeBookRoutesB.Book_m7250_o69.catalogue small_m7250_o69 (by decide) F Crt P lo hi noPole res

theorem count_m7400_o69 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_m7400_o69.fee book_m7400_o69.ordinateCredit
      book_m7400_o69.seedCredit 950 book_m7400_o69.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.MergeBookRoutesB.Book_m7400_o69.catalogue small_m7400_o69 (by decide) F Crt P lo hi noPole res

theorem count_m7510_o69 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_m7510_o69.fee book_m7510_o69.ordinateCredit
      book_m7510_o69.seedCredit 950 book_m7510_o69.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.MergeBookRoutesB.Book_m7510_o69.catalogue small_m7510_o69 (by decide) F Crt P lo hi noPole res

theorem count_m7550_o69 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_m7550_o69.fee book_m7550_o69.ordinateCredit
      book_m7550_o69.seedCredit 950 book_m7550_o69.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.MergeBookRoutesB.Book_m7550_o69.catalogue small_m7550_o69 (by decide) F Crt P lo hi noPole res

theorem count_m7640_o69 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_m7640_o69.fee book_m7640_o69.ordinateCredit
      book_m7640_o69.seedCredit 950 book_m7640_o69.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.MergeBookRoutesB.Book_m7640_o69.catalogue small_m7640_o69 (by decide) F Crt P lo hi noPole res

theorem count_m7700_o69 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_m7700_o69.fee book_m7700_o69.ordinateCredit
      book_m7700_o69.seedCredit 950 book_m7700_o69.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.MergeBookRoutesB.Book_m7700_o69.catalogue small_m7700_o69 (by decide) F Crt P lo hi noPole res

theorem count_m7740_o69 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_m7740_o69.fee book_m7740_o69.ordinateCredit
      book_m7740_o69.seedCredit 950 book_m7740_o69.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.MergeBookRoutesB.Book_m7740_o69.catalogue small_m7740_o69 (by decide) F Crt P lo hi noPole res

theorem count_m7850_o69 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_m7850_o69.fee book_m7850_o69.ordinateCredit
      book_m7850_o69.seedCredit 950 book_m7850_o69.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.MergeBookRoutesB.Book_m7850_o69.catalogue small_m7850_o69 (by decide) F Crt P lo hi noPole res

theorem count_m8000_o69 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_m8000_o69.fee book_m8000_o69.ordinateCredit
      book_m8000_o69.seedCredit 950 book_m8000_o69.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.MergeBookRoutesB.Book_m8000_o69.catalogue small_m8000_o69 (by decide) F Crt P lo hi noPole res

theorem count_m8600_o69 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Koala6972.Band2283.Packet391k.Packet F Crt book_m8600_o69.fee book_m8600_o69.ordinateCredit
      book_m8600_o69.seedCredit 950 book_m8600_o69.seedMass)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274812220161490044 :=
  Koala6972.Band2283.OrdinaryComplete.count
    Koala6972.Band2283.MergeBookRoutesB.Book_m8600_o69.catalogue small_m8600_o69 (by decide) F Crt P lo hi noPole res

end
end Koala6972.Band2283.MergeBook
