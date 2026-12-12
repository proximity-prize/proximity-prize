import ProximityPrize.SubmissionLower.Band2351_OrdSources
import ProximityPrize.SubmissionLower.Band2351_L1RP1
import ProximityPrize.SubmissionLower.Band2351_L1RP2
import ProximityPrize.SubmissionLower.Band2351_L1RP3

section Merged_Band2351_OrdRoutes

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6976.Band2351.OrdRoutes
open B2351
open B2351.Research6969
open Koala6976.Band2351.OrdinaryRoute (Tail plain join)
open Koala6976.Band2351.OrdSources

def book_ord_m0 : JointLedger.Book := ⟨207013263080374122, 4946, 93621852930000, 1931946740425⟩
namespace Book_ord_m0
theorem band0_a1 : Tail 2371 2428 book_ord_m0 259 25 25 11 1 0 :=
  (plain ⟨25, 25, 11, 1, 0, none, 128642, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2371 2428 book_ord_m0 259 25 25 11 2 0 :=
  (plain ⟨25, 25, 11, 2, 0, none, 257285, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2371 2428 book_ord_m0 259 25 25 11 3 0 :=
  (plain ⟨25, 25, 11, 3, 0, none, 385928, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2371 2428 book_ord_m0 259 25 25 11 4 0 :=
  (plain ⟨25, 25, 11, 4, 0, none, 514571, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2371 2428 book_ord_m0 259 25 25 11 5 0 :=
  (plain ⟨25, 25, 11, 5, 0, none, 643214, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2371 2428 book_ord_m0 259 25 25 11 6 0 :=
  (plain ⟨25, 25, 11, 6, 0, none, 771857, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2371 2428 book_ord_m0 259 25 25 11 7 0 :=
  (plain ⟨25, 25, 11, 7, 0, none, 900500, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2371 2428 book_ord_m0 259 26 26 11 1 0 :=
  (join (plain ⟨26, 26, 11, 1, 0, some 162, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 1, 163, none⟩ 26 128642 482000 20000 (by decide) (by decide) (by decide) L1RP1.rp_0 (by decide) (by decide) (by decide)))
theorem band1_a2 : Tail 2371 2428 book_ord_m0 259 26 26 11 2 0 :=
  (join (plain ⟨26, 26, 11, 2, 0, some 208, 257285, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 2, 209, none⟩ 26 257285 477000 25000 (by decide) (by decide) (by decide) L1RP1.rp_1 (by decide) (by decide) (by decide)))
theorem band1_a3 : Tail 2371 2428 book_ord_m0 259 26 26 11 3 0 :=
  (join (plain ⟨26, 26, 11, 3, 0, some 276, 385928, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 3, 277, none⟩ 26 385928 472000 30000 (by decide) (by decide) (by decide) L1RP1.rp_2 (by decide) (by decide) (by decide)))
theorem band1_a4 : Tail 2371 2428 book_ord_m0 259 26 26 11 4 0 :=
  (join (plain ⟨26, 26, 11, 4, 0, some 386, 514571, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 4, 387, none⟩ 26 514571 462000 40000 (by decide) (by decide) (by decide) L1RP1.rp_3 (by decide) (by decide) (by decide)))
theorem band1_a5 : Tail 2371 2428 book_ord_m0 259 26 26 11 5 0 :=
  (join (plain ⟨26, 26, 11, 5, 0, some 584, 643214, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 5, 585, none⟩ 26 643214 452000 50000 (by decide) (by decide) (by decide) L1RP1.rp_4 (by decide) (by decide) (by decide)))
theorem band1_a6 : Tail 2371 2428 book_ord_m0 259 26 26 11 6 0 :=
  (join (plain ⟨26, 26, 11, 6, 0, some 994, 771857, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 6, 995, none⟩ 26 771857 422000 80000 (by decide) (by decide) (by decide) L1RP1.rp_5 (by decide) (by decide) (by decide)))
theorem band1_a7 : Tail 2371 2428 book_ord_m0 259 26 26 11 7 0 :=
  (join (plain ⟨26, 26, 11, 7, 0, some 2158, 900500, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨26, 26, 11, 7, 2159, none⟩ 26 900500 382000 120000 (by decide) (by decide) (by decide) L1RP1.rp_6 (by decide) (by decide) (by decide)))
theorem band2_a1 : Tail 2371 2428 book_ord_m0 259 27 29 11 1 0 :=
  (join (plain ⟨27, 29, 11, 1, 0, some 140, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 1, 141, none⟩ 27 128642 487000 15000 (by decide) (by decide) (by decide) L1RP1.rp_7 (by decide) (by decide) (by decide)))
theorem band2_a2 : Tail 2371 2428 book_ord_m0 259 27 29 11 2 0 :=
  (join (plain ⟨27, 29, 11, 2, 0, some 170, 257285, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 2, 171, none⟩ 27 257285 482000 20000 (by decide) (by decide) (by decide) L1RP1.rp_8 (by decide) (by decide) (by decide)))
theorem band2_a3 : Tail 2371 2428 book_ord_m0 259 27 29 11 3 0 :=
  (join (plain ⟨27, 29, 11, 3, 0, some 216, 385928, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 3, 217, none⟩ 27 385928 477000 25000 (by decide) (by decide) (by decide) L1RP2.rp_9 (by decide) (by decide) (by decide)))
theorem band2_a4 : Tail 2371 2428 book_ord_m0 259 27 29 11 4 0 :=
  (join (plain ⟨27, 29, 11, 4, 0, some 284, 514571, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 4, 285, none⟩ 27 514571 472000 30000 (by decide) (by decide) (by decide) L1RP2.rp_10 (by decide) (by decide) (by decide)))
theorem band2_a5 : Tail 2371 2428 book_ord_m0 259 27 29 11 5 0 :=
  (join (plain ⟨27, 29, 11, 5, 0, some 386, 643214, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 5, 387, none⟩ 27 643214 462000 40000 (by decide) (by decide) (by decide) L1RP2.rp_11 (by decide) (by decide) (by decide)))
theorem band2_a6 : Tail 2371 2428 book_ord_m0 259 27 29 11 6 0 :=
  (join (plain ⟨27, 29, 11, 6, 0, some 560, 771857, [], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨27, 29, 11, 6, 561, none⟩ 27 771857 442000 60000 (by decide) (by decide) (by decide) L1RP2.rp_12 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2371 2428 book_ord_m0 259 30 37 11 1 0 :=
  (join (plain ⟨30, 37, 11, 1, 0, some 98, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 1, 99, none⟩ 30 128642 487000 15000 (by decide) (by decide) (by decide) L1RP2.rp_13 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2371 2428 book_ord_m0 259 30 37 11 2 0 :=
  (join (plain ⟨30, 37, 11, 2, 0, some 45, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 2, 46, some 114, 257285, [src_0], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 2, 115, none⟩ 30 257285 487000 15000 (by decide) (by decide) (by decide) L1RP2.rp_14 (by decide) (by decide) (by decide))))
theorem band3_a3 : Tail 2371 2428 book_ord_m0 259 30 37 11 3 0 :=
  (join (order2_small ⟨30, 37, 11, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 3, 28, some 29, 385928, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 30, some 35, 385928, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 36, some 83, 385928, [src_3], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 3, 84, some 130, 385928, [src_4], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 3, 131, none⟩ 30 385928 482000 20000 (by decide) (by decide) (by decide) L1RP2.rp_15 (by decide) (by decide) (by decide)))))))
theorem band3_a4 : Tail 2371 2428 book_ord_m0 259 30 37 11 4 0 :=
  (join (order2_small ⟨30, 37, 11, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 4, 22, some 38, 514571, [src_5], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 4, 39, some 152, 514571, [src_6], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 4, 153, none⟩ 30 514571 477000 25000 (by decide) (by decide) (by decide) L1RP2.rp_16 (by decide) (by decide) (by decide)))))
theorem band3_a5 : Tail 2371 2428 book_ord_m0 259 30 37 11 5 0 :=
  (join (order2_small ⟨30, 37, 11, 5, 0, some 18⟩ 18 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨30, 37, 11, 5, 19, some 120, 643214, [src_7], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨30, 37, 11, 5, 121, some 178, 643214, [src_8], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨30, 37, 11, 5, 179, none⟩ 30 643214 472000 30000 (by decide) (by decide) (by decide) L1RP3.rp_17 (by decide) (by decide) (by decide)))))
theorem band4_a1 : Tail 2371 2428 book_ord_m0 259 38 59 12 1 0 :=
  (join (plain ⟨38, 59, 12, 1, 0, some 66, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 1, 67, none⟩ 38 128642 492000 10000 (by decide) (by decide) (by decide) L1RP3.rp_18 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2371 2428 book_ord_m0 259 38 59 12 2 0 :=
  (join (plain ⟨38, 59, 12, 2, 0, some 43, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 44, some 63, 257285, [src_9], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 2, 64, some 70, 257285, [src_10], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 2, 71, none⟩ 38 257285 487000 15000 (by decide) (by decide) (by decide) L1RP3.rp_19 (by decide) (by decide) (by decide)))))
theorem band4_a3 : Tail 2371 2428 book_ord_m0 259 38 59 12 3 0 :=
  (join (order2_small ⟨38, 59, 12, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 3, 28, some 29, 385928, [src_1], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 30, some 34, 385928, [src_2], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 35, some 44, 385928, [src_11], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 45, some 54, 385928, [src_12], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 3, 55, some 72, 385928, [src_13, src_14], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 3, 73, none⟩ 38 385928 487000 15000 (by decide) (by decide) (by decide) L1RP3.rp_20 (by decide) (by decide) (by decide))))))))
theorem band4_a4 : Tail 2371 2428 book_ord_m0 259 38 59 12 4 0 :=
  (join (order2_small ⟨38, 59, 12, 4, 0, some 21⟩ 21 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨38, 59, 12, 4, 22, some 28, 514571, [src_5], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 29, some 36, 514571, [src_15], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 37, some 44, 514571, [src_16], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 45, some 50, 514571, [src_17], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 51, some 59, 514571, [src_18], .marked⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨38, 59, 12, 4, 60, some 76, 514571, [src_19, src_20], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨38, 59, 12, 4, 77, none⟩ 38 514571 482000 20000 (by decide) (by decide) (by decide) L1RP3.rp_21 (by decide) (by decide) (by decide)))))))))
theorem band5_a1 : Tail 2371 2428 book_ord_m0 259 60 259 15 1 0 :=
  (join (plain ⟨60, 259, 15, 1, 0, some 42, 128642, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 259, 15, 1, 43, none⟩ 60 128642 492000 10000 (by decide) (by decide) (by decide) L1RP3.rp_22 (by decide) (by decide) (by decide)))
theorem band5_a2 : Tail 2371 2428 book_ord_m0 259 60 259 15 2 0 :=
  (join (plain ⟨60, 259, 15, 2, 0, some 35, 257285, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 259, 15, 2, 36, some 42, 257285, [src_21], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 259, 15, 2, 43, none⟩ 60 257285 492000 10000 (by decide) (by decide) (by decide) L1RP3.rp_23 (by decide) (by decide) (by decide))))
theorem band5_a3 : Tail 2371 2428 book_ord_m0 259 60 259 15 3 0 :=
  (join (order2_small ⟨60, 259, 15, 3, 0, some 27⟩ 27 rfl (by decide) (by decide) (by decide) (by decide) (by decide +kernel)) (join (plain ⟨60, 259, 15, 3, 28, some 28, 385928, [src_22, src_23], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 259, 15, 3, 29, some 30, 385928, [src_24, src_25], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 259, 15, 3, 31, some 34, 385928, [src_26, src_27], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 259, 15, 3, 35, some 41, 385928, [src_28, src_11], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨60, 259, 15, 3, 42, some 42, 385928, [src_29], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect_le ⟨60, 259, 15, 3, 43, none⟩ 60 385928 492000 10000 (by decide) (by decide) (by decide) L1RP3.rp_24 (by decide) (by decide) (by decide))))))))
theorem catalogue : Koala6976.Band2351.OrdinaryComplete.Catalogue 2371 2428 book_ord_m0 259 := by
  intro b a ha hmax; fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact band0_a1
    · exact band0_a2
    · exact band0_a3
    · exact band0_a4
    · exact band0_a5
    · exact band0_a6
    · exact band0_a7
  · change a ≤ 7 at hmax; interval_cases a
    · exact band1_a1
    · exact band1_a2
    · exact band1_a3
    · exact band1_a4
    · exact band1_a5
    · exact band1_a6
    · exact band1_a7
  · change a ≤ 6 at hmax; interval_cases a
    · exact band2_a1
    · exact band2_a2
    · exact band2_a3
    · exact band2_a4
    · exact band2_a5
    · exact band2_a6
  · change a ≤ 5 at hmax; interval_cases a
    · exact band3_a1
    · exact band3_a2
    · exact band3_a3
    · exact band3_a4
    · exact band3_a5
  · change a ≤ 4 at hmax; interval_cases a
    · exact band4_a1
    · exact band4_a2
    · exact band4_a3
    · exact band4_a4
  · change a ≤ 3 at hmax; interval_cases a
    · exact band5_a1
    · exact band5_a2
    · exact band5_a3
end Book_ord_m0

end Koala6976.Band2351.OrdRoutes

end Merged_Band2351_OrdRoutes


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
    (lo : 2371 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274800650880719608 :=
  Koala6976.Band2351.OrdinaryComplete.count
    Koala6976.Band2351.OrdRoutes.Book_ord_m0.catalogue small_ord_m0 (by decide) F Crt P lo hi noPole res

end
end Koala6976.Band2351.OrdinaryClaim
