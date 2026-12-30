import ProximityPrize.SubmissionLower.SummitLots7114
import ProximityPrize.SubmissionLower.SummitJourney7114
import ProximityPrize.SubmissionLower.SummitRoutes0
import ProximityPrize.SubmissionLower.SummitRoutes1
import ProximityPrize.SubmissionLower.SummitRoutes2
import ProximityPrize.SubmissionLower.SummitRoutes3
import ProximityPrize.SubmissionLower.SummitRoutes4
import ProximityPrize.SubmissionLower.SummitRoutes5
import ProximityPrize.SubmissionLower.SummitRoutes6
import ProximityPrize.SubmissionLower.SummitRoutes7
import ProximityPrize.SubmissionLower.SummitRoutes8
import ProximityPrize.SubmissionLower.SummitRoutes9
import ProximityPrize.SubmissionLower.SummitRoutes10
import ProximityPrize.SubmissionLower.SummitRoutes11
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Auction.Peak
open Iris71.Dual
def venue (i : Bin) : Concert :=
  if i.lo = 0 then cell0 else
  if i.lo = 1250 then cell1 else
  if i.lo = 2602 then cell2 else
  if i.lo = 4072 then cell3 else
  if i.lo = 4832 then cell4 else
  if i.lo = 5067 then cell5 else
  if i.lo = 5190 then cell6 else
  if i.lo = 5294 then cell7 else
  if i.lo = 5408 then cell8 else
  if i.lo = 5504 then cell9 else
  if i.lo = 5544 then cell10 else
  if i.lo = 5591 then cell11 else
  if i.lo = 5640 then cell12 else
  if i.lo = 5693 then cell13 else
  if i.lo = 5738 then cell14 else
  if i.lo = 5788 then cell15 else
  if i.lo = 5830 then cell16 else
  if i.lo = 5878 then cell17 else
  if i.lo = 5936 then cell18 else
  if i.lo = 5997 then cell19 else
  if i.lo = 6066 then cell20 else
  if i.lo = 6137 then cell21 else
  if i.lo = 6216 then cell22 else
  if i.lo = 6270 then cell23 else
  if i.lo = 6297 then cell24 else
  if i.lo = 6313 then cell25 else
  if i.lo = 6323 then cell26 else
  if i.lo = 6331 then cell27 else
  if i.lo = 6351 then cell28 else
  if i.lo = 6369 then cell29 else
  if i.lo = 6375 then cell30 else
  if i.lo = 6379 then cell31 else
  if i.lo = 6394 then cell32 else
  if i.lo = 6404 then cell33 else
  if i.lo = 6409 then cell34 else
  if i.lo = 6415 then cell35 else
  if i.lo = 6424 then cell36 else
  if i.lo = 6463 then cell37 else
  if i.lo = 6554 then cell38 else
  if i.lo = 6658 then cell39 else
  if i.lo = 6769 then cell40 else
  if i.lo = 6883 then cell41 else
  if i.lo = 6999 then cell42 else
  if i.lo = 7115 then cell43 else
  if i.lo = 7240 then cell44 else
  if i.lo = 7293 then cell45 else
  if i.lo = 7351 then cell46 else
  if i.lo = 7411 then cell47 else
  if i.lo = 7443 then cell48 else
  if i.lo = 7478 then cell49 else
  if i.lo = 7507 then cell50 else
  if i.lo = 7519 then cell51 else
  if i.lo = 7529 then cell52 else
  if i.lo = 7537 then cell53 else
  if i.lo = 7549 then cell54 else
  if i.lo = 7645 then cell55 else
  if i.lo = 7800 then cell56 else
  if i.lo = 8100 then cell57 else
  cell58

structure Ready (i : Bin) : Prop where
  good : Certified (venue i)
  sale_eq : (venue i).core.sheet.rate = sale i
  high : (venue i).core.sheet.law.hi = i.hi
  stop : (venue i).stop = i.stop

private theorem prepend_ready {i : Bin} {l : List Bin} (h : Ready i) (t : ∀ j ∈ l, Ready j) :
    ∀ j ∈ i::l, Ready j := by
  intro j hj
  rcases List.mem_cons.mp hj with hj|hj
  · exact hj.symm ▸ h
  exact t j hj

theorem all_ready : ∀ i ∈ bp0 :: peakLane, Ready i := by
  exact
    prepend_ready (i := bp0) ⟨seal0,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp1) ⟨seal1,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp2) ⟨seal2,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp3) ⟨seal3,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp4) ⟨seal4,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp5) ⟨seal5,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp6) ⟨seal6,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp7) ⟨seal7,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp8) ⟨seal8,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp9) ⟨seal9,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp10) ⟨seal10,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp11) ⟨seal11,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp12) ⟨seal12,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp13) ⟨seal13,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp14) ⟨seal14,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp15) ⟨seal15,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp16) ⟨seal16,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp17) ⟨seal17,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp18) ⟨seal18,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp19) ⟨seal19,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp20) ⟨seal20,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp21) ⟨seal21,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp22) ⟨seal22,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp23) ⟨seal23,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp24) ⟨seal24,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp25) ⟨seal25,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp26) ⟨seal26,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp27) ⟨seal27,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp28) ⟨seal28,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp29) ⟨seal29,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp30) ⟨seal30,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp31) ⟨seal31,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp32) ⟨seal32,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp33) ⟨seal33,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp34) ⟨seal34,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp35) ⟨seal35,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp36) ⟨seal36,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp37) ⟨seal37,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp38) ⟨seal38,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp39) ⟨seal39,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp40) ⟨seal40,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp41) ⟨seal41,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp42) ⟨seal42,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp43) ⟨seal43,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp44) ⟨seal44,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp45) ⟨seal45,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp46) ⟨seal46,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp47) ⟨seal47,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp48) ⟨seal48,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp49) ⟨seal49,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp50) ⟨seal50,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp51) ⟨seal51,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp52) ⟨seal52,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp53) ⟨seal53,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp54) ⟨seal54,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp55) ⟨seal55,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp56) ⟨seal56,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp57) ⟨seal57,rfl,rfl,rfl⟩ <|
    prepend_ready (i := bp58) ⟨seal58,rfl,rfl,rfl⟩ <|
    fun j hj => by simp at hj

theorem quotes {i : Bin} (hi : i ∈ bp0::peakLane) {e : Entry} {z : ℚ}
    (h : Classified (venue i) e z) :
    ∃ x : Quote, Applies x e z ∧ 10000000000000000 ≤ score x (sale i) := by
  rw [← (all_ready i hi).sale_eq]
  exact (all_ready i hi).good.award h
end Iris71.Certificate.Corridor.Auction.Peak
