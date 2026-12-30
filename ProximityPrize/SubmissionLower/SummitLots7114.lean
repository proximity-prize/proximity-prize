import ProximityPrize.SubmissionLower.SummitLedger7114
import ProximityPrize.SubmissionLower.SummitWindow7114
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Auction.Peak
open Finset Iris71.Dual
def sale (i : Bin) : Scheme :=
  if i.lo = 0 then lots0 else
  if i.lo = 1250 then lots1 else
  if i.lo = 2602 then lots2 else
  if i.lo = 4072 then lots3 else
  if i.lo = 4832 then lots4 else
  if i.lo = 5067 then lots5 else
  if i.lo = 5190 then lots6 else
  if i.lo = 5294 then lots7 else
  if i.lo = 5408 then lots8 else
  if i.lo = 5504 then lots9 else
  if i.lo = 5544 then lots10 else
  if i.lo = 5591 then lots11 else
  if i.lo = 5640 then lots12 else
  if i.lo = 5693 then lots13 else
  if i.lo = 5738 then lots14 else
  if i.lo = 5788 then lots15 else
  if i.lo = 5830 then lots16 else
  if i.lo = 5878 then lots17 else
  if i.lo = 5936 then lots18 else
  if i.lo = 5997 then lots19 else
  if i.lo = 6066 then lots20 else
  if i.lo = 6137 then lots21 else
  if i.lo = 6216 then lots22 else
  if i.lo = 6270 then lots23 else
  if i.lo = 6297 then lots24 else
  if i.lo = 6313 then lots25 else
  if i.lo = 6323 then lots26 else
  if i.lo = 6331 then lots27 else
  if i.lo = 6351 then lots28 else
  if i.lo = 6369 then lots29 else
  if i.lo = 6375 then lots30 else
  if i.lo = 6379 then lots31 else
  if i.lo = 6394 then lots32 else
  if i.lo = 6404 then lots33 else
  if i.lo = 6409 then lots34 else
  if i.lo = 6415 then lots35 else
  if i.lo = 6424 then lots36 else
  if i.lo = 6463 then lots37 else
  if i.lo = 6554 then lots38 else
  if i.lo = 6658 then lots39 else
  if i.lo = 6769 then lots40 else
  if i.lo = 6883 then lots41 else
  if i.lo = 6999 then lots42 else
  if i.lo = 7115 then lots43 else
  if i.lo = 7240 then lots44 else
  if i.lo = 7293 then lots45 else
  if i.lo = 7351 then lots46 else
  if i.lo = 7411 then lots47 else
  if i.lo = 7443 then lots48 else
  if i.lo = 7478 then lots49 else
  if i.lo = 7507 then lots50 else
  if i.lo = 7519 then lots51 else
  if i.lo = 7529 then lots52 else
  if i.lo = 7537 then lots53 else
  if i.lo = 7549 then lots54 else
  if i.lo = 7645 then lots55 else
  if i.lo = 7800 then lots56 else
  if i.lo = 8100 then lots57 else
  lots58
theorem auctionOk : (bp0::peakLane).all
    (fun i => legal (sale i) i.hi (Settlement.peakCost i)) = true := by decide +kernel

theorem below {ι : Type*} {I : Finset ι} {r : ι → Entry} {z : ι → ℚ} {i j : Bin}
    (hi : i ∈ bp0::peakLane)
    (hf : (Settlement.mkFrame 11673472 15386 i j).safe (Settlement.peakCost i))
    (hq : (∑ a ∈ I, (r a).Q) ≤ rat 200 i.hi)
    (hgrid : ∀ a ∈ (sale i).lots, a.Full I (fun v => row (r v) (z v) a.slot))
    (hrow : ∀ a ∈ I, ∃ x : Quote, Applies x (r a) (z a) ∧ 10000000000000000 ≤ score x (sale i))
    {card : ℕ} (he : (card:ℚ)/Settlement.scale ≤
      (∑ a ∈ I, (r a).N)+(Settlement.mkFrame 11673472 15386 i j).bill) :
    card < 250220000000000000 := by
  have bound := settle (List.all_eq_true.mp auctionOk i hi) hgrid hrow hq
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hb⟩ := hf
  apply (Nat.cast_lt (α:=ℚ)).mp
  unfold budget at bound
  unfold Settlement.scale at he
  push_cast
  linarith only [he,bound,hb]
end Iris71.Certificate.Corridor.Auction.Peak
