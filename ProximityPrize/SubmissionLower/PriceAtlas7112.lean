import ProximityPrize.SubmissionLower.PriceLeaves0
import ProximityPrize.SubmissionLower.PriceLeaves1
import ProximityPrize.SubmissionLower.PriceLeaves6
import ProximityPrize.SubmissionLower.PriceLeaves7
import ProximityPrize.SubmissionLower.PriceLeaves12
import ProximityPrize.SubmissionLower.PriceLeaves13
import ProximityPrize.SubmissionLower.PriceLeaves18
import ProximityPrize.SubmissionLower.PriceLeaves19

set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction


def venue1 (b : Bin) : QuotePanel :=
  if b.lo = 0 then panel67 else
  if b.lo = 2500 then panel93 else
  if b.lo = 3700 then panel16 else
  if b.lo = 4500 then panel42 else
  if b.lo = 5000 then panel68 else
  if b.lo = 5400 then panel94 else
  if b.lo = 5700 then panel17 else
  if b.lo = 6000 then panel43 else
  if b.lo = 6300 then panel69 else
  if b.lo = 6600 then panel95 else
  if b.lo = 6900 then panel18 else
  if b.lo = 7200 then panel44 else
  if b.lo = 7500 then panel70 else
  panel67
def venue2 (b : Bin) : QuotePanel :=
  if b.lo = 0 then panel96 else
  if b.lo = 2500 then panel19 else
  if b.lo = 3700 then panel45 else
  if b.lo = 4500 then panel71 else
  if b.lo = 5000 then panel97 else
  if b.lo = 5400 then panel20 else
  if b.lo = 5700 then panel46 else
  if b.lo = 6000 then panel72 else
  if b.lo = 6300 then panel98 else
  if b.lo = 6600 then panel21 else
  if b.lo = 6900 then panel47 else
  panel96
def venue3 (b : Bin) : QuotePanel :=
  if b.lo = 0 then panel73 else
  if b.lo = 2500 then panel99 else
  if b.lo = 3700 then panel22 else
  if b.lo = 4500 then panel48 else
  if b.lo = 5000 then panel74 else
  if b.lo = 5400 then panel100 else
  if b.lo = 5700 then panel23 else
  if b.lo = 6000 then panel49 else
  if b.lo = 6300 then panel75 else
  if b.lo = 6600 then panel101 else
  if b.lo = 6900 then panel24 else
  if b.lo = 7200 then panel50 else
  if b.lo = 7500 then panel76 else
  panel73
def venue4 (_ : Bin) : QuotePanel := panel102

def venue (k : ℕ) := match k with
  | 0 => venue1
  | 1 => venue1
  | 2 => venue2
  | 3 => venue3
  | _ => venue4

structure Quoted (k : ℕ) (i : Bin) : Prop where
  ceiling : (venue k i).sheet.law.hi = i.hi
  sheet : (venue k i).sheet.rate = fees k i
  stop : (venue k i).stop = i.stop
  verified : Verified (venue k i)

theorem joinQuoted {k : ℕ} {l : List Bin} {i : Bin}
    (h : Quoted k i) (ht : ∀ j ∈ l, Quoted k j) :
    ∀ j ∈ i::l, Quoted k j := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl|h'
  · exact h
  exact ht j h'
set_option maxRecDepth 50000
set_option maxHeartbeats 40000000
theorem approved0 : ∀ i ∈ Settlement.lane 0, Quoted 0 i :=
  fun _ h => by simp [Settlement.lane] at h
theorem approved1 : ∀ i ∈ Settlement.lane 1, Quoted 1 i :=
  joinQuoted (k:=1) (i:=b1_0) ⟨rfl,rfl,rfl,validPanel67⟩ <|
  joinQuoted (k:=1) (i:=b1_1) ⟨rfl,rfl,rfl,validPanel93⟩ <|
  joinQuoted (k:=1) (i:=b1_2) ⟨rfl,rfl,rfl,validPanel16⟩ <|
  joinQuoted (k:=1) (i:=b1_3) ⟨rfl,rfl,rfl,validPanel42⟩ <|
  joinQuoted (k:=1) (i:=b1_4) ⟨rfl,rfl,rfl,validPanel68⟩ <|
  joinQuoted (k:=1) (i:=b1_5) ⟨rfl,rfl,rfl,validPanel94⟩ <|
  joinQuoted (k:=1) (i:=b1_6) ⟨rfl,rfl,rfl,validPanel17⟩ <|
  joinQuoted (k:=1) (i:=b1_7) ⟨rfl,rfl,rfl,validPanel43⟩ <|
  joinQuoted (k:=1) (i:=b1_8) ⟨rfl,rfl,rfl,validPanel69⟩ <|
  joinQuoted (k:=1) (i:=b1_9) ⟨rfl,rfl,rfl,validPanel95⟩ <|
  joinQuoted (k:=1) (i:=b1_10) ⟨rfl,rfl,rfl,validPanel18⟩ <|
  joinQuoted (k:=1) (i:=b1_11) ⟨rfl,rfl,rfl,validPanel44⟩ <|
  joinQuoted (k:=1) (i:=b1_12) ⟨rfl,rfl,rfl,validPanel70⟩ <|
  (by simp)
theorem approved2 : ∀ i ∈ Settlement.lane 2, Quoted 2 i :=
  joinQuoted (k:=2) (i:=b2_0) ⟨rfl,rfl,rfl,validPanel96⟩ <|
  joinQuoted (k:=2) (i:=b2_1) ⟨rfl,rfl,rfl,validPanel19⟩ <|
  joinQuoted (k:=2) (i:=b2_2) ⟨rfl,rfl,rfl,validPanel45⟩ <|
  joinQuoted (k:=2) (i:=b2_3) ⟨rfl,rfl,rfl,validPanel71⟩ <|
  joinQuoted (k:=2) (i:=b2_4) ⟨rfl,rfl,rfl,validPanel97⟩ <|
  joinQuoted (k:=2) (i:=b2_5) ⟨rfl,rfl,rfl,validPanel20⟩ <|
  joinQuoted (k:=2) (i:=b2_6) ⟨rfl,rfl,rfl,validPanel46⟩ <|
  joinQuoted (k:=2) (i:=b2_7) ⟨rfl,rfl,rfl,validPanel72⟩ <|
  joinQuoted (k:=2) (i:=b2_8) ⟨rfl,rfl,rfl,validPanel98⟩ <|
  joinQuoted (k:=2) (i:=b2_9) ⟨rfl,rfl,rfl,validPanel21⟩ <|
  joinQuoted (k:=2) (i:=b2_10) ⟨rfl,rfl,rfl,validPanel47⟩ <|
  (by simp)
theorem approved3 : ∀ i ∈ Settlement.lane 3, Quoted 3 i :=
  joinQuoted (k:=3) (i:=b3_0) ⟨rfl,rfl,rfl,validPanel73⟩ <|
  joinQuoted (k:=3) (i:=b3_1) ⟨rfl,rfl,rfl,validPanel99⟩ <|
  joinQuoted (k:=3) (i:=b3_2) ⟨rfl,rfl,rfl,validPanel22⟩ <|
  joinQuoted (k:=3) (i:=b3_3) ⟨rfl,rfl,rfl,validPanel48⟩ <|
  joinQuoted (k:=3) (i:=b3_4) ⟨rfl,rfl,rfl,validPanel74⟩ <|
  joinQuoted (k:=3) (i:=b3_5) ⟨rfl,rfl,rfl,validPanel100⟩ <|
  joinQuoted (k:=3) (i:=b3_6) ⟨rfl,rfl,rfl,validPanel23⟩ <|
  joinQuoted (k:=3) (i:=b3_7) ⟨rfl,rfl,rfl,validPanel49⟩ <|
  joinQuoted (k:=3) (i:=b3_8) ⟨rfl,rfl,rfl,validPanel75⟩ <|
  joinQuoted (k:=3) (i:=b3_9) ⟨rfl,rfl,rfl,validPanel101⟩ <|
  joinQuoted (k:=3) (i:=b3_10) ⟨rfl,rfl,rfl,validPanel24⟩ <|
  joinQuoted (k:=3) (i:=b3_11) ⟨rfl,rfl,rfl,validPanel50⟩ <|
  joinQuoted (k:=3) (i:=b3_12) ⟨rfl,rfl,rfl,validPanel76⟩ <|
  (by simp)
theorem approved4 : ∀ i ∈ Settlement.lane 4, Quoted 4 i :=
  joinQuoted (k:=4) (i:=b4_0) ⟨rfl,rfl,rfl,validPanel102⟩ <|
  (by simp [lane4])
end Iris71.Certificate.Corridor.Auction
