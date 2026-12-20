import ProximityPrize.SubmissionLower.Anchor25QCertTypes
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup8
import ProximityPrize.SubmissionLower.AnchorRankGroup22
import ProximityPrize.SubmissionLower.AnchorRankGroup28

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.BranchAnchorD4

structure Piece where
  large : Bool
  L : Nat
  s : Nat
  c : Nat
  lo : Nat
  hi : Nat
  betaOne : Nat
  betaMax : Nat

inductive Pricing where
  | first | second | aux | auxLinear

def bank (piece : Piece) : BankSpec :=
  let saved := getBank (if piece.large then 32 else 27)
  { saved with L := piece.L }

def agreement : Nat := 179147
def mLo : Nat := 2601
def mHi : Nat := 3747
def hMax : Nat := 4490000

def ranks (piece : Piece) : (BTree Nat × BTree Nat) × (BTree Nat × BTree Nat) :=
  if piece.large then
    ((baseRank_298_137, tailRank_298_137), (baseRank_296_136, tailRank_296_136))
  else
    ((baseRank_280_134, tailRank_280_134), (baseRank_278_133, tailRank_278_133))

def stats (piece : Piece) : (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) :=
  if piece.large then
    ((20299248, 12188113011, 3933024610, 8750890181979),
     (19961585, 11935880866, 3841737012, 8536473009890))
  else
    ((17165925, 9785973015, 3132789705, 6677556593085),
     (16864168, 9572132081, 3055905644, 6504926110269))

theorem ranks_eq (piece : Piece) :
    ranks piece =
      (buildWUTables (bank piece).w (bank piece).u,
       buildWUTables ((bank piece).w - 2) ((bank piece).u - 1)) := by
  cases piece with
  | mk large L s c lo hi betaOne betaMax =>
    cases large <;>
      simp [ranks, bank, getBank, rank_eq_298_137, rank_eq_296_136,
        rank_eq_280_134, rank_eq_278_133]

theorem stats_eq (piece : Piece) :
    stats piece =
      (statsWU (bank piece).D (bank piece).w (bank piece).u,
       statsWU ((bank piece).D - 4) ((bank piece).w - 2) ((bank piece).u - 1)) := by
  cases piece with
  | mk large L s c lo hi betaOne betaMax =>
    cases large <;>
      simp [stats, bank, getBank, groupStats_1056_298_137, groupStats_1052_296_136,
        groupStats_1004_280_134, groupStats_1000_278_133]

def weight (piece : Piece) (x : Nat) : Nat := piece.s * agreement - piece.c * x

def numerator (piece : Piece) (a x : Nat) : Int :=
  let bk := bank piece
  let (yR, yN, yI, yJ) := (stats piece).1
  let (pR, pN, pI, _) := (stats piece).2
  let fee1 : Int := bk.D * ((bk.L : Int) * yR - yN) -
    ((bk.D - 4 : Nat) : Int) * (((bk.L - 6 : Nat) : Int) * pR - pN)
  let fee2 : Int := yJ - ((bk.A + 1 - aMax7014 : Nat) : Int) * pR
  let W := weight piece x
  let loss := cofactorLossSum bk.L mLo (bk.D-4) (bk.w-2) (bk.u-1) 4 2 W x
  ((bk.A + 1 : Nat) : Int) * ((W : Int) * yR - b7014 * yN + yI) -
    ((bk.A + 1 - a : Nat) : Int) * (pR * ((W : Int) - x + 3 * mHi) -
      b7014 * pN + pI + loss) -
    mHi * max 0 (max fee1 fee2)

def priceShift (kind : Pricing) : Nat :=
  (match kind with
  | .first => 2
  | .second => 3
  | .aux | .auxLinear => 1) * b7014 + mLo - 2

def rankCost (piece : Piece) (a v : Nat) : Int :=
  let bk := bank piece
  let ((yB,yT),(pB,pT)) := ranks piece
  evalFv yB yT pB pT bk.D bk.w bk.A (bk.D-4) (bk.w-2) piece.s piece.c a v

def insideOrder (kind : Pricing) (v : Nat) : Nat :=
  match kind with
  | .first => max (v-2) (min 2 (v-1))
  | .second => max (v-3) (min 2 (v-2))
  | .aux | .auxLinear => v-1

def outsideOrder (kind : Pricing) (v : Nat) : Nat :=
  match kind with
  | .first => 0
  | .second => insideOrder kind v - 1
  | .aux => if v ≥ 3 then 1 else 0
  | .auxLinear => v - 2

def adjustedMax (piece : Piece) (beta a : Nat) (loss : Nat → Nat) : Int :=
  (List.range 7).foldl (fun upper v =>
    max upper (rankCost piece a v - (beta : Int) * loss v))
    (rankCost piece a 0 - (beta : Int) * loss 0)

def price (kind : Pricing) (piece : Piece) (beta a x : Nat) : Int :=
  (agreement : Int) * adjustedMax piece beta a (insideOrder kind) +
    ((n7014 - agreement : Nat) : Int) * adjustedMax piece beta a (outsideOrder kind) +
    (beta : Int) * ((x - priceShift kind : Nat) : Int)

def margin (kind : Pricing) (piece : Piece) (beta a x : Nat) : Int :=
  numerator piece a x - price kind piece beta a x

def checkAtHeight (heightMax : Nat) (kind : Pricing) (row : Piece) : Bool :=
  let bk := bank row
  let (D,w,u,A) := tierBankHi 4 2 1
  decide (bk.D ≤ D ∧ bk.w ≤ w ∧ bk.u ≤ u ∧ bk.A ≤ A ∧
    4 ≤ bk.D ∧ 2 ≤ bk.w ∧ 1 ≤ bk.u ∧ bk.w ≤ bk.D ∧ bk.w-2 ≤ bk.D-4 ∧
    398 ≤ bk.A ∧ bk.D ≤ bk.A ∧ bk.D + bk.w ≤ bk.L ∧ row.s < 1024 ∧
    row.lo ≤ row.hi ∧ 0 < weight row row.hi ∧ weight row row.lo + bk.L*mHi+heightMax < p7014) &&
    decide (0 < margin kind row row.betaOne 1 row.lo ∧
      0 < margin kind row row.betaOne 1 row.hi ∧
      0 < margin kind row row.betaMax 398 row.lo ∧
      0 < margin kind row row.betaMax 398 row.hi)

def check : Pricing → Piece → Bool := checkAtHeight hMax

def coverAtHeight (heightMax : Nat) (kind : Pricing) (expected final : Nat) : List Piece → Bool
  | [] => expected == final + 1
  | row :: rows =>
    row.lo == expected && checkAtHeight heightMax kind row &&
      coverAtHeight heightMax kind (row.hi + 1) final rows

def cover : Pricing → Nat → Nat → List Piece → Bool := coverAtHeight hMax

theorem coverAtHeight_has_checked {heightMax : Nat} {kind : Pricing}
    {rows : List Piece} {lo hi x : Nat}
    (hCover : coverAtHeight heightMax kind lo hi rows = true) (hxlo : lo ≤ x) (hxhi : x ≤ hi) :
    ∃ row ∈ rows, checkAtHeight heightMax kind row = true ∧ row.lo ≤ x ∧ x ≤ row.hi := by
  induction rows generalizing lo with
  | nil =>
    simp [coverAtHeight] at hCover
    omega
  | cons row rows ih =>
    simp only [coverAtHeight, Bool.and_eq_true, beq_iff_eq] at hCover
    obtain ⟨⟨hStart,hCheck⟩,hTail⟩ := hCover
    by_cases hx : x ≤ row.hi
    · exact ⟨row, by simp, hCheck, hStart ▸ hxlo, hx⟩
    · obtain ⟨w,hw,hwcheck,hlo,hhi⟩ := ih hTail (by omega)
      exact ⟨w, by simp [hw], hwcheck, hlo, hhi⟩

theorem cover_has_checked {kind : Pricing} {rows : List Piece} {lo hi x : Nat}
    (hCover : cover kind lo hi rows = true) (hxlo : lo ≤ x) (hxhi : x ≤ hi) :
    ∃ row ∈ rows, check kind row = true ∧ row.lo ≤ x ∧ x ≤ row.hi :=
  coverAtHeight_has_checked hCover hxlo hxhi

def fRows : List Piece := [
  ⟨false, 2963, 895, 53, 573715, 622959, 8752158991711, 8352775853055⟩,
  ⟨false, 2963, 895, 53, 622960, 632808, 5660895705975, 5299361672391⟩,
  ⟨false, 2963, 895, 53, 632809, 642657, 0, 0⟩,
  ⟨false, 3198, 895, 53, 642658, 652507, 0, 0⟩]

theorem fRows_checked : cover .first 573715 652507 fRows = true := by decide +kernel

def aTail : List Piece := [
  ⟨false, 2963, 895, 53, 583564, 593412, 138825482995, 0⟩,
  ⟨false, 2963, 895, 53, 593413, 622959, 138825482995, 0⟩,
  ⟨false, 2963, 895, 53, 622960, 642657, 138825482995, 0⟩,
  ⟨false, 3198, 895, 53, 642658, 652507, 138825482995, 0⟩]

theorem aTail_checked : cover .aux 583564 652507 aTail = true := by decide +kernel

theorem aFirst_checked :
    check .aux ⟨true, 1901, 940, 56, 573715, 573715, 11814392225442, 11490102807599⟩ = true :=
  by decide +kernel

def fTwoRows : List Piece :=
  ⟨false, 2963, 897, 52, 573715, 583563, 7622333371900, 7267494413012⟩ :: aTail

def aLinearRows : List Piece :=
  ⟨false, 2963, 897, 52, 573715, 583563, 7622333371900, 7267494413012⟩ :: aTail

theorem fTwoRows_checked : cover .second 573715 652507 fTwoRows = true := by decide +kernel

theorem aLinearRows_checked : cover .auxLinear 573715 652507 aLinearRows = true := by decide +kernel

theorem fPrefix_checked :
    cover .first 528029 573714
      [⟨true, 1901, 940, 56, 528029, 573714, 11970801698334, 11490102807599⟩] = true :=
  by decide +kernel

theorem aPrefix_checked :
    cover .aux 528029 573714
      [⟨true, 1901, 940, 56, 528029, 573714, 11814392225442, 11490102807599⟩] = true :=
  by decide +kernel

theorem wider_height_checks :
    coverAtHeight 4550000 .first 528029 573714
        [⟨true, 1901, 940, 56, 528029, 573714, 11970801698334, 11490102807599⟩] &&
      coverAtHeight 4550000 .aux 528029 573714
        [⟨true, 1901, 940, 56, 528029, 573714, 11814392225442, 11490102807599⟩] &&
      coverAtHeight 4550000 .first 573715 652507 fRows &&
      coverAtHeight 4550000 .second 573715 652507 fTwoRows &&
      coverAtHeight 4550000 .auxLinear 573715 652507 aLinearRows = true :=
  by decide +kernel

#print axioms fRows_checked
#print axioms aTail_checked
#print axioms aFirst_checked
#print axioms fTwoRows_checked
#print axioms aLinearRows_checked
#print axioms fPrefix_checked
#print axioms aPrefix_checked
#print axioms cover_has_checked
#print axioms wider_height_checks

end Koala7000.Anchor25QCert.BranchAnchorD4
