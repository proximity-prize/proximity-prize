import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes40
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows3_46e7a73e92f09c2b
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows0_7a19f2008429325f

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.PairReceipts280
section Z6969Source2877
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows5600 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨55,55,10,3,37,some 37,6,some 6,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,37,some 37,7,some 7,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,37,some 37,8,some 8,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,37,some 37,9,some 9,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1830]⟩,2,surfaceIntersection⟩,
  ⟨⟨55,55,10,3,37,some 37,10,some 10,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩]
private theorem paid5600 : EarlyJoinStockPairs.checked rows5600 = true := by decide +kernel
theorem route5600 (i : Fin 5) : (rows5600.get i).Done :=
  EarlyJoinStockPairs.doneAt paid5600 i

def cell5605:EarlyJoinPairCell.Row:=⟨55,55,10,3,37,some 37,11,some 11,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1832]⟩
theorem check5605:EarlyJoinThreeRule.check cell5605 (2:Fin 18)=true:=by decide +kernel
def cell5606:EarlyJoinPairCell.Row:=⟨55,55,10,3,37,some 37,12,some 12,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1833]⟩
theorem check5606:EarlyJoinThreeRule.check cell5606 (2:Fin 18)=true:=by decide +kernel
def cell5607:EarlyJoinPairCell.Row:=⟨55,55,10,3,37,some 37,13,some 13,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1834]⟩
theorem check5607:EarlyJoinThreeRule.check cell5607 (2:Fin 18)=true:=by decide +kernel
def cell5608:EarlyJoinPairCell.Row:=⟨55,55,10,3,37,some 37,14,some 14,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1835]⟩
theorem check5608:EarlyJoinThreeRule.check cell5608 (2:Fin 18)=true:=by decide +kernel
def cell5609:EarlyJoinPairCell.Row:=⟨55,55,10,3,37,some 37,15,some 15,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1836]⟩
theorem check5609:EarlyJoinThreeRule.check cell5609 (2:Fin 18)=true:=by decide +kernel
def cell5610:EarlyJoinPairCell.Row:=⟨55,55,10,3,37,some 37,16,some 16,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1837]⟩
theorem check5610:EarlyJoinThreeRule.check cell5610 (2:Fin 18)=true:=by decide +kernel
def cell5611:EarlyJoinPairCell.Row:=⟨55,55,10,3,37,some 37,17,some 17,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1838]⟩
theorem check5611:EarlyJoinThreeRule.check cell5611 (2:Fin 18)=true:=by decide +kernel
def cell5612:EarlyJoinPairCell.Row:=⟨55,55,10,3,37,some 37,18,some 18,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1839]⟩
theorem check5612:EarlyJoinThreeRule.check cell5612 (2:Fin 18)=true:=by decide +kernel
def cell5613:EarlyJoinPairCell.Row:=⟨55,55,10,3,37,some 37,19,some 19,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1840]⟩
theorem check5613:EarlyJoinThreeRule.check cell5613 (2:Fin 18)=true:=by decide +kernel
def cell5614:EarlyJoinPairCell.Row:=⟨55,55,10,3,37,some 37,20,some 20,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1841]⟩
theorem check5614:EarlyJoinThreeRule.check cell5614 (2:Fin 18)=true:=by decide +kernel
def cell5615:EarlyJoinPairCell.Row:=⟨55,55,10,3,37,some 37,21,some 21,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1842]⟩
theorem check5615:EarlyJoinThreeRule.check cell5615 (2:Fin 18)=true:=by decide +kernel
def cell5616:EarlyJoinPairCell.Row:=⟨55,55,10,3,37,some 37,22,some 22,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1843]⟩
theorem check5616:EarlyJoinThreeRule.check cell5616 (2:Fin 18)=true:=by decide +kernel
def cell5617:EarlyJoinPairCell.Row:=⟨55,55,10,3,37,some 37,23,some 23,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1844]⟩
theorem check5617:EarlyJoinThreeRule.check cell5617 (2:Fin 18)=true:=by decide +kernel
def cell5618:EarlyJoinPairCell.Row:=⟨55,55,10,3,37,some 37,24,some 24,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1845]⟩
theorem check5618:EarlyJoinThreeRule.check cell5618 (2:Fin 18)=true:=by decide +kernel
def cell5619:EarlyJoinPairCell.Row:=⟨55,55,10,3,37,some 37,25,some 25,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1845,EarlyJoinAxisChoices.test1846]⟩
theorem check5619:EarlyJoinThreeRule.check cell5619 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2877

-- Source: Research6969.PairReceipts281
section Z6969Source2878
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5620:EarlyJoinPairCell.Row:=⟨55,55,10,3,37,some 37,26,some 26,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1847]⟩
theorem check5620:EarlyJoinThreeRule.check cell5620 (2:Fin 18)=true:=by decide +kernel
def cell5621:EarlyJoinPairCell.Row:=⟨55,55,10,3,37,some 37,27,some 27,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848]⟩
theorem check5621:EarlyJoinThreeRule.check cell5621 (2:Fin 18)=true:=by decide +kernel
def cell5622:EarlyJoinPairCell.Row:=⟨55,55,10,3,37,some 37,28,some 28,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1849]⟩
theorem check5622:EarlyJoinThreeRule.check cell5622 (2:Fin 18)=true:=by decide +kernel
def cell5623:EarlyJoinPairCell.Row:=⟨55,55,10,3,37,some 37,29,some 29,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1849]⟩
theorem check5623:EarlyJoinThreeRule.check cell5623 (2:Fin 18)=true:=by decide +kernel
def cell5624:EarlyJoinPairCell.Row:=⟨55,55,10,3,37,some 37,30,some 30,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1851]⟩
theorem check5624:EarlyJoinThreeRule.check cell5624 (2:Fin 18)=true:=by decide +kernel
def cell5625:EarlyJoinPairCell.Row:=⟨55,55,10,3,37,some 37,31,some 31,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1852]⟩
theorem check5625:EarlyJoinThreeRule.check cell5625 (2:Fin 18)=true:=by decide +kernel
def cell5626:EarlyJoinPairCell.Row:=⟨55,55,10,3,37,some 37,32,some 32,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1853]⟩
theorem check5626:EarlyJoinThreeRule.check cell5626 (2:Fin 18)=true:=by decide +kernel
def cell5627:EarlyJoinPairCell.Row:=⟨55,55,10,3,37,some 37,33,some 33,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854]⟩
theorem check5627:EarlyJoinThreeRule.check cell5627 (2:Fin 18)=true:=by decide +kernel
def cell5628:EarlyJoinPairCell.Row:=⟨55,55,10,3,37,some 37,34,some 34,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1855]⟩
theorem check5628:EarlyJoinThreeRule.check cell5628 (2:Fin 18)=true:=by decide +kernel
def cell5629:EarlyJoinPairCell.Row:=⟨55,55,10,3,37,some 37,35,some 35,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1856]⟩
theorem check5629:EarlyJoinThreeRule.check cell5629 (2:Fin 18)=true:=by decide +kernel
def cell5630:EarlyJoinPairCell.Row:=⟨55,55,10,3,37,some 37,36,some 36,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1857]⟩
theorem check5630:EarlyJoinThreeRule.check cell5630 (2:Fin 18)=true:=by decide +kernel
def cell5631:EarlyJoinPairCell.Row:=⟨55,55,10,3,37,some 37,37,some 37,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1857,EarlyJoinAxisChoices.test1858]⟩
theorem check5631:EarlyJoinThreeRule.check cell5631 (2:Fin 18)=true:=by decide +kernel
private def rows5632 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨56,56,10,3,37,some 37,0,some 0,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,37,some 37,1,some 1,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,37,some 37,2,some 2,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,37,some 37,3,some 3,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,37,some 37,4,some 4,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,37,some 37,5,some 5,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,37,some 37,6,some 6,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,37,some 37,7,some 7,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩]
private theorem paid5632 : EarlyJoinStockPairs.checked rows5632 = true := by decide +kernel
theorem route5632 (i : Fin 8) : (rows5632.get i).Done :=
  EarlyJoinStockPairs.doneAt paid5632 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2878

-- Source: Research6969.PairReceipts282
section Z6969Source2879
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows5640 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨56,56,10,3,37,some 37,8,some 8,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,37,some 37,9,some 9,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1830]⟩,2,surfaceIntersection⟩,
  ⟨⟨56,56,10,3,37,some 37,10,some 10,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,37,some 37,11,some 11,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩]
private theorem paid5640 : EarlyJoinStockPairs.checked rows5640 = true := by decide +kernel
theorem route5640 (i : Fin 4) : (rows5640.get i).Done :=
  EarlyJoinStockPairs.doneAt paid5640 i

def cell5644:EarlyJoinPairCell.Row:=⟨56,56,10,3,37,some 37,12,some 12,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1833]⟩
theorem check5644:EarlyJoinThreeRule.check cell5644 (2:Fin 18)=true:=by decide +kernel
def cell5645:EarlyJoinPairCell.Row:=⟨56,56,10,3,37,some 37,13,some 13,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1834]⟩
theorem check5645:EarlyJoinThreeRule.check cell5645 (2:Fin 18)=true:=by decide +kernel
def cell5646:EarlyJoinPairCell.Row:=⟨56,56,10,3,37,some 37,14,some 14,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1835]⟩
theorem check5646:EarlyJoinThreeRule.check cell5646 (2:Fin 18)=true:=by decide +kernel
def cell5647:EarlyJoinPairCell.Row:=⟨56,56,10,3,37,some 37,15,some 15,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1836]⟩
theorem check5647:EarlyJoinThreeRule.check cell5647 (2:Fin 18)=true:=by decide +kernel
def cell5648:EarlyJoinPairCell.Row:=⟨56,56,10,3,37,some 37,16,some 16,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1837]⟩
theorem check5648:EarlyJoinThreeRule.check cell5648 (2:Fin 18)=true:=by decide +kernel
def cell5649:EarlyJoinPairCell.Row:=⟨56,56,10,3,37,some 37,17,some 17,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1838]⟩
theorem check5649:EarlyJoinThreeRule.check cell5649 (2:Fin 18)=true:=by decide +kernel
def cell5650:EarlyJoinPairCell.Row:=⟨56,56,10,3,37,some 37,18,some 18,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1839]⟩
theorem check5650:EarlyJoinThreeRule.check cell5650 (2:Fin 18)=true:=by decide +kernel
def cell5651:EarlyJoinPairCell.Row:=⟨56,56,10,3,37,some 37,19,some 19,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1840]⟩
theorem check5651:EarlyJoinThreeRule.check cell5651 (2:Fin 18)=true:=by decide +kernel
def cell5652:EarlyJoinPairCell.Row:=⟨56,56,10,3,37,some 37,20,some 20,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1841]⟩
theorem check5652:EarlyJoinThreeRule.check cell5652 (2:Fin 18)=true:=by decide +kernel
def cell5653:EarlyJoinPairCell.Row:=⟨56,56,10,3,37,some 37,21,some 21,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1842]⟩
theorem check5653:EarlyJoinThreeRule.check cell5653 (2:Fin 18)=true:=by decide +kernel
def cell5654:EarlyJoinPairCell.Row:=⟨56,56,10,3,37,some 37,22,some 22,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1843]⟩
theorem check5654:EarlyJoinThreeRule.check cell5654 (2:Fin 18)=true:=by decide +kernel
def cell5655:EarlyJoinPairCell.Row:=⟨56,56,10,3,37,some 37,23,some 23,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1844]⟩
theorem check5655:EarlyJoinThreeRule.check cell5655 (2:Fin 18)=true:=by decide +kernel
def cell5656:EarlyJoinPairCell.Row:=⟨56,56,10,3,37,some 37,24,some 24,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1845]⟩
theorem check5656:EarlyJoinThreeRule.check cell5656 (2:Fin 18)=true:=by decide +kernel
def cell5657:EarlyJoinPairCell.Row:=⟨56,56,10,3,37,some 37,25,some 25,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1845,EarlyJoinAxisChoices.test1846]⟩
theorem check5657:EarlyJoinThreeRule.check cell5657 (2:Fin 18)=true:=by decide +kernel
def cell5658:EarlyJoinPairCell.Row:=⟨56,56,10,3,37,some 37,26,some 26,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1847]⟩
theorem check5658:EarlyJoinThreeRule.check cell5658 (2:Fin 18)=true:=by decide +kernel
def cell5659:EarlyJoinPairCell.Row:=⟨56,56,10,3,37,some 37,27,some 27,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848]⟩
theorem check5659:EarlyJoinThreeRule.check cell5659 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2879

-- Source: Research6969.PairReceipts283
section Z6969Source2880
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5660:EarlyJoinPairCell.Row:=⟨56,56,10,3,37,some 37,28,some 28,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1849]⟩
theorem check5660:EarlyJoinThreeRule.check cell5660 (2:Fin 18)=true:=by decide +kernel
def cell5661:EarlyJoinPairCell.Row:=⟨56,56,10,3,37,some 37,29,some 29,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1849]⟩
theorem check5661:EarlyJoinThreeRule.check cell5661 (2:Fin 18)=true:=by decide +kernel
def cell5662:EarlyJoinPairCell.Row:=⟨56,56,10,3,37,some 37,30,some 30,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1851]⟩
theorem check5662:EarlyJoinThreeRule.check cell5662 (2:Fin 18)=true:=by decide +kernel
def cell5663:EarlyJoinPairCell.Row:=⟨56,56,10,3,37,some 37,31,some 31,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1852]⟩
theorem check5663:EarlyJoinThreeRule.check cell5663 (2:Fin 18)=true:=by decide +kernel
def cell5664:EarlyJoinPairCell.Row:=⟨56,56,10,3,37,some 37,32,some 32,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1853]⟩
theorem check5664:EarlyJoinThreeRule.check cell5664 (2:Fin 18)=true:=by decide +kernel
def cell5665:EarlyJoinPairCell.Row:=⟨56,56,10,3,37,some 37,33,some 33,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854]⟩
theorem check5665:EarlyJoinThreeRule.check cell5665 (2:Fin 18)=true:=by decide +kernel
def cell5666:EarlyJoinPairCell.Row:=⟨56,56,10,3,37,some 37,34,some 34,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1855]⟩
theorem check5666:EarlyJoinThreeRule.check cell5666 (2:Fin 18)=true:=by decide +kernel
def cell5667:EarlyJoinPairCell.Row:=⟨56,56,10,3,37,some 37,35,some 35,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1856]⟩
theorem check5667:EarlyJoinThreeRule.check cell5667 (2:Fin 18)=true:=by decide +kernel
def cell5668:EarlyJoinPairCell.Row:=⟨56,56,10,3,37,some 37,36,some 36,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1857]⟩
theorem check5668:EarlyJoinThreeRule.check cell5668 (2:Fin 18)=true:=by decide +kernel
def cell5669:EarlyJoinPairCell.Row:=⟨56,56,10,3,37,some 37,37,some 37,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1857,EarlyJoinAxisChoices.test1858]⟩
theorem check5669:EarlyJoinThreeRule.check cell5669 (2:Fin 18)=true:=by decide +kernel
private def rows5670 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨57,57,10,3,37,some 37,0,some 0,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,37,some 37,1,some 1,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,37,some 37,2,some 2,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,37,some 37,3,some 3,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,37,some 37,4,some 4,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,37,some 37,5,some 5,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,37,some 37,6,some 6,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,37,some 37,7,some 7,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,37,some 37,8,some 8,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,37,some 37,9,some 9,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1830]⟩,2,surfaceIntersection⟩]
private theorem paid5670 : EarlyJoinStockPairs.checked rows5670 = true := by decide +kernel
theorem route5670 (i : Fin 10) : (rows5670.get i).Done :=
  EarlyJoinStockPairs.doneAt paid5670 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2880

-- Source: Research6969.PairReceipts284
section Z6969Source2881
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows5680 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨57,57,10,3,37,some 37,10,some 10,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,37,some 37,11,some 11,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩]
private theorem paid5680 : EarlyJoinStockPairs.checked rows5680 = true := by decide +kernel
theorem route5680 (i : Fin 2) : (rows5680.get i).Done :=
  EarlyJoinStockPairs.doneAt paid5680 i

def cell5682:EarlyJoinPairCell.Row:=⟨57,57,10,3,37,some 37,12,some 12,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1833]⟩
theorem check5682:EarlyJoinThreeRule.check cell5682 (2:Fin 18)=true:=by decide +kernel
def cell5683:EarlyJoinPairCell.Row:=⟨57,57,10,3,37,some 37,13,some 13,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1834]⟩
theorem check5683:EarlyJoinThreeRule.check cell5683 (2:Fin 18)=true:=by decide +kernel
def cell5684:EarlyJoinPairCell.Row:=⟨57,57,10,3,37,some 37,14,some 14,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1835]⟩
theorem check5684:EarlyJoinThreeRule.check cell5684 (2:Fin 18)=true:=by decide +kernel
def cell5685:EarlyJoinPairCell.Row:=⟨57,57,10,3,37,some 37,15,some 15,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1836]⟩
theorem check5685:EarlyJoinThreeRule.check cell5685 (2:Fin 18)=true:=by decide +kernel
def cell5686:EarlyJoinPairCell.Row:=⟨57,57,10,3,37,some 37,16,some 16,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1837]⟩
theorem check5686:EarlyJoinThreeRule.check cell5686 (2:Fin 18)=true:=by decide +kernel
def cell5687:EarlyJoinPairCell.Row:=⟨57,57,10,3,37,some 37,17,some 17,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1838]⟩
theorem check5687:EarlyJoinThreeRule.check cell5687 (2:Fin 18)=true:=by decide +kernel
def cell5688:EarlyJoinPairCell.Row:=⟨57,57,10,3,37,some 37,18,some 18,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1839]⟩
theorem check5688:EarlyJoinThreeRule.check cell5688 (2:Fin 18)=true:=by decide +kernel
def cell5689:EarlyJoinPairCell.Row:=⟨57,57,10,3,37,some 37,19,some 19,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1840]⟩
theorem check5689:EarlyJoinThreeRule.check cell5689 (2:Fin 18)=true:=by decide +kernel
def cell5690:EarlyJoinPairCell.Row:=⟨57,57,10,3,37,some 37,20,some 20,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1841]⟩
theorem check5690:EarlyJoinThreeRule.check cell5690 (2:Fin 18)=true:=by decide +kernel
def cell5691:EarlyJoinPairCell.Row:=⟨57,57,10,3,37,some 37,21,some 21,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1842]⟩
theorem check5691:EarlyJoinThreeRule.check cell5691 (2:Fin 18)=true:=by decide +kernel
def cell5692:EarlyJoinPairCell.Row:=⟨57,57,10,3,37,some 37,22,some 22,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1843]⟩
theorem check5692:EarlyJoinThreeRule.check cell5692 (2:Fin 18)=true:=by decide +kernel
def cell5693:EarlyJoinPairCell.Row:=⟨57,57,10,3,37,some 37,23,some 23,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1844]⟩
theorem check5693:EarlyJoinThreeRule.check cell5693 (2:Fin 18)=true:=by decide +kernel
def cell5694:EarlyJoinPairCell.Row:=⟨57,57,10,3,37,some 37,24,some 24,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1845]⟩
theorem check5694:EarlyJoinThreeRule.check cell5694 (2:Fin 18)=true:=by decide +kernel
def cell5695:EarlyJoinPairCell.Row:=⟨57,57,10,3,37,some 37,25,some 25,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1845,EarlyJoinAxisChoices.test1846]⟩
theorem check5695:EarlyJoinThreeRule.check cell5695 (2:Fin 18)=true:=by decide +kernel
def cell5696:EarlyJoinPairCell.Row:=⟨57,57,10,3,37,some 37,26,some 26,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1847]⟩
theorem check5696:EarlyJoinThreeRule.check cell5696 (2:Fin 18)=true:=by decide +kernel
def cell5697:EarlyJoinPairCell.Row:=⟨57,57,10,3,37,some 37,27,some 27,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848]⟩
theorem check5697:EarlyJoinThreeRule.check cell5697 (2:Fin 18)=true:=by decide +kernel
def cell5698:EarlyJoinPairCell.Row:=⟨57,57,10,3,37,some 37,28,some 28,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1849]⟩
theorem check5698:EarlyJoinThreeRule.check cell5698 (2:Fin 18)=true:=by decide +kernel
def cell5699:EarlyJoinPairCell.Row:=⟨57,57,10,3,37,some 37,29,some 29,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1849]⟩
theorem check5699:EarlyJoinThreeRule.check cell5699 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2881

-- Source: Research6969.PairReceipts285
section Z6969Source2882
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5700:EarlyJoinPairCell.Row:=⟨57,57,10,3,37,some 37,30,some 30,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1851]⟩
theorem check5700:EarlyJoinThreeRule.check cell5700 (2:Fin 18)=true:=by decide +kernel
def cell5701:EarlyJoinPairCell.Row:=⟨57,57,10,3,37,some 37,31,some 31,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1852]⟩
theorem check5701:EarlyJoinThreeRule.check cell5701 (2:Fin 18)=true:=by decide +kernel
def cell5702:EarlyJoinPairCell.Row:=⟨57,57,10,3,37,some 37,32,some 32,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1853]⟩
theorem check5702:EarlyJoinThreeRule.check cell5702 (2:Fin 18)=true:=by decide +kernel
def cell5703:EarlyJoinPairCell.Row:=⟨57,57,10,3,37,some 37,33,some 33,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854]⟩
theorem check5703:EarlyJoinThreeRule.check cell5703 (2:Fin 18)=true:=by decide +kernel
def cell5704:EarlyJoinPairCell.Row:=⟨57,57,10,3,37,some 37,34,some 34,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1855]⟩
theorem check5704:EarlyJoinThreeRule.check cell5704 (2:Fin 18)=true:=by decide +kernel
def cell5705:EarlyJoinPairCell.Row:=⟨57,57,10,3,37,some 37,35,some 35,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1856]⟩
theorem check5705:EarlyJoinThreeRule.check cell5705 (2:Fin 18)=true:=by decide +kernel
def cell5706:EarlyJoinPairCell.Row:=⟨57,57,10,3,37,some 37,36,some 36,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1857]⟩
theorem check5706:EarlyJoinThreeRule.check cell5706 (2:Fin 18)=true:=by decide +kernel
def cell5707:EarlyJoinPairCell.Row:=⟨57,57,10,3,37,some 37,37,some 37,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1857,EarlyJoinAxisChoices.test1858]⟩
theorem check5707:EarlyJoinThreeRule.check cell5707 (2:Fin 18)=true:=by decide +kernel
private def rows5708 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨58,58,10,3,37,some 37,0,some 0,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,37,some 37,1,some 1,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,37,some 37,2,some 2,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,37,some 37,3,some 3,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,37,some 37,4,some 4,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,37,some 37,5,some 5,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,37,some 37,6,some 6,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,37,some 37,7,some 7,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,37,some 37,8,some 8,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,37,some 37,9,some 9,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1830]⟩,2,surfaceIntersection⟩,
  ⟨⟨58,58,10,3,37,some 37,10,some 10,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,37,some 37,11,some 11,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩]
private theorem paid5708 : EarlyJoinStockPairs.checked rows5708 = true := by decide +kernel
theorem route5708 (i : Fin 12) : (rows5708.get i).Done :=
  EarlyJoinStockPairs.doneAt paid5708 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2882

-- Source: Research6969.PairReceipts286
section Z6969Source2883
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5720:EarlyJoinPairCell.Row:=⟨58,58,10,3,37,some 37,12,some 12,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1833]⟩
theorem check5720:EarlyJoinThreeRule.check cell5720 (2:Fin 18)=true:=by decide +kernel
def cell5721:EarlyJoinPairCell.Row:=⟨58,58,10,3,37,some 37,13,some 13,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1834]⟩
theorem check5721:EarlyJoinThreeRule.check cell5721 (2:Fin 18)=true:=by decide +kernel
def cell5722:EarlyJoinPairCell.Row:=⟨58,58,10,3,37,some 37,14,some 14,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1835]⟩
theorem check5722:EarlyJoinThreeRule.check cell5722 (2:Fin 18)=true:=by decide +kernel
def cell5723:EarlyJoinPairCell.Row:=⟨58,58,10,3,37,some 37,15,some 15,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1836]⟩
theorem check5723:EarlyJoinThreeRule.check cell5723 (2:Fin 18)=true:=by decide +kernel
def cell5724:EarlyJoinPairCell.Row:=⟨58,58,10,3,37,some 37,16,some 16,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1837]⟩
theorem check5724:EarlyJoinThreeRule.check cell5724 (2:Fin 18)=true:=by decide +kernel
def cell5725:EarlyJoinPairCell.Row:=⟨58,58,10,3,37,some 37,17,some 17,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1838]⟩
theorem check5725:EarlyJoinThreeRule.check cell5725 (2:Fin 18)=true:=by decide +kernel
def cell5726:EarlyJoinPairCell.Row:=⟨58,58,10,3,37,some 37,18,some 18,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1839]⟩
theorem check5726:EarlyJoinThreeRule.check cell5726 (2:Fin 18)=true:=by decide +kernel
def cell5727:EarlyJoinPairCell.Row:=⟨58,58,10,3,37,some 37,19,some 19,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1840]⟩
theorem check5727:EarlyJoinThreeRule.check cell5727 (2:Fin 18)=true:=by decide +kernel
def cell5728:EarlyJoinPairCell.Row:=⟨58,58,10,3,37,some 37,20,some 20,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1841]⟩
theorem check5728:EarlyJoinThreeRule.check cell5728 (2:Fin 18)=true:=by decide +kernel
def cell5729:EarlyJoinPairCell.Row:=⟨58,58,10,3,37,some 37,21,some 21,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1842]⟩
theorem check5729:EarlyJoinThreeRule.check cell5729 (2:Fin 18)=true:=by decide +kernel
def cell5730:EarlyJoinPairCell.Row:=⟨58,58,10,3,37,some 37,22,some 22,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1843]⟩
theorem check5730:EarlyJoinThreeRule.check cell5730 (2:Fin 18)=true:=by decide +kernel
def cell5731:EarlyJoinPairCell.Row:=⟨58,58,10,3,37,some 37,23,some 23,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1844]⟩
theorem check5731:EarlyJoinThreeRule.check cell5731 (2:Fin 18)=true:=by decide +kernel
def cell5732:EarlyJoinPairCell.Row:=⟨58,58,10,3,37,some 37,24,some 24,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1845]⟩
theorem check5732:EarlyJoinThreeRule.check cell5732 (2:Fin 18)=true:=by decide +kernel
def cell5733:EarlyJoinPairCell.Row:=⟨58,58,10,3,37,some 37,25,some 25,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1845,EarlyJoinAxisChoices.test1846]⟩
theorem check5733:EarlyJoinThreeRule.check cell5733 (2:Fin 18)=true:=by decide +kernel
def cell5734:EarlyJoinPairCell.Row:=⟨58,58,10,3,37,some 37,26,some 26,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1847]⟩
theorem check5734:EarlyJoinThreeRule.check cell5734 (2:Fin 18)=true:=by decide +kernel
def cell5735:EarlyJoinPairCell.Row:=⟨58,58,10,3,37,some 37,27,some 27,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848]⟩
theorem check5735:EarlyJoinThreeRule.check cell5735 (2:Fin 18)=true:=by decide +kernel
def cell5736:EarlyJoinPairCell.Row:=⟨58,58,10,3,37,some 37,28,some 28,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1849]⟩
theorem check5736:EarlyJoinThreeRule.check cell5736 (2:Fin 18)=true:=by decide +kernel
def cell5737:EarlyJoinPairCell.Row:=⟨58,58,10,3,37,some 37,29,some 29,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1849]⟩
theorem check5737:EarlyJoinThreeRule.check cell5737 (2:Fin 18)=true:=by decide +kernel
def cell5738:EarlyJoinPairCell.Row:=⟨58,58,10,3,37,some 37,30,some 30,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1851]⟩
theorem check5738:EarlyJoinThreeRule.check cell5738 (2:Fin 18)=true:=by decide +kernel
def cell5739:EarlyJoinPairCell.Row:=⟨58,58,10,3,37,some 37,31,some 31,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1852]⟩
theorem check5739:EarlyJoinThreeRule.check cell5739 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2883

-- Source: Research6969.PairReceipts287
section Z6969Source2884
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5740:EarlyJoinPairCell.Row:=⟨58,58,10,3,37,some 37,32,some 32,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1853]⟩
theorem check5740:EarlyJoinThreeRule.check cell5740 (2:Fin 18)=true:=by decide +kernel
def cell5741:EarlyJoinPairCell.Row:=⟨58,58,10,3,37,some 37,33,some 33,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854]⟩
theorem check5741:EarlyJoinThreeRule.check cell5741 (2:Fin 18)=true:=by decide +kernel
def cell5742:EarlyJoinPairCell.Row:=⟨58,58,10,3,37,some 37,34,some 34,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1855]⟩
theorem check5742:EarlyJoinThreeRule.check cell5742 (2:Fin 18)=true:=by decide +kernel
def cell5743:EarlyJoinPairCell.Row:=⟨58,58,10,3,37,some 37,35,some 35,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1856]⟩
theorem check5743:EarlyJoinThreeRule.check cell5743 (2:Fin 18)=true:=by decide +kernel
def cell5744:EarlyJoinPairCell.Row:=⟨58,58,10,3,37,some 37,36,some 36,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1857]⟩
theorem check5744:EarlyJoinThreeRule.check cell5744 (2:Fin 18)=true:=by decide +kernel
def cell5745:EarlyJoinPairCell.Row:=⟨58,58,10,3,37,some 37,37,some 37,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1857,EarlyJoinAxisChoices.test1858]⟩
theorem check5745:EarlyJoinThreeRule.check cell5745 (2:Fin 18)=true:=by decide +kernel
private def rows5746 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨59,59,10,3,37,some 37,0,some 0,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,37,some 37,1,some 1,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,37,some 37,2,some 2,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,37,some 37,3,some 3,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,37,some 37,4,some 4,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,37,some 37,5,some 5,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,37,some 37,6,some 6,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,37,some 37,7,some 7,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,37,some 37,8,some 8,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,37,some 37,9,some 9,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1830]⟩,2,surfaceIntersection⟩,
  ⟨⟨59,59,10,3,37,some 37,10,some 10,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,37,some 37,11,some 11,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩]
private theorem paid5746 : EarlyJoinStockPairs.checked rows5746 = true := by decide +kernel
theorem route5746 (i : Fin 12) : (rows5746.get i).Done :=
  EarlyJoinStockPairs.doneAt paid5746 i

def cell5758:EarlyJoinPairCell.Row:=⟨59,59,10,3,37,some 37,12,some 12,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1833]⟩
theorem check5758:EarlyJoinThreeRule.check cell5758 (2:Fin 18)=true:=by decide +kernel
def cell5759:EarlyJoinPairCell.Row:=⟨59,59,10,3,37,some 37,13,some 13,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1834]⟩
theorem check5759:EarlyJoinThreeRule.check cell5759 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2884

-- Source: Research6969.PairReceipts288
section Z6969Source2885
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5760:EarlyJoinPairCell.Row:=⟨59,59,10,3,37,some 37,14,some 14,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1835]⟩
theorem check5760:EarlyJoinThreeRule.check cell5760 (2:Fin 18)=true:=by decide +kernel
def cell5761:EarlyJoinPairCell.Row:=⟨59,59,10,3,37,some 37,15,some 15,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1836]⟩
theorem check5761:EarlyJoinThreeRule.check cell5761 (2:Fin 18)=true:=by decide +kernel
def cell5762:EarlyJoinPairCell.Row:=⟨59,59,10,3,37,some 37,16,some 16,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1837]⟩
theorem check5762:EarlyJoinThreeRule.check cell5762 (2:Fin 18)=true:=by decide +kernel
def cell5763:EarlyJoinPairCell.Row:=⟨59,59,10,3,37,some 37,17,some 17,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1838]⟩
theorem check5763:EarlyJoinThreeRule.check cell5763 (2:Fin 18)=true:=by decide +kernel
def cell5764:EarlyJoinPairCell.Row:=⟨59,59,10,3,37,some 37,18,some 18,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1839]⟩
theorem check5764:EarlyJoinThreeRule.check cell5764 (2:Fin 18)=true:=by decide +kernel
def cell5765:EarlyJoinPairCell.Row:=⟨59,59,10,3,37,some 37,19,some 19,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1840]⟩
theorem check5765:EarlyJoinThreeRule.check cell5765 (2:Fin 18)=true:=by decide +kernel
def cell5766:EarlyJoinPairCell.Row:=⟨59,59,10,3,37,some 37,20,some 20,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1841]⟩
theorem check5766:EarlyJoinThreeRule.check cell5766 (2:Fin 18)=true:=by decide +kernel
def cell5767:EarlyJoinPairCell.Row:=⟨59,59,10,3,37,some 37,21,some 21,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1842]⟩
theorem check5767:EarlyJoinThreeRule.check cell5767 (2:Fin 18)=true:=by decide +kernel
def cell5768:EarlyJoinPairCell.Row:=⟨59,59,10,3,37,some 37,22,some 22,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1843]⟩
theorem check5768:EarlyJoinThreeRule.check cell5768 (2:Fin 18)=true:=by decide +kernel
def cell5769:EarlyJoinPairCell.Row:=⟨59,59,10,3,37,some 37,23,some 23,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1844]⟩
theorem check5769:EarlyJoinThreeRule.check cell5769 (2:Fin 18)=true:=by decide +kernel
def cell5770:EarlyJoinPairCell.Row:=⟨59,59,10,3,37,some 37,24,some 24,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1845]⟩
theorem check5770:EarlyJoinThreeRule.check cell5770 (2:Fin 18)=true:=by decide +kernel
def cell5771:EarlyJoinPairCell.Row:=⟨59,59,10,3,37,some 37,25,some 25,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1845,EarlyJoinAxisChoices.test1846]⟩
theorem check5771:EarlyJoinThreeRule.check cell5771 (2:Fin 18)=true:=by decide +kernel
def cell5772:EarlyJoinPairCell.Row:=⟨59,59,10,3,37,some 37,26,some 26,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1847]⟩
theorem check5772:EarlyJoinThreeRule.check cell5772 (2:Fin 18)=true:=by decide +kernel
def cell5773:EarlyJoinPairCell.Row:=⟨59,59,10,3,37,some 37,27,some 27,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848]⟩
theorem check5773:EarlyJoinThreeRule.check cell5773 (2:Fin 18)=true:=by decide +kernel
def cell5774:EarlyJoinPairCell.Row:=⟨59,59,10,3,37,some 37,28,some 28,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1849]⟩
theorem check5774:EarlyJoinThreeRule.check cell5774 (2:Fin 18)=true:=by decide +kernel
def cell5775:EarlyJoinPairCell.Row:=⟨59,59,10,3,37,some 37,29,some 29,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1849]⟩
theorem check5775:EarlyJoinThreeRule.check cell5775 (2:Fin 18)=true:=by decide +kernel
def cell5776:EarlyJoinPairCell.Row:=⟨59,59,10,3,37,some 37,30,some 30,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1851]⟩
theorem check5776:EarlyJoinThreeRule.check cell5776 (2:Fin 18)=true:=by decide +kernel
def cell5777:EarlyJoinPairCell.Row:=⟨59,59,10,3,37,some 37,31,some 31,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1852]⟩
theorem check5777:EarlyJoinThreeRule.check cell5777 (2:Fin 18)=true:=by decide +kernel
def cell5778:EarlyJoinPairCell.Row:=⟨59,59,10,3,37,some 37,32,some 32,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1853]⟩
theorem check5778:EarlyJoinThreeRule.check cell5778 (2:Fin 18)=true:=by decide +kernel
def cell5779:EarlyJoinPairCell.Row:=⟨59,59,10,3,37,some 37,33,some 33,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854]⟩
theorem check5779:EarlyJoinThreeRule.check cell5779 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2885

-- Source: Research6969.PairReceipts289
section Z6969Source2886
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5780:EarlyJoinPairCell.Row:=⟨59,59,10,3,37,some 37,34,some 34,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1855]⟩
theorem check5780:EarlyJoinThreeRule.check cell5780 (2:Fin 18)=true:=by decide +kernel
def cell5781:EarlyJoinPairCell.Row:=⟨59,59,10,3,37,some 37,35,some 35,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1856]⟩
theorem check5781:EarlyJoinThreeRule.check cell5781 (2:Fin 18)=true:=by decide +kernel
def cell5782:EarlyJoinPairCell.Row:=⟨59,59,10,3,37,some 37,36,some 36,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1857]⟩
theorem check5782:EarlyJoinThreeRule.check cell5782 (2:Fin 18)=true:=by decide +kernel
def cell5783:EarlyJoinPairCell.Row:=⟨59,59,10,3,37,some 37,37,some 37,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1857,EarlyJoinAxisChoices.test1858]⟩
theorem check5783:EarlyJoinThreeRule.check cell5783 (2:Fin 18)=true:=by decide +kernel
private def rows5784 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨60,60,10,3,37,some 37,0,some 0,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,37,some 37,1,some 1,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,37,some 37,2,some 2,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,37,some 37,3,some 3,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,37,some 37,4,some 4,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,37,some 37,5,some 5,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,37,some 37,6,some 6,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,37,some 37,7,some 7,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,37,some 37,8,some 8,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,37,some 37,9,some 9,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,37,some 37,10,some 10,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,37,some 37,11,some 11,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩]
private theorem paid5784 : EarlyJoinStockPairs.checked rows5784 = true := by decide +kernel
theorem route5784 (i : Fin 12) : (rows5784.get i).Done :=
  EarlyJoinStockPairs.doneAt paid5784 i

def cell5796:EarlyJoinPairCell.Row:=⟨60,60,10,3,37,some 37,12,some 12,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1833]⟩
theorem check5796:EarlyJoinThreeRule.check cell5796 (2:Fin 18)=true:=by decide +kernel
def cell5797:EarlyJoinPairCell.Row:=⟨60,60,10,3,37,some 37,13,some 13,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1834]⟩
theorem check5797:EarlyJoinThreeRule.check cell5797 (2:Fin 18)=true:=by decide +kernel
def cell5798:EarlyJoinPairCell.Row:=⟨60,60,10,3,37,some 37,14,some 14,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1835]⟩
theorem check5798:EarlyJoinThreeRule.check cell5798 (2:Fin 18)=true:=by decide +kernel
def cell5799:EarlyJoinPairCell.Row:=⟨60,60,10,3,37,some 37,15,some 15,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1836]⟩
theorem check5799:EarlyJoinThreeRule.check cell5799 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2886

-- Source: Research6969.PairReceipts290
section Z6969Source2887
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5800:EarlyJoinPairCell.Row:=⟨60,60,10,3,37,some 37,16,some 16,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1837]⟩
theorem check5800:EarlyJoinThreeRule.check cell5800 (2:Fin 18)=true:=by decide +kernel
def cell5801:EarlyJoinPairCell.Row:=⟨60,60,10,3,37,some 37,17,some 17,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1838]⟩
theorem check5801:EarlyJoinThreeRule.check cell5801 (2:Fin 18)=true:=by decide +kernel
def cell5802:EarlyJoinPairCell.Row:=⟨60,60,10,3,37,some 37,18,some 18,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1839]⟩
theorem check5802:EarlyJoinThreeRule.check cell5802 (2:Fin 18)=true:=by decide +kernel
def cell5803:EarlyJoinPairCell.Row:=⟨60,60,10,3,37,some 37,19,some 19,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1840]⟩
theorem check5803:EarlyJoinThreeRule.check cell5803 (2:Fin 18)=true:=by decide +kernel
def cell5804:EarlyJoinPairCell.Row:=⟨60,60,10,3,37,some 37,20,some 20,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1841]⟩
theorem check5804:EarlyJoinThreeRule.check cell5804 (2:Fin 18)=true:=by decide +kernel
def cell5805:EarlyJoinPairCell.Row:=⟨60,60,10,3,37,some 37,21,some 21,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1842]⟩
theorem check5805:EarlyJoinThreeRule.check cell5805 (2:Fin 18)=true:=by decide +kernel
def cell5806:EarlyJoinPairCell.Row:=⟨60,60,10,3,37,some 37,22,some 22,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1843]⟩
theorem check5806:EarlyJoinThreeRule.check cell5806 (2:Fin 18)=true:=by decide +kernel
def cell5807:EarlyJoinPairCell.Row:=⟨60,60,10,3,37,some 37,23,some 23,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1844]⟩
theorem check5807:EarlyJoinThreeRule.check cell5807 (2:Fin 18)=true:=by decide +kernel
def cell5808:EarlyJoinPairCell.Row:=⟨60,60,10,3,37,some 37,24,some 24,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1845]⟩
theorem check5808:EarlyJoinThreeRule.check cell5808 (2:Fin 18)=true:=by decide +kernel
def cell5809:EarlyJoinPairCell.Row:=⟨60,60,10,3,37,some 37,25,some 25,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1845,EarlyJoinAxisChoices.test1846]⟩
theorem check5809:EarlyJoinThreeRule.check cell5809 (2:Fin 18)=true:=by decide +kernel
def cell5810:EarlyJoinPairCell.Row:=⟨60,60,10,3,37,some 37,26,some 26,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1847]⟩
theorem check5810:EarlyJoinThreeRule.check cell5810 (2:Fin 18)=true:=by decide +kernel
def cell5811:EarlyJoinPairCell.Row:=⟨60,60,10,3,37,some 37,27,some 27,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848]⟩
theorem check5811:EarlyJoinThreeRule.check cell5811 (2:Fin 18)=true:=by decide +kernel
def cell5812:EarlyJoinPairCell.Row:=⟨60,60,10,3,37,some 37,28,some 28,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1849]⟩
theorem check5812:EarlyJoinThreeRule.check cell5812 (2:Fin 18)=true:=by decide +kernel
def cell5813:EarlyJoinPairCell.Row:=⟨60,60,10,3,37,some 37,29,some 29,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1849]⟩
theorem check5813:EarlyJoinThreeRule.check cell5813 (2:Fin 18)=true:=by decide +kernel
def cell5814:EarlyJoinPairCell.Row:=⟨60,60,10,3,37,some 37,30,some 30,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1848,EarlyJoinAxisChoices.test1851]⟩
theorem check5814:EarlyJoinThreeRule.check cell5814 (2:Fin 18)=true:=by decide +kernel
def cell5815:EarlyJoinPairCell.Row:=⟨60,60,10,3,37,some 37,31,some 31,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1852]⟩
theorem check5815:EarlyJoinThreeRule.check cell5815 (2:Fin 18)=true:=by decide +kernel
def cell5816:EarlyJoinPairCell.Row:=⟨60,60,10,3,37,some 37,32,some 32,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1853]⟩
theorem check5816:EarlyJoinThreeRule.check cell5816 (2:Fin 18)=true:=by decide +kernel
def cell5817:EarlyJoinPairCell.Row:=⟨60,60,10,3,37,some 37,33,some 33,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854]⟩
theorem check5817:EarlyJoinThreeRule.check cell5817 (2:Fin 18)=true:=by decide +kernel
def cell5818:EarlyJoinPairCell.Row:=⟨60,60,10,3,37,some 37,34,some 34,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1855]⟩
theorem check5818:EarlyJoinThreeRule.check cell5818 (2:Fin 18)=true:=by decide +kernel
def cell5819:EarlyJoinPairCell.Row:=⟨60,60,10,3,37,some 37,35,some 35,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1856]⟩
theorem check5819:EarlyJoinThreeRule.check cell5819 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2887

-- Source: Research6969.PairReceipts291
section Z6969Source2888
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell5820:EarlyJoinPairCell.Row:=⟨60,60,10,3,37,some 37,36,some 36,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1854,EarlyJoinAxisChoices.test1857]⟩
theorem check5820:EarlyJoinThreeRule.check cell5820 (2:Fin 18)=true:=by decide +kernel
def cell5821:EarlyJoinPairCell.Row:=⟨60,60,10,3,37,some 37,37,some 37,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1857,EarlyJoinAxisChoices.test1858]⟩
theorem check5821:EarlyJoinThreeRule.check cell5821 (2:Fin 18)=true:=by decide +kernel
private def rows5822 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨61,61,10,3,37,some 37,0,some 0,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,37,some 37,1,some 1,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,37,some 37,2,some 2,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,37,some 37,3,some 3,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,37,some 37,4,some 4,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,37,some 37,5,some 5,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,37,some 37,6,some 6,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,37,some 37,7,some 7,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,37,some 37,8,some 8,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,37,some 37,9,some 9,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,37,some 37,10,some 10,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,37,some 37,11,some 11,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩]
private theorem paid5822 : EarlyJoinStockPairs.checked rows5822 = true := by decide +kernel
theorem route5822 (i : Fin 12) : (rows5822.get i).Done :=
  EarlyJoinStockPairs.doneAt paid5822 i

def cell5834:EarlyJoinPairCell.Row:=⟨61,61,10,3,37,some 37,12,some 12,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1833]⟩
theorem check5834:EarlyJoinThreeRule.check cell5834 (2:Fin 18)=true:=by decide +kernel
def cell5835:EarlyJoinPairCell.Row:=⟨61,61,10,3,37,some 37,13,some 13,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1834]⟩
theorem check5835:EarlyJoinThreeRule.check cell5835 (2:Fin 18)=true:=by decide +kernel
def cell5836:EarlyJoinPairCell.Row:=⟨61,61,10,3,37,some 37,14,some 14,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1835]⟩
theorem check5836:EarlyJoinThreeRule.check cell5836 (2:Fin 18)=true:=by decide +kernel
def cell5837:EarlyJoinPairCell.Row:=⟨61,61,10,3,37,some 37,15,some 15,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1836]⟩
theorem check5837:EarlyJoinThreeRule.check cell5837 (2:Fin 18)=true:=by decide +kernel
def cell5838:EarlyJoinPairCell.Row:=⟨61,61,10,3,37,some 37,16,some 16,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1837]⟩
theorem check5838:EarlyJoinThreeRule.check cell5838 (2:Fin 18)=true:=by decide +kernel
def cell5839:EarlyJoinPairCell.Row:=⟨61,61,10,3,37,some 37,17,some 17,385979,[EarlyJoinMeasuredChoices.test1079],[EarlyJoinAxisChoices.test1838]⟩
theorem check5839:EarlyJoinThreeRule.check cell5839 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2888
