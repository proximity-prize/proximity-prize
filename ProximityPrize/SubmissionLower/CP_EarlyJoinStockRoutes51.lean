import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes50
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows0_7a19f2008429325f
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows3_46e7a73e92f09c2b

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.EarlyJoinHardFit6At060
section Z6969Source2996
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit6At060
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route4880 12)
private def leaf1 := (EarlyJoinPairReceipts.route4880 13)
private def weight2 := EarlyJoinPairRoute.weight 305811 leaf0 leaf1
theorem case60: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,23,some 23⟩:=EarlyJoinPairRoute.start _ weight2
private def leaf3 := (EarlyJoinPairReceipts.route4880 10)
private def leaf4 := (EarlyJoinPairReceipts.route4880 11)
private def weight5 := EarlyJoinPairRoute.weight 304158 leaf3 leaf4
theorem case61: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,24,some 24⟩:=EarlyJoinPairRoute.start _ weight5
private def leaf6 := (EarlyJoinPairReceipts.route4880 8)
private def leaf7 := (EarlyJoinPairReceipts.route4880 9)
private def weight8 := EarlyJoinPairRoute.weight 303418 leaf6 leaf7
theorem case62: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,25,some 26⟩:=EarlyJoinPairRoute.start _ weight8
private def leaf9 := (EarlyJoinPairReceipts.route4880 6)
private def leaf10 := (EarlyJoinPairReceipts.route4880 7)
private def weight11 := EarlyJoinPairRoute.weight 302619 leaf9 leaf10
theorem case63: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,27,some 28⟩:=EarlyJoinPairRoute.start _ weight11
private def leaf12 := (EarlyJoinPairReceipts.route4880 5)
theorem case64: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,29,some 30⟩:=EarlyJoinPairRoute.start _ leaf12
private def leaf13 := (EarlyJoinPairReceipts.route4880 4)
theorem case65: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,31,some 32⟩:=EarlyJoinPairRoute.start _ leaf13
private def leaf14 := (EarlyJoinPairReceipts.route4880 2)
private def leaf15 := (EarlyJoinPairReceipts.route4880 3)
private def weight16 := EarlyJoinPairRoute.weight 305352 leaf14 leaf15
theorem case66: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,33,some 36⟩:=EarlyJoinPairRoute.start _ weight16
private def leaf17 := (EarlyJoinPairReceipts.route4880 1)
theorem case67: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,37,some 38⟩:=EarlyJoinPairRoute.start _ leaf17
private def leaf18 := (EarlyJoinPairReceipts.route4880 0)
theorem case68: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,39,some 40⟩:=EarlyJoinPairRoute.start _ leaf18
private def leaf19 := (EarlyJoinPairReceipts.route4873 7)
private def leaf20 := (EarlyJoinPairReceipts.route4873 8)
private def weight21 := EarlyJoinPairRoute.weight 295365 leaf19 leaf20
theorem case69: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,41,some 42⟩:=EarlyJoinPairRoute.start _ weight21
end Research6969.EarlyJoinHardFit6At060
end Z6969Source2996

-- Source: Research6969.PairReceipts234
section Z6969Source2997
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4680 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨64,654,12,2,51,some 51,9,some 9,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,10,some 10,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,11,some 11,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1774]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,12,some 12,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1775]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,13,some 13,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1776]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,14,some 14,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1777]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,15,some 15,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1778]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,16,some 16,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1779]⟩,5,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,17,some 17,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1780]⟩,5,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,18,some 18,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1781]⟩,5,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,19,some 19,257319,[EarlyJoinMeasuredChoices.test64,EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1782]⟩,5,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,51,some 51,20,some 20,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1783]⟩,5,markedAxisWhole⟩]
private theorem paid4680 : EarlyJoinStockPairs.checked rows4680 = true := by decide +kernel
theorem route4680 (i : Fin 12) : (rows4680.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4680 i

def cell4692:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,21,some 21,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1784]⟩
theorem check4692:(cell4692.cap (5:Fin 18)).grade<cell4692.lowerGrade-cell4692.off:=by decide +kernel
def cell4693:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,22,some 22,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1785]⟩
theorem check4693:(cell4693.cap (5:Fin 18)).grade<cell4693.lowerGrade-cell4693.off:=by decide +kernel
def cell4694:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,23,some 23,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1786]⟩
theorem check4694:(cell4694.cap (5:Fin 18)).grade<cell4694.lowerGrade-cell4694.off:=by decide +kernel
def cell4695:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,24,some 24,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1787]⟩
theorem check4695:(cell4695.cap (5:Fin 18)).grade<cell4695.lowerGrade-cell4695.off:=by decide +kernel
def cell4696:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,25,some 25,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1788]⟩
theorem check4696:(cell4696.cap (5:Fin 18)).grade<cell4696.lowerGrade-cell4696.off:=by decide +kernel
def cell4697:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,26,some 26,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1789]⟩
theorem check4697:(cell4697.cap (5:Fin 18)).grade<cell4697.lowerGrade-cell4697.off:=by decide +kernel
def cell4698:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,27,some 27,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1790]⟩
theorem check4698:(cell4698.cap (5:Fin 18)).grade<cell4698.lowerGrade-cell4698.off:=by decide +kernel
def cell4699:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,28,some 28,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1791]⟩
theorem check4699:(cell4699.cap (5:Fin 18)).grade<cell4699.lowerGrade-cell4699.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2997

-- Source: Research6969.PairReceipts235
section Z6969Source2998
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell4700:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,29,some 29,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1791,EarlyJoinAxisChoices.test1792]⟩
theorem check4700:(cell4700.cap (5:Fin 18)).grade<cell4700.lowerGrade-cell4700.off:=by decide +kernel
def cell4701:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,30,some 30,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1792,EarlyJoinAxisChoices.test1793]⟩
theorem check4701:(cell4701.cap (5:Fin 18)).grade<cell4701.lowerGrade-cell4701.off:=by decide +kernel
def cell4702:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,31,some 31,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1793,EarlyJoinAxisChoices.test1794]⟩
theorem check4702:(cell4702.cap (5:Fin 18)).grade<cell4702.lowerGrade-cell4702.off:=by decide +kernel
def cell4703:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,32,some 32,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1795]⟩
theorem check4703:(cell4703.cap (5:Fin 18)).grade<cell4703.lowerGrade-cell4703.off:=by decide +kernel
def cell4704:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,33,some 33,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1796]⟩
theorem check4704:(cell4704.cap (5:Fin 18)).grade<cell4704.lowerGrade-cell4704.off:=by decide +kernel
def cell4705:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,34,some 34,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1797]⟩
theorem check4705:(cell4705.cap (5:Fin 18)).grade<cell4705.lowerGrade-cell4705.off:=by decide +kernel
def cell4706:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,35,some 35,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1798]⟩
theorem check4706:(cell4706.cap (5:Fin 18)).grade<cell4706.lowerGrade-cell4706.off:=by decide +kernel
def cell4707:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,36,some 36,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1799]⟩
theorem check4707:(cell4707.cap (5:Fin 18)).grade<cell4707.lowerGrade-cell4707.off:=by decide +kernel
def cell4708:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,37,some 37,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check4708:(cell4708.cap (5:Fin 18)).grade<cell4708.lowerGrade-cell4708.off:=by decide +kernel
def cell4709:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,38,some 38,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check4709:(cell4709.cap (5:Fin 18)).grade<cell4709.lowerGrade-cell4709.off:=by decide +kernel
def cell4710:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,39,some 39,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802]⟩
theorem check4710:(cell4710.cap (5:Fin 18)).grade<cell4710.lowerGrade-cell4710.off:=by decide +kernel
def cell4711:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,40,some 40,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1803]⟩
theorem check4711:(cell4711.cap (5:Fin 18)).grade<cell4711.lowerGrade-cell4711.off:=by decide +kernel
def cell4712:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,41,some 41,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check4712:(cell4712.cap (5:Fin 18)).grade<cell4712.lowerGrade-cell4712.off:=by decide +kernel
def cell4713:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,42,some 42,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check4713:(cell4713.cap (5:Fin 18)).grade<cell4713.lowerGrade-cell4713.off:=by decide +kernel
def cell4714:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,43,some 43,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1806]⟩
theorem check4714:(cell4714.cap (5:Fin 18)).grade<cell4714.lowerGrade-cell4714.off:=by decide +kernel
def cell4715:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,44,some 44,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1807]⟩
theorem check4715:(cell4715.cap (5:Fin 18)).grade<cell4715.lowerGrade-cell4715.off:=by decide +kernel
def cell4716:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,45,some 45,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1808]⟩
theorem check4716:(cell4716.cap (5:Fin 18)).grade<cell4716.lowerGrade-cell4716.off:=by decide +kernel
def cell4717:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,46,some 46,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check4717:(cell4717.cap (5:Fin 18)).grade<cell4717.lowerGrade-cell4717.off:=by decide +kernel
def cell4718:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,47,some 47,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check4718:(cell4718.cap (5:Fin 18)).grade<cell4718.lowerGrade-cell4718.off:=by decide +kernel
def cell4719:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,48,some 48,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1809,EarlyJoinAxisChoices.test1811]⟩
theorem check4719:(cell4719.cap (5:Fin 18)).grade<cell4719.lowerGrade-cell4719.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2998

-- Source: Research6969.PairReceipts236
section Z6969Source2999
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell4720:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,49,some 49,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1812]⟩
theorem check4720:(cell4720.cap (5:Fin 18)).grade<cell4720.lowerGrade-cell4720.off:=by decide +kernel
def cell4721:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,50,some 50,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1813]⟩
theorem check4721:(cell4721.cap (5:Fin 18)).grade<cell4721.lowerGrade-cell4721.off:=by decide +kernel
def cell4722:EarlyJoinPairCell.Row:=⟨64,654,12,2,51,some 51,51,some 51,257319,[EarlyJoinMeasuredChoices.test66],[EarlyJoinAxisChoices.test1813,EarlyJoinAxisChoices.test1814]⟩
theorem check4722:(cell4722.cap (5:Fin 18)).grade<cell4722.lowerGrade-cell4722.off:=by decide +kernel
private def rows4723 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨64,654,12,2,50,some 50,0,some 0,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,1,some 1,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,2,some 2,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,3,some 3,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,4,some 4,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,5,some 5,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,6,some 6,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,7,some 7,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,8,some 8,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,9,some 9,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,10,some 10,257319,[EarlyJoinMeasuredChoices.test64],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,11,some 11,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1774]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,12,some 12,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1775]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,13,some 13,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1776]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,14,some 14,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1777]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,15,some 15,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1778]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,16,some 16,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1779]⟩,5,separateWhole⟩]
private theorem paid4723 : EarlyJoinStockPairs.checked rows4723 = true := by decide +kernel
theorem route4723 (i : Fin 17) : (rows4723.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4723 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source2999

-- Source: Research6969.PairReceipts237
section Z6969Source3000
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4740 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨64,654,12,2,50,some 50,17,some 17,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1780]⟩,5,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,18,some 18,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1781]⟩,5,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,19,some 19,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1782]⟩,5,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,50,some 50,20,some 20,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1783]⟩,5,markedAxisWhole⟩]
private theorem paid4740 : EarlyJoinStockPairs.checked rows4740 = true := by decide +kernel
theorem route4740 (i : Fin 4) : (rows4740.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4740 i

def cell4744:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,21,some 21,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1784]⟩
theorem check4744:(cell4744.cap (5:Fin 18)).grade<cell4744.lowerGrade-cell4744.off:=by decide +kernel
def cell4745:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,22,some 22,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1785]⟩
theorem check4745:(cell4745.cap (5:Fin 18)).grade<cell4745.lowerGrade-cell4745.off:=by decide +kernel
def cell4746:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,23,some 23,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1786]⟩
theorem check4746:(cell4746.cap (5:Fin 18)).grade<cell4746.lowerGrade-cell4746.off:=by decide +kernel
def cell4747:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,24,some 24,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1787]⟩
theorem check4747:(cell4747.cap (5:Fin 18)).grade<cell4747.lowerGrade-cell4747.off:=by decide +kernel
def cell4748:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,25,some 25,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1788]⟩
theorem check4748:(cell4748.cap (5:Fin 18)).grade<cell4748.lowerGrade-cell4748.off:=by decide +kernel
def cell4749:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,26,some 26,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1789]⟩
theorem check4749:(cell4749.cap (5:Fin 18)).grade<cell4749.lowerGrade-cell4749.off:=by decide +kernel
def cell4750:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,27,some 27,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1790]⟩
theorem check4750:(cell4750.cap (5:Fin 18)).grade<cell4750.lowerGrade-cell4750.off:=by decide +kernel
def cell4751:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,28,some 28,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1791]⟩
theorem check4751:(cell4751.cap (5:Fin 18)).grade<cell4751.lowerGrade-cell4751.off:=by decide +kernel
def cell4752:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,29,some 29,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1791,EarlyJoinAxisChoices.test1792]⟩
theorem check4752:(cell4752.cap (5:Fin 18)).grade<cell4752.lowerGrade-cell4752.off:=by decide +kernel
def cell4753:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,30,some 30,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1792,EarlyJoinAxisChoices.test1793]⟩
theorem check4753:(cell4753.cap (5:Fin 18)).grade<cell4753.lowerGrade-cell4753.off:=by decide +kernel
def cell4754:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,31,some 31,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1793,EarlyJoinAxisChoices.test1794]⟩
theorem check4754:(cell4754.cap (5:Fin 18)).grade<cell4754.lowerGrade-cell4754.off:=by decide +kernel
def cell4755:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,32,some 32,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1795]⟩
theorem check4755:(cell4755.cap (5:Fin 18)).grade<cell4755.lowerGrade-cell4755.off:=by decide +kernel
def cell4756:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,33,some 33,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1796]⟩
theorem check4756:(cell4756.cap (5:Fin 18)).grade<cell4756.lowerGrade-cell4756.off:=by decide +kernel
def cell4757:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,34,some 34,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1797]⟩
theorem check4757:(cell4757.cap (5:Fin 18)).grade<cell4757.lowerGrade-cell4757.off:=by decide +kernel
def cell4758:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,35,some 35,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1798]⟩
theorem check4758:(cell4758.cap (5:Fin 18)).grade<cell4758.lowerGrade-cell4758.off:=by decide +kernel
def cell4759:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,36,some 36,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1799]⟩
theorem check4759:(cell4759.cap (5:Fin 18)).grade<cell4759.lowerGrade-cell4759.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source3000

-- Source: Research6969.PairReceipts238
section Z6969Source3001
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell4760:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,37,some 37,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check4760:(cell4760.cap (5:Fin 18)).grade<cell4760.lowerGrade-cell4760.off:=by decide +kernel
def cell4761:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,38,some 38,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check4761:(cell4761.cap (5:Fin 18)).grade<cell4761.lowerGrade-cell4761.off:=by decide +kernel
def cell4762:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,39,some 39,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1802]⟩
theorem check4762:(cell4762.cap (5:Fin 18)).grade<cell4762.lowerGrade-cell4762.off:=by decide +kernel
def cell4763:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,40,some 40,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1803]⟩
theorem check4763:(cell4763.cap (5:Fin 18)).grade<cell4763.lowerGrade-cell4763.off:=by decide +kernel
def cell4764:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,41,some 41,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check4764:(cell4764.cap (5:Fin 18)).grade<cell4764.lowerGrade-cell4764.off:=by decide +kernel
def cell4765:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,42,some 42,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check4765:(cell4765.cap (5:Fin 18)).grade<cell4765.lowerGrade-cell4765.off:=by decide +kernel
def cell4766:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,43,some 43,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1806]⟩
theorem check4766:(cell4766.cap (5:Fin 18)).grade<cell4766.lowerGrade-cell4766.off:=by decide +kernel
def cell4767:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,44,some 44,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1807]⟩
theorem check4767:(cell4767.cap (5:Fin 18)).grade<cell4767.lowerGrade-cell4767.off:=by decide +kernel
def cell4768:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,45,some 45,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1808]⟩
theorem check4768:(cell4768.cap (5:Fin 18)).grade<cell4768.lowerGrade-cell4768.off:=by decide +kernel
def cell4769:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,46,some 46,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check4769:(cell4769.cap (5:Fin 18)).grade<cell4769.lowerGrade-cell4769.off:=by decide +kernel
def cell4770:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,47,some 47,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check4770:(cell4770.cap (5:Fin 18)).grade<cell4770.lowerGrade-cell4770.off:=by decide +kernel
def cell4771:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,48,some 48,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1809,EarlyJoinAxisChoices.test1811]⟩
theorem check4771:(cell4771.cap (5:Fin 18)).grade<cell4771.lowerGrade-cell4771.off:=by decide +kernel
def cell4772:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,49,some 49,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1812]⟩
theorem check4772:(cell4772.cap (5:Fin 18)).grade<cell4772.lowerGrade-cell4772.off:=by decide +kernel
def cell4773:EarlyJoinPairCell.Row:=⟨64,654,12,2,50,some 50,50,some 50,257319,[EarlyJoinMeasuredChoices.test64],[EarlyJoinAxisChoices.test1813]⟩
theorem check4773:(cell4773.cap (5:Fin 18)).grade<cell4773.lowerGrade-cell4773.off:=by decide +kernel
private def rows4774 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨64,654,12,2,49,some 49,0,some 0,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,49,some 49,1,some 1,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,49,some 49,2,some 2,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,49,some 49,3,some 3,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,49,some 49,4,some 4,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,49,some 49,5,some 5,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[]⟩,5,separateWhole⟩]
private theorem paid4774 : EarlyJoinStockPairs.checked rows4774 = true := by decide +kernel
theorem route4774 (i : Fin 6) : (rows4774.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4774 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source3001

-- Source: Research6969.PairReceipts239
section Z6969Source3002
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4780 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨64,654,12,2,49,some 49,6,some 6,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,49,some 49,7,some 7,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,49,some 49,8,some 8,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,49,some 49,9,some 9,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,49,some 49,10,some 10,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,49,some 49,11,some 11,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1774]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,49,some 49,12,some 12,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1775]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,49,some 49,13,some 13,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1776]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,49,some 49,14,some 14,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1777]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,49,some 49,15,some 15,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1778]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,49,some 49,16,some 16,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1779]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,49,some 49,17,some 17,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1780]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,49,some 49,18,some 18,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1781]⟩,5,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,49,some 49,19,some 19,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1782]⟩,5,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,49,some 49,20,some 20,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1783]⟩,5,markedAxisWhole⟩]
private theorem paid4780 : EarlyJoinStockPairs.checked rows4780 = true := by decide +kernel
theorem route4780 (i : Fin 15) : (rows4780.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4780 i

def cell4795:EarlyJoinPairCell.Row:=⟨64,654,12,2,49,some 49,21,some 21,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1784]⟩
theorem check4795:(cell4795.cap (5:Fin 18)).grade<cell4795.lowerGrade-cell4795.off:=by decide +kernel
def cell4796:EarlyJoinPairCell.Row:=⟨64,654,12,2,49,some 49,22,some 22,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1785]⟩
theorem check4796:(cell4796.cap (5:Fin 18)).grade<cell4796.lowerGrade-cell4796.off:=by decide +kernel
def cell4797:EarlyJoinPairCell.Row:=⟨64,654,12,2,49,some 49,23,some 23,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1786]⟩
theorem check4797:(cell4797.cap (5:Fin 18)).grade<cell4797.lowerGrade-cell4797.off:=by decide +kernel
def cell4798:EarlyJoinPairCell.Row:=⟨64,654,12,2,49,some 49,24,some 24,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1787]⟩
theorem check4798:(cell4798.cap (5:Fin 18)).grade<cell4798.lowerGrade-cell4798.off:=by decide +kernel
def cell4799:EarlyJoinPairCell.Row:=⟨64,654,12,2,49,some 49,25,some 25,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1788]⟩
theorem check4799:(cell4799.cap (5:Fin 18)).grade<cell4799.lowerGrade-cell4799.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source3002

-- Source: Research6969.PairReceipts240
section Z6969Source3003
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell4800:EarlyJoinPairCell.Row:=⟨64,654,12,2,49,some 49,26,some 26,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1789]⟩
theorem check4800:(cell4800.cap (5:Fin 18)).grade<cell4800.lowerGrade-cell4800.off:=by decide +kernel
def cell4801:EarlyJoinPairCell.Row:=⟨64,654,12,2,49,some 49,27,some 27,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1790]⟩
theorem check4801:(cell4801.cap (5:Fin 18)).grade<cell4801.lowerGrade-cell4801.off:=by decide +kernel
def cell4802:EarlyJoinPairCell.Row:=⟨64,654,12,2,49,some 49,28,some 28,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1791]⟩
theorem check4802:(cell4802.cap (5:Fin 18)).grade<cell4802.lowerGrade-cell4802.off:=by decide +kernel
def cell4803:EarlyJoinPairCell.Row:=⟨64,654,12,2,49,some 49,29,some 29,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1791,EarlyJoinAxisChoices.test1792]⟩
theorem check4803:(cell4803.cap (5:Fin 18)).grade<cell4803.lowerGrade-cell4803.off:=by decide +kernel
def cell4804:EarlyJoinPairCell.Row:=⟨64,654,12,2,49,some 49,30,some 30,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1792,EarlyJoinAxisChoices.test1793]⟩
theorem check4804:(cell4804.cap (5:Fin 18)).grade<cell4804.lowerGrade-cell4804.off:=by decide +kernel
def cell4805:EarlyJoinPairCell.Row:=⟨64,654,12,2,49,some 49,31,some 31,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1793,EarlyJoinAxisChoices.test1794]⟩
theorem check4805:(cell4805.cap (5:Fin 18)).grade<cell4805.lowerGrade-cell4805.off:=by decide +kernel
def cell4806:EarlyJoinPairCell.Row:=⟨64,654,12,2,49,some 49,32,some 32,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1795]⟩
theorem check4806:(cell4806.cap (5:Fin 18)).grade<cell4806.lowerGrade-cell4806.off:=by decide +kernel
def cell4807:EarlyJoinPairCell.Row:=⟨64,654,12,2,49,some 49,33,some 33,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1796]⟩
theorem check4807:(cell4807.cap (5:Fin 18)).grade<cell4807.lowerGrade-cell4807.off:=by decide +kernel
def cell4808:EarlyJoinPairCell.Row:=⟨64,654,12,2,49,some 49,34,some 34,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1797]⟩
theorem check4808:(cell4808.cap (5:Fin 18)).grade<cell4808.lowerGrade-cell4808.off:=by decide +kernel
def cell4809:EarlyJoinPairCell.Row:=⟨64,654,12,2,49,some 49,35,some 35,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1798]⟩
theorem check4809:(cell4809.cap (5:Fin 18)).grade<cell4809.lowerGrade-cell4809.off:=by decide +kernel
def cell4810:EarlyJoinPairCell.Row:=⟨64,654,12,2,49,some 49,36,some 36,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1799]⟩
theorem check4810:(cell4810.cap (5:Fin 18)).grade<cell4810.lowerGrade-cell4810.off:=by decide +kernel
def cell4811:EarlyJoinPairCell.Row:=⟨64,654,12,2,49,some 49,37,some 37,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check4811:(cell4811.cap (5:Fin 18)).grade<cell4811.lowerGrade-cell4811.off:=by decide +kernel
def cell4812:EarlyJoinPairCell.Row:=⟨64,654,12,2,49,some 49,38,some 38,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1798,EarlyJoinAxisChoices.test1800]⟩
theorem check4812:(cell4812.cap (5:Fin 18)).grade<cell4812.lowerGrade-cell4812.off:=by decide +kernel
def cell4813:EarlyJoinPairCell.Row:=⟨64,654,12,2,49,some 49,39,some 39,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802]⟩
theorem check4813:(cell4813.cap (5:Fin 18)).grade<cell4813.lowerGrade-cell4813.off:=by decide +kernel
def cell4814:EarlyJoinPairCell.Row:=⟨64,654,12,2,49,some 49,40,some 40,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1803]⟩
theorem check4814:(cell4814.cap (5:Fin 18)).grade<cell4814.lowerGrade-cell4814.off:=by decide +kernel
def cell4815:EarlyJoinPairCell.Row:=⟨64,654,12,2,49,some 49,41,some 41,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check4815:(cell4815.cap (5:Fin 18)).grade<cell4815.lowerGrade-cell4815.off:=by decide +kernel
def cell4816:EarlyJoinPairCell.Row:=⟨64,654,12,2,49,some 49,42,some 42,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1804]⟩
theorem check4816:(cell4816.cap (5:Fin 18)).grade<cell4816.lowerGrade-cell4816.off:=by decide +kernel
def cell4817:EarlyJoinPairCell.Row:=⟨64,654,12,2,49,some 49,43,some 43,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1806]⟩
theorem check4817:(cell4817.cap (5:Fin 18)).grade<cell4817.lowerGrade-cell4817.off:=by decide +kernel
def cell4818:EarlyJoinPairCell.Row:=⟨64,654,12,2,49,some 49,44,some 44,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1807]⟩
theorem check4818:(cell4818.cap (5:Fin 18)).grade<cell4818.lowerGrade-cell4818.off:=by decide +kernel
def cell4819:EarlyJoinPairCell.Row:=⟨64,654,12,2,49,some 49,45,some 45,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1808]⟩
theorem check4819:(cell4819.cap (5:Fin 18)).grade<cell4819.lowerGrade-cell4819.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source3003

-- Source: Research6969.PairReceipts241
section Z6969Source3004
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell4820:EarlyJoinPairCell.Row:=⟨64,654,12,2,49,some 49,46,some 46,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check4820:(cell4820.cap (5:Fin 18)).grade<cell4820.lowerGrade-cell4820.off:=by decide +kernel
def cell4821:EarlyJoinPairCell.Row:=⟨64,654,12,2,49,some 49,47,some 47,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1802,EarlyJoinAxisChoices.test1809]⟩
theorem check4821:(cell4821.cap (5:Fin 18)).grade<cell4821.lowerGrade-cell4821.off:=by decide +kernel
def cell4822:EarlyJoinPairCell.Row:=⟨64,654,12,2,49,some 49,48,some 48,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1809,EarlyJoinAxisChoices.test1811]⟩
theorem check4822:(cell4822.cap (5:Fin 18)).grade<cell4822.lowerGrade-cell4822.off:=by decide +kernel
def cell4823:EarlyJoinPairCell.Row:=⟨64,654,12,2,49,some 49,49,some 49,257319,[EarlyJoinMeasuredChoices.test62],[EarlyJoinAxisChoices.test1812]⟩
theorem check4823:(cell4823.cap (5:Fin 18)).grade<cell4823.lowerGrade-cell4823.off:=by decide +kernel
private def rows4824 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨64,654,12,2,48,some 48,0,some 0,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test61],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,1,some 1,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test61],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,2,some 2,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test61],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,3,some 3,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test61],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,4,some 4,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test61],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,5,some 5,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test61],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,6,some 6,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test61],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,7,some 7,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test61],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,8,some 8,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test61],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,9,some 9,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test61],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,10,some 10,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test61],[]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,11,some 11,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test61],[EarlyJoinAxisChoices.test1774]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,12,some 12,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test61],[EarlyJoinAxisChoices.test1775]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,13,some 13,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test61],[EarlyJoinAxisChoices.test1776]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,14,some 14,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test61],[EarlyJoinAxisChoices.test1777]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,15,some 15,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test61],[EarlyJoinAxisChoices.test1778]⟩,5,separateWhole⟩]
private theorem paid4824 : EarlyJoinStockPairs.checked rows4824 = true := by decide +kernel
theorem route4824 (i : Fin 16) : (rows4824.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4824 i

end Research6969.EarlyJoinPairReceipts
end Z6969Source3004

-- Source: Research6969.PairReceipts242
section Z6969Source3005
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows4840 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨64,654,12,2,48,some 48,16,some 16,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test61],[EarlyJoinAxisChoices.test1779]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,17,some 17,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test61],[EarlyJoinAxisChoices.test1780]⟩,5,separateWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,18,some 18,257319,[EarlyJoinMeasuredChoices.test58,EarlyJoinMeasuredChoices.test61],[EarlyJoinAxisChoices.test1781]⟩,5,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,19,some 19,257319,[EarlyJoinMeasuredChoices.test61],[EarlyJoinAxisChoices.test1782]⟩,5,markedAxisWhole⟩,
  ⟨⟨64,654,12,2,48,some 48,20,some 20,257319,[EarlyJoinMeasuredChoices.test61],[EarlyJoinAxisChoices.test1783]⟩,5,markedAxisWhole⟩]
private theorem paid4840 : EarlyJoinStockPairs.checked rows4840 = true := by decide +kernel
theorem route4840 (i : Fin 5) : (rows4840.get i).Done :=
  EarlyJoinStockPairs.doneAt paid4840 i

def cell4845:EarlyJoinPairCell.Row:=⟨64,654,12,2,48,some 48,21,some 21,257319,[EarlyJoinMeasuredChoices.test61],[EarlyJoinAxisChoices.test1784]⟩
theorem check4845:(cell4845.cap (5:Fin 18)).grade<cell4845.lowerGrade-cell4845.off:=by decide +kernel
def cell4846:EarlyJoinPairCell.Row:=⟨64,654,12,2,48,some 48,22,some 22,257319,[EarlyJoinMeasuredChoices.test61],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1785]⟩
theorem check4846:(cell4846.cap (5:Fin 18)).grade<cell4846.lowerGrade-cell4846.off:=by decide +kernel
def cell4847:EarlyJoinPairCell.Row:=⟨64,654,12,2,48,some 48,23,some 23,257319,[EarlyJoinMeasuredChoices.test61],[EarlyJoinAxisChoices.test1784,EarlyJoinAxisChoices.test1786]⟩
theorem check4847:(cell4847.cap (5:Fin 18)).grade<cell4847.lowerGrade-cell4847.off:=by decide +kernel
def cell4848:EarlyJoinPairCell.Row:=⟨64,654,12,2,48,some 48,24,some 24,257319,[EarlyJoinMeasuredChoices.test61],[EarlyJoinAxisChoices.test1787]⟩
theorem check4848:(cell4848.cap (5:Fin 18)).grade<cell4848.lowerGrade-cell4848.off:=by decide +kernel
def cell4849:EarlyJoinPairCell.Row:=⟨64,654,12,2,48,some 48,25,some 25,257319,[EarlyJoinMeasuredChoices.test61],[EarlyJoinAxisChoices.test1788]⟩
theorem check4849:(cell4849.cap (5:Fin 18)).grade<cell4849.lowerGrade-cell4849.off:=by decide +kernel
def cell4850:EarlyJoinPairCell.Row:=⟨64,654,12,2,48,some 48,26,some 26,257319,[EarlyJoinMeasuredChoices.test61],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1789]⟩
theorem check4850:(cell4850.cap (5:Fin 18)).grade<cell4850.lowerGrade-cell4850.off:=by decide +kernel
def cell4851:EarlyJoinPairCell.Row:=⟨64,654,12,2,48,some 48,27,some 27,257319,[EarlyJoinMeasuredChoices.test61],[EarlyJoinAxisChoices.test1788,EarlyJoinAxisChoices.test1790]⟩
theorem check4851:(cell4851.cap (5:Fin 18)).grade<cell4851.lowerGrade-cell4851.off:=by decide +kernel
def cell4852:EarlyJoinPairCell.Row:=⟨64,654,12,2,48,some 48,28,some 28,257319,[EarlyJoinMeasuredChoices.test61],[EarlyJoinAxisChoices.test1791]⟩
theorem check4852:(cell4852.cap (5:Fin 18)).grade<cell4852.lowerGrade-cell4852.off:=by decide +kernel
def cell4853:EarlyJoinPairCell.Row:=⟨64,654,12,2,48,some 48,29,some 29,257319,[EarlyJoinMeasuredChoices.test61],[EarlyJoinAxisChoices.test1791,EarlyJoinAxisChoices.test1792]⟩
theorem check4853:(cell4853.cap (5:Fin 18)).grade<cell4853.lowerGrade-cell4853.off:=by decide +kernel
def cell4854:EarlyJoinPairCell.Row:=⟨64,654,12,2,48,some 48,30,some 30,257319,[EarlyJoinMeasuredChoices.test61],[EarlyJoinAxisChoices.test1792,EarlyJoinAxisChoices.test1793]⟩
theorem check4854:(cell4854.cap (5:Fin 18)).grade<cell4854.lowerGrade-cell4854.off:=by decide +kernel
def cell4855:EarlyJoinPairCell.Row:=⟨64,654,12,2,48,some 48,31,some 31,257319,[EarlyJoinMeasuredChoices.test61],[EarlyJoinAxisChoices.test1793,EarlyJoinAxisChoices.test1794]⟩
theorem check4855:(cell4855.cap (5:Fin 18)).grade<cell4855.lowerGrade-cell4855.off:=by decide +kernel
def cell4856:EarlyJoinPairCell.Row:=⟨64,654,12,2,48,some 48,32,some 32,257319,[EarlyJoinMeasuredChoices.test61],[EarlyJoinAxisChoices.test1795]⟩
theorem check4856:(cell4856.cap (5:Fin 18)).grade<cell4856.lowerGrade-cell4856.off:=by decide +kernel
def cell4857:EarlyJoinPairCell.Row:=⟨64,654,12,2,48,some 48,33,some 33,257319,[EarlyJoinMeasuredChoices.test61],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1796]⟩
theorem check4857:(cell4857.cap (5:Fin 18)).grade<cell4857.lowerGrade-cell4857.off:=by decide +kernel
def cell4858:EarlyJoinPairCell.Row:=⟨64,654,12,2,48,some 48,34,some 34,257319,[EarlyJoinMeasuredChoices.test61],[EarlyJoinAxisChoices.test1795,EarlyJoinAxisChoices.test1797]⟩
theorem check4858:(cell4858.cap (5:Fin 18)).grade<cell4858.lowerGrade-cell4858.off:=by decide +kernel
def cell4859:EarlyJoinPairCell.Row:=⟨64,654,12,2,48,some 48,35,some 35,257319,[EarlyJoinMeasuredChoices.test61],[EarlyJoinAxisChoices.test1798]⟩
theorem check4859:(cell4859.cap (5:Fin 18)).grade<cell4859.lowerGrade-cell4859.off:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source3005

-- Source: Research6969.EarlyJoinHardFit6At070
section Z6969Source3006
set_option autoImplicit true
namespace Research6969.EarlyJoinHardFit6At070
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (EarlyJoinPairReceipts.route4873 5)
private def leaf1 := (EarlyJoinPairReceipts.route4873 6)
private def weight2 := EarlyJoinPairRoute.weight 294092 leaf0 leaf1
theorem case70: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,43,some 44⟩:=EarlyJoinPairRoute.start _ weight2
private def leaf3 := (EarlyJoinPairReceipts.route4873 4)
theorem case71: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,45,some 46⟩:=EarlyJoinPairRoute.start _ leaf3
private def leaf4 := (EarlyJoinPairReceipts.route4873 0)
private def terminalLeaf7020 := (EarlyJoinPairReceipts.route4873 1)
private def terminalLeaf7021 := (EarlyJoinPairReceipts.route4873 2)
private def terminalLeaf7022 := (EarlyJoinPairReceipts.route4873 3)
private theorem leaf5:EarlyJoinPairRoute.Done (5:Fin 18) ⟨⟨64,654,12,2,47,some 47⟩,0,none,300246,none⟩:=(EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axis 17 terminalLeaf7020 (EarlyJoinPairRoute.axis 27 terminalLeaf7021 terminalLeaf7022)))
private def weight6 := EarlyJoinPairRoute.weight 300246 leaf4 leaf5
theorem case72: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,47,some 47⟩:=EarlyJoinPairRoute.start _ weight6
private theorem allAxes104:EarlyJoinPairRoute.Done (5:Fin 18) ⟨⟨64,654,12,2,48,some 48⟩,0,none,257319,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 48 ⟨
    (EarlyJoinPairReceipts.route4824 0),
    (EarlyJoinPairReceipts.route4824 1),
    (EarlyJoinPairReceipts.route4824 2),
    (EarlyJoinPairReceipts.route4824 3),
    (EarlyJoinPairReceipts.route4824 4),
    (EarlyJoinPairReceipts.route4824 5),
    (EarlyJoinPairReceipts.route4824 6),
    (EarlyJoinPairReceipts.route4824 7),
    (EarlyJoinPairReceipts.route4824 8),
    (EarlyJoinPairReceipts.route4824 9),
    (EarlyJoinPairReceipts.route4824 10),
    (EarlyJoinPairReceipts.route4824 11),
    (EarlyJoinPairReceipts.route4824 12),
    (EarlyJoinPairReceipts.route4824 13),
    (EarlyJoinPairReceipts.route4824 14),
    (EarlyJoinPairReceipts.route4824 15),
    (EarlyJoinPairReceipts.route4840 0),
    (EarlyJoinPairReceipts.route4840 1),
    (EarlyJoinPairReceipts.route4840 2),
    (EarlyJoinPairReceipts.route4840 3),
    (EarlyJoinPairReceipts.route4840 4),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4845 EarlyJoinPairReceipts.check4845 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4846 EarlyJoinPairReceipts.check4846 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4847 EarlyJoinPairReceipts.check4847 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4848 EarlyJoinPairReceipts.check4848 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4849 EarlyJoinPairReceipts.check4849 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4850 EarlyJoinPairReceipts.check4850 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4851 EarlyJoinPairReceipts.check4851 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4852 EarlyJoinPairReceipts.check4852 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4853 EarlyJoinPairReceipts.check4853 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4854 EarlyJoinPairReceipts.check4854 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4855 EarlyJoinPairReceipts.check4855 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4856 EarlyJoinPairReceipts.check4856 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4857 EarlyJoinPairReceipts.check4857 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4858 EarlyJoinPairReceipts.check4858 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4859 EarlyJoinPairReceipts.check4859 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4860 EarlyJoinPairReceipts.check4860 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4861 EarlyJoinPairReceipts.check4861 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4862 EarlyJoinPairReceipts.check4862 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4863 EarlyJoinPairReceipts.check4863 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4864 EarlyJoinPairReceipts.check4864 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4865 EarlyJoinPairReceipts.check4865 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4866 EarlyJoinPairReceipts.check4866 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4867 EarlyJoinPairReceipts.check4867 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4868 EarlyJoinPairReceipts.check4868 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4869 EarlyJoinPairReceipts.check4869 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4870 EarlyJoinPairReceipts.check4870 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4871 EarlyJoinPairReceipts.check4871 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4872 EarlyJoinPairReceipts.check4872 (none),
    trivial⟩)
theorem case73: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,48,some 48⟩:=EarlyJoinPairRoute.start _ allAxes104
private theorem allAxes204:EarlyJoinPairRoute.Done (5:Fin 18) ⟨⟨64,654,12,2,49,some 49⟩,0,none,257319,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 49 ⟨
    (EarlyJoinPairReceipts.route4774 0),
    (EarlyJoinPairReceipts.route4774 1),
    (EarlyJoinPairReceipts.route4774 2),
    (EarlyJoinPairReceipts.route4774 3),
    (EarlyJoinPairReceipts.route4774 4),
    (EarlyJoinPairReceipts.route4774 5),
    (EarlyJoinPairReceipts.route4780 0),
    (EarlyJoinPairReceipts.route4780 1),
    (EarlyJoinPairReceipts.route4780 2),
    (EarlyJoinPairReceipts.route4780 3),
    (EarlyJoinPairReceipts.route4780 4),
    (EarlyJoinPairReceipts.route4780 5),
    (EarlyJoinPairReceipts.route4780 6),
    (EarlyJoinPairReceipts.route4780 7),
    (EarlyJoinPairReceipts.route4780 8),
    (EarlyJoinPairReceipts.route4780 9),
    (EarlyJoinPairReceipts.route4780 10),
    (EarlyJoinPairReceipts.route4780 11),
    (EarlyJoinPairReceipts.route4780 12),
    (EarlyJoinPairReceipts.route4780 13),
    (EarlyJoinPairReceipts.route4780 14),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4795 EarlyJoinPairReceipts.check4795 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4796 EarlyJoinPairReceipts.check4796 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4797 EarlyJoinPairReceipts.check4797 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4798 EarlyJoinPairReceipts.check4798 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4799 EarlyJoinPairReceipts.check4799 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4800 EarlyJoinPairReceipts.check4800 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4801 EarlyJoinPairReceipts.check4801 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4802 EarlyJoinPairReceipts.check4802 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4803 EarlyJoinPairReceipts.check4803 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4804 EarlyJoinPairReceipts.check4804 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4805 EarlyJoinPairReceipts.check4805 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4806 EarlyJoinPairReceipts.check4806 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4807 EarlyJoinPairReceipts.check4807 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4808 EarlyJoinPairReceipts.check4808 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4809 EarlyJoinPairReceipts.check4809 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4810 EarlyJoinPairReceipts.check4810 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4811 EarlyJoinPairReceipts.check4811 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4812 EarlyJoinPairReceipts.check4812 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4813 EarlyJoinPairReceipts.check4813 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4814 EarlyJoinPairReceipts.check4814 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4815 EarlyJoinPairReceipts.check4815 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4816 EarlyJoinPairReceipts.check4816 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4817 EarlyJoinPairReceipts.check4817 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4818 EarlyJoinPairReceipts.check4818 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4819 EarlyJoinPairReceipts.check4819 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4820 EarlyJoinPairReceipts.check4820 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4821 EarlyJoinPairReceipts.check4821 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4822 EarlyJoinPairReceipts.check4822 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4823 EarlyJoinPairReceipts.check4823 (none),
    trivial⟩)
theorem case74: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,49,some 49⟩:=EarlyJoinPairRoute.start _ allAxes204
private theorem allAxes306:EarlyJoinPairRoute.Done (5:Fin 18) ⟨⟨64,654,12,2,50,some 50⟩,0,none,257319,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 50 ⟨
    (EarlyJoinPairReceipts.route4723 0),
    (EarlyJoinPairReceipts.route4723 1),
    (EarlyJoinPairReceipts.route4723 2),
    (EarlyJoinPairReceipts.route4723 3),
    (EarlyJoinPairReceipts.route4723 4),
    (EarlyJoinPairReceipts.route4723 5),
    (EarlyJoinPairReceipts.route4723 6),
    (EarlyJoinPairReceipts.route4723 7),
    (EarlyJoinPairReceipts.route4723 8),
    (EarlyJoinPairReceipts.route4723 9),
    (EarlyJoinPairReceipts.route4723 10),
    (EarlyJoinPairReceipts.route4723 11),
    (EarlyJoinPairReceipts.route4723 12),
    (EarlyJoinPairReceipts.route4723 13),
    (EarlyJoinPairReceipts.route4723 14),
    (EarlyJoinPairReceipts.route4723 15),
    (EarlyJoinPairReceipts.route4723 16),
    (EarlyJoinPairReceipts.route4740 0),
    (EarlyJoinPairReceipts.route4740 1),
    (EarlyJoinPairReceipts.route4740 2),
    (EarlyJoinPairReceipts.route4740 3),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4744 EarlyJoinPairReceipts.check4744 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4745 EarlyJoinPairReceipts.check4745 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4746 EarlyJoinPairReceipts.check4746 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4747 EarlyJoinPairReceipts.check4747 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4748 EarlyJoinPairReceipts.check4748 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4749 EarlyJoinPairReceipts.check4749 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4750 EarlyJoinPairReceipts.check4750 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4751 EarlyJoinPairReceipts.check4751 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4752 EarlyJoinPairReceipts.check4752 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4753 EarlyJoinPairReceipts.check4753 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4754 EarlyJoinPairReceipts.check4754 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4755 EarlyJoinPairReceipts.check4755 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4756 EarlyJoinPairReceipts.check4756 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4757 EarlyJoinPairReceipts.check4757 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4758 EarlyJoinPairReceipts.check4758 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4759 EarlyJoinPairReceipts.check4759 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4760 EarlyJoinPairReceipts.check4760 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4761 EarlyJoinPairReceipts.check4761 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4762 EarlyJoinPairReceipts.check4762 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4763 EarlyJoinPairReceipts.check4763 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4764 EarlyJoinPairReceipts.check4764 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4765 EarlyJoinPairReceipts.check4765 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4766 EarlyJoinPairReceipts.check4766 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4767 EarlyJoinPairReceipts.check4767 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4768 EarlyJoinPairReceipts.check4768 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4769 EarlyJoinPairReceipts.check4769 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4770 EarlyJoinPairReceipts.check4770 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4771 EarlyJoinPairReceipts.check4771 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4772 EarlyJoinPairReceipts.check4772 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4773 EarlyJoinPairReceipts.check4773 (none),
    trivial⟩)
theorem case75: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,50,some 50⟩:=EarlyJoinPairRoute.start _ allAxes306
private theorem allAxes410:EarlyJoinPairRoute.Done (5:Fin 18) ⟨⟨64,654,12,2,51,some 51⟩,0,none,257319,none⟩:=
  EarlyJoinPairRoute.axes_of_total (EarlyJoinPairRoute.axesOfRun 0 51 ⟨
    (EarlyJoinPairReceipts.route4660 10),
    (EarlyJoinPairReceipts.route4660 11),
    (EarlyJoinPairReceipts.route4660 12),
    (EarlyJoinPairReceipts.route4660 13),
    (EarlyJoinPairReceipts.route4660 14),
    (EarlyJoinPairReceipts.route4660 15),
    (EarlyJoinPairReceipts.route4660 16),
    (EarlyJoinPairReceipts.route4660 17),
    (EarlyJoinPairReceipts.route4660 18),
    (EarlyJoinPairReceipts.route4680 0),
    (EarlyJoinPairReceipts.route4680 1),
    (EarlyJoinPairReceipts.route4680 2),
    (EarlyJoinPairReceipts.route4680 3),
    (EarlyJoinPairReceipts.route4680 4),
    (EarlyJoinPairReceipts.route4680 5),
    (EarlyJoinPairReceipts.route4680 6),
    (EarlyJoinPairReceipts.route4680 7),
    (EarlyJoinPairReceipts.route4680 8),
    (EarlyJoinPairReceipts.route4680 9),
    (EarlyJoinPairReceipts.route4680 10),
    (EarlyJoinPairReceipts.route4680 11),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4692 EarlyJoinPairReceipts.check4692 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4693 EarlyJoinPairReceipts.check4693 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4694 EarlyJoinPairReceipts.check4694 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4695 EarlyJoinPairReceipts.check4695 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4696 EarlyJoinPairReceipts.check4696 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4697 EarlyJoinPairReceipts.check4697 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4698 EarlyJoinPairReceipts.check4698 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4699 EarlyJoinPairReceipts.check4699 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4700 EarlyJoinPairReceipts.check4700 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4701 EarlyJoinPairReceipts.check4701 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4702 EarlyJoinPairReceipts.check4702 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4703 EarlyJoinPairReceipts.check4703 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4704 EarlyJoinPairReceipts.check4704 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4705 EarlyJoinPairReceipts.check4705 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4706 EarlyJoinPairReceipts.check4706 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4707 EarlyJoinPairReceipts.check4707 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4708 EarlyJoinPairReceipts.check4708 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4709 EarlyJoinPairReceipts.check4709 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4710 EarlyJoinPairReceipts.check4710 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4711 EarlyJoinPairReceipts.check4711 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4712 EarlyJoinPairReceipts.check4712 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4713 EarlyJoinPairReceipts.check4713 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4714 EarlyJoinPairReceipts.check4714 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4715 EarlyJoinPairReceipts.check4715 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4716 EarlyJoinPairReceipts.check4716 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4717 EarlyJoinPairReceipts.check4717 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4718 EarlyJoinPairReceipts.check4718 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4719 EarlyJoinPairReceipts.check4719 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4720 EarlyJoinPairReceipts.check4720 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4721 EarlyJoinPairReceipts.check4721 (none),
    EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4722 EarlyJoinPairReceipts.check4722 (none),
    trivial⟩)
theorem case76: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,51,some 51⟩:=EarlyJoinPairRoute.start _ allAxes410
private def leaf411 := (EarlyJoinPairReceipts.route4660 9)
private theorem leaf412:EarlyJoinPairRoute.Done (5:Fin 18) ⟨⟨64,654,12,2,52,some 52⟩,0,none,288407,none⟩:=EarlyJoinPairLeaves.excluded EarlyJoinPairReceipts.cell4670 EarlyJoinPairReceipts.check4670 (none)
private def weight413 := EarlyJoinPairRoute.weight 288407 leaf411 leaf412
theorem case77: EarlyJoinNormalRoute.Done (5:Fin 18) ⟨64,654,12,2,52,some 52⟩:=EarlyJoinPairRoute.start _ weight413
end Research6969.EarlyJoinHardFit6At070
end Z6969Source3006

-- Source: Research6969.EarlyJoinHardComplete6
section Z6969Source3007
set_option autoImplicit true
namespace Research6969.EarlyJoinHardComplete6
open EarlyJoinNormalRoute
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
private theorem covered0_4 (j:Fin EarlyJoinHighPendingSeed6.regions.size) (l:0≤j.val) (h:j.val<4):Done (5:Fin 18) (EarlyJoinHighPendingSeed6.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit6At000.case0
  · exact EarlyJoinHardFit6At000.case1
  · exact EarlyJoinHardFit6At000.case2
  · exact EarlyJoinHardFit6At000.case3
private theorem covered4_9 (j:Fin EarlyJoinHighPendingSeed6.regions.size) (l:4≤j.val) (h:j.val<9):Done (5:Fin 18) (EarlyJoinHighPendingSeed6.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit6At000.case4
  · exact EarlyJoinHardFit6At000.case5
  · exact EarlyJoinHardFit6At000.case6
  · exact EarlyJoinHardFit6At000.case7
  · exact EarlyJoinHardFit6At000.case8
private theorem covered0_9 (j:Fin EarlyJoinHighPendingSeed6.regions.size) (l:0≤j.val) (h:j.val<9):Done (5:Fin 18) (EarlyJoinHighPendingSeed6.atIndex j):=by
  by_cases low:j.val<4
  · exact covered0_4 j l low
  · exact covered4_9 j (by omega) h
private theorem covered9_14 (j:Fin EarlyJoinHighPendingSeed6.regions.size) (l:9≤j.val) (h:j.val<14):Done (5:Fin 18) (EarlyJoinHighPendingSeed6.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit6At000.case9
  · exact EarlyJoinHardFit6At010.case10
  · exact EarlyJoinHardFit6At010.case11
  · exact EarlyJoinHardFit6At010.case12
  · exact EarlyJoinHardFit6At010.case13
private theorem covered14_19 (j:Fin EarlyJoinHighPendingSeed6.regions.size) (l:14≤j.val) (h:j.val<19):Done (5:Fin 18) (EarlyJoinHighPendingSeed6.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit6At010.case14
  · exact EarlyJoinHardFit6At010.case15
  · exact EarlyJoinHardFit6At010.case16
  · exact EarlyJoinHardFit6At010.case17
  · exact EarlyJoinHardFit6At010.case18
private theorem covered9_19 (j:Fin EarlyJoinHighPendingSeed6.regions.size) (l:9≤j.val) (h:j.val<19):Done (5:Fin 18) (EarlyJoinHighPendingSeed6.atIndex j):=by
  by_cases low:j.val<14
  · exact covered9_14 j l low
  · exact covered14_19 j (by omega) h
private theorem covered0_19 (j:Fin EarlyJoinHighPendingSeed6.regions.size) (l:0≤j.val) (h:j.val<19):Done (5:Fin 18) (EarlyJoinHighPendingSeed6.atIndex j):=by
  by_cases low:j.val<9
  · exact covered0_9 j l low
  · exact covered9_19 j (by omega) h
private theorem covered19_24 (j:Fin EarlyJoinHighPendingSeed6.regions.size) (l:19≤j.val) (h:j.val<24):Done (5:Fin 18) (EarlyJoinHighPendingSeed6.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit6At010.case19
  · exact EarlyJoinHardFit6At020.case20
  · exact EarlyJoinHardFit6At020.case21
  · exact EarlyJoinHardFit6At020.case22
  · exact EarlyJoinHardFit6At020.case23
private theorem covered24_29 (j:Fin EarlyJoinHighPendingSeed6.regions.size) (l:24≤j.val) (h:j.val<29):Done (5:Fin 18) (EarlyJoinHighPendingSeed6.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit6At020.case24
  · exact EarlyJoinHardFit6At020.case25
  · exact EarlyJoinHardFit6At020.case26
  · exact EarlyJoinHardFit6At020.case27
  · exact EarlyJoinHardFit6At020.case28
private theorem covered19_29 (j:Fin EarlyJoinHighPendingSeed6.regions.size) (l:19≤j.val) (h:j.val<29):Done (5:Fin 18) (EarlyJoinHighPendingSeed6.atIndex j):=by
  by_cases low:j.val<24
  · exact covered19_24 j l low
  · exact covered24_29 j (by omega) h
private theorem covered29_34 (j:Fin EarlyJoinHighPendingSeed6.regions.size) (l:29≤j.val) (h:j.val<34):Done (5:Fin 18) (EarlyJoinHighPendingSeed6.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit6At020.case29
  · exact EarlyJoinHardFit6At030.case30
  · exact EarlyJoinHardFit6At030.case31
  · exact EarlyJoinHardFit6At030.case32
  · exact EarlyJoinHardFit6At030.case33
private theorem covered34_39 (j:Fin EarlyJoinHighPendingSeed6.regions.size) (l:34≤j.val) (h:j.val<39):Done (5:Fin 18) (EarlyJoinHighPendingSeed6.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit6At030.case34
  · exact EarlyJoinHardFit6At030.case35
  · exact EarlyJoinHardFit6At030.case36
  · exact EarlyJoinHardFit6At030.case37
  · exact EarlyJoinHardFit6At030.case38
private theorem covered29_39 (j:Fin EarlyJoinHighPendingSeed6.regions.size) (l:29≤j.val) (h:j.val<39):Done (5:Fin 18) (EarlyJoinHighPendingSeed6.atIndex j):=by
  by_cases low:j.val<34
  · exact covered29_34 j l low
  · exact covered34_39 j (by omega) h
private theorem covered19_39 (j:Fin EarlyJoinHighPendingSeed6.regions.size) (l:19≤j.val) (h:j.val<39):Done (5:Fin 18) (EarlyJoinHighPendingSeed6.atIndex j):=by
  by_cases low:j.val<29
  · exact covered19_29 j l low
  · exact covered29_39 j (by omega) h
private theorem covered0_39 (j:Fin EarlyJoinHighPendingSeed6.regions.size) (l:0≤j.val) (h:j.val<39):Done (5:Fin 18) (EarlyJoinHighPendingSeed6.atIndex j):=by
  by_cases low:j.val<19
  · exact covered0_19 j l low
  · exact covered19_39 j (by omega) h
private theorem covered39_43 (j:Fin EarlyJoinHighPendingSeed6.regions.size) (l:39≤j.val) (h:j.val<43):Done (5:Fin 18) (EarlyJoinHighPendingSeed6.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit6At030.case39
  · exact EarlyJoinHardFit6At040.case40
  · exact EarlyJoinHardFit6At040.case41
  · exact EarlyJoinHardFit6At040.case42
private theorem covered43_48 (j:Fin EarlyJoinHighPendingSeed6.regions.size) (l:43≤j.val) (h:j.val<48):Done (5:Fin 18) (EarlyJoinHighPendingSeed6.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit6At040.case43
  · exact EarlyJoinHardFit6At040.case44
  · exact EarlyJoinHardFit6At040.case45
  · exact EarlyJoinHardFit6At040.case46
  · exact EarlyJoinHardFit6At040.case47
private theorem covered39_48 (j:Fin EarlyJoinHighPendingSeed6.regions.size) (l:39≤j.val) (h:j.val<48):Done (5:Fin 18) (EarlyJoinHighPendingSeed6.atIndex j):=by
  by_cases low:j.val<43
  · exact covered39_43 j l low
  · exact covered43_48 j (by omega) h
private theorem covered48_53 (j:Fin EarlyJoinHighPendingSeed6.regions.size) (l:48≤j.val) (h:j.val<53):Done (5:Fin 18) (EarlyJoinHighPendingSeed6.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit6At040.case48
  · exact EarlyJoinHardFit6At040.case49
  · exact EarlyJoinHardFit6At050.case50
  · exact EarlyJoinHardFit6At050.case51
  · exact EarlyJoinHardFit6At050.case52
private theorem covered53_58 (j:Fin EarlyJoinHighPendingSeed6.regions.size) (l:53≤j.val) (h:j.val<58):Done (5:Fin 18) (EarlyJoinHighPendingSeed6.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit6At050.case53
  · exact EarlyJoinHardFit6At050.case54
  · exact EarlyJoinHardFit6At050.case55
  · exact EarlyJoinHardFit6At050.case56
  · exact EarlyJoinHardFit6At050.case57
private theorem covered48_58 (j:Fin EarlyJoinHighPendingSeed6.regions.size) (l:48≤j.val) (h:j.val<58):Done (5:Fin 18) (EarlyJoinHighPendingSeed6.atIndex j):=by
  by_cases low:j.val<53
  · exact covered48_53 j l low
  · exact covered53_58 j (by omega) h
private theorem covered39_58 (j:Fin EarlyJoinHighPendingSeed6.regions.size) (l:39≤j.val) (h:j.val<58):Done (5:Fin 18) (EarlyJoinHighPendingSeed6.atIndex j):=by
  by_cases low:j.val<48
  · exact covered39_48 j l low
  · exact covered48_58 j (by omega) h
private theorem covered58_63 (j:Fin EarlyJoinHighPendingSeed6.regions.size) (l:58≤j.val) (h:j.val<63):Done (5:Fin 18) (EarlyJoinHighPendingSeed6.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit6At050.case58
  · exact EarlyJoinHardFit6At050.case59
  · exact EarlyJoinHardFit6At060.case60
  · exact EarlyJoinHardFit6At060.case61
  · exact EarlyJoinHardFit6At060.case62
private theorem covered63_68 (j:Fin EarlyJoinHighPendingSeed6.regions.size) (l:63≤j.val) (h:j.val<68):Done (5:Fin 18) (EarlyJoinHighPendingSeed6.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit6At060.case63
  · exact EarlyJoinHardFit6At060.case64
  · exact EarlyJoinHardFit6At060.case65
  · exact EarlyJoinHardFit6At060.case66
  · exact EarlyJoinHardFit6At060.case67
private theorem covered58_68 (j:Fin EarlyJoinHighPendingSeed6.regions.size) (l:58≤j.val) (h:j.val<68):Done (5:Fin 18) (EarlyJoinHighPendingSeed6.atIndex j):=by
  by_cases low:j.val<63
  · exact covered58_63 j l low
  · exact covered63_68 j (by omega) h
private theorem covered68_73 (j:Fin EarlyJoinHighPendingSeed6.regions.size) (l:68≤j.val) (h:j.val<73):Done (5:Fin 18) (EarlyJoinHighPendingSeed6.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit6At060.case68
  · exact EarlyJoinHardFit6At060.case69
  · exact EarlyJoinHardFit6At070.case70
  · exact EarlyJoinHardFit6At070.case71
  · exact EarlyJoinHardFit6At070.case72
private theorem covered73_78 (j:Fin EarlyJoinHighPendingSeed6.regions.size) (l:73≤j.val) (h:j.val<78):Done (5:Fin 18) (EarlyJoinHighPendingSeed6.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact EarlyJoinHardFit6At070.case73
  · exact EarlyJoinHardFit6At070.case74
  · exact EarlyJoinHardFit6At070.case75
  · exact EarlyJoinHardFit6At070.case76
  · exact EarlyJoinHardFit6At070.case77
private theorem covered68_78 (j:Fin EarlyJoinHighPendingSeed6.regions.size) (l:68≤j.val) (h:j.val<78):Done (5:Fin 18) (EarlyJoinHighPendingSeed6.atIndex j):=by
  by_cases low:j.val<73
  · exact covered68_73 j l low
  · exact covered73_78 j (by omega) h
private theorem covered58_78 (j:Fin EarlyJoinHighPendingSeed6.regions.size) (l:58≤j.val) (h:j.val<78):Done (5:Fin 18) (EarlyJoinHighPendingSeed6.atIndex j):=by
  by_cases low:j.val<68
  · exact covered58_68 j l low
  · exact covered68_78 j (by omega) h
private theorem covered39_78 (j:Fin EarlyJoinHighPendingSeed6.regions.size) (l:39≤j.val) (h:j.val<78):Done (5:Fin 18) (EarlyJoinHighPendingSeed6.atIndex j):=by
  by_cases low:j.val<58
  · exact covered39_58 j l low
  · exact covered58_78 j (by omega) h
private theorem covered0_78 (j:Fin EarlyJoinHighPendingSeed6.regions.size) (l:0≤j.val) (h:j.val<78):Done (5:Fin 18) (EarlyJoinHighPendingSeed6.atIndex j):=by
  by_cases low:j.val<39
  · exact covered0_39 j l low
  · exact covered39_78 j (by omega) h
theorem required:EarlyJoinHighPendingSeed6.Required:=fun j=>covered0_78 j (Nat.zero_le _) j.isLt
end Research6969.EarlyJoinHardComplete6
end Z6969Source3007
