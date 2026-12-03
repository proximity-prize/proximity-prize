import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinNormalPower0_6406370027b2826d
import ProximityPrize.SubmissionLower.CP_EarlyJoinStockRoutes36
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows0_7a19f2008429325f
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinMeasuresRows3_46e7a73e92f09c2b

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
-- Source: Research6969.PairReceipts299
section Z6969Source2828
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows5980 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨52,52,10,3,17,some 17,8,some 8,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,17,some 17,9,some 9,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,17,some 17,10,some 10,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,17,some 17,0,some 0,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,17,some 17,1,some 1,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,17,some 17,2,some 2,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,17,some 17,3,some 3,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,17,some 17,4,some 4,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,17,some 17,5,some 5,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,17,some 17,6,some 6,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,17,some 17,7,some 7,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,17,some 17,8,some 8,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,17,some 17,9,some 9,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩]
private theorem paid5980 : EarlyJoinStockPairs.checked rows5980 = true := by decide +kernel
theorem route5980 (i : Fin 13) : (rows5980.get i).Done :=
  EarlyJoinStockPairs.doneAt paid5980 i

def cell5983:EarlyJoinPairCell.Row:=⟨52,52,10,3,17,some 17,11,some 11,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1832]⟩
theorem check5983:EarlyJoinThreeRule.check cell5983 (2:Fin 18)=true:=by decide +kernel
def cell5984:EarlyJoinPairCell.Row:=⟨52,52,10,3,17,some 17,12,some 12,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1833]⟩
theorem check5984:EarlyJoinThreeRule.check cell5984 (2:Fin 18)=true:=by decide +kernel
def cell5985:EarlyJoinPairCell.Row:=⟨52,52,10,3,17,some 17,13,some 13,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1834]⟩
theorem check5985:EarlyJoinThreeRule.check cell5985 (2:Fin 18)=true:=by decide +kernel
def cell5986:EarlyJoinPairCell.Row:=⟨52,52,10,3,17,some 17,14,some 14,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1835]⟩
theorem check5986:EarlyJoinThreeRule.check cell5986 (2:Fin 18)=true:=by decide +kernel
def cell5987:EarlyJoinPairCell.Row:=⟨52,52,10,3,17,some 17,15,some 15,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1836]⟩
theorem check5987:EarlyJoinThreeRule.check cell5987 (2:Fin 18)=true:=by decide +kernel
def cell5988:EarlyJoinPairCell.Row:=⟨52,52,10,3,17,some 17,16,some 16,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1837]⟩
theorem check5988:EarlyJoinThreeRule.check cell5988 (2:Fin 18)=true:=by decide +kernel
def cell5989:EarlyJoinPairCell.Row:=⟨52,52,10,3,17,some 17,17,some 17,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1838]⟩
theorem check5989:EarlyJoinThreeRule.check cell5989 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinPairReceipts
end Z6969Source2828

-- Source: Research6969.PairReceipts300
section Z6969Source2829
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6000 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨53,53,10,3,17,some 17,10,some 10,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,17,some 17,0,some 0,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,17,some 17,1,some 1,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,17,some 17,2,some 2,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,17,some 17,3,some 3,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,17,some 17,4,some 4,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,17,some 17,5,some 5,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,17,some 17,6,some 6,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,17,some 17,7,some 7,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,17,some 17,8,some 8,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,17,some 17,9,some 9,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,17,some 17,10,some 10,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩]
private theorem paid6000 : EarlyJoinStockPairs.checked rows6000 = true := by decide +kernel
theorem route6000 (i : Fin 12) : (rows6000.get i).Done :=
  EarlyJoinStockPairs.doneAt paid6000 i
def cell6001:EarlyJoinPairCell.Row:=⟨53,53,10,3,17,some 17,11,some 11,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1832]⟩
theorem check6001:EarlyJoinThreeRule.check cell6001 (2:Fin 18)=true:=by decide +kernel
def cell6002:EarlyJoinPairCell.Row:=⟨53,53,10,3,17,some 17,12,some 12,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1833]⟩
theorem check6002:EarlyJoinThreeRule.check cell6002 (2:Fin 18)=true:=by decide +kernel
def cell6003:EarlyJoinPairCell.Row:=⟨53,53,10,3,17,some 17,13,some 13,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1834]⟩
theorem check6003:EarlyJoinThreeRule.check cell6003 (2:Fin 18)=true:=by decide +kernel
def cell6004:EarlyJoinPairCell.Row:=⟨53,53,10,3,17,some 17,14,some 14,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1835]⟩
theorem check6004:EarlyJoinThreeRule.check cell6004 (2:Fin 18)=true:=by decide +kernel
def cell6005:EarlyJoinPairCell.Row:=⟨53,53,10,3,17,some 17,15,some 15,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1836]⟩
theorem check6005:EarlyJoinThreeRule.check cell6005 (2:Fin 18)=true:=by decide +kernel
def cell6006:EarlyJoinPairCell.Row:=⟨53,53,10,3,17,some 17,16,some 16,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1837]⟩
theorem check6006:EarlyJoinThreeRule.check cell6006 (2:Fin 18)=true:=by decide +kernel
def cell6007:EarlyJoinPairCell.Row:=⟨53,53,10,3,17,some 17,17,some 17,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1838]⟩
theorem check6007:EarlyJoinThreeRule.check cell6007 (2:Fin 18)=true:=by decide +kernel

def cell6019:EarlyJoinPairCell.Row:=⟨54,54,10,3,17,some 17,11,some 11,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1832]⟩
theorem check6019:EarlyJoinThreeRule.check cell6019 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2829

-- Source: Research6969.PairReceipts301
section Z6969Source2830
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell6020:EarlyJoinPairCell.Row:=⟨54,54,10,3,17,some 17,12,some 12,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1833]⟩
theorem check6020:EarlyJoinThreeRule.check cell6020 (2:Fin 18)=true:=by decide +kernel
def cell6021:EarlyJoinPairCell.Row:=⟨54,54,10,3,17,some 17,13,some 13,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1834]⟩
theorem check6021:EarlyJoinThreeRule.check cell6021 (2:Fin 18)=true:=by decide +kernel
def cell6022:EarlyJoinPairCell.Row:=⟨54,54,10,3,17,some 17,14,some 14,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1835]⟩
theorem check6022:EarlyJoinThreeRule.check cell6022 (2:Fin 18)=true:=by decide +kernel
def cell6023:EarlyJoinPairCell.Row:=⟨54,54,10,3,17,some 17,15,some 15,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1836]⟩
theorem check6023:EarlyJoinThreeRule.check cell6023 (2:Fin 18)=true:=by decide +kernel
def cell6024:EarlyJoinPairCell.Row:=⟨54,54,10,3,17,some 17,16,some 16,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1837]⟩
theorem check6024:EarlyJoinThreeRule.check cell6024 (2:Fin 18)=true:=by decide +kernel
def cell6025:EarlyJoinPairCell.Row:=⟨54,54,10,3,17,some 17,17,some 17,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1838]⟩
theorem check6025:EarlyJoinThreeRule.check cell6025 (2:Fin 18)=true:=by decide +kernel
private def rows6026 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨55,55,10,3,17,some 17,0,some 0,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,17,some 17,1,some 1,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,17,some 17,2,some 2,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,17,some 17,3,some 3,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,17,some 17,4,some 4,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,17,some 17,5,some 5,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,17,some 17,6,some 6,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,17,some 17,7,some 7,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,17,some 17,8,some 8,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,17,some 17,9,some 9,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,17,some 17,10,some 10,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩]
private theorem paid6026 : EarlyJoinStockPairs.checked rows6026 = true := by decide +kernel
theorem route6026 (i : Fin 11) : (rows6026.get i).Done :=
  EarlyJoinStockPairs.doneAt paid6026 i

def cell6037:EarlyJoinPairCell.Row:=⟨55,55,10,3,17,some 17,11,some 11,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1832]⟩
theorem check6037:EarlyJoinThreeRule.check cell6037 (2:Fin 18)=true:=by decide +kernel
def cell6038:EarlyJoinPairCell.Row:=⟨55,55,10,3,17,some 17,12,some 12,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1833]⟩
theorem check6038:EarlyJoinThreeRule.check cell6038 (2:Fin 18)=true:=by decide +kernel
def cell6039:EarlyJoinPairCell.Row:=⟨55,55,10,3,17,some 17,13,some 13,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1834]⟩
theorem check6039:EarlyJoinThreeRule.check cell6039 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2830

-- Source: Research6969.PairReceipts302
section Z6969Source2831
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell6040:EarlyJoinPairCell.Row:=⟨55,55,10,3,17,some 17,14,some 14,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1835]⟩
theorem check6040:EarlyJoinThreeRule.check cell6040 (2:Fin 18)=true:=by decide +kernel
def cell6041:EarlyJoinPairCell.Row:=⟨55,55,10,3,17,some 17,15,some 15,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1836]⟩
theorem check6041:EarlyJoinThreeRule.check cell6041 (2:Fin 18)=true:=by decide +kernel
def cell6042:EarlyJoinPairCell.Row:=⟨55,55,10,3,17,some 17,16,some 16,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1837]⟩
theorem check6042:EarlyJoinThreeRule.check cell6042 (2:Fin 18)=true:=by decide +kernel
def cell6043:EarlyJoinPairCell.Row:=⟨55,55,10,3,17,some 17,17,some 17,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1838]⟩
theorem check6043:EarlyJoinThreeRule.check cell6043 (2:Fin 18)=true:=by decide +kernel
private def rows6044 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨56,56,10,3,17,some 17,0,some 0,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,17,some 17,1,some 1,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,17,some 17,2,some 2,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,17,some 17,3,some 3,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,17,some 17,4,some 4,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,17,some 17,5,some 5,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,17,some 17,6,some 6,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,17,some 17,7,some 7,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,17,some 17,8,some 8,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,17,some 17,9,some 9,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,17,some 17,10,some 10,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,17,some 17,11,some 11,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩]
private theorem paid6044 : EarlyJoinStockPairs.checked rows6044 = true := by decide +kernel
theorem route6044 (i : Fin 12) : (rows6044.get i).Done :=
  EarlyJoinStockPairs.doneAt paid6044 i

def cell6056:EarlyJoinPairCell.Row:=⟨56,56,10,3,17,some 17,12,some 12,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1833]⟩
theorem check6056:EarlyJoinThreeRule.check cell6056 (2:Fin 18)=true:=by decide +kernel
def cell6057:EarlyJoinPairCell.Row:=⟨56,56,10,3,17,some 17,13,some 13,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1834]⟩
theorem check6057:EarlyJoinThreeRule.check cell6057 (2:Fin 18)=true:=by decide +kernel
def cell6058:EarlyJoinPairCell.Row:=⟨56,56,10,3,17,some 17,14,some 14,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1835]⟩
theorem check6058:EarlyJoinThreeRule.check cell6058 (2:Fin 18)=true:=by decide +kernel
def cell6059:EarlyJoinPairCell.Row:=⟨56,56,10,3,17,some 17,15,some 15,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1836]⟩
theorem check6059:EarlyJoinThreeRule.check cell6059 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2831

-- Source: Research6969.PairReceipts303
section Z6969Source2832
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell6060:EarlyJoinPairCell.Row:=⟨56,56,10,3,17,some 17,16,some 16,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1837]⟩
theorem check6060:EarlyJoinThreeRule.check cell6060 (2:Fin 18)=true:=by decide +kernel
def cell6061:EarlyJoinPairCell.Row:=⟨56,56,10,3,17,some 17,17,some 17,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1838]⟩
theorem check6061:EarlyJoinThreeRule.check cell6061 (2:Fin 18)=true:=by decide +kernel
private def rows6062 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨57,57,10,3,17,some 17,0,some 0,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,17,some 17,1,some 1,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,17,some 17,2,some 2,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,17,some 17,3,some 3,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,17,some 17,4,some 4,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,17,some 17,5,some 5,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,17,some 17,6,some 6,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,17,some 17,7,some 7,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,17,some 17,8,some 8,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,17,some 17,9,some 9,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,17,some 17,10,some 10,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,17,some 17,11,some 11,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩]
private theorem paid6062 : EarlyJoinStockPairs.checked rows6062 = true := by decide +kernel
theorem route6062 (i : Fin 12) : (rows6062.get i).Done :=
  EarlyJoinStockPairs.doneAt paid6062 i

def cell6074:EarlyJoinPairCell.Row:=⟨57,57,10,3,17,some 17,12,some 12,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1833]⟩
theorem check6074:EarlyJoinThreeRule.check cell6074 (2:Fin 18)=true:=by decide +kernel
def cell6075:EarlyJoinPairCell.Row:=⟨57,57,10,3,17,some 17,13,some 13,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1834]⟩
theorem check6075:EarlyJoinThreeRule.check cell6075 (2:Fin 18)=true:=by decide +kernel
def cell6076:EarlyJoinPairCell.Row:=⟨57,57,10,3,17,some 17,14,some 14,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1835]⟩
theorem check6076:EarlyJoinThreeRule.check cell6076 (2:Fin 18)=true:=by decide +kernel
def cell6077:EarlyJoinPairCell.Row:=⟨57,57,10,3,17,some 17,15,some 15,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1836]⟩
theorem check6077:EarlyJoinThreeRule.check cell6077 (2:Fin 18)=true:=by decide +kernel
def cell6078:EarlyJoinPairCell.Row:=⟨57,57,10,3,17,some 17,16,some 16,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1837]⟩
theorem check6078:EarlyJoinThreeRule.check cell6078 (2:Fin 18)=true:=by decide +kernel
def cell6079:EarlyJoinPairCell.Row:=⟨57,57,10,3,17,some 17,17,some 17,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1838]⟩
theorem check6079:EarlyJoinThreeRule.check cell6079 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2832

-- Source: Research6969.PairReceipts304
section Z6969Source2833
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6080 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨58,58,10,3,17,some 17,0,some 0,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,17,some 17,1,some 1,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,17,some 17,2,some 2,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,17,some 17,3,some 3,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,17,some 17,4,some 4,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,17,some 17,5,some 5,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,17,some 17,6,some 6,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,17,some 17,7,some 7,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,17,some 17,8,some 8,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,17,some 17,9,some 9,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,17,some 17,10,some 10,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,17,some 17,11,some 11,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,17,some 17,0,some 0,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,17,some 17,1,some 1,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩]
private theorem paid6080 : EarlyJoinStockPairs.checked rows6080 = true := by decide +kernel
theorem route6080 (i : Fin 14) : (rows6080.get i).Done :=
  EarlyJoinStockPairs.doneAt paid6080 i

def cell6092:EarlyJoinPairCell.Row:=⟨58,58,10,3,17,some 17,12,some 12,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1833]⟩
theorem check6092:EarlyJoinThreeRule.check cell6092 (2:Fin 18)=true:=by decide +kernel
def cell6093:EarlyJoinPairCell.Row:=⟨58,58,10,3,17,some 17,13,some 13,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1834]⟩
theorem check6093:EarlyJoinThreeRule.check cell6093 (2:Fin 18)=true:=by decide +kernel
def cell6094:EarlyJoinPairCell.Row:=⟨58,58,10,3,17,some 17,14,some 14,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1835]⟩
theorem check6094:EarlyJoinThreeRule.check cell6094 (2:Fin 18)=true:=by decide +kernel
def cell6095:EarlyJoinPairCell.Row:=⟨58,58,10,3,17,some 17,15,some 15,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1836]⟩
theorem check6095:EarlyJoinThreeRule.check cell6095 (2:Fin 18)=true:=by decide +kernel
def cell6096:EarlyJoinPairCell.Row:=⟨58,58,10,3,17,some 17,16,some 16,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1837]⟩
theorem check6096:EarlyJoinThreeRule.check cell6096 (2:Fin 18)=true:=by decide +kernel
def cell6097:EarlyJoinPairCell.Row:=⟨58,58,10,3,17,some 17,17,some 17,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1838]⟩
theorem check6097:EarlyJoinThreeRule.check cell6097 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinPairReceipts
end Z6969Source2833

-- Source: Research6969.PairReceipts305
section Z6969Source2834
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6100 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨59,59,10,3,17,some 17,2,some 2,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,17,some 17,3,some 3,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,17,some 17,4,some 4,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,17,some 17,5,some 5,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,17,some 17,6,some 6,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,17,some 17,7,some 7,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,17,some 17,8,some 8,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,17,some 17,9,some 9,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,17,some 17,10,some 10,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,17,some 17,11,some 11,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,17,some 17,0,some 0,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,17,some 17,1,some 1,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,17,some 17,2,some 2,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,17,some 17,3,some 3,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩]
private theorem paid6100 : EarlyJoinStockPairs.checked rows6100 = true := by decide +kernel
theorem route6100 (i : Fin 14) : (rows6100.get i).Done :=
  EarlyJoinStockPairs.doneAt paid6100 i

def cell6110:EarlyJoinPairCell.Row:=⟨59,59,10,3,17,some 17,12,some 12,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1833]⟩
theorem check6110:EarlyJoinThreeRule.check cell6110 (2:Fin 18)=true:=by decide +kernel
def cell6111:EarlyJoinPairCell.Row:=⟨59,59,10,3,17,some 17,13,some 13,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1834]⟩
theorem check6111:EarlyJoinThreeRule.check cell6111 (2:Fin 18)=true:=by decide +kernel
def cell6112:EarlyJoinPairCell.Row:=⟨59,59,10,3,17,some 17,14,some 14,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1835]⟩
theorem check6112:EarlyJoinThreeRule.check cell6112 (2:Fin 18)=true:=by decide +kernel
def cell6113:EarlyJoinPairCell.Row:=⟨59,59,10,3,17,some 17,15,some 15,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1836]⟩
theorem check6113:EarlyJoinThreeRule.check cell6113 (2:Fin 18)=true:=by decide +kernel
def cell6114:EarlyJoinPairCell.Row:=⟨59,59,10,3,17,some 17,16,some 16,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1837]⟩
theorem check6114:EarlyJoinThreeRule.check cell6114 (2:Fin 18)=true:=by decide +kernel
def cell6115:EarlyJoinPairCell.Row:=⟨59,59,10,3,17,some 17,17,some 17,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1838]⟩
theorem check6115:EarlyJoinThreeRule.check cell6115 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinPairReceipts
end Z6969Source2834

-- Source: Research6969.PairReceipts306
section Z6969Source2835
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6120 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨60,60,10,3,17,some 17,4,some 4,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,17,some 17,5,some 5,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,17,some 17,6,some 6,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,17,some 17,7,some 7,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,17,some 17,8,some 8,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,17,some 17,9,some 9,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,17,some 17,10,some 10,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,17,some 17,11,some 11,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,17,some 17,0,some 0,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,17,some 17,1,some 1,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,17,some 17,2,some 2,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,17,some 17,3,some 3,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,17,some 17,4,some 4,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,17,some 17,5,some 5,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩]
private theorem paid6120 : EarlyJoinStockPairs.checked rows6120 = true := by decide +kernel
theorem route6120 (i : Fin 14) : (rows6120.get i).Done :=
  EarlyJoinStockPairs.doneAt paid6120 i

def cell6128:EarlyJoinPairCell.Row:=⟨60,60,10,3,17,some 17,12,some 12,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1833]⟩
theorem check6128:EarlyJoinThreeRule.check cell6128 (2:Fin 18)=true:=by decide +kernel
def cell6129:EarlyJoinPairCell.Row:=⟨60,60,10,3,17,some 17,13,some 13,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1834]⟩
theorem check6129:EarlyJoinThreeRule.check cell6129 (2:Fin 18)=true:=by decide +kernel
def cell6130:EarlyJoinPairCell.Row:=⟨60,60,10,3,17,some 17,14,some 14,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1835]⟩
theorem check6130:EarlyJoinThreeRule.check cell6130 (2:Fin 18)=true:=by decide +kernel
def cell6131:EarlyJoinPairCell.Row:=⟨60,60,10,3,17,some 17,15,some 15,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1836]⟩
theorem check6131:EarlyJoinThreeRule.check cell6131 (2:Fin 18)=true:=by decide +kernel
def cell6132:EarlyJoinPairCell.Row:=⟨60,60,10,3,17,some 17,16,some 16,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1837]⟩
theorem check6132:EarlyJoinThreeRule.check cell6132 (2:Fin 18)=true:=by decide +kernel
def cell6133:EarlyJoinPairCell.Row:=⟨60,60,10,3,17,some 17,17,some 17,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1838]⟩
theorem check6133:EarlyJoinThreeRule.check cell6133 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinPairReceipts
end Z6969Source2835

-- Source: Research6969.PairReceipts307
section Z6969Source2836
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6140 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨61,61,10,3,17,some 17,6,some 6,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,17,some 17,7,some 7,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,17,some 17,8,some 8,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,17,some 17,9,some 9,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,17,some 17,10,some 10,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,17,some 17,11,some 11,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,17,some 17,0,some 0,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,17,some 17,1,some 1,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,17,some 17,2,some 2,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,17,some 17,3,some 3,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,17,some 17,4,some 4,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,17,some 17,5,some 5,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,17,some 17,6,some 6,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,17,some 17,7,some 7,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩]
private theorem paid6140 : EarlyJoinStockPairs.checked rows6140 = true := by decide +kernel
theorem route6140 (i : Fin 14) : (rows6140.get i).Done :=
  EarlyJoinStockPairs.doneAt paid6140 i

def cell6146:EarlyJoinPairCell.Row:=⟨61,61,10,3,17,some 17,12,some 12,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1833]⟩
theorem check6146:EarlyJoinThreeRule.check cell6146 (2:Fin 18)=true:=by decide +kernel
def cell6147:EarlyJoinPairCell.Row:=⟨61,61,10,3,17,some 17,13,some 13,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1834]⟩
theorem check6147:EarlyJoinThreeRule.check cell6147 (2:Fin 18)=true:=by decide +kernel
def cell6148:EarlyJoinPairCell.Row:=⟨61,61,10,3,17,some 17,14,some 14,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1835]⟩
theorem check6148:EarlyJoinThreeRule.check cell6148 (2:Fin 18)=true:=by decide +kernel
def cell6149:EarlyJoinPairCell.Row:=⟨61,61,10,3,17,some 17,15,some 15,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1836]⟩
theorem check6149:EarlyJoinThreeRule.check cell6149 (2:Fin 18)=true:=by decide +kernel
def cell6150:EarlyJoinPairCell.Row:=⟨61,61,10,3,17,some 17,16,some 16,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1837]⟩
theorem check6150:EarlyJoinThreeRule.check cell6150 (2:Fin 18)=true:=by decide +kernel
def cell6151:EarlyJoinPairCell.Row:=⟨61,61,10,3,17,some 17,17,some 17,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1838]⟩
theorem check6151:EarlyJoinThreeRule.check cell6151 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinPairReceipts
end Z6969Source2836

-- Source: Research6969.PairReceipts308
section Z6969Source2837
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6160 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨62,62,10,3,17,some 17,8,some 8,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,17,some 17,9,some 9,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,17,some 17,10,some 10,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,17,some 17,11,some 11,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,17,some 17,0,some 0,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,17,some 17,1,some 1,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,17,some 17,2,some 2,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,17,some 17,3,some 3,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,17,some 17,4,some 4,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,17,some 17,5,some 5,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,17,some 17,6,some 6,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,17,some 17,7,some 7,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,17,some 17,8,some 8,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,17,some 17,9,some 9,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩]
private theorem paid6160 : EarlyJoinStockPairs.checked rows6160 = true := by decide +kernel
theorem route6160 (i : Fin 14) : (rows6160.get i).Done :=
  EarlyJoinStockPairs.doneAt paid6160 i

def cell6164:EarlyJoinPairCell.Row:=⟨62,62,10,3,17,some 17,12,some 12,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1833]⟩
theorem check6164:EarlyJoinThreeRule.check cell6164 (2:Fin 18)=true:=by decide +kernel
def cell6165:EarlyJoinPairCell.Row:=⟨62,62,10,3,17,some 17,13,some 13,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1834]⟩
theorem check6165:EarlyJoinThreeRule.check cell6165 (2:Fin 18)=true:=by decide +kernel
def cell6166:EarlyJoinPairCell.Row:=⟨62,62,10,3,17,some 17,14,some 14,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1835]⟩
theorem check6166:EarlyJoinThreeRule.check cell6166 (2:Fin 18)=true:=by decide +kernel
def cell6167:EarlyJoinPairCell.Row:=⟨62,62,10,3,17,some 17,15,some 15,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1836]⟩
theorem check6167:EarlyJoinThreeRule.check cell6167 (2:Fin 18)=true:=by decide +kernel
def cell6168:EarlyJoinPairCell.Row:=⟨62,62,10,3,17,some 17,16,some 16,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1837]⟩
theorem check6168:EarlyJoinThreeRule.check cell6168 (2:Fin 18)=true:=by decide +kernel
def cell6169:EarlyJoinPairCell.Row:=⟨62,62,10,3,17,some 17,17,some 17,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1838]⟩
theorem check6169:EarlyJoinThreeRule.check cell6169 (2:Fin 18)=true:=by decide +kernel

end Research6969.EarlyJoinPairReceipts
end Z6969Source2837

-- Source: Research6969.PairReceipts309
section Z6969Source2838
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6180 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨63,63,10,3,17,some 17,10,some 10,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,17,some 17,11,some 11,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,16,some 16,0,some 0,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,16,some 16,1,some 1,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,16,some 16,2,some 2,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,16,some 16,3,some 3,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,16,some 16,4,some 4,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,16,some 16,5,some 5,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,16,some 16,6,some 6,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,16,some 16,7,some 7,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,16,some 16,8,some 8,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,16,some 16,9,some 9,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩]
private theorem paid6180 : EarlyJoinStockPairs.checked rows6180 = true := by decide +kernel
theorem route6180 (i : Fin 12) : (rows6180.get i).Done :=
  EarlyJoinStockPairs.doneAt paid6180 i

def cell6182:EarlyJoinPairCell.Row:=⟨63,63,10,3,17,some 17,12,some 12,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1833]⟩
theorem check6182:EarlyJoinThreeRule.check cell6182 (2:Fin 18)=true:=by decide +kernel
def cell6183:EarlyJoinPairCell.Row:=⟨63,63,10,3,17,some 17,13,some 13,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1834]⟩
theorem check6183:EarlyJoinThreeRule.check cell6183 (2:Fin 18)=true:=by decide +kernel
def cell6184:EarlyJoinPairCell.Row:=⟨63,63,10,3,17,some 17,14,some 14,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1835]⟩
theorem check6184:EarlyJoinThreeRule.check cell6184 (2:Fin 18)=true:=by decide +kernel
def cell6185:EarlyJoinPairCell.Row:=⟨63,63,10,3,17,some 17,15,some 15,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1836]⟩
theorem check6185:EarlyJoinThreeRule.check cell6185 (2:Fin 18)=true:=by decide +kernel
def cell6186:EarlyJoinPairCell.Row:=⟨63,63,10,3,17,some 17,16,some 16,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1837]⟩
theorem check6186:EarlyJoinThreeRule.check cell6186 (2:Fin 18)=true:=by decide +kernel
def cell6187:EarlyJoinPairCell.Row:=⟨63,63,10,3,17,some 17,17,some 17,385979,[EarlyJoinMeasuredChoices.test821],[EarlyJoinAxisChoices.test1838]⟩
theorem check6187:EarlyJoinThreeRule.check cell6187 (2:Fin 18)=true:=by decide +kernel

def cell6198:EarlyJoinPairCell.Row:=⟨50,50,10,3,16,some 16,10,some 10,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1831]⟩
theorem check6198:EarlyJoinThreeRule.check cell6198 (2:Fin 18)=true:=by decide +kernel
def cell6199:EarlyJoinPairCell.Row:=⟨50,50,10,3,16,some 16,11,some 11,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1832]⟩
theorem check6199:EarlyJoinThreeRule.check cell6199 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2838

-- Source: Research6969.PairReceipts310
section Z6969Source2839
set_option autoImplicit true
namespace Research6969.EarlyJoinPairReceipts
open EarlyJoinStockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell6200:EarlyJoinPairCell.Row:=⟨50,50,10,3,16,some 16,12,some 12,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1833]⟩
theorem check6200:EarlyJoinThreeRule.check cell6200 (2:Fin 18)=true:=by decide +kernel
def cell6201:EarlyJoinPairCell.Row:=⟨50,50,10,3,16,some 16,13,some 13,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1834]⟩
theorem check6201:EarlyJoinThreeRule.check cell6201 (2:Fin 18)=true:=by decide +kernel
def cell6202:EarlyJoinPairCell.Row:=⟨50,50,10,3,16,some 16,14,some 14,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1835]⟩
theorem check6202:EarlyJoinThreeRule.check cell6202 (2:Fin 18)=true:=by decide +kernel
def cell6203:EarlyJoinPairCell.Row:=⟨50,50,10,3,16,some 16,15,some 15,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1836]⟩
theorem check6203:EarlyJoinThreeRule.check cell6203 (2:Fin 18)=true:=by decide +kernel
def cell6204:EarlyJoinPairCell.Row:=⟨50,50,10,3,16,some 16,16,some 16,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1837]⟩
theorem check6204:EarlyJoinThreeRule.check cell6204 (2:Fin 18)=true:=by decide +kernel
private def rows6205 : List EarlyJoinStockPairs.Receipt := [
  ⟨⟨51,51,10,3,16,some 16,0,some 0,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,16,some 16,1,some 1,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,16,some 16,2,some 2,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,16,some 16,3,some 3,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,16,some 16,4,some 4,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,16,some 16,5,some 5,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,16,some 16,6,some 6,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,16,some 16,7,some 7,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,16,some 16,8,some 8,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,16,some 16,9,some 9,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,16,some 16,10,some 10,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1831]⟩,2,separateIntersection⟩]
private theorem paid6205 : EarlyJoinStockPairs.checked rows6205 = true := by decide +kernel
theorem route6205 (i : Fin 11) : (rows6205.get i).Done :=
  EarlyJoinStockPairs.doneAt paid6205 i

def cell6216:EarlyJoinPairCell.Row:=⟨51,51,10,3,16,some 16,11,some 11,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1832]⟩
theorem check6216:EarlyJoinThreeRule.check cell6216 (2:Fin 18)=true:=by decide +kernel
def cell6217:EarlyJoinPairCell.Row:=⟨51,51,10,3,16,some 16,12,some 12,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1833]⟩
theorem check6217:EarlyJoinThreeRule.check cell6217 (2:Fin 18)=true:=by decide +kernel
def cell6218:EarlyJoinPairCell.Row:=⟨51,51,10,3,16,some 16,13,some 13,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1834]⟩
theorem check6218:EarlyJoinThreeRule.check cell6218 (2:Fin 18)=true:=by decide +kernel
def cell6219:EarlyJoinPairCell.Row:=⟨51,51,10,3,16,some 16,14,some 14,385979,[EarlyJoinMeasuredChoices.test807],[EarlyJoinAxisChoices.test1835]⟩
theorem check6219:EarlyJoinThreeRule.check cell6219 (2:Fin 18)=true:=by decide +kernel
end Research6969.EarlyJoinPairReceipts
end Z6969Source2839
