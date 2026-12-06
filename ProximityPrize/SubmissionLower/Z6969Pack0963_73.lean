import ProximityPrize.SubmissionLower.Opt6972FastCover_73
import ProximityPrize.SubmissionLower.Z6970StockReceiptIndex_73
import ProximityPrize.SubmissionLower.Z6970StockPairRoutes_73
import ProximityPrize.SubmissionLower.Z6969Pack0934_73
import ProximityPrize.SubmissionLower.Z6969Pack0666_73
import ProximityPrize.SubmissionLower.Z6969Pack0671_73
import ProximityPrize.SubmissionLower.Z6969Pack0954_73
import ProximityPrize.SubmissionLower.Z6969Pack0955_73
import ProximityPrize.SubmissionLower.Z6969Pack0953_73
import ProximityPrize.SubmissionLower.Z6969Pack0960_73
import ProximityPrize.SubmissionLower.Z6969Pack0949_73
import ProximityPrize.SubmissionLower.Z6969Pack0950_73
import ProximityPrize.SubmissionLower.Z6969Pack0951_73
import ProximityPrize.SubmissionLower.Z6969Pack0952_73
import ProximityPrize.SubmissionLower.Z6969Pack0962_73
import ProximityPrize.SubmissionLower.Z6969Pack0682_73
import ProximityPrize.SubmissionLower.Z6969Pack0672_73
import ProximityPrize.SubmissionLower.Z6969Pack0668_73

section ZMerged_Z6969Pack0956
set_option Elab.async false

-- Source: Research6969.PairReceipts302
section Z6969Source2831
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell6040:PairCell.Row:=⟨55,55,10,3,17,some 17,14,some 14,385787,[MeasuredChoices.test821],[AxisChoices.test1835]⟩
theorem check6040:ThreeRule.check cell6040 (2:Fin 18)=true:=by decide +kernel
def cell6041:PairCell.Row:=⟨55,55,10,3,17,some 17,15,some 15,385787,[MeasuredChoices.test821],[AxisChoices.test1836]⟩
theorem check6041:ThreeRule.check cell6041 (2:Fin 18)=true:=by decide +kernel
def cell6042:PairCell.Row:=⟨55,55,10,3,17,some 17,16,some 16,385787,[MeasuredChoices.test821],[AxisChoices.test1837]⟩
theorem check6042:ThreeRule.check cell6042 (2:Fin 18)=true:=by decide +kernel
def cell6043:PairCell.Row:=⟨55,55,10,3,17,some 17,17,some 17,385787,[MeasuredChoices.test821],[AxisChoices.test1838]⟩
theorem check6043:ThreeRule.check cell6043 (2:Fin 18)=true:=by decide +kernel
private def rows6044 : List StockPairs.Receipt := [
  ⟨⟨56,56,10,3,17,some 17,0,some 0,385787,[MeasuredChoices.test821],[AxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,17,some 17,1,some 1,385787,[MeasuredChoices.test821],[AxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,17,some 17,2,some 2,385787,[MeasuredChoices.test821],[AxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,17,some 17,3,some 3,385787,[MeasuredChoices.test821],[AxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,17,some 17,4,some 4,385787,[MeasuredChoices.test821],[AxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,17,some 17,5,some 5,385787,[MeasuredChoices.test821],[AxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,17,some 17,6,some 6,385787,[MeasuredChoices.test821],[AxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,17,some 17,7,some 7,385787,[MeasuredChoices.test821],[AxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,17,some 17,8,some 8,385787,[MeasuredChoices.test821],[AxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,17,some 17,9,some 9,385787,[MeasuredChoices.test821],[AxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,17,some 17,10,some 10,385787,[MeasuredChoices.test821],[AxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,17,some 17,11,some 11,385787,[MeasuredChoices.test821],[AxisChoices.test1832]⟩,2,separateIntersection⟩]
private theorem paid6044 : StockPairs.checked rows6044 = true := by decide +kernel
theorem route6044 (i : Fin 12) : (rows6044.get i).Done :=
  StockPairs.doneAt paid6044 i

def cell6056:PairCell.Row:=⟨56,56,10,3,17,some 17,12,some 12,385787,[MeasuredChoices.test821],[AxisChoices.test1833]⟩
theorem check6056:ThreeRule.check cell6056 (2:Fin 18)=true:=by decide +kernel
def cell6057:PairCell.Row:=⟨56,56,10,3,17,some 17,13,some 13,385787,[MeasuredChoices.test821],[AxisChoices.test1834]⟩
theorem check6057:ThreeRule.check cell6057 (2:Fin 18)=true:=by decide +kernel
def cell6058:PairCell.Row:=⟨56,56,10,3,17,some 17,14,some 14,385787,[MeasuredChoices.test821],[AxisChoices.test1835]⟩
theorem check6058:ThreeRule.check cell6058 (2:Fin 18)=true:=by decide +kernel
def cell6059:PairCell.Row:=⟨56,56,10,3,17,some 17,15,some 15,385787,[MeasuredChoices.test821],[AxisChoices.test1836]⟩
theorem check6059:ThreeRule.check cell6059 (2:Fin 18)=true:=by decide +kernel
end Research6969.PairReceipts
end Z6969Source2831

-- Source: Research6969.PairReceipts303
section Z6969Source2832
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell6060:PairCell.Row:=⟨56,56,10,3,17,some 17,16,some 16,385787,[MeasuredChoices.test821],[AxisChoices.test1837]⟩
theorem check6060:ThreeRule.check cell6060 (2:Fin 18)=true:=by decide +kernel
def cell6061:PairCell.Row:=⟨56,56,10,3,17,some 17,17,some 17,385787,[MeasuredChoices.test821],[AxisChoices.test1838]⟩
theorem check6061:ThreeRule.check cell6061 (2:Fin 18)=true:=by decide +kernel
private def rows6062 : List StockPairs.Receipt := [
  ⟨⟨57,57,10,3,17,some 17,0,some 0,385787,[MeasuredChoices.test821],[AxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,17,some 17,1,some 1,385787,[MeasuredChoices.test821],[AxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,17,some 17,2,some 2,385787,[MeasuredChoices.test821],[AxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,17,some 17,3,some 3,385787,[MeasuredChoices.test821],[AxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,17,some 17,4,some 4,385787,[MeasuredChoices.test821],[AxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,17,some 17,5,some 5,385787,[MeasuredChoices.test821],[AxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,17,some 17,6,some 6,385787,[MeasuredChoices.test821],[AxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,17,some 17,7,some 7,385787,[MeasuredChoices.test821],[AxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,17,some 17,8,some 8,385787,[MeasuredChoices.test821],[AxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,17,some 17,9,some 9,385787,[MeasuredChoices.test821],[AxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,17,some 17,10,some 10,385787,[MeasuredChoices.test821],[AxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,17,some 17,11,some 11,385787,[MeasuredChoices.test821],[AxisChoices.test1832]⟩,2,separateIntersection⟩]
private theorem paid6062 : StockPairs.checked rows6062 = true := by decide +kernel
theorem route6062 (i : Fin 12) : (rows6062.get i).Done :=
  StockPairs.doneAt paid6062 i

def cell6074:PairCell.Row:=⟨57,57,10,3,17,some 17,12,some 12,385787,[MeasuredChoices.test821],[AxisChoices.test1833]⟩
theorem check6074:ThreeRule.check cell6074 (2:Fin 18)=true:=by decide +kernel
def cell6075:PairCell.Row:=⟨57,57,10,3,17,some 17,13,some 13,385787,[MeasuredChoices.test821],[AxisChoices.test1834]⟩
theorem check6075:ThreeRule.check cell6075 (2:Fin 18)=true:=by decide +kernel
def cell6076:PairCell.Row:=⟨57,57,10,3,17,some 17,14,some 14,385787,[MeasuredChoices.test821],[AxisChoices.test1835]⟩
theorem check6076:ThreeRule.check cell6076 (2:Fin 18)=true:=by decide +kernel
def cell6077:PairCell.Row:=⟨57,57,10,3,17,some 17,15,some 15,385787,[MeasuredChoices.test821],[AxisChoices.test1836]⟩
theorem check6077:ThreeRule.check cell6077 (2:Fin 18)=true:=by decide +kernel
def cell6078:PairCell.Row:=⟨57,57,10,3,17,some 17,16,some 16,385787,[MeasuredChoices.test821],[AxisChoices.test1837]⟩
theorem check6078:ThreeRule.check cell6078 (2:Fin 18)=true:=by decide +kernel
def cell6079:PairCell.Row:=⟨57,57,10,3,17,some 17,17,some 17,385787,[MeasuredChoices.test821],[AxisChoices.test1838]⟩
theorem check6079:ThreeRule.check cell6079 (2:Fin 18)=true:=by decide +kernel
end Research6969.PairReceipts
end Z6969Source2832

-- Source: Research6969.PairReceipts304
section Z6969Source2833
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6080 : List StockPairs.Receipt := [
  ⟨⟨58,58,10,3,17,some 17,0,some 0,385787,[MeasuredChoices.test821],[AxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,17,some 17,1,some 1,385787,[MeasuredChoices.test821],[AxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,17,some 17,2,some 2,385787,[MeasuredChoices.test821],[AxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,17,some 17,3,some 3,385787,[MeasuredChoices.test821],[AxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,17,some 17,4,some 4,385787,[MeasuredChoices.test821],[AxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,17,some 17,5,some 5,385787,[MeasuredChoices.test821],[AxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,17,some 17,6,some 6,385787,[MeasuredChoices.test821],[AxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,17,some 17,7,some 7,385787,[MeasuredChoices.test821],[AxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,17,some 17,8,some 8,385787,[MeasuredChoices.test821],[AxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,17,some 17,9,some 9,385787,[MeasuredChoices.test821],[AxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,17,some 17,10,some 10,385787,[MeasuredChoices.test821],[AxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,17,some 17,11,some 11,385787,[MeasuredChoices.test821],[AxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,17,some 17,0,some 0,385787,[MeasuredChoices.test821],[AxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,17,some 17,1,some 1,385787,[MeasuredChoices.test821],[AxisChoices.test1822]⟩,2,separateIntersection⟩]
private theorem paid6080 : StockPairs.checked rows6080 = true := by decide +kernel
theorem route6080 (i : Fin 14) : (rows6080.get i).Done :=
  StockPairs.doneAt paid6080 i

def cell6092:PairCell.Row:=⟨58,58,10,3,17,some 17,12,some 12,385787,[MeasuredChoices.test821],[AxisChoices.test1833]⟩
theorem check6092:ThreeRule.check cell6092 (2:Fin 18)=true:=by decide +kernel
def cell6093:PairCell.Row:=⟨58,58,10,3,17,some 17,13,some 13,385787,[MeasuredChoices.test821],[AxisChoices.test1834]⟩
theorem check6093:ThreeRule.check cell6093 (2:Fin 18)=true:=by decide +kernel
def cell6094:PairCell.Row:=⟨58,58,10,3,17,some 17,14,some 14,385787,[MeasuredChoices.test821],[AxisChoices.test1835]⟩
theorem check6094:ThreeRule.check cell6094 (2:Fin 18)=true:=by decide +kernel
def cell6095:PairCell.Row:=⟨58,58,10,3,17,some 17,15,some 15,385787,[MeasuredChoices.test821],[AxisChoices.test1836]⟩
theorem check6095:ThreeRule.check cell6095 (2:Fin 18)=true:=by decide +kernel
def cell6096:PairCell.Row:=⟨58,58,10,3,17,some 17,16,some 16,385787,[MeasuredChoices.test821],[AxisChoices.test1837]⟩
theorem check6096:ThreeRule.check cell6096 (2:Fin 18)=true:=by decide +kernel
def cell6097:PairCell.Row:=⟨58,58,10,3,17,some 17,17,some 17,385787,[MeasuredChoices.test821],[AxisChoices.test1838]⟩
theorem check6097:ThreeRule.check cell6097 (2:Fin 18)=true:=by decide +kernel

end Research6969.PairReceipts
end Z6969Source2833

-- Source: Research6969.PairReceipts305
section Z6969Source2834
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6100 : List StockPairs.Receipt := [
  ⟨⟨59,59,10,3,17,some 17,2,some 2,385787,[MeasuredChoices.test821],[AxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,17,some 17,3,some 3,385787,[MeasuredChoices.test821],[AxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,17,some 17,4,some 4,385787,[MeasuredChoices.test821],[AxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,17,some 17,5,some 5,385787,[MeasuredChoices.test821],[AxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,17,some 17,6,some 6,385787,[MeasuredChoices.test821],[AxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,17,some 17,7,some 7,385787,[MeasuredChoices.test821],[AxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,17,some 17,8,some 8,385787,[MeasuredChoices.test821],[AxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,17,some 17,9,some 9,385787,[MeasuredChoices.test821],[AxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,17,some 17,10,some 10,385787,[MeasuredChoices.test821],[AxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,17,some 17,11,some 11,385787,[MeasuredChoices.test821],[AxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,17,some 17,0,some 0,385787,[MeasuredChoices.test821],[AxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,17,some 17,1,some 1,385787,[MeasuredChoices.test821],[AxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,17,some 17,2,some 2,385787,[MeasuredChoices.test821],[AxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,17,some 17,3,some 3,385787,[MeasuredChoices.test821],[AxisChoices.test1824]⟩,2,separateIntersection⟩]
private theorem paid6100 : StockPairs.checked rows6100 = true := by decide +kernel
theorem route6100 (i : Fin 14) : (rows6100.get i).Done :=
  StockPairs.doneAt paid6100 i

def cell6110:PairCell.Row:=⟨59,59,10,3,17,some 17,12,some 12,385787,[MeasuredChoices.test821],[AxisChoices.test1833]⟩
theorem check6110:ThreeRule.check cell6110 (2:Fin 18)=true:=by decide +kernel
def cell6111:PairCell.Row:=⟨59,59,10,3,17,some 17,13,some 13,385787,[MeasuredChoices.test821],[AxisChoices.test1834]⟩
theorem check6111:ThreeRule.check cell6111 (2:Fin 18)=true:=by decide +kernel
def cell6112:PairCell.Row:=⟨59,59,10,3,17,some 17,14,some 14,385787,[MeasuredChoices.test821],[AxisChoices.test1835]⟩
theorem check6112:ThreeRule.check cell6112 (2:Fin 18)=true:=by decide +kernel
def cell6113:PairCell.Row:=⟨59,59,10,3,17,some 17,15,some 15,385787,[MeasuredChoices.test821],[AxisChoices.test1836]⟩
theorem check6113:ThreeRule.check cell6113 (2:Fin 18)=true:=by decide +kernel
def cell6114:PairCell.Row:=⟨59,59,10,3,17,some 17,16,some 16,385787,[MeasuredChoices.test821],[AxisChoices.test1837]⟩
theorem check6114:ThreeRule.check cell6114 (2:Fin 18)=true:=by decide +kernel
def cell6115:PairCell.Row:=⟨59,59,10,3,17,some 17,17,some 17,385787,[MeasuredChoices.test821],[AxisChoices.test1838]⟩
theorem check6115:ThreeRule.check cell6115 (2:Fin 18)=true:=by decide +kernel

end Research6969.PairReceipts
end Z6969Source2834

-- Source: Research6969.PairReceipts306
section Z6969Source2835
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6120 : List StockPairs.Receipt := [
  ⟨⟨60,60,10,3,17,some 17,4,some 4,385787,[MeasuredChoices.test821],[AxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,17,some 17,5,some 5,385787,[MeasuredChoices.test821],[AxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,17,some 17,6,some 6,385787,[MeasuredChoices.test821],[AxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,17,some 17,7,some 7,385787,[MeasuredChoices.test821],[AxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,17,some 17,8,some 8,385787,[MeasuredChoices.test821],[AxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,17,some 17,9,some 9,385787,[MeasuredChoices.test821],[AxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,17,some 17,10,some 10,385787,[MeasuredChoices.test821],[AxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,17,some 17,11,some 11,385787,[MeasuredChoices.test821],[AxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,17,some 17,0,some 0,385787,[MeasuredChoices.test821],[AxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,17,some 17,1,some 1,385787,[MeasuredChoices.test821],[AxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,17,some 17,2,some 2,385787,[MeasuredChoices.test821],[AxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,17,some 17,3,some 3,385787,[MeasuredChoices.test821],[AxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,17,some 17,4,some 4,385787,[MeasuredChoices.test821],[AxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,17,some 17,5,some 5,385787,[MeasuredChoices.test821],[AxisChoices.test1826]⟩,2,separateIntersection⟩]
private theorem paid6120 : StockPairs.checked rows6120 = true := by decide +kernel
theorem route6120 (i : Fin 14) : (rows6120.get i).Done :=
  StockPairs.doneAt paid6120 i

def cell6128:PairCell.Row:=⟨60,60,10,3,17,some 17,12,some 12,385787,[MeasuredChoices.test821],[AxisChoices.test1833]⟩
theorem check6128:ThreeRule.check cell6128 (2:Fin 18)=true:=by decide +kernel
def cell6129:PairCell.Row:=⟨60,60,10,3,17,some 17,13,some 13,385787,[MeasuredChoices.test821],[AxisChoices.test1834]⟩
theorem check6129:ThreeRule.check cell6129 (2:Fin 18)=true:=by decide +kernel
def cell6130:PairCell.Row:=⟨60,60,10,3,17,some 17,14,some 14,385787,[MeasuredChoices.test821],[AxisChoices.test1835]⟩
theorem check6130:ThreeRule.check cell6130 (2:Fin 18)=true:=by decide +kernel
def cell6131:PairCell.Row:=⟨60,60,10,3,17,some 17,15,some 15,385787,[MeasuredChoices.test821],[AxisChoices.test1836]⟩
theorem check6131:ThreeRule.check cell6131 (2:Fin 18)=true:=by decide +kernel
def cell6132:PairCell.Row:=⟨60,60,10,3,17,some 17,16,some 16,385787,[MeasuredChoices.test821],[AxisChoices.test1837]⟩
theorem check6132:ThreeRule.check cell6132 (2:Fin 18)=true:=by decide +kernel
def cell6133:PairCell.Row:=⟨60,60,10,3,17,some 17,17,some 17,385787,[MeasuredChoices.test821],[AxisChoices.test1838]⟩
theorem check6133:ThreeRule.check cell6133 (2:Fin 18)=true:=by decide +kernel

end Research6969.PairReceipts
end Z6969Source2835

-- Source: Research6969.PairReceipts307
section Z6969Source2836
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6140 : List StockPairs.Receipt := [
  ⟨⟨61,61,10,3,17,some 17,6,some 6,385787,[MeasuredChoices.test821],[AxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,17,some 17,7,some 7,385787,[MeasuredChoices.test821],[AxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,17,some 17,8,some 8,385787,[MeasuredChoices.test821],[AxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,17,some 17,9,some 9,385787,[MeasuredChoices.test821],[AxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,17,some 17,10,some 10,385787,[MeasuredChoices.test821],[AxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,17,some 17,11,some 11,385787,[MeasuredChoices.test821],[AxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,17,some 17,0,some 0,385787,[MeasuredChoices.test821],[AxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,17,some 17,1,some 1,385787,[MeasuredChoices.test821],[AxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,17,some 17,2,some 2,385787,[MeasuredChoices.test821],[AxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,17,some 17,3,some 3,385787,[MeasuredChoices.test821],[AxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,17,some 17,4,some 4,385787,[MeasuredChoices.test821],[AxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,17,some 17,5,some 5,385787,[MeasuredChoices.test821],[AxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,17,some 17,6,some 6,385787,[MeasuredChoices.test821],[AxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,17,some 17,7,some 7,385787,[MeasuredChoices.test821],[AxisChoices.test1828]⟩,2,separateIntersection⟩]
private theorem paid6140 : StockPairs.checked rows6140 = true := by decide +kernel
theorem route6140 (i : Fin 14) : (rows6140.get i).Done :=
  StockPairs.doneAt paid6140 i

def cell6146:PairCell.Row:=⟨61,61,10,3,17,some 17,12,some 12,385787,[MeasuredChoices.test821],[AxisChoices.test1833]⟩
theorem check6146:ThreeRule.check cell6146 (2:Fin 18)=true:=by decide +kernel
def cell6147:PairCell.Row:=⟨61,61,10,3,17,some 17,13,some 13,385787,[MeasuredChoices.test821],[AxisChoices.test1834]⟩
theorem check6147:ThreeRule.check cell6147 (2:Fin 18)=true:=by decide +kernel
def cell6148:PairCell.Row:=⟨61,61,10,3,17,some 17,14,some 14,385787,[MeasuredChoices.test821],[AxisChoices.test1835]⟩
theorem check6148:ThreeRule.check cell6148 (2:Fin 18)=true:=by decide +kernel
def cell6149:PairCell.Row:=⟨61,61,10,3,17,some 17,15,some 15,385787,[MeasuredChoices.test821],[AxisChoices.test1836]⟩
theorem check6149:ThreeRule.check cell6149 (2:Fin 18)=true:=by decide +kernel
def cell6150:PairCell.Row:=⟨61,61,10,3,17,some 17,16,some 16,385787,[MeasuredChoices.test821],[AxisChoices.test1837]⟩
theorem check6150:ThreeRule.check cell6150 (2:Fin 18)=true:=by decide +kernel
def cell6151:PairCell.Row:=⟨61,61,10,3,17,some 17,17,some 17,385787,[MeasuredChoices.test821],[AxisChoices.test1838]⟩
theorem check6151:ThreeRule.check cell6151 (2:Fin 18)=true:=by decide +kernel

end Research6969.PairReceipts
end Z6969Source2836

-- Source: Research6969.PairReceipts308
section Z6969Source2837
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6160 : List StockPairs.Receipt := [
  ⟨⟨62,62,10,3,17,some 17,8,some 8,385787,[MeasuredChoices.test821],[AxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,17,some 17,9,some 9,385787,[MeasuredChoices.test821],[AxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,17,some 17,10,some 10,385787,[MeasuredChoices.test821],[AxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,17,some 17,11,some 11,385787,[MeasuredChoices.test821],[AxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,17,some 17,0,some 0,385787,[MeasuredChoices.test821],[AxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,17,some 17,1,some 1,385787,[MeasuredChoices.test821],[AxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,17,some 17,2,some 2,385787,[MeasuredChoices.test821],[AxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,17,some 17,3,some 3,385787,[MeasuredChoices.test821],[AxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,17,some 17,4,some 4,385787,[MeasuredChoices.test821],[AxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,17,some 17,5,some 5,385787,[MeasuredChoices.test821],[AxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,17,some 17,6,some 6,385787,[MeasuredChoices.test821],[AxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,17,some 17,7,some 7,385787,[MeasuredChoices.test821],[AxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,17,some 17,8,some 8,385787,[MeasuredChoices.test821],[AxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,17,some 17,9,some 9,385787,[MeasuredChoices.test821],[AxisChoices.test1830]⟩,2,separateIntersection⟩]
private theorem paid6160 : StockPairs.checked rows6160 = true := by decide +kernel
theorem route6160 (i : Fin 14) : (rows6160.get i).Done :=
  StockPairs.doneAt paid6160 i

def cell6164:PairCell.Row:=⟨62,62,10,3,17,some 17,12,some 12,385787,[MeasuredChoices.test821],[AxisChoices.test1833]⟩
theorem check6164:ThreeRule.check cell6164 (2:Fin 18)=true:=by decide +kernel
def cell6165:PairCell.Row:=⟨62,62,10,3,17,some 17,13,some 13,385787,[MeasuredChoices.test821],[AxisChoices.test1834]⟩
theorem check6165:ThreeRule.check cell6165 (2:Fin 18)=true:=by decide +kernel
def cell6166:PairCell.Row:=⟨62,62,10,3,17,some 17,14,some 14,385787,[MeasuredChoices.test821],[AxisChoices.test1835]⟩
theorem check6166:ThreeRule.check cell6166 (2:Fin 18)=true:=by decide +kernel
def cell6167:PairCell.Row:=⟨62,62,10,3,17,some 17,15,some 15,385787,[MeasuredChoices.test821],[AxisChoices.test1836]⟩
theorem check6167:ThreeRule.check cell6167 (2:Fin 18)=true:=by decide +kernel
def cell6168:PairCell.Row:=⟨62,62,10,3,17,some 17,16,some 16,385787,[MeasuredChoices.test821],[AxisChoices.test1837]⟩
theorem check6168:ThreeRule.check cell6168 (2:Fin 18)=true:=by decide +kernel
def cell6169:PairCell.Row:=⟨62,62,10,3,17,some 17,17,some 17,385787,[MeasuredChoices.test821],[AxisChoices.test1838]⟩
theorem check6169:ThreeRule.check cell6169 (2:Fin 18)=true:=by decide +kernel

end Research6969.PairReceipts
end Z6969Source2837

-- Source: Research6969.PairReceipts309
section Z6969Source2838
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6180 : List StockPairs.Receipt := [
  ⟨⟨63,63,10,3,17,some 17,10,some 10,385787,[MeasuredChoices.test821],[AxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,17,some 17,11,some 11,385787,[MeasuredChoices.test821],[AxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,16,some 16,0,some 0,385787,[MeasuredChoices.test807],[AxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,16,some 16,1,some 1,385787,[MeasuredChoices.test807],[AxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,16,some 16,2,some 2,385787,[MeasuredChoices.test807],[AxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,16,some 16,3,some 3,385787,[MeasuredChoices.test807],[AxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,16,some 16,4,some 4,385787,[MeasuredChoices.test807],[AxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,16,some 16,5,some 5,385787,[MeasuredChoices.test807],[AxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,16,some 16,6,some 6,385787,[MeasuredChoices.test807],[AxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,16,some 16,7,some 7,385787,[MeasuredChoices.test807],[AxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,16,some 16,8,some 8,385787,[MeasuredChoices.test807],[AxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,16,some 16,9,some 9,385787,[MeasuredChoices.test807],[AxisChoices.test1830]⟩,2,separateIntersection⟩]
private theorem paid6180 : StockPairs.checked rows6180 = true := by decide +kernel
theorem route6180 (i : Fin 12) : (rows6180.get i).Done :=
  StockPairs.doneAt paid6180 i

def cell6182:PairCell.Row:=⟨63,63,10,3,17,some 17,12,some 12,385787,[MeasuredChoices.test821],[AxisChoices.test1833]⟩
theorem check6182:ThreeRule.check cell6182 (2:Fin 18)=true:=by decide +kernel
def cell6183:PairCell.Row:=⟨63,63,10,3,17,some 17,13,some 13,385787,[MeasuredChoices.test821],[AxisChoices.test1834]⟩
theorem check6183:ThreeRule.check cell6183 (2:Fin 18)=true:=by decide +kernel
def cell6184:PairCell.Row:=⟨63,63,10,3,17,some 17,14,some 14,385787,[MeasuredChoices.test821],[AxisChoices.test1835]⟩
theorem check6184:ThreeRule.check cell6184 (2:Fin 18)=true:=by decide +kernel
def cell6185:PairCell.Row:=⟨63,63,10,3,17,some 17,15,some 15,385787,[MeasuredChoices.test821],[AxisChoices.test1836]⟩
theorem check6185:ThreeRule.check cell6185 (2:Fin 18)=true:=by decide +kernel
def cell6186:PairCell.Row:=⟨63,63,10,3,17,some 17,16,some 16,385787,[MeasuredChoices.test821],[AxisChoices.test1837]⟩
theorem check6186:ThreeRule.check cell6186 (2:Fin 18)=true:=by decide +kernel
def cell6187:PairCell.Row:=⟨63,63,10,3,17,some 17,17,some 17,385787,[MeasuredChoices.test821],[AxisChoices.test1838]⟩
theorem check6187:ThreeRule.check cell6187 (2:Fin 18)=true:=by decide +kernel

def cell6198:PairCell.Row:=⟨50,50,10,3,16,some 16,10,some 10,385787,[MeasuredChoices.test807],[AxisChoices.test1831]⟩
theorem check6198:ThreeRule.check cell6198 (2:Fin 18)=true:=by decide +kernel
def cell6199:PairCell.Row:=⟨50,50,10,3,16,some 16,11,some 11,385787,[MeasuredChoices.test807],[AxisChoices.test1832]⟩
theorem check6199:ThreeRule.check cell6199 (2:Fin 18)=true:=by decide +kernel
end Research6969.PairReceipts
end Z6969Source2838

-- Source: Research6969.PairReceipts310
section Z6969Source2839
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell6200:PairCell.Row:=⟨50,50,10,3,16,some 16,12,some 12,385787,[MeasuredChoices.test807],[AxisChoices.test1833]⟩
theorem check6200:ThreeRule.check cell6200 (2:Fin 18)=true:=by decide +kernel
def cell6201:PairCell.Row:=⟨50,50,10,3,16,some 16,13,some 13,385787,[MeasuredChoices.test807],[AxisChoices.test1834]⟩
theorem check6201:ThreeRule.check cell6201 (2:Fin 18)=true:=by decide +kernel
def cell6202:PairCell.Row:=⟨50,50,10,3,16,some 16,14,some 14,385787,[MeasuredChoices.test807],[AxisChoices.test1835]⟩
theorem check6202:ThreeRule.check cell6202 (2:Fin 18)=true:=by decide +kernel
def cell6203:PairCell.Row:=⟨50,50,10,3,16,some 16,15,some 15,385787,[MeasuredChoices.test807],[AxisChoices.test1836]⟩
theorem check6203:ThreeRule.check cell6203 (2:Fin 18)=true:=by decide +kernel
def cell6204:PairCell.Row:=⟨50,50,10,3,16,some 16,16,some 16,385787,[MeasuredChoices.test807],[AxisChoices.test1837]⟩
theorem check6204:ThreeRule.check cell6204 (2:Fin 18)=true:=by decide +kernel
private def rows6205 : List StockPairs.Receipt := [
  ⟨⟨51,51,10,3,16,some 16,0,some 0,385787,[MeasuredChoices.test807],[AxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,16,some 16,1,some 1,385787,[MeasuredChoices.test807],[AxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,16,some 16,2,some 2,385787,[MeasuredChoices.test807],[AxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,16,some 16,3,some 3,385787,[MeasuredChoices.test807],[AxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,16,some 16,4,some 4,385787,[MeasuredChoices.test807],[AxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,16,some 16,5,some 5,385787,[MeasuredChoices.test807],[AxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,16,some 16,6,some 6,385787,[MeasuredChoices.test807],[AxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,16,some 16,7,some 7,385787,[MeasuredChoices.test807],[AxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,16,some 16,8,some 8,385787,[MeasuredChoices.test807],[AxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,16,some 16,9,some 9,385787,[MeasuredChoices.test807],[AxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,16,some 16,10,some 10,385787,[MeasuredChoices.test807],[AxisChoices.test1831]⟩,2,separateIntersection⟩]
private theorem paid6205 : StockPairs.checked rows6205 = true := by decide +kernel
theorem route6205 (i : Fin 11) : (rows6205.get i).Done :=
  StockPairs.doneAt paid6205 i

def cell6216:PairCell.Row:=⟨51,51,10,3,16,some 16,11,some 11,385787,[MeasuredChoices.test807],[AxisChoices.test1832]⟩
theorem check6216:ThreeRule.check cell6216 (2:Fin 18)=true:=by decide +kernel
def cell6217:PairCell.Row:=⟨51,51,10,3,16,some 16,12,some 12,385787,[MeasuredChoices.test807],[AxisChoices.test1833]⟩
theorem check6217:ThreeRule.check cell6217 (2:Fin 18)=true:=by decide +kernel
def cell6218:PairCell.Row:=⟨51,51,10,3,16,some 16,13,some 13,385787,[MeasuredChoices.test807],[AxisChoices.test1834]⟩
theorem check6218:ThreeRule.check cell6218 (2:Fin 18)=true:=by decide +kernel
def cell6219:PairCell.Row:=⟨51,51,10,3,16,some 16,14,some 14,385787,[MeasuredChoices.test807],[AxisChoices.test1835]⟩
theorem check6219:ThreeRule.check cell6219 (2:Fin 18)=true:=by decide +kernel
end Research6969.PairReceipts
end Z6969Source2839

-- Source: Research6969.PairReceipts311
section Z6969Source2840
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell6220:PairCell.Row:=⟨51,51,10,3,16,some 16,15,some 15,385787,[MeasuredChoices.test807],[AxisChoices.test1836]⟩
theorem check6220:ThreeRule.check cell6220 (2:Fin 18)=true:=by decide +kernel
def cell6221:PairCell.Row:=⟨51,51,10,3,16,some 16,16,some 16,385787,[MeasuredChoices.test807],[AxisChoices.test1837]⟩
theorem check6221:ThreeRule.check cell6221 (2:Fin 18)=true:=by decide +kernel
private def rows6222 : List StockPairs.Receipt := [
  ⟨⟨52,52,10,3,16,some 16,0,some 0,385787,[MeasuredChoices.test807],[AxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,16,some 16,1,some 1,385787,[MeasuredChoices.test807],[AxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,16,some 16,2,some 2,385787,[MeasuredChoices.test807],[AxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,16,some 16,3,some 3,385787,[MeasuredChoices.test807],[AxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,16,some 16,4,some 4,385787,[MeasuredChoices.test807],[AxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,16,some 16,5,some 5,385787,[MeasuredChoices.test807],[AxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,16,some 16,6,some 6,385787,[MeasuredChoices.test807],[AxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,16,some 16,7,some 7,385787,[MeasuredChoices.test807],[AxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,16,some 16,8,some 8,385787,[MeasuredChoices.test807],[AxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,16,some 16,9,some 9,385787,[MeasuredChoices.test807],[AxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,16,some 16,10,some 10,385787,[MeasuredChoices.test807],[AxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,16,some 16,0,some 0,385787,[MeasuredChoices.test807],[AxisChoices.test1821]⟩,2,separateIntersection⟩]
private theorem paid6222 : StockPairs.checked rows6222 = true := by decide +kernel
theorem route6222 (i : Fin 12) : (rows6222.get i).Done :=
  StockPairs.doneAt paid6222 i

def cell6233:PairCell.Row:=⟨52,52,10,3,16,some 16,11,some 11,385787,[MeasuredChoices.test807],[AxisChoices.test1832]⟩
theorem check6233:ThreeRule.check cell6233 (2:Fin 18)=true:=by decide +kernel
def cell6234:PairCell.Row:=⟨52,52,10,3,16,some 16,12,some 12,385787,[MeasuredChoices.test807],[AxisChoices.test1833]⟩
theorem check6234:ThreeRule.check cell6234 (2:Fin 18)=true:=by decide +kernel
def cell6235:PairCell.Row:=⟨52,52,10,3,16,some 16,13,some 13,385787,[MeasuredChoices.test807],[AxisChoices.test1834]⟩
theorem check6235:ThreeRule.check cell6235 (2:Fin 18)=true:=by decide +kernel
def cell6236:PairCell.Row:=⟨52,52,10,3,16,some 16,14,some 14,385787,[MeasuredChoices.test807],[AxisChoices.test1835]⟩
theorem check6236:ThreeRule.check cell6236 (2:Fin 18)=true:=by decide +kernel
def cell6237:PairCell.Row:=⟨52,52,10,3,16,some 16,15,some 15,385787,[MeasuredChoices.test807],[AxisChoices.test1836]⟩
theorem check6237:ThreeRule.check cell6237 (2:Fin 18)=true:=by decide +kernel
def cell6238:PairCell.Row:=⟨52,52,10,3,16,some 16,16,some 16,385787,[MeasuredChoices.test807],[AxisChoices.test1837]⟩
theorem check6238:ThreeRule.check cell6238 (2:Fin 18)=true:=by decide +kernel

end Research6969.PairReceipts
end Z6969Source2840

-- Source: Research6969.PairReceipts312
section Z6969Source2841
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6240 : List StockPairs.Receipt := [
  ⟨⟨53,53,10,3,16,some 16,1,some 1,385787,[MeasuredChoices.test807],[AxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,16,some 16,2,some 2,385787,[MeasuredChoices.test807],[AxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,16,some 16,3,some 3,385787,[MeasuredChoices.test807],[AxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,16,some 16,4,some 4,385787,[MeasuredChoices.test807],[AxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,16,some 16,5,some 5,385787,[MeasuredChoices.test807],[AxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,16,some 16,6,some 6,385787,[MeasuredChoices.test807],[AxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,16,some 16,7,some 7,385787,[MeasuredChoices.test807],[AxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,16,some 16,8,some 8,385787,[MeasuredChoices.test807],[AxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,16,some 16,9,some 9,385787,[MeasuredChoices.test807],[AxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,16,some 16,10,some 10,385787,[MeasuredChoices.test807],[AxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,16,some 16,0,some 0,385787,[MeasuredChoices.test807],[AxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,16,some 16,1,some 1,385787,[MeasuredChoices.test807],[AxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,16,some 16,2,some 2,385787,[MeasuredChoices.test807],[AxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,16,some 16,3,some 3,385787,[MeasuredChoices.test807],[AxisChoices.test1824]⟩,2,separateIntersection⟩]
private theorem paid6240 : StockPairs.checked rows6240 = true := by decide +kernel
theorem route6240 (i : Fin 14) : (rows6240.get i).Done :=
  StockPairs.doneAt paid6240 i

def cell6250:PairCell.Row:=⟨53,53,10,3,16,some 16,11,some 11,385787,[MeasuredChoices.test807],[AxisChoices.test1832]⟩
theorem check6250:ThreeRule.check cell6250 (2:Fin 18)=true:=by decide +kernel
def cell6251:PairCell.Row:=⟨53,53,10,3,16,some 16,12,some 12,385787,[MeasuredChoices.test807],[AxisChoices.test1833]⟩
theorem check6251:ThreeRule.check cell6251 (2:Fin 18)=true:=by decide +kernel
def cell6252:PairCell.Row:=⟨53,53,10,3,16,some 16,13,some 13,385787,[MeasuredChoices.test807],[AxisChoices.test1834]⟩
theorem check6252:ThreeRule.check cell6252 (2:Fin 18)=true:=by decide +kernel
def cell6253:PairCell.Row:=⟨53,53,10,3,16,some 16,14,some 14,385787,[MeasuredChoices.test807],[AxisChoices.test1835]⟩
theorem check6253:ThreeRule.check cell6253 (2:Fin 18)=true:=by decide +kernel
def cell6254:PairCell.Row:=⟨53,53,10,3,16,some 16,15,some 15,385787,[MeasuredChoices.test807],[AxisChoices.test1836]⟩
theorem check6254:ThreeRule.check cell6254 (2:Fin 18)=true:=by decide +kernel
def cell6255:PairCell.Row:=⟨53,53,10,3,16,some 16,16,some 16,385787,[MeasuredChoices.test807],[AxisChoices.test1837]⟩
theorem check6255:ThreeRule.check cell6255 (2:Fin 18)=true:=by decide +kernel

end Research6969.PairReceipts
end Z6969Source2841

-- Source: Research6969.PairReceipts313
section Z6969Source2842
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6260 : List StockPairs.Receipt := [
  ⟨⟨54,54,10,3,16,some 16,4,some 4,385787,[MeasuredChoices.test807],[AxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,16,some 16,5,some 5,385787,[MeasuredChoices.test807],[AxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,16,some 16,6,some 6,385787,[MeasuredChoices.test807],[AxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,16,some 16,7,some 7,385787,[MeasuredChoices.test807],[AxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,16,some 16,8,some 8,385787,[MeasuredChoices.test807],[AxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,16,some 16,9,some 9,385787,[MeasuredChoices.test807],[AxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,16,some 16,10,some 10,385787,[MeasuredChoices.test807],[AxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,16,some 16,0,some 0,385787,[MeasuredChoices.test807],[AxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,16,some 16,1,some 1,385787,[MeasuredChoices.test807],[AxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,16,some 16,2,some 2,385787,[MeasuredChoices.test807],[AxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,16,some 16,3,some 3,385787,[MeasuredChoices.test807],[AxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,16,some 16,4,some 4,385787,[MeasuredChoices.test807],[AxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,16,some 16,5,some 5,385787,[MeasuredChoices.test807],[AxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,16,some 16,6,some 6,385787,[MeasuredChoices.test807],[AxisChoices.test1827]⟩,2,separateIntersection⟩]
private theorem paid6260 : StockPairs.checked rows6260 = true := by decide +kernel
theorem route6260 (i : Fin 14) : (rows6260.get i).Done :=
  StockPairs.doneAt paid6260 i

def cell6267:PairCell.Row:=⟨54,54,10,3,16,some 16,11,some 11,385787,[MeasuredChoices.test807],[AxisChoices.test1832]⟩
theorem check6267:ThreeRule.check cell6267 (2:Fin 18)=true:=by decide +kernel
def cell6268:PairCell.Row:=⟨54,54,10,3,16,some 16,12,some 12,385787,[MeasuredChoices.test807],[AxisChoices.test1833]⟩
theorem check6268:ThreeRule.check cell6268 (2:Fin 18)=true:=by decide +kernel
def cell6269:PairCell.Row:=⟨54,54,10,3,16,some 16,13,some 13,385787,[MeasuredChoices.test807],[AxisChoices.test1834]⟩
theorem check6269:ThreeRule.check cell6269 (2:Fin 18)=true:=by decide +kernel
def cell6270:PairCell.Row:=⟨54,54,10,3,16,some 16,14,some 14,385787,[MeasuredChoices.test807],[AxisChoices.test1835]⟩
theorem check6270:ThreeRule.check cell6270 (2:Fin 18)=true:=by decide +kernel
def cell6271:PairCell.Row:=⟨54,54,10,3,16,some 16,15,some 15,385787,[MeasuredChoices.test807],[AxisChoices.test1836]⟩
theorem check6271:ThreeRule.check cell6271 (2:Fin 18)=true:=by decide +kernel
def cell6272:PairCell.Row:=⟨54,54,10,3,16,some 16,16,some 16,385787,[MeasuredChoices.test807],[AxisChoices.test1837]⟩
theorem check6272:ThreeRule.check cell6272 (2:Fin 18)=true:=by decide +kernel

end Research6969.PairReceipts
end Z6969Source2842

end ZMerged_Z6969Pack0956

section ZMerged_Z6969Pack0957
set_option Elab.async false

-- Source: Research6969.PairReceipts314
section Z6969Source2843
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6280 : List StockPairs.Receipt := [
  ⟨⟨55,55,10,3,16,some 16,7,some 7,385787,[MeasuredChoices.test807],[AxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,16,some 16,8,some 8,385787,[MeasuredChoices.test807],[AxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,16,some 16,9,some 9,385787,[MeasuredChoices.test807],[AxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,16,some 16,10,some 10,385787,[MeasuredChoices.test807],[AxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,16,some 16,0,some 0,385787,[MeasuredChoices.test807],[AxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,16,some 16,1,some 1,385787,[MeasuredChoices.test807],[AxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,16,some 16,2,some 2,385787,[MeasuredChoices.test807],[AxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,16,some 16,3,some 3,385787,[MeasuredChoices.test807],[AxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,16,some 16,4,some 4,385787,[MeasuredChoices.test807],[AxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,16,some 16,5,some 5,385787,[MeasuredChoices.test807],[AxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,16,some 16,6,some 6,385787,[MeasuredChoices.test807],[AxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,16,some 16,7,some 7,385787,[MeasuredChoices.test807],[AxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,16,some 16,8,some 8,385787,[MeasuredChoices.test807],[AxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,16,some 16,9,some 9,385787,[MeasuredChoices.test807],[AxisChoices.test1830]⟩,2,separateIntersection⟩]
private theorem paid6280 : StockPairs.checked rows6280 = true := by decide +kernel
theorem route6280 (i : Fin 14) : (rows6280.get i).Done :=
  StockPairs.doneAt paid6280 i

def cell6284:PairCell.Row:=⟨55,55,10,3,16,some 16,11,some 11,385787,[MeasuredChoices.test807],[AxisChoices.test1832]⟩
theorem check6284:ThreeRule.check cell6284 (2:Fin 18)=true:=by decide +kernel
def cell6285:PairCell.Row:=⟨55,55,10,3,16,some 16,12,some 12,385787,[MeasuredChoices.test807],[AxisChoices.test1833]⟩
theorem check6285:ThreeRule.check cell6285 (2:Fin 18)=true:=by decide +kernel
def cell6286:PairCell.Row:=⟨55,55,10,3,16,some 16,13,some 13,385787,[MeasuredChoices.test807],[AxisChoices.test1834]⟩
theorem check6286:ThreeRule.check cell6286 (2:Fin 18)=true:=by decide +kernel
def cell6287:PairCell.Row:=⟨55,55,10,3,16,some 16,14,some 14,385787,[MeasuredChoices.test807],[AxisChoices.test1835]⟩
theorem check6287:ThreeRule.check cell6287 (2:Fin 18)=true:=by decide +kernel
def cell6288:PairCell.Row:=⟨55,55,10,3,16,some 16,15,some 15,385787,[MeasuredChoices.test807],[AxisChoices.test1836]⟩
theorem check6288:ThreeRule.check cell6288 (2:Fin 18)=true:=by decide +kernel
def cell6289:PairCell.Row:=⟨55,55,10,3,16,some 16,16,some 16,385787,[MeasuredChoices.test807],[AxisChoices.test1837]⟩
theorem check6289:ThreeRule.check cell6289 (2:Fin 18)=true:=by decide +kernel

end Research6969.PairReceipts
end Z6969Source2843

-- Source: Research6969.PairReceipts315
section Z6969Source2844
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6300 : List StockPairs.Receipt := [
  ⟨⟨56,56,10,3,16,some 16,10,some 10,385787,[MeasuredChoices.test807],[AxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,16,some 16,11,some 11,385787,[MeasuredChoices.test807],[AxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,16,some 16,0,some 0,385787,[MeasuredChoices.test807],[AxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,16,some 16,1,some 1,385787,[MeasuredChoices.test807],[AxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,16,some 16,2,some 2,385787,[MeasuredChoices.test807],[AxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,16,some 16,3,some 3,385787,[MeasuredChoices.test807],[AxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,16,some 16,4,some 4,385787,[MeasuredChoices.test807],[AxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,16,some 16,5,some 5,385787,[MeasuredChoices.test807],[AxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,16,some 16,6,some 6,385787,[MeasuredChoices.test807],[AxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,16,some 16,7,some 7,385787,[MeasuredChoices.test807],[AxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,16,some 16,8,some 8,385787,[MeasuredChoices.test807],[AxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,16,some 16,9,some 9,385787,[MeasuredChoices.test807],[AxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,16,some 16,10,some 10,385787,[MeasuredChoices.test807],[AxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,16,some 16,11,some 11,385787,[MeasuredChoices.test807],[AxisChoices.test1832]⟩,2,separateIntersection⟩]
private theorem paid6300 : StockPairs.checked rows6300 = true := by decide +kernel
theorem route6300 (i : Fin 14) : (rows6300.get i).Done :=
  StockPairs.doneAt paid6300 i

def cell6302:PairCell.Row:=⟨56,56,10,3,16,some 16,12,some 12,385787,[MeasuredChoices.test807],[AxisChoices.test1833]⟩
theorem check6302:ThreeRule.check cell6302 (2:Fin 18)=true:=by decide +kernel
def cell6303:PairCell.Row:=⟨56,56,10,3,16,some 16,13,some 13,385787,[MeasuredChoices.test807],[AxisChoices.test1834]⟩
theorem check6303:ThreeRule.check cell6303 (2:Fin 18)=true:=by decide +kernel
def cell6304:PairCell.Row:=⟨56,56,10,3,16,some 16,14,some 14,385787,[MeasuredChoices.test807],[AxisChoices.test1835]⟩
theorem check6304:ThreeRule.check cell6304 (2:Fin 18)=true:=by decide +kernel
def cell6305:PairCell.Row:=⟨56,56,10,3,16,some 16,15,some 15,385787,[MeasuredChoices.test807],[AxisChoices.test1836]⟩
theorem check6305:ThreeRule.check cell6305 (2:Fin 18)=true:=by decide +kernel
def cell6306:PairCell.Row:=⟨56,56,10,3,16,some 16,16,some 16,385787,[MeasuredChoices.test807],[AxisChoices.test1837]⟩
theorem check6306:ThreeRule.check cell6306 (2:Fin 18)=true:=by decide +kernel

def cell6319:PairCell.Row:=⟨57,57,10,3,16,some 16,12,some 12,385787,[MeasuredChoices.test807],[AxisChoices.test1833]⟩
theorem check6319:ThreeRule.check cell6319 (2:Fin 18)=true:=by decide +kernel
end Research6969.PairReceipts
end Z6969Source2844

-- Source: Research6969.PairReceipts316
section Z6969Source2845
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell6320:PairCell.Row:=⟨57,57,10,3,16,some 16,13,some 13,385787,[MeasuredChoices.test807],[AxisChoices.test1834]⟩
theorem check6320:ThreeRule.check cell6320 (2:Fin 18)=true:=by decide +kernel
def cell6321:PairCell.Row:=⟨57,57,10,3,16,some 16,14,some 14,385787,[MeasuredChoices.test807],[AxisChoices.test1835]⟩
theorem check6321:ThreeRule.check cell6321 (2:Fin 18)=true:=by decide +kernel
def cell6322:PairCell.Row:=⟨57,57,10,3,16,some 16,15,some 15,385787,[MeasuredChoices.test807],[AxisChoices.test1836]⟩
theorem check6322:ThreeRule.check cell6322 (2:Fin 18)=true:=by decide +kernel
def cell6323:PairCell.Row:=⟨57,57,10,3,16,some 16,16,some 16,385787,[MeasuredChoices.test807],[AxisChoices.test1837]⟩
theorem check6323:ThreeRule.check cell6323 (2:Fin 18)=true:=by decide +kernel
private def rows6324 : List StockPairs.Receipt := [
  ⟨⟨58,58,10,3,16,some 16,0,some 0,385787,[MeasuredChoices.test807],[AxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,16,some 16,1,some 1,385787,[MeasuredChoices.test807],[AxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,16,some 16,2,some 2,385787,[MeasuredChoices.test807],[AxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,16,some 16,3,some 3,385787,[MeasuredChoices.test807],[AxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,16,some 16,4,some 4,385787,[MeasuredChoices.test807],[AxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,16,some 16,5,some 5,385787,[MeasuredChoices.test807],[AxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,16,some 16,6,some 6,385787,[MeasuredChoices.test807],[AxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,16,some 16,7,some 7,385787,[MeasuredChoices.test807],[AxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,16,some 16,8,some 8,385787,[MeasuredChoices.test807],[AxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,16,some 16,9,some 9,385787,[MeasuredChoices.test807],[AxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,16,some 16,10,some 10,385787,[MeasuredChoices.test807],[AxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,16,some 16,11,some 11,385787,[MeasuredChoices.test807],[AxisChoices.test1832]⟩,2,separateIntersection⟩]
private theorem paid6324 : StockPairs.checked rows6324 = true := by decide +kernel
theorem route6324 (i : Fin 12) : (rows6324.get i).Done :=
  StockPairs.doneAt paid6324 i

def cell6336:PairCell.Row:=⟨58,58,10,3,16,some 16,12,some 12,385787,[MeasuredChoices.test807],[AxisChoices.test1833]⟩
theorem check6336:ThreeRule.check cell6336 (2:Fin 18)=true:=by decide +kernel
def cell6337:PairCell.Row:=⟨58,58,10,3,16,some 16,13,some 13,385787,[MeasuredChoices.test807],[AxisChoices.test1834]⟩
theorem check6337:ThreeRule.check cell6337 (2:Fin 18)=true:=by decide +kernel
def cell6338:PairCell.Row:=⟨58,58,10,3,16,some 16,14,some 14,385787,[MeasuredChoices.test807],[AxisChoices.test1835]⟩
theorem check6338:ThreeRule.check cell6338 (2:Fin 18)=true:=by decide +kernel
def cell6339:PairCell.Row:=⟨58,58,10,3,16,some 16,15,some 15,385787,[MeasuredChoices.test807],[AxisChoices.test1836]⟩
theorem check6339:ThreeRule.check cell6339 (2:Fin 18)=true:=by decide +kernel
end Research6969.PairReceipts
end Z6969Source2845

-- Source: Research6969.PairReceipts317
section Z6969Source2846
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell6340:PairCell.Row:=⟨58,58,10,3,16,some 16,16,some 16,385787,[MeasuredChoices.test807],[AxisChoices.test1837]⟩
theorem check6340:ThreeRule.check cell6340 (2:Fin 18)=true:=by decide +kernel
private def rows6341 : List StockPairs.Receipt := [
  ⟨⟨59,59,10,3,16,some 16,0,some 0,385787,[MeasuredChoices.test807],[AxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,16,some 16,1,some 1,385787,[MeasuredChoices.test807],[AxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,16,some 16,2,some 2,385787,[MeasuredChoices.test807],[AxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,16,some 16,3,some 3,385787,[MeasuredChoices.test807],[AxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,16,some 16,4,some 4,385787,[MeasuredChoices.test807],[AxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,16,some 16,5,some 5,385787,[MeasuredChoices.test807],[AxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,16,some 16,6,some 6,385787,[MeasuredChoices.test807],[AxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,16,some 16,7,some 7,385787,[MeasuredChoices.test807],[AxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,16,some 16,8,some 8,385787,[MeasuredChoices.test807],[AxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,16,some 16,9,some 9,385787,[MeasuredChoices.test807],[AxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,16,some 16,10,some 10,385787,[MeasuredChoices.test807],[AxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,16,some 16,11,some 11,385787,[MeasuredChoices.test807],[AxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,16,some 16,0,some 0,385787,[MeasuredChoices.test807],[AxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,16,some 16,1,some 1,385787,[MeasuredChoices.test807],[AxisChoices.test1822]⟩,2,separateIntersection⟩]
private theorem paid6341 : StockPairs.checked rows6341 = true := by decide +kernel
theorem route6341 (i : Fin 14) : (rows6341.get i).Done :=
  StockPairs.doneAt paid6341 i

def cell6353:PairCell.Row:=⟨59,59,10,3,16,some 16,12,some 12,385787,[MeasuredChoices.test807],[AxisChoices.test1833]⟩
theorem check6353:ThreeRule.check cell6353 (2:Fin 18)=true:=by decide +kernel
def cell6354:PairCell.Row:=⟨59,59,10,3,16,some 16,13,some 13,385787,[MeasuredChoices.test807],[AxisChoices.test1834]⟩
theorem check6354:ThreeRule.check cell6354 (2:Fin 18)=true:=by decide +kernel
def cell6355:PairCell.Row:=⟨59,59,10,3,16,some 16,14,some 14,385787,[MeasuredChoices.test807],[AxisChoices.test1835]⟩
theorem check6355:ThreeRule.check cell6355 (2:Fin 18)=true:=by decide +kernel
def cell6356:PairCell.Row:=⟨59,59,10,3,16,some 16,15,some 15,385787,[MeasuredChoices.test807],[AxisChoices.test1836]⟩
theorem check6356:ThreeRule.check cell6356 (2:Fin 18)=true:=by decide +kernel
def cell6357:PairCell.Row:=⟨59,59,10,3,16,some 16,16,some 16,385787,[MeasuredChoices.test807],[AxisChoices.test1837]⟩
theorem check6357:ThreeRule.check cell6357 (2:Fin 18)=true:=by decide +kernel

end Research6969.PairReceipts
end Z6969Source2846

-- Source: Research6969.PairReceipts318
section Z6969Source2847
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6360 : List StockPairs.Receipt := [
  ⟨⟨60,60,10,3,16,some 16,2,some 2,385787,[MeasuredChoices.test807],[AxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,16,some 16,3,some 3,385787,[MeasuredChoices.test807],[AxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,16,some 16,4,some 4,385787,[MeasuredChoices.test807],[AxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,16,some 16,5,some 5,385787,[MeasuredChoices.test807],[AxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,16,some 16,6,some 6,385787,[MeasuredChoices.test807],[AxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,16,some 16,7,some 7,385787,[MeasuredChoices.test807],[AxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,16,some 16,8,some 8,385787,[MeasuredChoices.test807],[AxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,16,some 16,9,some 9,385787,[MeasuredChoices.test807],[AxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,16,some 16,10,some 10,385787,[MeasuredChoices.test807],[AxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,16,some 16,11,some 11,385787,[MeasuredChoices.test807],[AxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,16,some 16,0,some 0,385787,[MeasuredChoices.test807],[AxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,16,some 16,1,some 1,385787,[MeasuredChoices.test807],[AxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,16,some 16,2,some 2,385787,[MeasuredChoices.test807],[AxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,16,some 16,3,some 3,385787,[MeasuredChoices.test807],[AxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,16,some 16,4,some 4,385787,[MeasuredChoices.test807],[AxisChoices.test1825]⟩,2,separateIntersection⟩]
private theorem paid6360 : StockPairs.checked rows6360 = true := by decide +kernel
theorem route6360 (i : Fin 15) : (rows6360.get i).Done :=
  StockPairs.doneAt paid6360 i

def cell6370:PairCell.Row:=⟨60,60,10,3,16,some 16,12,some 12,385787,[MeasuredChoices.test807],[AxisChoices.test1833]⟩
theorem check6370:ThreeRule.check cell6370 (2:Fin 18)=true:=by decide +kernel
def cell6371:PairCell.Row:=⟨60,60,10,3,16,some 16,13,some 13,385787,[MeasuredChoices.test807],[AxisChoices.test1834]⟩
theorem check6371:ThreeRule.check cell6371 (2:Fin 18)=true:=by decide +kernel
def cell6372:PairCell.Row:=⟨60,60,10,3,16,some 16,14,some 14,385787,[MeasuredChoices.test807],[AxisChoices.test1835]⟩
theorem check6372:ThreeRule.check cell6372 (2:Fin 18)=true:=by decide +kernel
def cell6373:PairCell.Row:=⟨60,60,10,3,16,some 16,15,some 15,385787,[MeasuredChoices.test807],[AxisChoices.test1836]⟩
theorem check6373:ThreeRule.check cell6373 (2:Fin 18)=true:=by decide +kernel
def cell6374:PairCell.Row:=⟨60,60,10,3,16,some 16,16,some 16,385787,[MeasuredChoices.test807],[AxisChoices.test1837]⟩
theorem check6374:ThreeRule.check cell6374 (2:Fin 18)=true:=by decide +kernel

end Research6969.PairReceipts
end Z6969Source2847

-- Source: Research6969.PairReceipts319
section Z6969Source2848
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6380 : List StockPairs.Receipt := [
  ⟨⟨61,61,10,3,16,some 16,5,some 5,385787,[MeasuredChoices.test807],[AxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,16,some 16,6,some 6,385787,[MeasuredChoices.test807],[AxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,16,some 16,7,some 7,385787,[MeasuredChoices.test807],[AxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,16,some 16,8,some 8,385787,[MeasuredChoices.test807],[AxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,16,some 16,9,some 9,385787,[MeasuredChoices.test807],[AxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,16,some 16,10,some 10,385787,[MeasuredChoices.test807],[AxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,16,some 16,11,some 11,385787,[MeasuredChoices.test807],[AxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,16,some 16,0,some 0,385787,[MeasuredChoices.test807],[AxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,16,some 16,1,some 1,385787,[MeasuredChoices.test807],[AxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,16,some 16,2,some 2,385787,[MeasuredChoices.test807],[AxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,16,some 16,3,some 3,385787,[MeasuredChoices.test807],[AxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,16,some 16,4,some 4,385787,[MeasuredChoices.test807],[AxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,16,some 16,5,some 5,385787,[MeasuredChoices.test807],[AxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,16,some 16,6,some 6,385787,[MeasuredChoices.test807],[AxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,16,some 16,7,some 7,385787,[MeasuredChoices.test807],[AxisChoices.test1828]⟩,2,separateIntersection⟩]
private theorem paid6380 : StockPairs.checked rows6380 = true := by decide +kernel
theorem route6380 (i : Fin 15) : (rows6380.get i).Done :=
  StockPairs.doneAt paid6380 i

def cell6387:PairCell.Row:=⟨61,61,10,3,16,some 16,12,some 12,385787,[MeasuredChoices.test807],[AxisChoices.test1833]⟩
theorem check6387:ThreeRule.check cell6387 (2:Fin 18)=true:=by decide +kernel
def cell6388:PairCell.Row:=⟨61,61,10,3,16,some 16,13,some 13,385787,[MeasuredChoices.test807],[AxisChoices.test1834]⟩
theorem check6388:ThreeRule.check cell6388 (2:Fin 18)=true:=by decide +kernel
def cell6389:PairCell.Row:=⟨61,61,10,3,16,some 16,14,some 14,385787,[MeasuredChoices.test807],[AxisChoices.test1835]⟩
theorem check6389:ThreeRule.check cell6389 (2:Fin 18)=true:=by decide +kernel
def cell6390:PairCell.Row:=⟨61,61,10,3,16,some 16,15,some 15,385787,[MeasuredChoices.test807],[AxisChoices.test1836]⟩
theorem check6390:ThreeRule.check cell6390 (2:Fin 18)=true:=by decide +kernel
def cell6391:PairCell.Row:=⟨61,61,10,3,16,some 16,16,some 16,385787,[MeasuredChoices.test807],[AxisChoices.test1837]⟩
theorem check6391:ThreeRule.check cell6391 (2:Fin 18)=true:=by decide +kernel

end Research6969.PairReceipts
end Z6969Source2848

-- Source: Research6969.PairReceipts320
section Z6969Source2849
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6400 : List StockPairs.Receipt := [
  ⟨⟨62,62,10,3,16,some 16,8,some 8,385787,[MeasuredChoices.test807],[AxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,16,some 16,9,some 9,385787,[MeasuredChoices.test807],[AxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,16,some 16,10,some 10,385787,[MeasuredChoices.test807],[AxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,16,some 16,11,some 11,385787,[MeasuredChoices.test807],[AxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,16,some 16,0,some 0,385787,[MeasuredChoices.test807],[AxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,16,some 16,1,some 1,385787,[MeasuredChoices.test807],[AxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,16,some 16,2,some 2,385787,[MeasuredChoices.test807],[AxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,16,some 16,3,some 3,385787,[MeasuredChoices.test807],[AxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,16,some 16,4,some 4,385787,[MeasuredChoices.test807],[AxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,16,some 16,5,some 5,385787,[MeasuredChoices.test807],[AxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,16,some 16,6,some 6,385787,[MeasuredChoices.test807],[AxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,16,some 16,7,some 7,385787,[MeasuredChoices.test807],[AxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,16,some 16,8,some 8,385787,[MeasuredChoices.test807],[AxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,16,some 16,9,some 9,385787,[MeasuredChoices.test807],[AxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,16,some 16,10,some 10,385787,[MeasuredChoices.test807],[AxisChoices.test1831]⟩,2,separateIntersection⟩]
private theorem paid6400 : StockPairs.checked rows6400 = true := by decide +kernel
theorem route6400 (i : Fin 15) : (rows6400.get i).Done :=
  StockPairs.doneAt paid6400 i

def cell6404:PairCell.Row:=⟨62,62,10,3,16,some 16,12,some 12,385787,[MeasuredChoices.test807],[AxisChoices.test1833]⟩
theorem check6404:ThreeRule.check cell6404 (2:Fin 18)=true:=by decide +kernel
def cell6405:PairCell.Row:=⟨62,62,10,3,16,some 16,13,some 13,385787,[MeasuredChoices.test807],[AxisChoices.test1834]⟩
theorem check6405:ThreeRule.check cell6405 (2:Fin 18)=true:=by decide +kernel
def cell6406:PairCell.Row:=⟨62,62,10,3,16,some 16,14,some 14,385787,[MeasuredChoices.test807],[AxisChoices.test1835]⟩
theorem check6406:ThreeRule.check cell6406 (2:Fin 18)=true:=by decide +kernel
def cell6407:PairCell.Row:=⟨62,62,10,3,16,some 16,15,some 15,385787,[MeasuredChoices.test807],[AxisChoices.test1836]⟩
theorem check6407:ThreeRule.check cell6407 (2:Fin 18)=true:=by decide +kernel
def cell6408:PairCell.Row:=⟨62,62,10,3,16,some 16,16,some 16,385787,[MeasuredChoices.test807],[AxisChoices.test1837]⟩
theorem check6408:ThreeRule.check cell6408 (2:Fin 18)=true:=by decide +kernel

end Research6969.PairReceipts
end Z6969Source2849

-- Source: Research6969.PairReceipts321
section Z6969Source2850
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6420 : List StockPairs.Receipt := [
  ⟨⟨63,63,10,3,16,some 16,11,some 11,385787,[MeasuredChoices.test807],[AxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,15,some 15,0,some 0,385787,[MeasuredChoices.test797],[AxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,15,some 15,1,some 1,385787,[MeasuredChoices.test797],[AxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,15,some 15,2,some 2,385787,[MeasuredChoices.test797],[AxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,15,some 15,3,some 3,385787,[MeasuredChoices.test797],[AxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,15,some 15,4,some 4,385787,[MeasuredChoices.test797],[AxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,15,some 15,5,some 5,385787,[MeasuredChoices.test797],[AxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,15,some 15,6,some 6,385787,[MeasuredChoices.test797],[AxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,15,some 15,7,some 7,385787,[MeasuredChoices.test797],[AxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,15,some 15,8,some 8,385787,[MeasuredChoices.test797],[AxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨50,50,10,3,15,some 15,9,some 9,385787,[MeasuredChoices.test797],[AxisChoices.test1830]⟩,2,separateIntersection⟩]
private theorem paid6420 : StockPairs.checked rows6420 = true := by decide +kernel
theorem route6420 (i : Fin 11) : (rows6420.get i).Done :=
  StockPairs.doneAt paid6420 i
def cell6421:PairCell.Row:=⟨63,63,10,3,16,some 16,12,some 12,385787,[MeasuredChoices.test807],[AxisChoices.test1833]⟩
theorem check6421:ThreeRule.check cell6421 (2:Fin 18)=true:=by decide +kernel
def cell6422:PairCell.Row:=⟨63,63,10,3,16,some 16,13,some 13,385787,[MeasuredChoices.test807],[AxisChoices.test1834]⟩
theorem check6422:ThreeRule.check cell6422 (2:Fin 18)=true:=by decide +kernel
def cell6423:PairCell.Row:=⟨63,63,10,3,16,some 16,14,some 14,385787,[MeasuredChoices.test807],[AxisChoices.test1835]⟩
theorem check6423:ThreeRule.check cell6423 (2:Fin 18)=true:=by decide +kernel
def cell6424:PairCell.Row:=⟨63,63,10,3,16,some 16,15,some 15,385787,[MeasuredChoices.test807],[AxisChoices.test1836]⟩
theorem check6424:ThreeRule.check cell6424 (2:Fin 18)=true:=by decide +kernel
def cell6425:PairCell.Row:=⟨63,63,10,3,16,some 16,16,some 16,385787,[MeasuredChoices.test807],[AxisChoices.test1837]⟩
theorem check6425:ThreeRule.check cell6425 (2:Fin 18)=true:=by decide +kernel

def cell6436:PairCell.Row:=⟨50,50,10,3,15,some 15,10,some 10,385787,[MeasuredChoices.test797],[AxisChoices.test1831]⟩
theorem check6436:ThreeRule.check cell6436 (2:Fin 18)=true:=by decide +kernel
def cell6437:PairCell.Row:=⟨50,50,10,3,15,some 15,11,some 11,385787,[MeasuredChoices.test797],[AxisChoices.test1832]⟩
theorem check6437:ThreeRule.check cell6437 (2:Fin 18)=true:=by decide +kernel
def cell6438:PairCell.Row:=⟨50,50,10,3,15,some 15,12,some 12,385787,[MeasuredChoices.test797],[AxisChoices.test1833]⟩
theorem check6438:ThreeRule.check cell6438 (2:Fin 18)=true:=by decide +kernel
def cell6439:PairCell.Row:=⟨50,50,10,3,15,some 15,13,some 13,385787,[MeasuredChoices.test797],[AxisChoices.test1834]⟩
theorem check6439:ThreeRule.check cell6439 (2:Fin 18)=true:=by decide +kernel
end Research6969.PairReceipts
end Z6969Source2850

-- Source: Research6969.PairReceipts322
section Z6969Source2851
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell6440:PairCell.Row:=⟨50,50,10,3,15,some 15,14,some 14,385787,[MeasuredChoices.test797],[AxisChoices.test1835]⟩
theorem check6440:ThreeRule.check cell6440 (2:Fin 18)=true:=by decide +kernel
def cell6441:PairCell.Row:=⟨50,50,10,3,15,some 15,15,some 15,385787,[MeasuredChoices.test797],[AxisChoices.test1836]⟩
theorem check6441:ThreeRule.check cell6441 (2:Fin 18)=true:=by decide +kernel
private def rows6442 : List StockPairs.Receipt := [
  ⟨⟨51,51,10,3,15,some 15,0,some 0,385787,[MeasuredChoices.test797],[AxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,15,some 15,1,some 1,385787,[MeasuredChoices.test797],[AxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,15,some 15,2,some 2,385787,[MeasuredChoices.test797],[AxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,15,some 15,3,some 3,385787,[MeasuredChoices.test797],[AxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,15,some 15,4,some 4,385787,[MeasuredChoices.test797],[AxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,15,some 15,5,some 5,385787,[MeasuredChoices.test797],[AxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,15,some 15,6,some 6,385787,[MeasuredChoices.test797],[AxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,15,some 15,7,some 7,385787,[MeasuredChoices.test797],[AxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,15,some 15,8,some 8,385787,[MeasuredChoices.test797],[AxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,15,some 15,9,some 9,385787,[MeasuredChoices.test797],[AxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨51,51,10,3,15,some 15,10,some 10,385787,[MeasuredChoices.test797],[AxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,15,some 15,0,some 0,385787,[MeasuredChoices.test797],[AxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,15,some 15,1,some 1,385787,[MeasuredChoices.test797],[AxisChoices.test1822]⟩,2,separateIntersection⟩]
private theorem paid6442 : StockPairs.checked rows6442 = true := by decide +kernel
theorem route6442 (i : Fin 13) : (rows6442.get i).Done :=
  StockPairs.doneAt paid6442 i

def cell6453:PairCell.Row:=⟨51,51,10,3,15,some 15,11,some 11,385787,[MeasuredChoices.test797],[AxisChoices.test1832]⟩
theorem check6453:ThreeRule.check cell6453 (2:Fin 18)=true:=by decide +kernel
def cell6454:PairCell.Row:=⟨51,51,10,3,15,some 15,12,some 12,385787,[MeasuredChoices.test797],[AxisChoices.test1833]⟩
theorem check6454:ThreeRule.check cell6454 (2:Fin 18)=true:=by decide +kernel
def cell6455:PairCell.Row:=⟨51,51,10,3,15,some 15,13,some 13,385787,[MeasuredChoices.test797],[AxisChoices.test1834]⟩
theorem check6455:ThreeRule.check cell6455 (2:Fin 18)=true:=by decide +kernel
def cell6456:PairCell.Row:=⟨51,51,10,3,15,some 15,14,some 14,385787,[MeasuredChoices.test797],[AxisChoices.test1835]⟩
theorem check6456:ThreeRule.check cell6456 (2:Fin 18)=true:=by decide +kernel
def cell6457:PairCell.Row:=⟨51,51,10,3,15,some 15,15,some 15,385787,[MeasuredChoices.test797],[AxisChoices.test1836]⟩
theorem check6457:ThreeRule.check cell6457 (2:Fin 18)=true:=by decide +kernel

end Research6969.PairReceipts
end Z6969Source2851

-- Source: Research6969.PairReceipts323
section Z6969Source2852
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6460 : List StockPairs.Receipt := [
  ⟨⟨52,52,10,3,15,some 15,2,some 2,385787,[MeasuredChoices.test797],[AxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,15,some 15,3,some 3,385787,[MeasuredChoices.test797],[AxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,15,some 15,4,some 4,385787,[MeasuredChoices.test797],[AxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,15,some 15,5,some 5,385787,[MeasuredChoices.test797],[AxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,15,some 15,6,some 6,385787,[MeasuredChoices.test797],[AxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,15,some 15,7,some 7,385787,[MeasuredChoices.test797],[AxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,15,some 15,8,some 8,385787,[MeasuredChoices.test797],[AxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,15,some 15,9,some 9,385787,[MeasuredChoices.test797],[AxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨52,52,10,3,15,some 15,10,some 10,385787,[MeasuredChoices.test797],[AxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,15,some 15,0,some 0,385787,[MeasuredChoices.test797],[AxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,15,some 15,1,some 1,385787,[MeasuredChoices.test797],[AxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,15,some 15,2,some 2,385787,[MeasuredChoices.test797],[AxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,15,some 15,3,some 3,385787,[MeasuredChoices.test797],[AxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,15,some 15,4,some 4,385787,[MeasuredChoices.test797],[AxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,15,some 15,5,some 5,385787,[MeasuredChoices.test797],[AxisChoices.test1826]⟩,2,separateIntersection⟩]
private theorem paid6460 : StockPairs.checked rows6460 = true := by decide +kernel
theorem route6460 (i : Fin 15) : (rows6460.get i).Done :=
  StockPairs.doneAt paid6460 i

def cell6469:PairCell.Row:=⟨52,52,10,3,15,some 15,11,some 11,385787,[MeasuredChoices.test797],[AxisChoices.test1832]⟩
theorem check6469:ThreeRule.check cell6469 (2:Fin 18)=true:=by decide +kernel
def cell6470:PairCell.Row:=⟨52,52,10,3,15,some 15,12,some 12,385787,[MeasuredChoices.test797],[AxisChoices.test1833]⟩
theorem check6470:ThreeRule.check cell6470 (2:Fin 18)=true:=by decide +kernel
def cell6471:PairCell.Row:=⟨52,52,10,3,15,some 15,13,some 13,385787,[MeasuredChoices.test797],[AxisChoices.test1834]⟩
theorem check6471:ThreeRule.check cell6471 (2:Fin 18)=true:=by decide +kernel
def cell6472:PairCell.Row:=⟨52,52,10,3,15,some 15,14,some 14,385787,[MeasuredChoices.test797],[AxisChoices.test1835]⟩
theorem check6472:ThreeRule.check cell6472 (2:Fin 18)=true:=by decide +kernel
def cell6473:PairCell.Row:=⟨52,52,10,3,15,some 15,15,some 15,385787,[MeasuredChoices.test797],[AxisChoices.test1836]⟩
theorem check6473:ThreeRule.check cell6473 (2:Fin 18)=true:=by decide +kernel

end Research6969.PairReceipts
end Z6969Source2852

-- Source: Research6969.PairReceipts324
section Z6969Source2853
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6480 : List StockPairs.Receipt := [
  ⟨⟨53,53,10,3,15,some 15,6,some 6,385787,[MeasuredChoices.test797],[AxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,15,some 15,7,some 7,385787,[MeasuredChoices.test797],[AxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,15,some 15,8,some 8,385787,[MeasuredChoices.test797],[AxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,15,some 15,9,some 9,385787,[MeasuredChoices.test797],[AxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨53,53,10,3,15,some 15,10,some 10,385787,[MeasuredChoices.test797],[AxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,15,some 15,0,some 0,385787,[MeasuredChoices.test797],[AxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,15,some 15,1,some 1,385787,[MeasuredChoices.test797],[AxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,15,some 15,2,some 2,385787,[MeasuredChoices.test797],[AxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,15,some 15,3,some 3,385787,[MeasuredChoices.test797],[AxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,15,some 15,4,some 4,385787,[MeasuredChoices.test797],[AxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,15,some 15,5,some 5,385787,[MeasuredChoices.test797],[AxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,15,some 15,6,some 6,385787,[MeasuredChoices.test797],[AxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,15,some 15,7,some 7,385787,[MeasuredChoices.test797],[AxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,15,some 15,8,some 8,385787,[MeasuredChoices.test797],[AxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨54,54,10,3,15,some 15,9,some 9,385787,[MeasuredChoices.test797],[AxisChoices.test1830]⟩,2,separateIntersection⟩]
private theorem paid6480 : StockPairs.checked rows6480 = true := by decide +kernel
theorem route6480 (i : Fin 15) : (rows6480.get i).Done :=
  StockPairs.doneAt paid6480 i

def cell6485:PairCell.Row:=⟨53,53,10,3,15,some 15,11,some 11,385787,[MeasuredChoices.test797],[AxisChoices.test1832]⟩
theorem check6485:ThreeRule.check cell6485 (2:Fin 18)=true:=by decide +kernel
def cell6486:PairCell.Row:=⟨53,53,10,3,15,some 15,12,some 12,385787,[MeasuredChoices.test797],[AxisChoices.test1833]⟩
theorem check6486:ThreeRule.check cell6486 (2:Fin 18)=true:=by decide +kernel
def cell6487:PairCell.Row:=⟨53,53,10,3,15,some 15,13,some 13,385787,[MeasuredChoices.test797],[AxisChoices.test1834]⟩
theorem check6487:ThreeRule.check cell6487 (2:Fin 18)=true:=by decide +kernel
def cell6488:PairCell.Row:=⟨53,53,10,3,15,some 15,14,some 14,385787,[MeasuredChoices.test797],[AxisChoices.test1835]⟩
theorem check6488:ThreeRule.check cell6488 (2:Fin 18)=true:=by decide +kernel
def cell6489:PairCell.Row:=⟨53,53,10,3,15,some 15,15,some 15,385787,[MeasuredChoices.test797],[AxisChoices.test1836]⟩
theorem check6489:ThreeRule.check cell6489 (2:Fin 18)=true:=by decide +kernel

end Research6969.PairReceipts
end Z6969Source2853

-- Source: Research6969.PairReceipts325
section Z6969Source2854
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6500 : List StockPairs.Receipt := [
  ⟨⟨54,54,10,3,15,some 15,10,some 10,385787,[MeasuredChoices.test797],[AxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,15,some 15,0,some 0,385787,[MeasuredChoices.test797],[AxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,15,some 15,1,some 1,385787,[MeasuredChoices.test797],[AxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,15,some 15,2,some 2,385787,[MeasuredChoices.test797],[AxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,15,some 15,3,some 3,385787,[MeasuredChoices.test797],[AxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,15,some 15,4,some 4,385787,[MeasuredChoices.test797],[AxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,15,some 15,5,some 5,385787,[MeasuredChoices.test797],[AxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,15,some 15,6,some 6,385787,[MeasuredChoices.test797],[AxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,15,some 15,7,some 7,385787,[MeasuredChoices.test797],[AxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,15,some 15,8,some 8,385787,[MeasuredChoices.test797],[AxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,15,some 15,9,some 9,385787,[MeasuredChoices.test797],[AxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨55,55,10,3,15,some 15,10,some 10,385787,[MeasuredChoices.test797],[AxisChoices.test1831]⟩,2,separateIntersection⟩]
private theorem paid6500 : StockPairs.checked rows6500 = true := by decide +kernel
theorem route6500 (i : Fin 12) : (rows6500.get i).Done :=
  StockPairs.doneAt paid6500 i
def cell6501:PairCell.Row:=⟨54,54,10,3,15,some 15,11,some 11,385787,[MeasuredChoices.test797],[AxisChoices.test1832]⟩
theorem check6501:ThreeRule.check cell6501 (2:Fin 18)=true:=by decide +kernel
def cell6502:PairCell.Row:=⟨54,54,10,3,15,some 15,12,some 12,385787,[MeasuredChoices.test797],[AxisChoices.test1833]⟩
theorem check6502:ThreeRule.check cell6502 (2:Fin 18)=true:=by decide +kernel
def cell6503:PairCell.Row:=⟨54,54,10,3,15,some 15,13,some 13,385787,[MeasuredChoices.test797],[AxisChoices.test1834]⟩
theorem check6503:ThreeRule.check cell6503 (2:Fin 18)=true:=by decide +kernel
def cell6504:PairCell.Row:=⟨54,54,10,3,15,some 15,14,some 14,385787,[MeasuredChoices.test797],[AxisChoices.test1835]⟩
theorem check6504:ThreeRule.check cell6504 (2:Fin 18)=true:=by decide +kernel
def cell6505:PairCell.Row:=⟨54,54,10,3,15,some 15,15,some 15,385787,[MeasuredChoices.test797],[AxisChoices.test1836]⟩
theorem check6505:ThreeRule.check cell6505 (2:Fin 18)=true:=by decide +kernel

def cell6517:PairCell.Row:=⟨55,55,10,3,15,some 15,11,some 11,385787,[MeasuredChoices.test797],[AxisChoices.test1832]⟩
theorem check6517:ThreeRule.check cell6517 (2:Fin 18)=true:=by decide +kernel
def cell6518:PairCell.Row:=⟨55,55,10,3,15,some 15,12,some 12,385787,[MeasuredChoices.test797],[AxisChoices.test1833]⟩
theorem check6518:ThreeRule.check cell6518 (2:Fin 18)=true:=by decide +kernel
def cell6519:PairCell.Row:=⟨55,55,10,3,15,some 15,13,some 13,385787,[MeasuredChoices.test797],[AxisChoices.test1834]⟩
theorem check6519:ThreeRule.check cell6519 (2:Fin 18)=true:=by decide +kernel
end Research6969.PairReceipts
end Z6969Source2854

end ZMerged_Z6969Pack0957

section ZMerged_Z6969Pack0958
set_option Elab.async false

-- Source: Research6969.PairReceipts326
section Z6969Source2855
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell6520:PairCell.Row:=⟨55,55,10,3,15,some 15,14,some 14,385787,[MeasuredChoices.test797],[AxisChoices.test1835]⟩
theorem check6520:ThreeRule.check cell6520 (2:Fin 18)=true:=by decide +kernel
def cell6521:PairCell.Row:=⟨55,55,10,3,15,some 15,15,some 15,385787,[MeasuredChoices.test797],[AxisChoices.test1836]⟩
theorem check6521:ThreeRule.check cell6521 (2:Fin 18)=true:=by decide +kernel
private def rows6522 : List StockPairs.Receipt := [
  ⟨⟨56,56,10,3,15,some 15,0,some 0,385787,[MeasuredChoices.test797],[AxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,15,some 15,1,some 1,385787,[MeasuredChoices.test797],[AxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,15,some 15,2,some 2,385787,[MeasuredChoices.test797],[AxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,15,some 15,3,some 3,385787,[MeasuredChoices.test797],[AxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,15,some 15,4,some 4,385787,[MeasuredChoices.test797],[AxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,15,some 15,5,some 5,385787,[MeasuredChoices.test797],[AxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,15,some 15,6,some 6,385787,[MeasuredChoices.test797],[AxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,15,some 15,7,some 7,385787,[MeasuredChoices.test797],[AxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,15,some 15,8,some 8,385787,[MeasuredChoices.test797],[AxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,15,some 15,9,some 9,385787,[MeasuredChoices.test797],[AxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,15,some 15,10,some 10,385787,[MeasuredChoices.test797],[AxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨56,56,10,3,15,some 15,11,some 11,385787,[MeasuredChoices.test797],[AxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,15,some 15,0,some 0,385787,[MeasuredChoices.test797],[AxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,15,some 15,1,some 1,385787,[MeasuredChoices.test797],[AxisChoices.test1822]⟩,2,separateIntersection⟩]
private theorem paid6522 : StockPairs.checked rows6522 = true := by decide +kernel
theorem route6522 (i : Fin 14) : (rows6522.get i).Done :=
  StockPairs.doneAt paid6522 i

def cell6534:PairCell.Row:=⟨56,56,10,3,15,some 15,12,some 12,385787,[MeasuredChoices.test797],[AxisChoices.test1833]⟩
theorem check6534:ThreeRule.check cell6534 (2:Fin 18)=true:=by decide +kernel
def cell6535:PairCell.Row:=⟨56,56,10,3,15,some 15,13,some 13,385787,[MeasuredChoices.test797],[AxisChoices.test1834]⟩
theorem check6535:ThreeRule.check cell6535 (2:Fin 18)=true:=by decide +kernel
def cell6536:PairCell.Row:=⟨56,56,10,3,15,some 15,14,some 14,385787,[MeasuredChoices.test797],[AxisChoices.test1835]⟩
theorem check6536:ThreeRule.check cell6536 (2:Fin 18)=true:=by decide +kernel
def cell6537:PairCell.Row:=⟨56,56,10,3,15,some 15,15,some 15,385787,[MeasuredChoices.test797],[AxisChoices.test1836]⟩
theorem check6537:ThreeRule.check cell6537 (2:Fin 18)=true:=by decide +kernel

end Research6969.PairReceipts
end Z6969Source2855

-- Source: Research6969.PairReceipts327
section Z6969Source2856
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6540 : List StockPairs.Receipt := [
  ⟨⟨57,57,10,3,15,some 15,2,some 2,385787,[MeasuredChoices.test797],[AxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,15,some 15,3,some 3,385787,[MeasuredChoices.test797],[AxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,15,some 15,4,some 4,385787,[MeasuredChoices.test797],[AxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,15,some 15,5,some 5,385787,[MeasuredChoices.test797],[AxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,15,some 15,6,some 6,385787,[MeasuredChoices.test797],[AxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,15,some 15,7,some 7,385787,[MeasuredChoices.test797],[AxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,15,some 15,8,some 8,385787,[MeasuredChoices.test797],[AxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,15,some 15,9,some 9,385787,[MeasuredChoices.test797],[AxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,15,some 15,10,some 10,385787,[MeasuredChoices.test797],[AxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨57,57,10,3,15,some 15,11,some 11,385787,[MeasuredChoices.test797],[AxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,15,some 15,0,some 0,385787,[MeasuredChoices.test797],[AxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,15,some 15,1,some 1,385787,[MeasuredChoices.test797],[AxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,15,some 15,2,some 2,385787,[MeasuredChoices.test797],[AxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,15,some 15,3,some 3,385787,[MeasuredChoices.test797],[AxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,15,some 15,4,some 4,385787,[MeasuredChoices.test797],[AxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,15,some 15,5,some 5,385787,[MeasuredChoices.test797],[AxisChoices.test1826]⟩,2,separateIntersection⟩]
private theorem paid6540 : StockPairs.checked rows6540 = true := by decide +kernel
theorem route6540 (i : Fin 16) : (rows6540.get i).Done :=
  StockPairs.doneAt paid6540 i

def cell6550:PairCell.Row:=⟨57,57,10,3,15,some 15,12,some 12,385787,[MeasuredChoices.test797],[AxisChoices.test1833]⟩
theorem check6550:ThreeRule.check cell6550 (2:Fin 18)=true:=by decide +kernel
def cell6551:PairCell.Row:=⟨57,57,10,3,15,some 15,13,some 13,385787,[MeasuredChoices.test797],[AxisChoices.test1834]⟩
theorem check6551:ThreeRule.check cell6551 (2:Fin 18)=true:=by decide +kernel
def cell6552:PairCell.Row:=⟨57,57,10,3,15,some 15,14,some 14,385787,[MeasuredChoices.test797],[AxisChoices.test1835]⟩
theorem check6552:ThreeRule.check cell6552 (2:Fin 18)=true:=by decide +kernel
def cell6553:PairCell.Row:=⟨57,57,10,3,15,some 15,15,some 15,385787,[MeasuredChoices.test797],[AxisChoices.test1836]⟩
theorem check6553:ThreeRule.check cell6553 (2:Fin 18)=true:=by decide +kernel

end Research6969.PairReceipts
end Z6969Source2856

-- Source: Research6969.PairReceipts328
section Z6969Source2857
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6560 : List StockPairs.Receipt := [
  ⟨⟨58,58,10,3,15,some 15,6,some 6,385787,[MeasuredChoices.test797],[AxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,15,some 15,7,some 7,385787,[MeasuredChoices.test797],[AxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,15,some 15,8,some 8,385787,[MeasuredChoices.test797],[AxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,15,some 15,9,some 9,385787,[MeasuredChoices.test797],[AxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,15,some 15,10,some 10,385787,[MeasuredChoices.test797],[AxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨58,58,10,3,15,some 15,11,some 11,385787,[MeasuredChoices.test797],[AxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,15,some 15,0,some 0,385787,[MeasuredChoices.test797],[AxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,15,some 15,1,some 1,385787,[MeasuredChoices.test797],[AxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,15,some 15,2,some 2,385787,[MeasuredChoices.test797],[AxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,15,some 15,3,some 3,385787,[MeasuredChoices.test797],[AxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,15,some 15,4,some 4,385787,[MeasuredChoices.test797],[AxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,15,some 15,5,some 5,385787,[MeasuredChoices.test797],[AxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,15,some 15,6,some 6,385787,[MeasuredChoices.test797],[AxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,15,some 15,7,some 7,385787,[MeasuredChoices.test797],[AxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,15,some 15,8,some 8,385787,[MeasuredChoices.test797],[AxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,15,some 15,9,some 9,385787,[MeasuredChoices.test797],[AxisChoices.test1830]⟩,2,separateIntersection⟩]
private theorem paid6560 : StockPairs.checked rows6560 = true := by decide +kernel
theorem route6560 (i : Fin 16) : (rows6560.get i).Done :=
  StockPairs.doneAt paid6560 i

def cell6566:PairCell.Row:=⟨58,58,10,3,15,some 15,12,some 12,385787,[MeasuredChoices.test797],[AxisChoices.test1833]⟩
theorem check6566:ThreeRule.check cell6566 (2:Fin 18)=true:=by decide +kernel
def cell6567:PairCell.Row:=⟨58,58,10,3,15,some 15,13,some 13,385787,[MeasuredChoices.test797],[AxisChoices.test1834]⟩
theorem check6567:ThreeRule.check cell6567 (2:Fin 18)=true:=by decide +kernel
def cell6568:PairCell.Row:=⟨58,58,10,3,15,some 15,14,some 14,385787,[MeasuredChoices.test797],[AxisChoices.test1835]⟩
theorem check6568:ThreeRule.check cell6568 (2:Fin 18)=true:=by decide +kernel
def cell6569:PairCell.Row:=⟨58,58,10,3,15,some 15,15,some 15,385787,[MeasuredChoices.test797],[AxisChoices.test1836]⟩
theorem check6569:ThreeRule.check cell6569 (2:Fin 18)=true:=by decide +kernel

end Research6969.PairReceipts
end Z6969Source2857

-- Source: Research6969.PairReceipts329
section Z6969Source2858
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6580 : List StockPairs.Receipt := [
  ⟨⟨59,59,10,3,15,some 15,10,some 10,385787,[MeasuredChoices.test797],[AxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨59,59,10,3,15,some 15,11,some 11,385787,[MeasuredChoices.test797],[AxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,15,some 15,0,some 0,385787,[MeasuredChoices.test797],[AxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,15,some 15,1,some 1,385787,[MeasuredChoices.test797],[AxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,15,some 15,2,some 2,385787,[MeasuredChoices.test797],[AxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,15,some 15,3,some 3,385787,[MeasuredChoices.test797],[AxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,15,some 15,4,some 4,385787,[MeasuredChoices.test797],[AxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,15,some 15,5,some 5,385787,[MeasuredChoices.test797],[AxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,15,some 15,6,some 6,385787,[MeasuredChoices.test797],[AxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,15,some 15,7,some 7,385787,[MeasuredChoices.test797],[AxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,15,some 15,8,some 8,385787,[MeasuredChoices.test797],[AxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,15,some 15,9,some 9,385787,[MeasuredChoices.test797],[AxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,15,some 15,10,some 10,385787,[MeasuredChoices.test797],[AxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨60,60,10,3,15,some 15,11,some 11,385787,[MeasuredChoices.test797],[AxisChoices.test1832]⟩,2,separateIntersection⟩]
private theorem paid6580 : StockPairs.checked rows6580 = true := by decide +kernel
theorem route6580 (i : Fin 14) : (rows6580.get i).Done :=
  StockPairs.doneAt paid6580 i

def cell6582:PairCell.Row:=⟨59,59,10,3,15,some 15,12,some 12,385787,[MeasuredChoices.test797],[AxisChoices.test1833]⟩
theorem check6582:ThreeRule.check cell6582 (2:Fin 18)=true:=by decide +kernel
def cell6583:PairCell.Row:=⟨59,59,10,3,15,some 15,13,some 13,385787,[MeasuredChoices.test797],[AxisChoices.test1834]⟩
theorem check6583:ThreeRule.check cell6583 (2:Fin 18)=true:=by decide +kernel
def cell6584:PairCell.Row:=⟨59,59,10,3,15,some 15,14,some 14,385787,[MeasuredChoices.test797],[AxisChoices.test1835]⟩
theorem check6584:ThreeRule.check cell6584 (2:Fin 18)=true:=by decide +kernel
def cell6585:PairCell.Row:=⟨59,59,10,3,15,some 15,15,some 15,385787,[MeasuredChoices.test797],[AxisChoices.test1836]⟩
theorem check6585:ThreeRule.check cell6585 (2:Fin 18)=true:=by decide +kernel

def cell6598:PairCell.Row:=⟨60,60,10,3,15,some 15,12,some 12,385787,[MeasuredChoices.test797],[AxisChoices.test1833]⟩
theorem check6598:ThreeRule.check cell6598 (2:Fin 18)=true:=by decide +kernel
def cell6599:PairCell.Row:=⟨60,60,10,3,15,some 15,13,some 13,385787,[MeasuredChoices.test797],[AxisChoices.test1834]⟩
theorem check6599:ThreeRule.check cell6599 (2:Fin 18)=true:=by decide +kernel
end Research6969.PairReceipts
end Z6969Source2858

-- Source: Research6969.PairReceipts330
section Z6969Source2859
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
def cell6600:PairCell.Row:=⟨60,60,10,3,15,some 15,14,some 14,385787,[MeasuredChoices.test797],[AxisChoices.test1835]⟩
theorem check6600:ThreeRule.check cell6600 (2:Fin 18)=true:=by decide +kernel
def cell6601:PairCell.Row:=⟨60,60,10,3,15,some 15,15,some 15,385787,[MeasuredChoices.test797],[AxisChoices.test1836]⟩
theorem check6601:ThreeRule.check cell6601 (2:Fin 18)=true:=by decide +kernel
private def rows6602 : List StockPairs.Receipt := [
  ⟨⟨61,61,10,3,15,some 15,0,some 0,385787,[MeasuredChoices.test797],[AxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,15,some 15,1,some 1,385787,[MeasuredChoices.test797],[AxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,15,some 15,2,some 2,385787,[MeasuredChoices.test797],[AxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,15,some 15,3,some 3,385787,[MeasuredChoices.test797],[AxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,15,some 15,4,some 4,385787,[MeasuredChoices.test797],[AxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,15,some 15,5,some 5,385787,[MeasuredChoices.test797],[AxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,15,some 15,6,some 6,385787,[MeasuredChoices.test797],[AxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,15,some 15,7,some 7,385787,[MeasuredChoices.test797],[AxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,15,some 15,8,some 8,385787,[MeasuredChoices.test797],[AxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,15,some 15,9,some 9,385787,[MeasuredChoices.test797],[AxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,15,some 15,10,some 10,385787,[MeasuredChoices.test797],[AxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨61,61,10,3,15,some 15,11,some 11,385787,[MeasuredChoices.test797],[AxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,15,some 15,0,some 0,385787,[MeasuredChoices.test797],[AxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,15,some 15,1,some 1,385787,[MeasuredChoices.test797],[AxisChoices.test1822]⟩,2,separateIntersection⟩]
private theorem paid6602 : StockPairs.checked rows6602 = true := by decide +kernel
theorem route6602 (i : Fin 14) : (rows6602.get i).Done :=
  StockPairs.doneAt paid6602 i

def cell6614:PairCell.Row:=⟨61,61,10,3,15,some 15,12,some 12,385787,[MeasuredChoices.test797],[AxisChoices.test1833]⟩
theorem check6614:ThreeRule.check cell6614 (2:Fin 18)=true:=by decide +kernel
def cell6615:PairCell.Row:=⟨61,61,10,3,15,some 15,13,some 13,385787,[MeasuredChoices.test797],[AxisChoices.test1834]⟩
theorem check6615:ThreeRule.check cell6615 (2:Fin 18)=true:=by decide +kernel
def cell6616:PairCell.Row:=⟨61,61,10,3,15,some 15,14,some 14,385787,[MeasuredChoices.test797],[AxisChoices.test1835]⟩
theorem check6616:ThreeRule.check cell6616 (2:Fin 18)=true:=by decide +kernel
def cell6617:PairCell.Row:=⟨61,61,10,3,15,some 15,15,some 15,385787,[MeasuredChoices.test797],[AxisChoices.test1836]⟩
theorem check6617:ThreeRule.check cell6617 (2:Fin 18)=true:=by decide +kernel

end Research6969.PairReceipts
end Z6969Source2859

-- Source: Research6969.PairReceipts331
section Z6969Source2860
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows6620 : List StockPairs.Receipt := [
  ⟨⟨62,62,10,3,15,some 15,2,some 2,385787,[MeasuredChoices.test797],[AxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,15,some 15,3,some 3,385787,[MeasuredChoices.test797],[AxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,15,some 15,4,some 4,385787,[MeasuredChoices.test797],[AxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,15,some 15,5,some 5,385787,[MeasuredChoices.test797],[AxisChoices.test1826]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,15,some 15,6,some 6,385787,[MeasuredChoices.test797],[AxisChoices.test1827]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,15,some 15,7,some 7,385787,[MeasuredChoices.test797],[AxisChoices.test1828]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,15,some 15,8,some 8,385787,[MeasuredChoices.test797],[AxisChoices.test1829]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,15,some 15,9,some 9,385787,[MeasuredChoices.test797],[AxisChoices.test1830]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,15,some 15,10,some 10,385787,[MeasuredChoices.test797],[AxisChoices.test1831]⟩,2,separateIntersection⟩,
  ⟨⟨62,62,10,3,15,some 15,11,some 11,385787,[MeasuredChoices.test797],[AxisChoices.test1832]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,15,some 15,0,some 0,385787,[MeasuredChoices.test797],[AxisChoices.test1821]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,15,some 15,1,some 1,385787,[MeasuredChoices.test797],[AxisChoices.test1822]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,15,some 15,2,some 2,385787,[MeasuredChoices.test797],[AxisChoices.test1823]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,15,some 15,3,some 3,385787,[MeasuredChoices.test797],[AxisChoices.test1824]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,15,some 15,4,some 4,385787,[MeasuredChoices.test797],[AxisChoices.test1825]⟩,2,separateIntersection⟩,
  ⟨⟨63,63,10,3,15,some 15,5,some 5,385787,[MeasuredChoices.test797],[AxisChoices.test1826]⟩,2,separateIntersection⟩]
private theorem paid6620 : StockPairs.checked rows6620 = true := by decide +kernel
theorem route6620 (i : Fin 16) : (rows6620.get i).Done :=
  StockPairs.doneAt paid6620 i

def cell6630:PairCell.Row:=⟨62,62,10,3,15,some 15,12,some 12,385787,[MeasuredChoices.test797],[AxisChoices.test1833]⟩
theorem check6630:ThreeRule.check cell6630 (2:Fin 18)=true:=by decide +kernel
def cell6631:PairCell.Row:=⟨62,62,10,3,15,some 15,13,some 13,385787,[MeasuredChoices.test797],[AxisChoices.test1834]⟩
theorem check6631:ThreeRule.check cell6631 (2:Fin 18)=true:=by decide +kernel
def cell6632:PairCell.Row:=⟨62,62,10,3,15,some 15,14,some 14,385787,[MeasuredChoices.test797],[AxisChoices.test1835]⟩
theorem check6632:ThreeRule.check cell6632 (2:Fin 18)=true:=by decide +kernel
def cell6633:PairCell.Row:=⟨62,62,10,3,15,some 15,15,some 15,385787,[MeasuredChoices.test797],[AxisChoices.test1836]⟩
theorem check6633:ThreeRule.check cell6633 (2:Fin 18)=true:=by decide +kernel

end Research6969.PairReceipts
end Z6969Source2860

end ZMerged_Z6969Pack0958

section ZMerged_Z6969Pack0959
set_option Elab.async false

-- Source: Research6969.HardFit3At140
set_option autoImplicit true
namespace Research6969.HardFit3At140
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private theorem allAxes31:PairRoute.Done (2:Fin 18) ⟨⟨50,50,10,3,15,some 15⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 15 ⟨
    (PairReceipts.route6420 1),
    (PairReceipts.route6420 2),
    (PairReceipts.route6420 3),
    (PairReceipts.route6420 4),
    (PairReceipts.route6420 5),
    (PairReceipts.route6420 6),
    (PairReceipts.route6420 7),
    (PairReceipts.route6420 8),
    (PairReceipts.route6420 9),
    (PairReceipts.route6420 10),
    PairLeaves.three PairReceipts.cell6436 PairReceipts.check6436 (by decide) (none),
    PairLeaves.three PairReceipts.cell6437 PairReceipts.check6437 (by decide) (none),
    PairLeaves.three PairReceipts.cell6438 PairReceipts.check6438 (by decide) (none),
    PairLeaves.three PairReceipts.cell6439 PairReceipts.check6439 (by decide) (none),
    PairLeaves.three PairReceipts.cell6440 PairReceipts.check6440 (by decide) (none),
    PairLeaves.three PairReceipts.cell6441 PairReceipts.check6441 (by decide) (none),
    trivial⟩)
private theorem allAxes63:PairRoute.Done (2:Fin 18) ⟨⟨51,51,10,3,15,some 15⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 15 ⟨
    (PairReceipts.route6442 0),
    (PairReceipts.route6442 1),
    (PairReceipts.route6442 2),
    (PairReceipts.route6442 3),
    (PairReceipts.route6442 4),
    (PairReceipts.route6442 5),
    (PairReceipts.route6442 6),
    (PairReceipts.route6442 7),
    (PairReceipts.route6442 8),
    (PairReceipts.route6442 9),
    (PairReceipts.route6442 10),
    PairLeaves.three PairReceipts.cell6453 PairReceipts.check6453 (by decide) (none),
    PairLeaves.three PairReceipts.cell6454 PairReceipts.check6454 (by decide) (none),
    PairLeaves.three PairReceipts.cell6455 PairReceipts.check6455 (by decide) (none),
    PairLeaves.three PairReceipts.cell6456 PairReceipts.check6456 (by decide) (none),
    PairLeaves.three PairReceipts.cell6457 PairReceipts.check6457 (by decide) (none),
    trivial⟩)
private theorem allAxes95:PairRoute.Done (2:Fin 18) ⟨⟨52,52,10,3,15,some 15⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 15 ⟨
    (PairReceipts.route6442 11),
    (PairReceipts.route6442 12),
    (PairReceipts.route6460 0),
    (PairReceipts.route6460 1),
    (PairReceipts.route6460 2),
    (PairReceipts.route6460 3),
    (PairReceipts.route6460 4),
    (PairReceipts.route6460 5),
    (PairReceipts.route6460 6),
    (PairReceipts.route6460 7),
    (PairReceipts.route6460 8),
    PairLeaves.three PairReceipts.cell6469 PairReceipts.check6469 (by decide) (none),
    PairLeaves.three PairReceipts.cell6470 PairReceipts.check6470 (by decide) (none),
    PairLeaves.three PairReceipts.cell6471 PairReceipts.check6471 (by decide) (none),
    PairLeaves.three PairReceipts.cell6472 PairReceipts.check6472 (by decide) (none),
    PairLeaves.three PairReceipts.cell6473 PairReceipts.check6473 (by decide) (none),
    trivial⟩)
private theorem allAxes127:PairRoute.Done (2:Fin 18) ⟨⟨53,53,10,3,15,some 15⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 15 ⟨
    (PairReceipts.route6460 9),
    (PairReceipts.route6460 10),
    (PairReceipts.route6460 11),
    (PairReceipts.route6460 12),
    (PairReceipts.route6460 13),
    (PairReceipts.route6460 14),
    (PairReceipts.route6480 0),
    (PairReceipts.route6480 1),
    (PairReceipts.route6480 2),
    (PairReceipts.route6480 3),
    (PairReceipts.route6480 4),
    PairLeaves.three PairReceipts.cell6485 PairReceipts.check6485 (by decide) (none),
    PairLeaves.three PairReceipts.cell6486 PairReceipts.check6486 (by decide) (none),
    PairLeaves.three PairReceipts.cell6487 PairReceipts.check6487 (by decide) (none),
    PairLeaves.three PairReceipts.cell6488 PairReceipts.check6488 (by decide) (none),
    PairLeaves.three PairReceipts.cell6489 PairReceipts.check6489 (by decide) (none),
    trivial⟩)
private theorem allAxes159:PairRoute.Done (2:Fin 18) ⟨⟨54,54,10,3,15,some 15⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 15 ⟨
    (PairReceipts.route6480 5),
    (PairReceipts.route6480 6),
    (PairReceipts.route6480 7),
    (PairReceipts.route6480 8),
    (PairReceipts.route6480 9),
    (PairReceipts.route6480 10),
    (PairReceipts.route6480 11),
    (PairReceipts.route6480 12),
    (PairReceipts.route6480 13),
    (PairReceipts.route6480 14),
    (PairReceipts.route6500 0),
    PairLeaves.three PairReceipts.cell6501 PairReceipts.check6501 (by decide) (none),
    PairLeaves.three PairReceipts.cell6502 PairReceipts.check6502 (by decide) (none),
    PairLeaves.three PairReceipts.cell6503 PairReceipts.check6503 (by decide) (none),
    PairLeaves.three PairReceipts.cell6504 PairReceipts.check6504 (by decide) (none),
    PairLeaves.three PairReceipts.cell6505 PairReceipts.check6505 (by decide) (none),
    trivial⟩)
private theorem allAxes191:PairRoute.Done (2:Fin 18) ⟨⟨55,55,10,3,15,some 15⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 15 ⟨
    (PairReceipts.route6500 1),
    (PairReceipts.route6500 2),
    (PairReceipts.route6500 3),
    (PairReceipts.route6500 4),
    (PairReceipts.route6500 5),
    (PairReceipts.route6500 6),
    (PairReceipts.route6500 7),
    (PairReceipts.route6500 8),
    (PairReceipts.route6500 9),
    (PairReceipts.route6500 10),
    (PairReceipts.route6500 11),
    PairLeaves.three PairReceipts.cell6517 PairReceipts.check6517 (by decide) (none),
    PairLeaves.three PairReceipts.cell6518 PairReceipts.check6518 (by decide) (none),
    PairLeaves.three PairReceipts.cell6519 PairReceipts.check6519 (by decide) (none),
    PairLeaves.three PairReceipts.cell6520 PairReceipts.check6520 (by decide) (none),
    PairLeaves.three PairReceipts.cell6521 PairReceipts.check6521 (by decide) (none),
    trivial⟩)
private theorem allAxes223:PairRoute.Done (2:Fin 18) ⟨⟨56,56,10,3,15,some 15⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 15 ⟨
    (PairReceipts.route6522 0),
    (PairReceipts.route6522 1),
    (PairReceipts.route6522 2),
    (PairReceipts.route6522 3),
    (PairReceipts.route6522 4),
    (PairReceipts.route6522 5),
    (PairReceipts.route6522 6),
    (PairReceipts.route6522 7),
    (PairReceipts.route6522 8),
    (PairReceipts.route6522 9),
    (PairReceipts.route6522 10),
    (PairReceipts.route6522 11),
    PairLeaves.three PairReceipts.cell6534 PairReceipts.check6534 (by decide) (none),
    PairLeaves.three PairReceipts.cell6535 PairReceipts.check6535 (by decide) (none),
    PairLeaves.three PairReceipts.cell6536 PairReceipts.check6536 (by decide) (none),
    PairLeaves.three PairReceipts.cell6537 PairReceipts.check6537 (by decide) (none),
    trivial⟩)
private theorem allAxes255:PairRoute.Done (2:Fin 18) ⟨⟨57,57,10,3,15,some 15⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 15 ⟨
    (PairReceipts.route6522 12),
    (PairReceipts.route6522 13),
    (PairReceipts.route6540 0),
    (PairReceipts.route6540 1),
    (PairReceipts.route6540 2),
    (PairReceipts.route6540 3),
    (PairReceipts.route6540 4),
    (PairReceipts.route6540 5),
    (PairReceipts.route6540 6),
    (PairReceipts.route6540 7),
    (PairReceipts.route6540 8),
    (PairReceipts.route6540 9),
    PairLeaves.three PairReceipts.cell6550 PairReceipts.check6550 (by decide) (none),
    PairLeaves.three PairReceipts.cell6551 PairReceipts.check6551 (by decide) (none),
    PairLeaves.three PairReceipts.cell6552 PairReceipts.check6552 (by decide) (none),
    PairLeaves.three PairReceipts.cell6553 PairReceipts.check6553 (by decide) (none),
    trivial⟩)
private theorem allAxes287:PairRoute.Done (2:Fin 18) ⟨⟨58,58,10,3,15,some 15⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 15 ⟨
    (PairReceipts.route6540 10),
    (PairReceipts.route6540 11),
    (PairReceipts.route6540 12),
    (PairReceipts.route6540 13),
    (PairReceipts.route6540 14),
    (PairReceipts.route6540 15),
    (PairReceipts.route6560 0),
    (PairReceipts.route6560 1),
    (PairReceipts.route6560 2),
    (PairReceipts.route6560 3),
    (PairReceipts.route6560 4),
    (PairReceipts.route6560 5),
    PairLeaves.three PairReceipts.cell6566 PairReceipts.check6566 (by decide) (none),
    PairLeaves.three PairReceipts.cell6567 PairReceipts.check6567 (by decide) (none),
    PairLeaves.three PairReceipts.cell6568 PairReceipts.check6568 (by decide) (none),
    PairLeaves.three PairReceipts.cell6569 PairReceipts.check6569 (by decide) (none),
    trivial⟩)
private theorem allAxes319:PairRoute.Done (2:Fin 18) ⟨⟨59,59,10,3,15,some 15⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 15 ⟨
    (PairReceipts.route6560 6),
    (PairReceipts.route6560 7),
    (PairReceipts.route6560 8),
    (PairReceipts.route6560 9),
    (PairReceipts.route6560 10),
    (PairReceipts.route6560 11),
    (PairReceipts.route6560 12),
    (PairReceipts.route6560 13),
    (PairReceipts.route6560 14),
    (PairReceipts.route6560 15),
    (PairReceipts.route6580 0),
    (PairReceipts.route6580 1),
    PairLeaves.three PairReceipts.cell6582 PairReceipts.check6582 (by decide) (none),
    PairLeaves.three PairReceipts.cell6583 PairReceipts.check6583 (by decide) (none),
    PairLeaves.three PairReceipts.cell6584 PairReceipts.check6584 (by decide) (none),
    PairLeaves.three PairReceipts.cell6585 PairReceipts.check6585 (by decide) (none),
    trivial⟩)
private theorem allAxes351:PairRoute.Done (2:Fin 18) ⟨⟨60,60,10,3,15,some 15⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 15 ⟨
    (PairReceipts.route6580 2),
    (PairReceipts.route6580 3),
    (PairReceipts.route6580 4),
    (PairReceipts.route6580 5),
    (PairReceipts.route6580 6),
    (PairReceipts.route6580 7),
    (PairReceipts.route6580 8),
    (PairReceipts.route6580 9),
    (PairReceipts.route6580 10),
    (PairReceipts.route6580 11),
    (PairReceipts.route6580 12),
    (PairReceipts.route6580 13),
    PairLeaves.three PairReceipts.cell6598 PairReceipts.check6598 (by decide) (none),
    PairLeaves.three PairReceipts.cell6599 PairReceipts.check6599 (by decide) (none),
    PairLeaves.three PairReceipts.cell6600 PairReceipts.check6600 (by decide) (none),
    PairLeaves.three PairReceipts.cell6601 PairReceipts.check6601 (by decide) (none),
    trivial⟩)
private theorem allAxes383:PairRoute.Done (2:Fin 18) ⟨⟨61,61,10,3,15,some 15⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 15 ⟨
    (PairReceipts.route6602 0),
    (PairReceipts.route6602 1),
    (PairReceipts.route6602 2),
    (PairReceipts.route6602 3),
    (PairReceipts.route6602 4),
    (PairReceipts.route6602 5),
    (PairReceipts.route6602 6),
    (PairReceipts.route6602 7),
    (PairReceipts.route6602 8),
    (PairReceipts.route6602 9),
    (PairReceipts.route6602 10),
    (PairReceipts.route6602 11),
    PairLeaves.three PairReceipts.cell6614 PairReceipts.check6614 (by decide) (none),
    PairLeaves.three PairReceipts.cell6615 PairReceipts.check6615 (by decide) (none),
    PairLeaves.three PairReceipts.cell6616 PairReceipts.check6616 (by decide) (none),
    PairLeaves.three PairReceipts.cell6617 PairReceipts.check6617 (by decide) (none),
    trivial⟩)
private theorem allAxes415:PairRoute.Done (2:Fin 18) ⟨⟨62,62,10,3,15,some 15⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 15 ⟨
    (PairReceipts.route6602 12),
    (PairReceipts.route6602 13),
    (PairReceipts.route6620 0),
    (PairReceipts.route6620 1),
    (PairReceipts.route6620 2),
    (PairReceipts.route6620 3),
    (PairReceipts.route6620 4),
    (PairReceipts.route6620 5),
    (PairReceipts.route6620 6),
    (PairReceipts.route6620 7),
    (PairReceipts.route6620 8),
    (PairReceipts.route6620 9),
    PairLeaves.three PairReceipts.cell6630 PairReceipts.check6630 (by decide) (none),
    PairLeaves.three PairReceipts.cell6631 PairReceipts.check6631 (by decide) (none),
    PairLeaves.three PairReceipts.cell6632 PairReceipts.check6632 (by decide) (none),
    PairLeaves.three PairReceipts.cell6633 PairReceipts.check6633 (by decide) (none),
    trivial⟩)
private theorem allAxes447:PairRoute.Done (2:Fin 18) ⟨⟨63,63,10,3,15,some 15⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 15 ⟨
    (PairReceipts.route6620 10),
    (PairReceipts.route6620 11),
    (PairReceipts.route6620 12),
    (PairReceipts.route6620 13),
    (PairReceipts.route6620 14),
    (PairReceipts.route6620 15),
    (PairReceipts.route6640 0),
    (PairReceipts.route6640 1),
    (PairReceipts.route6640 2),
    (PairReceipts.route6640 3),
    (PairReceipts.route6640 4),
    (PairReceipts.route6640 5),
    PairLeaves.three PairReceipts.cell6646 PairReceipts.check6646 (by decide) (none),
    PairLeaves.three PairReceipts.cell6647 PairReceipts.check6647 (by decide) (none),
    PairLeaves.three PairReceipts.cell6648 PairReceipts.check6648 (by decide) (none),
    PairLeaves.three PairReceipts.cell6649 PairReceipts.check6649 (by decide) (none),
    trivial⟩)
private def grade448 := PairRoute.grade 62 allAxes415 allAxes447
private def grade449 := PairRoute.grade 61 allAxes383 grade448
private def grade450 := PairRoute.grade 60 allAxes351 grade449
private def grade451 := PairRoute.grade 59 allAxes319 grade450
private def grade452 := PairRoute.grade 58 allAxes287 grade451
private def grade453 := PairRoute.grade 57 allAxes255 grade452
private def grade454 := PairRoute.grade 56 allAxes223 grade453
private def grade455 := PairRoute.grade 55 allAxes191 grade454
private def grade456 := PairRoute.grade 54 allAxes159 grade455
private def grade457 := PairRoute.grade 53 allAxes127 grade456
private def grade458 := PairRoute.grade 52 allAxes95 grade457
private def grade459 := PairRoute.grade 51 allAxes63 grade458
private def grade460 := PairRoute.grade 50 allAxes31 grade459
theorem case140: NormalRoute.Done (2:Fin 18) ⟨50,63,10,3,15,some 15⟩:=PairRoute.start _ grade460
private theorem allAxes494:PairRoute.Done (2:Fin 18) ⟨⟨50,50,10,3,16,some 16⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 16 ⟨
    (PairReceipts.route6180 2),
    (PairReceipts.route6180 3),
    (PairReceipts.route6180 4),
    (PairReceipts.route6180 5),
    (PairReceipts.route6180 6),
    (PairReceipts.route6180 7),
    (PairReceipts.route6180 8),
    (PairReceipts.route6180 9),
    (PairReceipts.route6180 10),
    (PairReceipts.route6180 11),
    PairLeaves.three PairReceipts.cell6198 PairReceipts.check6198 (by decide) (none),
    PairLeaves.three PairReceipts.cell6199 PairReceipts.check6199 (by decide) (none),
    PairLeaves.three PairReceipts.cell6200 PairReceipts.check6200 (by decide) (none),
    PairLeaves.three PairReceipts.cell6201 PairReceipts.check6201 (by decide) (none),
    PairLeaves.three PairReceipts.cell6202 PairReceipts.check6202 (by decide) (none),
    PairLeaves.three PairReceipts.cell6203 PairReceipts.check6203 (by decide) (none),
    PairLeaves.three PairReceipts.cell6204 PairReceipts.check6204 (by decide) (none),
    trivial⟩)
private theorem allAxes528:PairRoute.Done (2:Fin 18) ⟨⟨51,51,10,3,16,some 16⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 16 ⟨
    (PairReceipts.route6205 0),
    (PairReceipts.route6205 1),
    (PairReceipts.route6205 2),
    (PairReceipts.route6205 3),
    (PairReceipts.route6205 4),
    (PairReceipts.route6205 5),
    (PairReceipts.route6205 6),
    (PairReceipts.route6205 7),
    (PairReceipts.route6205 8),
    (PairReceipts.route6205 9),
    (PairReceipts.route6205 10),
    PairLeaves.three PairReceipts.cell6216 PairReceipts.check6216 (by decide) (none),
    PairLeaves.three PairReceipts.cell6217 PairReceipts.check6217 (by decide) (none),
    PairLeaves.three PairReceipts.cell6218 PairReceipts.check6218 (by decide) (none),
    PairLeaves.three PairReceipts.cell6219 PairReceipts.check6219 (by decide) (none),
    PairLeaves.three PairReceipts.cell6220 PairReceipts.check6220 (by decide) (none),
    PairLeaves.three PairReceipts.cell6221 PairReceipts.check6221 (by decide) (none),
    trivial⟩)
private theorem allAxes562:PairRoute.Done (2:Fin 18) ⟨⟨52,52,10,3,16,some 16⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 16 ⟨
    (PairReceipts.route6222 0),
    (PairReceipts.route6222 1),
    (PairReceipts.route6222 2),
    (PairReceipts.route6222 3),
    (PairReceipts.route6222 4),
    (PairReceipts.route6222 5),
    (PairReceipts.route6222 6),
    (PairReceipts.route6222 7),
    (PairReceipts.route6222 8),
    (PairReceipts.route6222 9),
    (PairReceipts.route6222 10),
    PairLeaves.three PairReceipts.cell6233 PairReceipts.check6233 (by decide) (none),
    PairLeaves.three PairReceipts.cell6234 PairReceipts.check6234 (by decide) (none),
    PairLeaves.three PairReceipts.cell6235 PairReceipts.check6235 (by decide) (none),
    PairLeaves.three PairReceipts.cell6236 PairReceipts.check6236 (by decide) (none),
    PairLeaves.three PairReceipts.cell6237 PairReceipts.check6237 (by decide) (none),
    PairLeaves.three PairReceipts.cell6238 PairReceipts.check6238 (by decide) (none),
    trivial⟩)
private theorem allAxes596:PairRoute.Done (2:Fin 18) ⟨⟨53,53,10,3,16,some 16⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 16 ⟨
    (PairReceipts.route6222 11),
    (PairReceipts.route6240 0),
    (PairReceipts.route6240 1),
    (PairReceipts.route6240 2),
    (PairReceipts.route6240 3),
    (PairReceipts.route6240 4),
    (PairReceipts.route6240 5),
    (PairReceipts.route6240 6),
    (PairReceipts.route6240 7),
    (PairReceipts.route6240 8),
    (PairReceipts.route6240 9),
    PairLeaves.three PairReceipts.cell6250 PairReceipts.check6250 (by decide) (none),
    PairLeaves.three PairReceipts.cell6251 PairReceipts.check6251 (by decide) (none),
    PairLeaves.three PairReceipts.cell6252 PairReceipts.check6252 (by decide) (none),
    PairLeaves.three PairReceipts.cell6253 PairReceipts.check6253 (by decide) (none),
    PairLeaves.three PairReceipts.cell6254 PairReceipts.check6254 (by decide) (none),
    PairLeaves.three PairReceipts.cell6255 PairReceipts.check6255 (by decide) (none),
    trivial⟩)
private theorem allAxes630:PairRoute.Done (2:Fin 18) ⟨⟨54,54,10,3,16,some 16⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 16 ⟨
    (PairReceipts.route6240 10),
    (PairReceipts.route6240 11),
    (PairReceipts.route6240 12),
    (PairReceipts.route6240 13),
    (PairReceipts.route6260 0),
    (PairReceipts.route6260 1),
    (PairReceipts.route6260 2),
    (PairReceipts.route6260 3),
    (PairReceipts.route6260 4),
    (PairReceipts.route6260 5),
    (PairReceipts.route6260 6),
    PairLeaves.three PairReceipts.cell6267 PairReceipts.check6267 (by decide) (none),
    PairLeaves.three PairReceipts.cell6268 PairReceipts.check6268 (by decide) (none),
    PairLeaves.three PairReceipts.cell6269 PairReceipts.check6269 (by decide) (none),
    PairLeaves.three PairReceipts.cell6270 PairReceipts.check6270 (by decide) (none),
    PairLeaves.three PairReceipts.cell6271 PairReceipts.check6271 (by decide) (none),
    PairLeaves.three PairReceipts.cell6272 PairReceipts.check6272 (by decide) (none),
    trivial⟩)
private theorem allAxes664:PairRoute.Done (2:Fin 18) ⟨⟨55,55,10,3,16,some 16⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 16 ⟨
    (PairReceipts.route6260 7),
    (PairReceipts.route6260 8),
    (PairReceipts.route6260 9),
    (PairReceipts.route6260 10),
    (PairReceipts.route6260 11),
    (PairReceipts.route6260 12),
    (PairReceipts.route6260 13),
    (PairReceipts.route6280 0),
    (PairReceipts.route6280 1),
    (PairReceipts.route6280 2),
    (PairReceipts.route6280 3),
    PairLeaves.three PairReceipts.cell6284 PairReceipts.check6284 (by decide) (none),
    PairLeaves.three PairReceipts.cell6285 PairReceipts.check6285 (by decide) (none),
    PairLeaves.three PairReceipts.cell6286 PairReceipts.check6286 (by decide) (none),
    PairLeaves.three PairReceipts.cell6287 PairReceipts.check6287 (by decide) (none),
    PairLeaves.three PairReceipts.cell6288 PairReceipts.check6288 (by decide) (none),
    PairLeaves.three PairReceipts.cell6289 PairReceipts.check6289 (by decide) (none),
    trivial⟩)
private theorem allAxes698:PairRoute.Done (2:Fin 18) ⟨⟨56,56,10,3,16,some 16⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 16 ⟨
    (PairReceipts.route6280 4),
    (PairReceipts.route6280 5),
    (PairReceipts.route6280 6),
    (PairReceipts.route6280 7),
    (PairReceipts.route6280 8),
    (PairReceipts.route6280 9),
    (PairReceipts.route6280 10),
    (PairReceipts.route6280 11),
    (PairReceipts.route6280 12),
    (PairReceipts.route6280 13),
    (PairReceipts.route6300 0),
    (PairReceipts.route6300 1),
    PairLeaves.three PairReceipts.cell6302 PairReceipts.check6302 (by decide) (none),
    PairLeaves.three PairReceipts.cell6303 PairReceipts.check6303 (by decide) (none),
    PairLeaves.three PairReceipts.cell6304 PairReceipts.check6304 (by decide) (none),
    PairLeaves.three PairReceipts.cell6305 PairReceipts.check6305 (by decide) (none),
    PairLeaves.three PairReceipts.cell6306 PairReceipts.check6306 (by decide) (none),
    trivial⟩)
private theorem allAxes732:PairRoute.Done (2:Fin 18) ⟨⟨57,57,10,3,16,some 16⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 16 ⟨
    (PairReceipts.route6300 2),
    (PairReceipts.route6300 3),
    (PairReceipts.route6300 4),
    (PairReceipts.route6300 5),
    (PairReceipts.route6300 6),
    (PairReceipts.route6300 7),
    (PairReceipts.route6300 8),
    (PairReceipts.route6300 9),
    (PairReceipts.route6300 10),
    (PairReceipts.route6300 11),
    (PairReceipts.route6300 12),
    (PairReceipts.route6300 13),
    PairLeaves.three PairReceipts.cell6319 PairReceipts.check6319 (by decide) (none),
    PairLeaves.three PairReceipts.cell6320 PairReceipts.check6320 (by decide) (none),
    PairLeaves.three PairReceipts.cell6321 PairReceipts.check6321 (by decide) (none),
    PairLeaves.three PairReceipts.cell6322 PairReceipts.check6322 (by decide) (none),
    PairLeaves.three PairReceipts.cell6323 PairReceipts.check6323 (by decide) (none),
    trivial⟩)
private theorem allAxes766:PairRoute.Done (2:Fin 18) ⟨⟨58,58,10,3,16,some 16⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 16 ⟨
    (PairReceipts.route6324 0),
    (PairReceipts.route6324 1),
    (PairReceipts.route6324 2),
    (PairReceipts.route6324 3),
    (PairReceipts.route6324 4),
    (PairReceipts.route6324 5),
    (PairReceipts.route6324 6),
    (PairReceipts.route6324 7),
    (PairReceipts.route6324 8),
    (PairReceipts.route6324 9),
    (PairReceipts.route6324 10),
    (PairReceipts.route6324 11),
    PairLeaves.three PairReceipts.cell6336 PairReceipts.check6336 (by decide) (none),
    PairLeaves.three PairReceipts.cell6337 PairReceipts.check6337 (by decide) (none),
    PairLeaves.three PairReceipts.cell6338 PairReceipts.check6338 (by decide) (none),
    PairLeaves.three PairReceipts.cell6339 PairReceipts.check6339 (by decide) (none),
    PairLeaves.three PairReceipts.cell6340 PairReceipts.check6340 (by decide) (none),
    trivial⟩)
private theorem allAxes800:PairRoute.Done (2:Fin 18) ⟨⟨59,59,10,3,16,some 16⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 16 ⟨
    (PairReceipts.route6341 0),
    (PairReceipts.route6341 1),
    (PairReceipts.route6341 2),
    (PairReceipts.route6341 3),
    (PairReceipts.route6341 4),
    (PairReceipts.route6341 5),
    (PairReceipts.route6341 6),
    (PairReceipts.route6341 7),
    (PairReceipts.route6341 8),
    (PairReceipts.route6341 9),
    (PairReceipts.route6341 10),
    (PairReceipts.route6341 11),
    PairLeaves.three PairReceipts.cell6353 PairReceipts.check6353 (by decide) (none),
    PairLeaves.three PairReceipts.cell6354 PairReceipts.check6354 (by decide) (none),
    PairLeaves.three PairReceipts.cell6355 PairReceipts.check6355 (by decide) (none),
    PairLeaves.three PairReceipts.cell6356 PairReceipts.check6356 (by decide) (none),
    PairLeaves.three PairReceipts.cell6357 PairReceipts.check6357 (by decide) (none),
    trivial⟩)
private theorem allAxes834:PairRoute.Done (2:Fin 18) ⟨⟨60,60,10,3,16,some 16⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 16 ⟨
    (PairReceipts.route6341 12),
    (PairReceipts.route6341 13),
    (PairReceipts.route6360 0),
    (PairReceipts.route6360 1),
    (PairReceipts.route6360 2),
    (PairReceipts.route6360 3),
    (PairReceipts.route6360 4),
    (PairReceipts.route6360 5),
    (PairReceipts.route6360 6),
    (PairReceipts.route6360 7),
    (PairReceipts.route6360 8),
    (PairReceipts.route6360 9),
    PairLeaves.three PairReceipts.cell6370 PairReceipts.check6370 (by decide) (none),
    PairLeaves.three PairReceipts.cell6371 PairReceipts.check6371 (by decide) (none),
    PairLeaves.three PairReceipts.cell6372 PairReceipts.check6372 (by decide) (none),
    PairLeaves.three PairReceipts.cell6373 PairReceipts.check6373 (by decide) (none),
    PairLeaves.three PairReceipts.cell6374 PairReceipts.check6374 (by decide) (none),
    trivial⟩)
private theorem allAxes868:PairRoute.Done (2:Fin 18) ⟨⟨61,61,10,3,16,some 16⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 16 ⟨
    (PairReceipts.route6360 10),
    (PairReceipts.route6360 11),
    (PairReceipts.route6360 12),
    (PairReceipts.route6360 13),
    (PairReceipts.route6360 14),
    (PairReceipts.route6380 0),
    (PairReceipts.route6380 1),
    (PairReceipts.route6380 2),
    (PairReceipts.route6380 3),
    (PairReceipts.route6380 4),
    (PairReceipts.route6380 5),
    (PairReceipts.route6380 6),
    PairLeaves.three PairReceipts.cell6387 PairReceipts.check6387 (by decide) (none),
    PairLeaves.three PairReceipts.cell6388 PairReceipts.check6388 (by decide) (none),
    PairLeaves.three PairReceipts.cell6389 PairReceipts.check6389 (by decide) (none),
    PairLeaves.three PairReceipts.cell6390 PairReceipts.check6390 (by decide) (none),
    PairLeaves.three PairReceipts.cell6391 PairReceipts.check6391 (by decide) (none),
    trivial⟩)
private theorem allAxes902:PairRoute.Done (2:Fin 18) ⟨⟨62,62,10,3,16,some 16⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 16 ⟨
    (PairReceipts.route6380 7),
    (PairReceipts.route6380 8),
    (PairReceipts.route6380 9),
    (PairReceipts.route6380 10),
    (PairReceipts.route6380 11),
    (PairReceipts.route6380 12),
    (PairReceipts.route6380 13),
    (PairReceipts.route6380 14),
    (PairReceipts.route6400 0),
    (PairReceipts.route6400 1),
    (PairReceipts.route6400 2),
    (PairReceipts.route6400 3),
    PairLeaves.three PairReceipts.cell6404 PairReceipts.check6404 (by decide) (none),
    PairLeaves.three PairReceipts.cell6405 PairReceipts.check6405 (by decide) (none),
    PairLeaves.three PairReceipts.cell6406 PairReceipts.check6406 (by decide) (none),
    PairLeaves.three PairReceipts.cell6407 PairReceipts.check6407 (by decide) (none),
    PairLeaves.three PairReceipts.cell6408 PairReceipts.check6408 (by decide) (none),
    trivial⟩)
private theorem allAxes936:PairRoute.Done (2:Fin 18) ⟨⟨63,63,10,3,16,some 16⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 16 ⟨
    (PairReceipts.route6400 4),
    (PairReceipts.route6400 5),
    (PairReceipts.route6400 6),
    (PairReceipts.route6400 7),
    (PairReceipts.route6400 8),
    (PairReceipts.route6400 9),
    (PairReceipts.route6400 10),
    (PairReceipts.route6400 11),
    (PairReceipts.route6400 12),
    (PairReceipts.route6400 13),
    (PairReceipts.route6400 14),
    (PairReceipts.route6420 0),
    PairLeaves.three PairReceipts.cell6421 PairReceipts.check6421 (by decide) (none),
    PairLeaves.three PairReceipts.cell6422 PairReceipts.check6422 (by decide) (none),
    PairLeaves.three PairReceipts.cell6423 PairReceipts.check6423 (by decide) (none),
    PairLeaves.three PairReceipts.cell6424 PairReceipts.check6424 (by decide) (none),
    PairLeaves.three PairReceipts.cell6425 PairReceipts.check6425 (by decide) (none),
    trivial⟩)
private def grade937 := PairRoute.grade 62 allAxes902 allAxes936
private def grade938 := PairRoute.grade 61 allAxes868 grade937
private def grade939 := PairRoute.grade 60 allAxes834 grade938
private def grade940 := PairRoute.grade 59 allAxes800 grade939
private def grade941 := PairRoute.grade 58 allAxes766 grade940
private def grade942 := PairRoute.grade 57 allAxes732 grade941
private def grade943 := PairRoute.grade 56 allAxes698 grade942
private def grade944 := PairRoute.grade 55 allAxes664 grade943
private def grade945 := PairRoute.grade 54 allAxes630 grade944
private def grade946 := PairRoute.grade 53 allAxes596 grade945
private def grade947 := PairRoute.grade 52 allAxes562 grade946
private def grade948 := PairRoute.grade 51 allAxes528 grade947
private def grade949 := PairRoute.grade 50 allAxes494 grade948
theorem case141: NormalRoute.Done (2:Fin 18) ⟨50,63,10,3,16,some 16⟩:=PairRoute.start _ grade949
private theorem allAxes985:PairRoute.Done (2:Fin 18) ⟨⟨50,50,10,3,17,some 17⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 17 ⟨
    (PairReceipts.route5936 0),
    (PairReceipts.route5936 1),
    (PairReceipts.route5936 2),
    (PairReceipts.route5936 3),
    (PairReceipts.route5940 0),
    (PairReceipts.route5940 1),
    (PairReceipts.route5940 2),
    (PairReceipts.route5940 3),
    (PairReceipts.route5940 4),
    (PairReceipts.route5940 5),
    PairLeaves.three PairReceipts.cell5946 PairReceipts.check5946 (by decide) (none),
    PairLeaves.three PairReceipts.cell5947 PairReceipts.check5947 (by decide) (none),
    PairLeaves.three PairReceipts.cell5948 PairReceipts.check5948 (by decide) (none),
    PairLeaves.three PairReceipts.cell5949 PairReceipts.check5949 (by decide) (none),
    PairLeaves.three PairReceipts.cell5950 PairReceipts.check5950 (by decide) (none),
    PairLeaves.three PairReceipts.cell5951 PairReceipts.check5951 (by decide) (none),
    PairLeaves.three PairReceipts.cell5952 PairReceipts.check5952 (by decide) (none),
    PairLeaves.three PairReceipts.cell5953 PairReceipts.check5953 (by decide) (none),
    trivial⟩)
private theorem allAxes1021:PairRoute.Done (2:Fin 18) ⟨⟨51,51,10,3,17,some 17⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 17 ⟨
    (PairReceipts.route5940 6),
    (PairReceipts.route5940 7),
    (PairReceipts.route5940 8),
    (PairReceipts.route5940 9),
    (PairReceipts.route5940 10),
    (PairReceipts.route5940 11),
    (PairReceipts.route5960 0),
    (PairReceipts.route5960 1),
    (PairReceipts.route5960 2),
    (PairReceipts.route5960 3),
    (PairReceipts.route5960 4),
    PairLeaves.three PairReceipts.cell5965 PairReceipts.check5965 (by decide) (none),
    PairLeaves.three PairReceipts.cell5966 PairReceipts.check5966 (by decide) (none),
    PairLeaves.three PairReceipts.cell5967 PairReceipts.check5967 (by decide) (none),
    PairLeaves.three PairReceipts.cell5968 PairReceipts.check5968 (by decide) (none),
    PairLeaves.three PairReceipts.cell5969 PairReceipts.check5969 (by decide) (none),
    PairLeaves.three PairReceipts.cell5970 PairReceipts.check5970 (by decide) (none),
    PairLeaves.three PairReceipts.cell5971 PairReceipts.check5971 (by decide) (none),
    trivial⟩)
private theorem allAxes1057:PairRoute.Done (2:Fin 18) ⟨⟨52,52,10,3,17,some 17⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 17 ⟨
    (PairReceipts.route5960 5),
    (PairReceipts.route5960 6),
    (PairReceipts.route5960 7),
    (PairReceipts.route5960 8),
    (PairReceipts.route5960 9),
    (PairReceipts.route5960 10),
    (PairReceipts.route5960 11),
    (PairReceipts.route5960 12),
    (PairReceipts.route5980 0),
    (PairReceipts.route5980 1),
    (PairReceipts.route5980 2),
    PairLeaves.three PairReceipts.cell5983 PairReceipts.check5983 (by decide) (none),
    PairLeaves.three PairReceipts.cell5984 PairReceipts.check5984 (by decide) (none),
    PairLeaves.three PairReceipts.cell5985 PairReceipts.check5985 (by decide) (none),
    PairLeaves.three PairReceipts.cell5986 PairReceipts.check5986 (by decide) (none),
    PairLeaves.three PairReceipts.cell5987 PairReceipts.check5987 (by decide) (none),
    PairLeaves.three PairReceipts.cell5988 PairReceipts.check5988 (by decide) (none),
    PairLeaves.three PairReceipts.cell5989 PairReceipts.check5989 (by decide) (none),
    trivial⟩)
private theorem allAxes1093:PairRoute.Done (2:Fin 18) ⟨⟨53,53,10,3,17,some 17⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 17 ⟨
    (PairReceipts.route5980 3),
    (PairReceipts.route5980 4),
    (PairReceipts.route5980 5),
    (PairReceipts.route5980 6),
    (PairReceipts.route5980 7),
    (PairReceipts.route5980 8),
    (PairReceipts.route5980 9),
    (PairReceipts.route5980 10),
    (PairReceipts.route5980 11),
    (PairReceipts.route5980 12),
    (PairReceipts.route6000 0),
    PairLeaves.three PairReceipts.cell6001 PairReceipts.check6001 (by decide) (none),
    PairLeaves.three PairReceipts.cell6002 PairReceipts.check6002 (by decide) (none),
    PairLeaves.three PairReceipts.cell6003 PairReceipts.check6003 (by decide) (none),
    PairLeaves.three PairReceipts.cell6004 PairReceipts.check6004 (by decide) (none),
    PairLeaves.three PairReceipts.cell6005 PairReceipts.check6005 (by decide) (none),
    PairLeaves.three PairReceipts.cell6006 PairReceipts.check6006 (by decide) (none),
    PairLeaves.three PairReceipts.cell6007 PairReceipts.check6007 (by decide) (none),
    trivial⟩)
private theorem allAxes1129:PairRoute.Done (2:Fin 18) ⟨⟨54,54,10,3,17,some 17⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 17 ⟨
    (PairReceipts.route6000 1),
    (PairReceipts.route6000 2),
    (PairReceipts.route6000 3),
    (PairReceipts.route6000 4),
    (PairReceipts.route6000 5),
    (PairReceipts.route6000 6),
    (PairReceipts.route6000 7),
    (PairReceipts.route6000 8),
    (PairReceipts.route6000 9),
    (PairReceipts.route6000 10),
    (PairReceipts.route6000 11),
    PairLeaves.three PairReceipts.cell6019 PairReceipts.check6019 (by decide) (none),
    PairLeaves.three PairReceipts.cell6020 PairReceipts.check6020 (by decide) (none),
    PairLeaves.three PairReceipts.cell6021 PairReceipts.check6021 (by decide) (none),
    PairLeaves.three PairReceipts.cell6022 PairReceipts.check6022 (by decide) (none),
    PairLeaves.three PairReceipts.cell6023 PairReceipts.check6023 (by decide) (none),
    PairLeaves.three PairReceipts.cell6024 PairReceipts.check6024 (by decide) (none),
    PairLeaves.three PairReceipts.cell6025 PairReceipts.check6025 (by decide) (none),
    trivial⟩)
private theorem allAxes1165:PairRoute.Done (2:Fin 18) ⟨⟨55,55,10,3,17,some 17⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 17 ⟨
    (PairReceipts.route6026 0),
    (PairReceipts.route6026 1),
    (PairReceipts.route6026 2),
    (PairReceipts.route6026 3),
    (PairReceipts.route6026 4),
    (PairReceipts.route6026 5),
    (PairReceipts.route6026 6),
    (PairReceipts.route6026 7),
    (PairReceipts.route6026 8),
    (PairReceipts.route6026 9),
    (PairReceipts.route6026 10),
    PairLeaves.three PairReceipts.cell6037 PairReceipts.check6037 (by decide) (none),
    PairLeaves.three PairReceipts.cell6038 PairReceipts.check6038 (by decide) (none),
    PairLeaves.three PairReceipts.cell6039 PairReceipts.check6039 (by decide) (none),
    PairLeaves.three PairReceipts.cell6040 PairReceipts.check6040 (by decide) (none),
    PairLeaves.three PairReceipts.cell6041 PairReceipts.check6041 (by decide) (none),
    PairLeaves.three PairReceipts.cell6042 PairReceipts.check6042 (by decide) (none),
    PairLeaves.three PairReceipts.cell6043 PairReceipts.check6043 (by decide) (none),
    trivial⟩)
private theorem allAxes1201:PairRoute.Done (2:Fin 18) ⟨⟨56,56,10,3,17,some 17⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 17 ⟨
    (PairReceipts.route6044 0),
    (PairReceipts.route6044 1),
    (PairReceipts.route6044 2),
    (PairReceipts.route6044 3),
    (PairReceipts.route6044 4),
    (PairReceipts.route6044 5),
    (PairReceipts.route6044 6),
    (PairReceipts.route6044 7),
    (PairReceipts.route6044 8),
    (PairReceipts.route6044 9),
    (PairReceipts.route6044 10),
    (PairReceipts.route6044 11),
    PairLeaves.three PairReceipts.cell6056 PairReceipts.check6056 (by decide) (none),
    PairLeaves.three PairReceipts.cell6057 PairReceipts.check6057 (by decide) (none),
    PairLeaves.three PairReceipts.cell6058 PairReceipts.check6058 (by decide) (none),
    PairLeaves.three PairReceipts.cell6059 PairReceipts.check6059 (by decide) (none),
    PairLeaves.three PairReceipts.cell6060 PairReceipts.check6060 (by decide) (none),
    PairLeaves.three PairReceipts.cell6061 PairReceipts.check6061 (by decide) (none),
    trivial⟩)
private theorem allAxes1237:PairRoute.Done (2:Fin 18) ⟨⟨57,57,10,3,17,some 17⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 17 ⟨
    (PairReceipts.route6062 0),
    (PairReceipts.route6062 1),
    (PairReceipts.route6062 2),
    (PairReceipts.route6062 3),
    (PairReceipts.route6062 4),
    (PairReceipts.route6062 5),
    (PairReceipts.route6062 6),
    (PairReceipts.route6062 7),
    (PairReceipts.route6062 8),
    (PairReceipts.route6062 9),
    (PairReceipts.route6062 10),
    (PairReceipts.route6062 11),
    PairLeaves.three PairReceipts.cell6074 PairReceipts.check6074 (by decide) (none),
    PairLeaves.three PairReceipts.cell6075 PairReceipts.check6075 (by decide) (none),
    PairLeaves.three PairReceipts.cell6076 PairReceipts.check6076 (by decide) (none),
    PairLeaves.three PairReceipts.cell6077 PairReceipts.check6077 (by decide) (none),
    PairLeaves.three PairReceipts.cell6078 PairReceipts.check6078 (by decide) (none),
    PairLeaves.three PairReceipts.cell6079 PairReceipts.check6079 (by decide) (none),
    trivial⟩)
private theorem allAxes1273:PairRoute.Done (2:Fin 18) ⟨⟨58,58,10,3,17,some 17⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 17 ⟨
    (PairReceipts.route6080 0),
    (PairReceipts.route6080 1),
    (PairReceipts.route6080 2),
    (PairReceipts.route6080 3),
    (PairReceipts.route6080 4),
    (PairReceipts.route6080 5),
    (PairReceipts.route6080 6),
    (PairReceipts.route6080 7),
    (PairReceipts.route6080 8),
    (PairReceipts.route6080 9),
    (PairReceipts.route6080 10),
    (PairReceipts.route6080 11),
    PairLeaves.three PairReceipts.cell6092 PairReceipts.check6092 (by decide) (none),
    PairLeaves.three PairReceipts.cell6093 PairReceipts.check6093 (by decide) (none),
    PairLeaves.three PairReceipts.cell6094 PairReceipts.check6094 (by decide) (none),
    PairLeaves.three PairReceipts.cell6095 PairReceipts.check6095 (by decide) (none),
    PairLeaves.three PairReceipts.cell6096 PairReceipts.check6096 (by decide) (none),
    PairLeaves.three PairReceipts.cell6097 PairReceipts.check6097 (by decide) (none),
    trivial⟩)
private theorem allAxes1309:PairRoute.Done (2:Fin 18) ⟨⟨59,59,10,3,17,some 17⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 17 ⟨
    (PairReceipts.route6080 12),
    (PairReceipts.route6080 13),
    (PairReceipts.route6100 0),
    (PairReceipts.route6100 1),
    (PairReceipts.route6100 2),
    (PairReceipts.route6100 3),
    (PairReceipts.route6100 4),
    (PairReceipts.route6100 5),
    (PairReceipts.route6100 6),
    (PairReceipts.route6100 7),
    (PairReceipts.route6100 8),
    (PairReceipts.route6100 9),
    PairLeaves.three PairReceipts.cell6110 PairReceipts.check6110 (by decide) (none),
    PairLeaves.three PairReceipts.cell6111 PairReceipts.check6111 (by decide) (none),
    PairLeaves.three PairReceipts.cell6112 PairReceipts.check6112 (by decide) (none),
    PairLeaves.three PairReceipts.cell6113 PairReceipts.check6113 (by decide) (none),
    PairLeaves.three PairReceipts.cell6114 PairReceipts.check6114 (by decide) (none),
    PairLeaves.three PairReceipts.cell6115 PairReceipts.check6115 (by decide) (none),
    trivial⟩)
private theorem allAxes1345:PairRoute.Done (2:Fin 18) ⟨⟨60,60,10,3,17,some 17⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 17 ⟨
    (PairReceipts.route6100 10),
    (PairReceipts.route6100 11),
    (PairReceipts.route6100 12),
    (PairReceipts.route6100 13),
    (PairReceipts.route6120 0),
    (PairReceipts.route6120 1),
    (PairReceipts.route6120 2),
    (PairReceipts.route6120 3),
    (PairReceipts.route6120 4),
    (PairReceipts.route6120 5),
    (PairReceipts.route6120 6),
    (PairReceipts.route6120 7),
    PairLeaves.three PairReceipts.cell6128 PairReceipts.check6128 (by decide) (none),
    PairLeaves.three PairReceipts.cell6129 PairReceipts.check6129 (by decide) (none),
    PairLeaves.three PairReceipts.cell6130 PairReceipts.check6130 (by decide) (none),
    PairLeaves.three PairReceipts.cell6131 PairReceipts.check6131 (by decide) (none),
    PairLeaves.three PairReceipts.cell6132 PairReceipts.check6132 (by decide) (none),
    PairLeaves.three PairReceipts.cell6133 PairReceipts.check6133 (by decide) (none),
    trivial⟩)
private theorem allAxes1381:PairRoute.Done (2:Fin 18) ⟨⟨61,61,10,3,17,some 17⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 17 ⟨
    (PairReceipts.route6120 8),
    (PairReceipts.route6120 9),
    (PairReceipts.route6120 10),
    (PairReceipts.route6120 11),
    (PairReceipts.route6120 12),
    (PairReceipts.route6120 13),
    (PairReceipts.route6140 0),
    (PairReceipts.route6140 1),
    (PairReceipts.route6140 2),
    (PairReceipts.route6140 3),
    (PairReceipts.route6140 4),
    (PairReceipts.route6140 5),
    PairLeaves.three PairReceipts.cell6146 PairReceipts.check6146 (by decide) (none),
    PairLeaves.three PairReceipts.cell6147 PairReceipts.check6147 (by decide) (none),
    PairLeaves.three PairReceipts.cell6148 PairReceipts.check6148 (by decide) (none),
    PairLeaves.three PairReceipts.cell6149 PairReceipts.check6149 (by decide) (none),
    PairLeaves.three PairReceipts.cell6150 PairReceipts.check6150 (by decide) (none),
    PairLeaves.three PairReceipts.cell6151 PairReceipts.check6151 (by decide) (none),
    trivial⟩)
private theorem allAxes1417:PairRoute.Done (2:Fin 18) ⟨⟨62,62,10,3,17,some 17⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 17 ⟨
    (PairReceipts.route6140 6),
    (PairReceipts.route6140 7),
    (PairReceipts.route6140 8),
    (PairReceipts.route6140 9),
    (PairReceipts.route6140 10),
    (PairReceipts.route6140 11),
    (PairReceipts.route6140 12),
    (PairReceipts.route6140 13),
    (PairReceipts.route6160 0),
    (PairReceipts.route6160 1),
    (PairReceipts.route6160 2),
    (PairReceipts.route6160 3),
    PairLeaves.three PairReceipts.cell6164 PairReceipts.check6164 (by decide) (none),
    PairLeaves.three PairReceipts.cell6165 PairReceipts.check6165 (by decide) (none),
    PairLeaves.three PairReceipts.cell6166 PairReceipts.check6166 (by decide) (none),
    PairLeaves.three PairReceipts.cell6167 PairReceipts.check6167 (by decide) (none),
    PairLeaves.three PairReceipts.cell6168 PairReceipts.check6168 (by decide) (none),
    PairLeaves.three PairReceipts.cell6169 PairReceipts.check6169 (by decide) (none),
    trivial⟩)
private theorem allAxes1453:PairRoute.Done (2:Fin 18) ⟨⟨63,63,10,3,17,some 17⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 17 ⟨
    (PairReceipts.route6160 4),
    (PairReceipts.route6160 5),
    (PairReceipts.route6160 6),
    (PairReceipts.route6160 7),
    (PairReceipts.route6160 8),
    (PairReceipts.route6160 9),
    (PairReceipts.route6160 10),
    (PairReceipts.route6160 11),
    (PairReceipts.route6160 12),
    (PairReceipts.route6160 13),
    (PairReceipts.route6180 0),
    (PairReceipts.route6180 1),
    PairLeaves.three PairReceipts.cell6182 PairReceipts.check6182 (by decide) (none),
    PairLeaves.three PairReceipts.cell6183 PairReceipts.check6183 (by decide) (none),
    PairLeaves.three PairReceipts.cell6184 PairReceipts.check6184 (by decide) (none),
    PairLeaves.three PairReceipts.cell6185 PairReceipts.check6185 (by decide) (none),
    PairLeaves.three PairReceipts.cell6186 PairReceipts.check6186 (by decide) (none),
    PairLeaves.three PairReceipts.cell6187 PairReceipts.check6187 (by decide) (none),
    trivial⟩)
private def grade1454 := PairRoute.grade 62 allAxes1417 allAxes1453
private def grade1455 := PairRoute.grade 61 allAxes1381 grade1454
private def grade1456 := PairRoute.grade 60 allAxes1345 grade1455
private def grade1457 := PairRoute.grade 59 allAxes1309 grade1456
private def grade1458 := PairRoute.grade 58 allAxes1273 grade1457
private def grade1459 := PairRoute.grade 57 allAxes1237 grade1458
private def grade1460 := PairRoute.grade 56 allAxes1201 grade1459
private def grade1461 := PairRoute.grade 55 allAxes1165 grade1460
private def grade1462 := PairRoute.grade 54 allAxes1129 grade1461
private def grade1463 := PairRoute.grade 53 allAxes1093 grade1462
private def grade1464 := PairRoute.grade 52 allAxes1057 grade1463
private def grade1465 := PairRoute.grade 51 allAxes1021 grade1464
private def grade1466 := PairRoute.grade 50 allAxes985 grade1465
theorem case142: NormalRoute.Done (2:Fin 18) ⟨50,63,10,3,17,some 17⟩:=PairRoute.start _ grade1466
private theorem allAxes1504:PairRoute.Done (2:Fin 18) ⟨⟨50,63,10,3,18,some 18⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 18 ⟨
    (PairReceipts.route3360 7),
    (PairReceipts.route3360 8),
    (PairReceipts.route3360 9),
    (PairReceipts.route3360 10),
    (PairReceipts.route3360 11),
    (PairReceipts.route3360 12),
    (PairReceipts.route3360 13),
    (PairReceipts.route3360 14),
    (PairReceipts.route3360 15),
    (PairReceipts.route3360 16),
    (PairReceipts.route3360 17),
    (PairReceipts.route3360 18),
    (PairReceipts.route3360 19),
    (PairReceipts.route3380 0),
    (PairReceipts.route3380 1),
    (PairReceipts.route3380 2),
    (PairReceipts.route3380 3),
    (PairReceipts.route3380 4),
    (PairReceipts.route3380 5),
    trivial⟩)
theorem case143: NormalRoute.Done (2:Fin 18) ⟨50,63,10,3,18,some 18⟩:=PairRoute.start _ allAxes1504
private theorem allAxes1544:PairRoute.Done (2:Fin 18) ⟨⟨50,63,10,3,19,some 19⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 19 ⟨
    (PairReceipts.route3340 7),
    (PairReceipts.route3340 8),
    (PairReceipts.route3340 9),
    (PairReceipts.route3340 10),
    (PairReceipts.route3340 11),
    (PairReceipts.route3340 12),
    (PairReceipts.route3340 13),
    (PairReceipts.route3340 14),
    (PairReceipts.route3340 15),
    (PairReceipts.route3340 16),
    (PairReceipts.route3340 17),
    (PairReceipts.route3340 18),
    (PairReceipts.route3340 19),
    (PairReceipts.route3360 0),
    (PairReceipts.route3360 1),
    (PairReceipts.route3360 2),
    (PairReceipts.route3360 3),
    (PairReceipts.route3360 4),
    (PairReceipts.route3360 5),
    (PairReceipts.route3360 6),
    trivial⟩)
theorem case144: NormalRoute.Done (2:Fin 18) ⟨50,63,10,3,19,some 19⟩:=PairRoute.start _ allAxes1544
private theorem allAxes1586:PairRoute.Done (2:Fin 18) ⟨⟨50,63,10,3,20,some 20⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 20 ⟨
    (PairReceipts.route3320 6),
    (PairReceipts.route3320 7),
    (PairReceipts.route3320 8),
    (PairReceipts.route3320 9),
    (PairReceipts.route3320 10),
    (PairReceipts.route3320 11),
    (PairReceipts.route3320 12),
    (PairReceipts.route3320 13),
    (PairReceipts.route3320 14),
    (PairReceipts.route3320 15),
    (PairReceipts.route3320 16),
    (PairReceipts.route3320 17),
    (PairReceipts.route3320 18),
    (PairReceipts.route3320 19),
    (PairReceipts.route3340 0),
    (PairReceipts.route3340 1),
    (PairReceipts.route3340 2),
    (PairReceipts.route3340 3),
    (PairReceipts.route3340 4),
    (PairReceipts.route3340 5),
    (PairReceipts.route3340 6),
    trivial⟩)
theorem case145: NormalRoute.Done (2:Fin 18) ⟨50,63,10,3,20,some 20⟩:=PairRoute.start _ allAxes1586
private theorem allAxes1630:PairRoute.Done (2:Fin 18) ⟨⟨50,63,10,3,21,some 21⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 21 ⟨
    (PairReceipts.route3300 4),
    (PairReceipts.route3300 5),
    (PairReceipts.route3300 6),
    (PairReceipts.route3300 7),
    (PairReceipts.route3300 8),
    (PairReceipts.route3300 9),
    (PairReceipts.route3300 10),
    (PairReceipts.route3300 11),
    (PairReceipts.route3300 12),
    (PairReceipts.route3300 13),
    (PairReceipts.route3300 14),
    (PairReceipts.route3300 15),
    (PairReceipts.route3300 16),
    (PairReceipts.route3300 17),
    (PairReceipts.route3300 18),
    (PairReceipts.route3300 19),
    (PairReceipts.route3320 0),
    (PairReceipts.route3320 1),
    (PairReceipts.route3320 2),
    (PairReceipts.route3320 3),
    (PairReceipts.route3320 4),
    (PairReceipts.route3320 5),
    trivial⟩)
theorem case146: NormalRoute.Done (2:Fin 18) ⟨50,63,10,3,21,some 21⟩:=PairRoute.start _ allAxes1630
private theorem allAxes1676:PairRoute.Done (2:Fin 18) ⟨⟨50,63,10,3,22,some 22⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 22 ⟨
    (PairReceipts.route3280 1),
    (PairReceipts.route3280 2),
    (PairReceipts.route3280 3),
    (PairReceipts.route3280 4),
    (PairReceipts.route3280 5),
    (PairReceipts.route3280 6),
    (PairReceipts.route3280 7),
    (PairReceipts.route3280 8),
    (PairReceipts.route3280 9),
    (PairReceipts.route3280 10),
    (PairReceipts.route3280 11),
    (PairReceipts.route3280 12),
    (PairReceipts.route3280 13),
    (PairReceipts.route3280 14),
    (PairReceipts.route3280 15),
    (PairReceipts.route3280 16),
    (PairReceipts.route3280 17),
    (PairReceipts.route3280 18),
    (PairReceipts.route3280 19),
    (PairReceipts.route3300 0),
    (PairReceipts.route3300 1),
    (PairReceipts.route3300 2),
    (PairReceipts.route3300 3),
    trivial⟩)
theorem case147: NormalRoute.Done (2:Fin 18) ⟨50,63,10,3,22,some 22⟩:=PairRoute.start _ allAxes1676
private theorem allAxes1724:PairRoute.Done (2:Fin 18) ⟨⟨50,63,10,3,23,some 23⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 23 ⟨
    (PairReceipts.route3240 17),
    (PairReceipts.route3240 18),
    (PairReceipts.route3240 19),
    (PairReceipts.route3260 0),
    (PairReceipts.route3260 1),
    (PairReceipts.route3260 2),
    (PairReceipts.route3260 3),
    (PairReceipts.route3260 4),
    (PairReceipts.route3260 5),
    (PairReceipts.route3260 6),
    (PairReceipts.route3260 7),
    (PairReceipts.route3260 8),
    (PairReceipts.route3260 9),
    (PairReceipts.route3260 10),
    (PairReceipts.route3260 11),
    (PairReceipts.route3260 12),
    (PairReceipts.route3260 13),
    (PairReceipts.route3260 14),
    (PairReceipts.route3260 15),
    (PairReceipts.route3260 16),
    (PairReceipts.route3260 17),
    (PairReceipts.route3260 18),
    (PairReceipts.route3260 19),
    (PairReceipts.route3280 0),
    trivial⟩)
theorem case148: NormalRoute.Done (2:Fin 18) ⟨50,63,10,3,23,some 23⟩:=PairRoute.start _ allAxes1724
private def leaf1725 := (PairReceipts.route3240 16)
theorem case149: NormalRoute.Done (2:Fin 18) ⟨50,63,10,3,24,some 24⟩:=PairRoute.start _ leaf1725
end Research6969.HardFit3At140

end ZMerged_Z6969Pack0959

section ZMerged_Z6969Pack0963
set_option Elab.async false

-- Source: Research6969.HardFit3At180
section Z6969Source2896
set_option autoImplicit true
namespace Research6969.HardFit3At180
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (PairReceipts.route3400 18)
theorem case180: NormalRoute.Done (2:Fin 18) ⟨64,722,12,2,17,some 20⟩:=PairRoute.start _ leaf0
private def leaf1 := (PairReceipts.route3400 17)
theorem case181: NormalRoute.Done (2:Fin 18) ⟨64,722,12,2,21,some 22⟩:=PairRoute.start _ leaf1
private def leaf2 := (PairReceipts.route3400 15)
private def leaf3 := (PairReceipts.route3400 16)
private def weight4 := PairRoute.weight 304030 leaf2 leaf3
theorem case182: NormalRoute.Done (2:Fin 18) ⟨64,722,12,2,23,some 24⟩:=PairRoute.start _ weight4
private def leaf5 := (PairReceipts.route3400 13)
private def leaf6 := (PairReceipts.route3400 14)
private def weight7 := PairRoute.weight 304425 leaf5 leaf6
theorem case183: NormalRoute.Done (2:Fin 18) ⟨64,722,12,2,25,some 28⟩:=PairRoute.start _ weight7
private def leaf8 := (PairReceipts.route3400 11)
private def leaf9 := (PairReceipts.route3400 12)
private def weight10 := PairRoute.weight 300714 leaf8 leaf9
theorem case184: NormalRoute.Done (2:Fin 18) ⟨64,722,12,2,29,some 32⟩:=PairRoute.start _ weight10
private def leaf11 := (PairReceipts.route3400 10)
theorem case185: NormalRoute.Done (2:Fin 18) ⟨64,722,12,2,33,some 36⟩:=PairRoute.start _ leaf11
private def leaf12 := (PairReceipts.route3400 9)
theorem case186: NormalRoute.Done (2:Fin 18) ⟨64,722,12,2,37,some 40⟩:=PairRoute.start _ leaf12
private def leaf13 := (PairReceipts.route3400 7)
private def leaf14 := (PairReceipts.route3400 8)
private def weight15 := PairRoute.weight 293964 leaf13 leaf14
theorem case187: NormalRoute.Done (2:Fin 18) ⟨64,722,12,2,41,some 44⟩:=PairRoute.start _ weight15
private def leaf16 := (PairReceipts.route3400 6)
theorem case188: NormalRoute.Done (2:Fin 18) ⟨64,722,12,2,45,some 48⟩:=PairRoute.start _ leaf16
private def leaf17 := (PairReceipts.route3400 4)
private def leaf18 := (PairReceipts.route3400 5)
private def weight19 := PairRoute.weight 289789 leaf17 leaf18
theorem case189: NormalRoute.Done (2:Fin 18) ⟨64,722,12,2,49,some 50⟩:=PairRoute.start _ weight19
end Research6969.HardFit3At180
end Z6969Source2896

-- Source: Research6969.HardFit3At190
section Z6969Source2897
set_option autoImplicit true
namespace Research6969.HardFit3At190
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (PairReceipts.route3400 3)
theorem case190: NormalRoute.Done (2:Fin 18) ⟨64,722,12,2,51,some 51⟩:=PairRoute.start _ leaf0
private def leaf1 := (PairReceipts.route3400 2)
private theorem leaf2:PairRoute.Done (2:Fin 18) ⟨⟨64,722,12,2,52,some 52⟩,0,none,288279,none⟩:=PairLeaves.excluded PairReceipts.cell3403 PairReceipts.check3403 (none)
private def weight3 := PairRoute.weight 288279 leaf1 leaf2
theorem case191: NormalRoute.Done (2:Fin 18) ⟨64,722,12,2,52,some 52⟩:=PairRoute.start _ weight3
end Research6969.HardFit3At190
end Z6969Source2897

-- Source: Research6969.HardComplete3
section Z6969Source2898
set_option autoImplicit true
namespace Research6969.HardComplete3
open NormalRoute
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
private theorem covered0_6 (j:Fin HighPendingSeed3.regions.size) (l:0≤j.val) (h:j.val<6):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact HardFit3At000.case0
  · exact HardFit3At000.case1
  · exact HardFit3At000.case2
  · exact HardFit3At000.case3
  · exact HardFit3At000.case4
  · exact HardFit3At000.case5
private theorem covered6_12 (j:Fin HighPendingSeed3.regions.size) (l:6≤j.val) (h:j.val<12):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact HardFit3At000.case6
  · exact HardFit3At000.case7
  · exact HardFit3At000.case8
  · exact HardFit3At000.case9
  · exact HardFit3At010.case10
  · exact HardFit3At010.case11
private theorem covered0_12 (j:Fin HighPendingSeed3.regions.size) (l:0≤j.val) (h:j.val<12):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  by_cases low:j.val<6
  · exact covered0_6 j l low
  · exact covered6_12 j (by omega) h
private theorem covered12_18 (j:Fin HighPendingSeed3.regions.size) (l:12≤j.val) (h:j.val<18):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact HardFit3At010.case12
  · exact HardFit3At010.case13
  · exact HardFit3At010.case14
  · exact HardFit3At010.case15
  · exact HardFit3At010.case16
  · exact HardFit3At010.case17
private theorem covered18_24 (j:Fin HighPendingSeed3.regions.size) (l:18≤j.val) (h:j.val<24):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact HardFit3At010.case18
  · exact HardFit3At010.case19
  · exact HardFit3At020.case20
  · exact HardFit3At020.case21
  · exact HardFit3At020.case22
  · exact HardFit3At020.case23
private theorem covered12_24 (j:Fin HighPendingSeed3.regions.size) (l:12≤j.val) (h:j.val<24):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  by_cases low:j.val<18
  · exact covered12_18 j l low
  · exact covered18_24 j (by omega) h
private theorem covered0_24 (j:Fin HighPendingSeed3.regions.size) (l:0≤j.val) (h:j.val<24):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  by_cases low:j.val<12
  · exact covered0_12 j l low
  · exact covered12_24 j (by omega) h
private theorem covered24_30 (j:Fin HighPendingSeed3.regions.size) (l:24≤j.val) (h:j.val<30):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact HardFit3At020.case24
  · exact HardFit3At020.case25
  · exact HardFit3At020.case26
  · exact HardFit3At020.case27
  · exact HardFit3At020.case28
  · exact HardFit3At020.case29
private theorem covered30_36 (j:Fin HighPendingSeed3.regions.size) (l:30≤j.val) (h:j.val<36):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact HardFit3At030.case30
  · exact HardFit3At030.case31
  · exact HardFit3At030.case32
  · exact HardFit3At030.case33
  · exact HardFit3At030.case34
  · exact HardFit3At030.case35
private theorem covered24_36 (j:Fin HighPendingSeed3.regions.size) (l:24≤j.val) (h:j.val<36):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  by_cases low:j.val<30
  · exact covered24_30 j l low
  · exact covered30_36 j (by omega) h
private theorem covered36_42 (j:Fin HighPendingSeed3.regions.size) (l:36≤j.val) (h:j.val<42):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact HardFit3At030.case36
  · exact HardFit3At030.case37
  · exact HardFit3At030.case38
  · exact HardFit3At030.case39
  · exact HardFit3At040.case40
  · exact HardFit3At040.case41
private theorem covered42_48 (j:Fin HighPendingSeed3.regions.size) (l:42≤j.val) (h:j.val<48):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact HardFit3At040.case42
  · exact HardFit3At040.case43
  · exact HardFit3At040.case44
  · exact HardFit3At040.case45
  · exact HardFit3At040.case46
  · exact HardFit3At040.case47
private theorem covered36_48 (j:Fin HighPendingSeed3.regions.size) (l:36≤j.val) (h:j.val<48):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  by_cases low:j.val<42
  · exact covered36_42 j l low
  · exact covered42_48 j (by omega) h
private theorem covered24_48 (j:Fin HighPendingSeed3.regions.size) (l:24≤j.val) (h:j.val<48):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  by_cases low:j.val<36
  · exact covered24_36 j l low
  · exact covered36_48 j (by omega) h
private theorem covered0_48 (j:Fin HighPendingSeed3.regions.size) (l:0≤j.val) (h:j.val<48):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  by_cases low:j.val<24
  · exact covered0_24 j l low
  · exact covered24_48 j (by omega) h
private theorem covered48_54 (j:Fin HighPendingSeed3.regions.size) (l:48≤j.val) (h:j.val<54):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact HardFit3At040.case48
  · exact HardFit3At040.case49
  · exact HardFit3At050.case50
  · exact HardFit3At050.case51
  · exact HardFit3At050.case52
  · exact HardFit3At050.case53
private theorem covered54_60 (j:Fin HighPendingSeed3.regions.size) (l:54≤j.val) (h:j.val<60):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact HardFit3At050.case54
  · exact HardFit3At050.case55
  · exact HardFit3At050.case56
  · exact HardFit3At050.case57
  · exact HardFit3At050.case58
  · exact HardFit3At050.case59
private theorem covered48_60 (j:Fin HighPendingSeed3.regions.size) (l:48≤j.val) (h:j.val<60):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  by_cases low:j.val<54
  · exact covered48_54 j l low
  · exact covered54_60 j (by omega) h
private theorem covered60_66 (j:Fin HighPendingSeed3.regions.size) (l:60≤j.val) (h:j.val<66):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact HardFit3At060.case60
  · exact HardFit3At060.case61
  · exact HardFit3At060.case62
  · exact HardFit3At060.case63
  · exact HardFit3At060.case64
  · exact HardFit3At060.case65
private theorem covered66_72 (j:Fin HighPendingSeed3.regions.size) (l:66≤j.val) (h:j.val<72):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact HardFit3At060.case66
  · exact HardFit3At060.case67
  · exact HardFit3At060.case68
  · exact HardFit3At060.case69
  · exact HardFit3At070.case70
  · exact HardFit3At070.case71
private theorem covered60_72 (j:Fin HighPendingSeed3.regions.size) (l:60≤j.val) (h:j.val<72):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  by_cases low:j.val<66
  · exact covered60_66 j l low
  · exact covered66_72 j (by omega) h
private theorem covered48_72 (j:Fin HighPendingSeed3.regions.size) (l:48≤j.val) (h:j.val<72):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  by_cases low:j.val<60
  · exact covered48_60 j l low
  · exact covered60_72 j (by omega) h
private theorem covered72_78 (j:Fin HighPendingSeed3.regions.size) (l:72≤j.val) (h:j.val<78):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact HardFit3At070.case72
  · exact HardFit3At070.case73
  · exact HardFit3At070.case74
  · exact HardFit3At070.case75
  · exact HardFit3At070.case76
  · exact HardFit3At070.case77
private theorem covered78_84 (j:Fin HighPendingSeed3.regions.size) (l:78≤j.val) (h:j.val<84):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact HardFit3At070.case78
  · exact HardFit3At070.case79
  · exact HardFit3At080.case80
  · exact HardFit3At080.case81
  · exact HardFit3At080.case82
  · exact HardFit3At080.case83
private theorem covered72_84 (j:Fin HighPendingSeed3.regions.size) (l:72≤j.val) (h:j.val<84):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  by_cases low:j.val<78
  · exact covered72_78 j l low
  · exact covered78_84 j (by omega) h
private theorem covered84_90 (j:Fin HighPendingSeed3.regions.size) (l:84≤j.val) (h:j.val<90):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact HardFit3At080.case84
  · exact HardFit3At080.case85
  · exact HardFit3At080.case86
  · exact HardFit3At080.case87
  · exact HardFit3At080.case88
  · exact HardFit3At080.case89
private theorem covered90_96 (j:Fin HighPendingSeed3.regions.size) (l:90≤j.val) (h:j.val<96):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact HardFit3At090.case90
  · exact HardFit3At090.case91
  · exact HardFit3At090.case92
  · exact HardFit3At090.case93
  · exact HardFit3At090.case94
  · exact HardFit3At090.case95
private theorem covered84_96 (j:Fin HighPendingSeed3.regions.size) (l:84≤j.val) (h:j.val<96):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  by_cases low:j.val<90
  · exact covered84_90 j l low
  · exact covered90_96 j (by omega) h
private theorem covered72_96 (j:Fin HighPendingSeed3.regions.size) (l:72≤j.val) (h:j.val<96):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  by_cases low:j.val<84
  · exact covered72_84 j l low
  · exact covered84_96 j (by omega) h
private theorem covered48_96 (j:Fin HighPendingSeed3.regions.size) (l:48≤j.val) (h:j.val<96):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  by_cases low:j.val<72
  · exact covered48_72 j l low
  · exact covered72_96 j (by omega) h
private theorem covered0_96 (j:Fin HighPendingSeed3.regions.size) (l:0≤j.val) (h:j.val<96):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  by_cases low:j.val<48
  · exact covered0_48 j l low
  · exact covered48_96 j (by omega) h
private theorem covered96_102 (j:Fin HighPendingSeed3.regions.size) (l:96≤j.val) (h:j.val<102):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact HardFit3At090.case96
  · exact HardFit3At090.case97
  · exact HardFit3At090.case98
  · exact HardFit3At090.case99
  · exact HardFit3At100.case100
  · exact HardFit3At100.case101
private theorem covered102_108 (j:Fin HighPendingSeed3.regions.size) (l:102≤j.val) (h:j.val<108):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact HardFit3At100.case102
  · exact HardFit3At100.case103
  · exact HardFit3At100.case104
  · exact HardFit3At100.case105
  · exact HardFit3At100.case106
  · exact HardFit3At100.case107
private theorem covered96_108 (j:Fin HighPendingSeed3.regions.size) (l:96≤j.val) (h:j.val<108):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  by_cases low:j.val<102
  · exact covered96_102 j l low
  · exact covered102_108 j (by omega) h
private theorem covered108_114 (j:Fin HighPendingSeed3.regions.size) (l:108≤j.val) (h:j.val<114):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact HardFit3At100.case108
  · exact HardFit3At100.case109
  · exact HardFit3At110.case110
  · exact HardFit3At110.case111
  · exact HardFit3At110.case112
  · exact HardFit3At110.case113
private theorem covered114_120 (j:Fin HighPendingSeed3.regions.size) (l:114≤j.val) (h:j.val<120):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact HardFit3At110.case114
  · exact HardFit3At110.case115
  · exact HardFit3At110.case116
  · exact HardFit3At110.case117
  · exact HardFit3At110.case118
  · exact HardFit3At110.case119
private theorem covered108_120 (j:Fin HighPendingSeed3.regions.size) (l:108≤j.val) (h:j.val<120):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  by_cases low:j.val<114
  · exact covered108_114 j l low
  · exact covered114_120 j (by omega) h
private theorem covered96_120 (j:Fin HighPendingSeed3.regions.size) (l:96≤j.val) (h:j.val<120):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  by_cases low:j.val<108
  · exact covered96_108 j l low
  · exact covered108_120 j (by omega) h
private theorem covered120_126 (j:Fin HighPendingSeed3.regions.size) (l:120≤j.val) (h:j.val<126):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact HardFit3At120.case120
  · exact HardFit3At120.case121
  · exact HardFit3At120.case122
  · exact HardFit3At120.case123
  · exact HardFit3At120.case124
  · exact HardFit3At120.case125
private theorem covered126_132 (j:Fin HighPendingSeed3.regions.size) (l:126≤j.val) (h:j.val<132):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact HardFit3At120.case126
  · exact HardFit3At120.case127
  · exact HardFit3At120.case128
  · exact HardFit3At120.case129
  · exact HardFit3At130.case130
  · exact HardFit3At130.case131
private theorem covered120_132 (j:Fin HighPendingSeed3.regions.size) (l:120≤j.val) (h:j.val<132):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  by_cases low:j.val<126
  · exact covered120_126 j l low
  · exact covered126_132 j (by omega) h
private theorem covered132_138 (j:Fin HighPendingSeed3.regions.size) (l:132≤j.val) (h:j.val<138):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact HardFit3At130.case132
  · exact HardFit3At130.case133
  · exact HardFit3At130.case134
  · exact HardFit3At130.case135
  · exact HardFit3At130.case136
  · exact HardFit3At130.case137
private theorem covered138_144 (j:Fin HighPendingSeed3.regions.size) (l:138≤j.val) (h:j.val<144):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact HardFit3At130.case138
  · exact HardFit3At130.case139
  · exact HardFit3At140.case140
  · exact HardFit3At140.case141
  · exact HardFit3At140.case142
  · exact HardFit3At140.case143
private theorem covered132_144 (j:Fin HighPendingSeed3.regions.size) (l:132≤j.val) (h:j.val<144):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  by_cases low:j.val<138
  · exact covered132_138 j l low
  · exact covered138_144 j (by omega) h
private theorem covered120_144 (j:Fin HighPendingSeed3.regions.size) (l:120≤j.val) (h:j.val<144):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  by_cases low:j.val<132
  · exact covered120_132 j l low
  · exact covered132_144 j (by omega) h
private theorem covered96_144 (j:Fin HighPendingSeed3.regions.size) (l:96≤j.val) (h:j.val<144):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  by_cases low:j.val<120
  · exact covered96_120 j l low
  · exact covered120_144 j (by omega) h
private theorem covered144_150 (j:Fin HighPendingSeed3.regions.size) (l:144≤j.val) (h:j.val<150):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact HardFit3At140.case144
  · exact HardFit3At140.case145
  · exact HardFit3At140.case146
  · exact HardFit3At140.case147
  · exact HardFit3At140.case148
  · exact HardFit3At140.case149
private theorem covered150_156 (j:Fin HighPendingSeed3.regions.size) (l:150≤j.val) (h:j.val<156):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact HardFit3At150.case150
  · exact HardFit3At150.case151
  · exact HardFit3At150.case152
  · exact HardFit3At150.case153
  · exact HardFit3At150.case154
  · exact HardFit3At150.case155
private theorem covered144_156 (j:Fin HighPendingSeed3.regions.size) (l:144≤j.val) (h:j.val<156):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  by_cases low:j.val<150
  · exact covered144_150 j l low
  · exact covered150_156 j (by omega) h
private theorem covered156_162 (j:Fin HighPendingSeed3.regions.size) (l:156≤j.val) (h:j.val<162):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact HardFit3At150.case156
  · exact HardFit3At150.case157
  · exact HardFit3At150.case158
  · exact HardFit3At150.case159
  · exact HardFit3At160.case160
  · exact HardFit3At160.case161
private theorem covered162_168 (j:Fin HighPendingSeed3.regions.size) (l:162≤j.val) (h:j.val<168):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact HardFit3At160.case162
  · exact HardFit3At160.case163
  · exact HardFit3At160.case164
  · exact HardFit3At160.case165
  · exact HardFit3At160.case166
  · exact HardFit3At160.case167
private theorem covered156_168 (j:Fin HighPendingSeed3.regions.size) (l:156≤j.val) (h:j.val<168):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  by_cases low:j.val<162
  · exact covered156_162 j l low
  · exact covered162_168 j (by omega) h
private theorem covered144_168 (j:Fin HighPendingSeed3.regions.size) (l:144≤j.val) (h:j.val<168):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  by_cases low:j.val<156
  · exact covered144_156 j l low
  · exact covered156_168 j (by omega) h
private theorem covered168_174 (j:Fin HighPendingSeed3.regions.size) (l:168≤j.val) (h:j.val<174):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact HardFit3At160.case168
  · exact HardFit3At160.case169
  · exact HardFit3At170.case170
  · exact HardFit3At170.case171
  · exact HardFit3At170.case172
  · exact HardFit3At170.case173
private theorem covered174_180 (j:Fin HighPendingSeed3.regions.size) (l:174≤j.val) (h:j.val<180):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact HardFit3At170.case174
  · exact HardFit3At170.case175
  · exact HardFit3At170.case176
  · exact HardFit3At170.case177
  · exact HardFit3At170.case178
  · exact HardFit3At170.case179
private theorem covered168_180 (j:Fin HighPendingSeed3.regions.size) (l:168≤j.val) (h:j.val<180):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  by_cases low:j.val<174
  · exact covered168_174 j l low
  · exact covered174_180 j (by omega) h
private theorem covered180_186 (j:Fin HighPendingSeed3.regions.size) (l:180≤j.val) (h:j.val<186):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact HardFit3At180.case180
  · exact HardFit3At180.case181
  · exact HardFit3At180.case182
  · exact HardFit3At180.case183
  · exact HardFit3At180.case184
  · exact HardFit3At180.case185
private theorem covered186_192 (j:Fin HighPendingSeed3.regions.size) (l:186≤j.val) (h:j.val<192):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  rcases j with ⟨k,kFit⟩
  change _≤k at l
  change k<_ at h
  interval_cases k
  · exact HardFit3At180.case186
  · exact HardFit3At180.case187
  · exact HardFit3At180.case188
  · exact HardFit3At180.case189
  · exact HardFit3At190.case190
  · exact HardFit3At190.case191
private theorem covered180_192 (j:Fin HighPendingSeed3.regions.size) (l:180≤j.val) (h:j.val<192):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  by_cases low:j.val<186
  · exact covered180_186 j l low
  · exact covered186_192 j (by omega) h
private theorem covered168_192 (j:Fin HighPendingSeed3.regions.size) (l:168≤j.val) (h:j.val<192):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  by_cases low:j.val<180
  · exact covered168_180 j l low
  · exact covered180_192 j (by omega) h
private theorem covered144_192 (j:Fin HighPendingSeed3.regions.size) (l:144≤j.val) (h:j.val<192):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  by_cases low:j.val<168
  · exact covered144_168 j l low
  · exact covered168_192 j (by omega) h
private theorem covered96_192 (j:Fin HighPendingSeed3.regions.size) (l:96≤j.val) (h:j.val<192):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  by_cases low:j.val<144
  · exact covered96_144 j l low
  · exact covered144_192 j (by omega) h
private theorem covered0_192 (j:Fin HighPendingSeed3.regions.size) (l:0≤j.val) (h:j.val<192):Done (2:Fin 18) (HighPendingSeed3.atIndex j):=by
  by_cases low:j.val<96
  · exact covered0_96 j l low
  · exact covered96_192 j (by omega) h
theorem required:HighPendingSeed3.Required:=fun j=>covered0_192 j (Nat.zero_le _) j.isLt
end Research6969.HardComplete3
end Z6969Source2898

-- Source: Research6969.PairReceipts172
section Z6969Source2899
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3440 : List StockPairs.Receipt := [
  ⟨⟨23,24,9,3,17,some 20,10,some 10,385787,[MeasuredChoices.test821],[AxisChoices.test1831]⟩,3,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,17,some 20,11,some 11,385787,[MeasuredChoices.test821],[AxisChoices.test1832]⟩,3,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,17,some 20,12,some 12,385787,[MeasuredChoices.test821],[AxisChoices.test1833]⟩,3,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,17,some 20,13,some 13,385787,[MeasuredChoices.test821],[AxisChoices.test1834]⟩,3,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,17,some 20,14,some 14,385787,[MeasuredChoices.test821],[AxisChoices.test1835]⟩,3,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,17,some 20,15,some 15,385787,[MeasuredChoices.test821],[AxisChoices.test1836]⟩,3,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,17,some 20,16,some 16,385787,[MeasuredChoices.test821],[AxisChoices.test1837]⟩,3,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,17,some 20,17,some 17,385787,[MeasuredChoices.test821],[AxisChoices.test1838]⟩,3,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,17,some 20,18,some 18,385787,[MeasuredChoices.test821],[AxisChoices.test1839]⟩,3,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,17,some 20,19,some 19,385787,[MeasuredChoices.test821],[AxisChoices.test1840]⟩,3,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,17,some 20,20,some 20,385787,[MeasuredChoices.test821],[AxisChoices.test1841]⟩,3,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,13,some 16,0,some 0,385787,[MeasuredChoices.test770],[AxisChoices.test1821]⟩,3,separateIntersection⟩,
  ⟨⟨23,24,9,3,13,some 16,1,some 1,385787,[MeasuredChoices.test770],[AxisChoices.test1822]⟩,3,separateIntersection⟩,
  ⟨⟨23,24,9,3,13,some 16,2,some 2,385787,[MeasuredChoices.test770],[AxisChoices.test1823]⟩,3,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,13,some 16,3,some 3,385787,[MeasuredChoices.test770],[AxisChoices.test1824]⟩,3,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,13,some 16,4,some 4,385787,[MeasuredChoices.test770],[AxisChoices.test1825]⟩,3,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,13,some 16,5,some 5,385787,[MeasuredChoices.test770],[AxisChoices.test1826]⟩,3,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,13,some 16,6,some 6,385787,[MeasuredChoices.test770],[AxisChoices.test1827]⟩,3,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,13,some 16,7,some 7,385787,[MeasuredChoices.test770],[AxisChoices.test1828]⟩,3,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,13,some 16,8,some 8,385787,[MeasuredChoices.test770],[AxisChoices.test1829]⟩,3,markedAxisIntersection⟩]
private theorem paid3440 : StockPairs.checked rows3440 = true := by decide +kernel
theorem route3440 (i : Fin 20) : (rows3440.get i).Done :=
  StockPairs.doneAt paid3440 i

end Research6969.PairReceipts
end Z6969Source2899

-- Source: Research6969.PairReceipts173
section Z6969Source2900
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3460 : List StockPairs.Receipt := [
  ⟨⟨23,24,9,3,13,some 16,9,some 9,385787,[MeasuredChoices.test770],[AxisChoices.test1830]⟩,3,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,13,some 16,10,some 10,385787,[MeasuredChoices.test770],[AxisChoices.test1831]⟩,3,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,13,some 16,11,some 11,385787,[MeasuredChoices.test770],[AxisChoices.test1832]⟩,3,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,13,some 16,12,some 12,385787,[MeasuredChoices.test770],[AxisChoices.test1833]⟩,3,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,13,some 16,13,some 13,385787,[MeasuredChoices.test770],[AxisChoices.test1834]⟩,3,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,13,some 16,14,some 14,385787,[MeasuredChoices.test770],[AxisChoices.test1835]⟩,3,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,13,some 16,15,some 15,385787,[MeasuredChoices.test770],[AxisChoices.test1836]⟩,3,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,13,some 16,16,some 16,385787,[MeasuredChoices.test770],[AxisChoices.test1837]⟩,3,markedAxisIntersection⟩,
  ⟨⟨23,24,9,3,9,some 12,0,none,385787,[MeasuredChoices.test724],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,25,some 28,0,none,257191,[MeasuredChoices.test36],[]⟩,3,⟨(.node 8057071857955107),.intersection,.impossible,302491⟩⟩,
  ⟨⟨25,27,9,2,25,some 28,0,none,302491,[MeasuredChoices.test166],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,21,some 24,0,none,257191,[MeasuredChoices.test25],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,17,some 20,0,none,257191,[],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,13,some 16,0,none,257191,[],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,9,some 12,0,none,257191,[],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨25,27,9,2,4,some 8,0,none,257191,[],[]⟩,3,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨25,27,9,3,21,some 24,0,none,385787,[MeasuredChoices.test869],[]⟩,3,markedIntersection⟩,
  ⟨⟨25,27,9,3,19,some 20,0,none,385787,[MeasuredChoices.test843],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨25,27,9,3,18,some 18,0,none,385787,[MeasuredChoices.test831],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨25,27,9,3,17,some 17,0,none,385787,[MeasuredChoices.test821],[]⟩,3,surfaceIntersection⟩]
private theorem paid3460 : StockPairs.checked rows3460 = true := by decide +kernel
theorem route3460 (i : Fin 20) : (rows3460.get i).Done :=
  StockPairs.doneAt paid3460 i

end Research6969.PairReceipts
end Z6969Source2900

-- Source: Research6969.HardFit4At000
section Z6969Source2901
set_option autoImplicit true
namespace Research6969.HardFit4At000
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (PairReceipts.route3420 9)
theorem case0: NormalRoute.Done (3:Fin 18) ⟨23,24,9,2,4,some 8⟩:=PairRoute.start _ leaf0
private def leaf1 := (PairReceipts.route3420 8)
theorem case1: NormalRoute.Done (3:Fin 18) ⟨23,24,9,2,9,some 12⟩:=PairRoute.start _ leaf1
private def leaf2 := (PairReceipts.route3420 7)
theorem case2: NormalRoute.Done (3:Fin 18) ⟨23,24,9,2,13,some 16⟩:=PairRoute.start _ leaf2
private def leaf3 := (PairReceipts.route3420 6)
theorem case3: NormalRoute.Done (3:Fin 18) ⟨23,24,9,2,17,some 20⟩:=PairRoute.start _ leaf3
private def leaf4 := (PairReceipts.route3420 5)
theorem case4: NormalRoute.Done (3:Fin 18) ⟨23,24,9,2,21,some 24⟩:=PairRoute.start _ leaf4
private def leaf5 := (PairReceipts.route3420 3)
private def leaf6 := (PairReceipts.route3420 4)
private def weight7 := PairRoute.weight 302491 leaf5 leaf6
theorem case5: NormalRoute.Done (3:Fin 18) ⟨23,24,9,2,25,some 28⟩:=PairRoute.start _ weight7
private def leaf8 := (PairReceipts.route3460 8)
theorem case6: NormalRoute.Done (3:Fin 18) ⟨23,24,9,3,9,some 12⟩:=PairRoute.start _ leaf8
private theorem allAxes42:PairRoute.Done (3:Fin 18) ⟨⟨23,24,9,3,13,some 16⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 16 ⟨
    (PairReceipts.route3440 11),
    (PairReceipts.route3440 12),
    (PairReceipts.route3440 13),
    (PairReceipts.route3440 14),
    (PairReceipts.route3440 15),
    (PairReceipts.route3440 16),
    (PairReceipts.route3440 17),
    (PairReceipts.route3440 18),
    (PairReceipts.route3440 19),
    (PairReceipts.route3460 0),
    (PairReceipts.route3460 1),
    (PairReceipts.route3460 2),
    (PairReceipts.route3460 3),
    (PairReceipts.route3460 4),
    (PairReceipts.route3460 5),
    (PairReceipts.route3460 6),
    (PairReceipts.route3460 7),
    trivial⟩)
theorem case7: NormalRoute.Done (3:Fin 18) ⟨23,24,9,3,13,some 16⟩:=PairRoute.start _ allAxes42
private theorem allAxes84:PairRoute.Done (3:Fin 18) ⟨⟨23,24,9,3,17,some 20⟩,0,none,385787,none⟩:=
  PairRoute.axes_of_total (PairRoute.axesOfRun 0 20 ⟨
    (PairReceipts.route3420 10),
    (PairReceipts.route3420 11),
    (PairReceipts.route3420 12),
    (PairReceipts.route3420 13),
    (PairReceipts.route3420 14),
    (PairReceipts.route3420 15),
    (PairReceipts.route3420 16),
    (PairReceipts.route3420 17),
    (PairReceipts.route3420 18),
    (PairReceipts.route3420 19),
    (PairReceipts.route3440 0),
    (PairReceipts.route3440 1),
    (PairReceipts.route3440 2),
    (PairReceipts.route3440 3),
    (PairReceipts.route3440 4),
    (PairReceipts.route3440 5),
    (PairReceipts.route3440 6),
    (PairReceipts.route3440 7),
    (PairReceipts.route3440 8),
    (PairReceipts.route3440 9),
    (PairReceipts.route3440 10),
    trivial⟩)
theorem case8: NormalRoute.Done (3:Fin 18) ⟨23,24,9,3,17,some 20⟩:=PairRoute.start _ allAxes84
private def leaf85 := (PairReceipts.route3460 15)
theorem case9: NormalRoute.Done (3:Fin 18) ⟨25,27,9,2,4,some 8⟩:=PairRoute.start _ leaf85
end Research6969.HardFit4At000
end Z6969Source2901

-- Source: Research6969.PairReceipts174
section Z6969Source2902
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def src821_rows3480_72 : PhysicalWindow.Request := ⟨⟨⟨2600,3628,793,74886⟩,532875289296896,4792991160379⟩,22,3,1,385787,17⟩
private theorem fit821_rows3480_72 : TerminalWitness.Fits src821_rows3480_72 2378 2475 SpreadCatalogue.shape := ⟨Research6969.PackedRanks.TerminalRanks52To55.rank53 74886, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩
private theorem cover821_rows3480_72 : PhysicalWindow.Cover (PhysicalWindow.Triangular src821_rows3480_72) 2475 2378 [2378, 2380, 2386, 2403, 2450, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
private def test821_rows3480_72 : MeasuredBound.Test := ⟨src821_rows3480_72,.triangle,fit821_rows3480_72,⟨_,cover821_rows3480_72⟩⟩
private def rows3480 : List StockPairs.Receipt := [
  ⟨⟨25,27,9,3,15,some 16,0,none,385787,[MeasuredChoices.test797],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨25,27,9,3,13,some 14,0,none,385787,[MeasuredChoices.test770],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨25,27,9,3,9,some 12,0,none,385787,[MeasuredChoices.test724],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,29,some 32,0,none,257191,[MeasuredChoices.test39],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,25,some 28,0,none,257191,[MeasuredChoices.test36],[]⟩,3,⟨(.node 8057071857955107),.intersection,.impossible,302491⟩⟩,
  ⟨⟨28,32,9,2,25,some 28,0,none,302491,[MeasuredChoices.test166],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,21,some 24,0,none,257191,[MeasuredChoices.test25],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,17,some 20,0,none,257191,[],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,13,some 16,0,none,257191,[],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,9,some 12,0,none,257191,[],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨28,32,9,2,4,some 8,0,none,257191,[],[]⟩,3,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨28,32,9,3,25,some 28,0,none,385787,[MeasuredChoices.test924],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,23,some 24,0,none,385787,[MeasuredChoices.test896],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,21,some 22,0,none,385787,[MeasuredChoices.test869],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,19,some 20,0,none,385787,[MeasuredChoices.test843],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,17,some 18,0,none,385787,[test821_rows3480_72],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,15,some 16,0,none,385787,[MeasuredChoices.test797],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,13,some 14,0,none,385787,[MeasuredChoices.test770],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨28,32,9,3,9,some 12,0,none,385787,[MeasuredChoices.test724],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,49,some 64,0,none,257191,[MeasuredChoices.test62],[]⟩,3,markedIntersection⟩]
private theorem paid3480 : StockPairs.checked rows3480 = true := by decide +kernel
theorem route3480 (i : Fin 20) : (rows3480.get i).Done :=
  StockPairs.doneAt paid3480 i

end Research6969.PairReceipts
end Z6969Source2902

-- Source: Research6969.HardFit4At010
section Z6969Source2903
set_option autoImplicit true
namespace Research6969.HardFit4At010
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (PairReceipts.route3460 14)
theorem case10: NormalRoute.Done (3:Fin 18) ⟨25,27,9,2,9,some 12⟩:=PairRoute.start _ leaf0
private def leaf1 := (PairReceipts.route3460 13)
theorem case11: NormalRoute.Done (3:Fin 18) ⟨25,27,9,2,13,some 16⟩:=PairRoute.start _ leaf1
private def leaf2 := (PairReceipts.route3460 12)
theorem case12: NormalRoute.Done (3:Fin 18) ⟨25,27,9,2,17,some 20⟩:=PairRoute.start _ leaf2
private def leaf3 := (PairReceipts.route3460 11)
theorem case13: NormalRoute.Done (3:Fin 18) ⟨25,27,9,2,21,some 24⟩:=PairRoute.start _ leaf3
private def leaf4 := (PairReceipts.route3460 9)
private def leaf5 := (PairReceipts.route3460 10)
private def weight6 := PairRoute.weight 302491 leaf4 leaf5
theorem case14: NormalRoute.Done (3:Fin 18) ⟨25,27,9,2,25,some 28⟩:=PairRoute.start _ weight6
private def leaf7 := (PairReceipts.route3480 2)
theorem case15: NormalRoute.Done (3:Fin 18) ⟨25,27,9,3,9,some 12⟩:=PairRoute.start _ leaf7
private def leaf8 := (PairReceipts.route3480 1)
theorem case16: NormalRoute.Done (3:Fin 18) ⟨25,27,9,3,13,some 14⟩:=PairRoute.start _ leaf8
private def leaf9 := (PairReceipts.route3480 0)
theorem case17: NormalRoute.Done (3:Fin 18) ⟨25,27,9,3,15,some 16⟩:=PairRoute.start _ leaf9
private def leaf10 := (PairReceipts.route3460 19)
theorem case18: NormalRoute.Done (3:Fin 18) ⟨25,27,9,3,17,some 17⟩:=PairRoute.start _ leaf10
private def leaf11 := (PairReceipts.route3460 18)
theorem case19: NormalRoute.Done (3:Fin 18) ⟨25,27,9,3,18,some 18⟩:=PairRoute.start _ leaf11
end Research6969.HardFit4At010
end Z6969Source2903

-- Source: Research6969.HardFit4At020
section Z6969Source2904
set_option autoImplicit true
namespace Research6969.HardFit4At020
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (PairReceipts.route3460 17)
theorem case20: NormalRoute.Done (3:Fin 18) ⟨25,27,9,3,19,some 20⟩:=PairRoute.start _ leaf0
private def leaf1 := (PairReceipts.route3460 16)
theorem case21: NormalRoute.Done (3:Fin 18) ⟨25,27,9,3,21,some 24⟩:=PairRoute.start _ leaf1
private def leaf2 := (PairReceipts.route3480 10)
theorem case22: NormalRoute.Done (3:Fin 18) ⟨28,32,9,2,4,some 8⟩:=PairRoute.start _ leaf2
private def leaf3 := (PairReceipts.route3480 9)
theorem case23: NormalRoute.Done (3:Fin 18) ⟨28,32,9,2,9,some 12⟩:=PairRoute.start _ leaf3
private def leaf4 := (PairReceipts.route3480 8)
theorem case24: NormalRoute.Done (3:Fin 18) ⟨28,32,9,2,13,some 16⟩:=PairRoute.start _ leaf4
private def leaf5 := (PairReceipts.route3480 7)
theorem case25: NormalRoute.Done (3:Fin 18) ⟨28,32,9,2,17,some 20⟩:=PairRoute.start _ leaf5
private def leaf6 := (PairReceipts.route3480 6)
theorem case26: NormalRoute.Done (3:Fin 18) ⟨28,32,9,2,21,some 24⟩:=PairRoute.start _ leaf6
private def leaf7 := (PairReceipts.route3480 4)
private def leaf8 := (PairReceipts.route3480 5)
private def weight9 := PairRoute.weight 302491 leaf7 leaf8
theorem case27: NormalRoute.Done (3:Fin 18) ⟨28,32,9,2,25,some 28⟩:=PairRoute.start _ weight9
private def leaf10 := (PairReceipts.route3480 3)
theorem case28: NormalRoute.Done (3:Fin 18) ⟨28,32,9,2,29,some 32⟩:=PairRoute.start _ leaf10
private def leaf11 := (PairReceipts.route3480 18)
theorem case29: NormalRoute.Done (3:Fin 18) ⟨28,32,9,3,9,some 12⟩:=PairRoute.start _ leaf11
end Research6969.HardFit4At020
end Z6969Source2904

-- Source: Research6969.PairReceipts175
section Z6969Source2905
set_option autoImplicit true
namespace Research6969.PairReceipts
open StockPairs
set_option maxHeartbeats 0
set_option maxRecDepth 15000
private def rows3500 : List StockPairs.Receipt := [
  ⟨⟨33,40,9,2,29,some 32,0,none,257191,[MeasuredChoices.test39],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,25,some 28,0,none,257191,[MeasuredChoices.test36],[]⟩,3,⟨(.node 8057071857955107),.intersection,.impossible,302491⟩⟩,
  ⟨⟨33,40,9,2,25,some 28,0,none,302491,[MeasuredChoices.test166],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,21,some 24,0,none,257191,[MeasuredChoices.test25],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,17,some 20,0,none,257191,[],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,13,some 16,0,none,257191,[],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,9,some 12,0,none,257191,[],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨33,40,9,2,4,some 8,0,none,257191,[],[]⟩,3,⟨.surface,.intersection,.surface,0⟩⟩,
  ⟨⟨33,40,9,3,33,some 39,0,none,385787,[MeasuredChoices.test1029],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,40,some 40,0,none,385787,[MeasuredChoices.test1120],[]⟩,3,markedIntersection⟩,
  ⟨⟨33,40,9,3,29,some 32,0,none,385787,[MeasuredChoices.test977],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,25,some 28,0,none,385787,[MeasuredChoices.test924],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,23,some 24,0,none,385787,[MeasuredChoices.test896],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,21,some 22,0,none,385787,[MeasuredChoices.test869],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,19,some 20,0,none,385787,[MeasuredChoices.test843],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,17,some 18,0,none,385787,[MeasuredChoices.test821],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,15,some 16,0,none,385787,[MeasuredChoices.test797],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,13,some 14,0,none,385787,[MeasuredChoices.test770],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨33,40,9,3,9,some 12,0,none,385787,[MeasuredChoices.test724],[]⟩,3,surfaceIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,0,some 0,257191,[MeasuredChoices.test62],[]⟩,3,separateIntersection⟩,
  ⟨⟨41,49,9,2,49,some 64,1,some 1,257191,[MeasuredChoices.test62],[]⟩,3,separateIntersection⟩]
private theorem paid3500 : StockPairs.checked rows3500 = true := by decide +kernel
theorem route3500 (i : Fin 21) : (rows3500.get i).Done :=
  StockPairs.doneAt paid3500 i

end Research6969.PairReceipts
end Z6969Source2905

-- Source: Research6969.HardFit4At030
section Z6969Source2906
set_option autoImplicit true
namespace Research6969.HardFit4At030
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (PairReceipts.route3480 17)
theorem case30: NormalRoute.Done (3:Fin 18) ⟨28,32,9,3,13,some 14⟩:=PairRoute.start _ leaf0
private def leaf1 := (PairReceipts.route3480 16)
theorem case31: NormalRoute.Done (3:Fin 18) ⟨28,32,9,3,15,some 16⟩:=PairRoute.start _ leaf1
private def leaf2 := (PairReceipts.route3480 15)
theorem case32: NormalRoute.Done (3:Fin 18) ⟨28,32,9,3,17,some 18⟩:=PairRoute.start _ leaf2
private def leaf3 := (PairReceipts.route3480 14)
theorem case33: NormalRoute.Done (3:Fin 18) ⟨28,32,9,3,19,some 20⟩:=PairRoute.start _ leaf3
private def leaf4 := (PairReceipts.route3480 13)
theorem case34: NormalRoute.Done (3:Fin 18) ⟨28,32,9,3,21,some 22⟩:=PairRoute.start _ leaf4
private def leaf5 := (PairReceipts.route3480 12)
theorem case35: NormalRoute.Done (3:Fin 18) ⟨28,32,9,3,23,some 24⟩:=PairRoute.start _ leaf5
private def leaf6 := (PairReceipts.route3480 11)
theorem case36: NormalRoute.Done (3:Fin 18) ⟨28,32,9,3,25,some 28⟩:=PairRoute.start _ leaf6
private def leaf7 := (PairReceipts.route3500 7)
theorem case37: NormalRoute.Done (3:Fin 18) ⟨33,40,9,2,4,some 8⟩:=PairRoute.start _ leaf7
private def leaf8 := (PairReceipts.route3500 6)
theorem case38: NormalRoute.Done (3:Fin 18) ⟨33,40,9,2,9,some 12⟩:=PairRoute.start _ leaf8
private def leaf9 := (PairReceipts.route3500 5)
theorem case39: NormalRoute.Done (3:Fin 18) ⟨33,40,9,2,13,some 16⟩:=PairRoute.start _ leaf9
end Research6969.HardFit4At030
end Z6969Source2906

-- Source: Research6969.HardFit4At040
section Z6969Source2907
set_option autoImplicit true
namespace Research6969.HardFit4At040
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
private def leaf0 := (PairReceipts.route3500 4)
theorem case40: NormalRoute.Done (3:Fin 18) ⟨33,40,9,2,17,some 20⟩:=PairRoute.start _ leaf0
private def leaf1 := (PairReceipts.route3500 3)
theorem case41: NormalRoute.Done (3:Fin 18) ⟨33,40,9,2,21,some 24⟩:=PairRoute.start _ leaf1
private def leaf2 := (PairReceipts.route3500 1)
private def leaf3 := (PairReceipts.route3500 2)
private def weight4 := PairRoute.weight 302491 leaf2 leaf3
theorem case42: NormalRoute.Done (3:Fin 18) ⟨33,40,9,2,25,some 28⟩:=PairRoute.start _ weight4
private def leaf5 := (PairReceipts.route3500 0)
theorem case43: NormalRoute.Done (3:Fin 18) ⟨33,40,9,2,29,some 32⟩:=PairRoute.start _ leaf5
private def leaf6 := (PairReceipts.route3480 19)
theorem case44: NormalRoute.Done (3:Fin 18) ⟨33,40,9,2,49,some 64⟩:=PairRoute.start _ leaf6
private def leaf7 := (PairReceipts.route3500 18)
theorem case45: NormalRoute.Done (3:Fin 18) ⟨33,40,9,3,9,some 12⟩:=PairRoute.start _ leaf7
private def leaf8 := (PairReceipts.route3500 17)
theorem case46: NormalRoute.Done (3:Fin 18) ⟨33,40,9,3,13,some 14⟩:=PairRoute.start _ leaf8
private def leaf9 := (PairReceipts.route3500 16)
theorem case47: NormalRoute.Done (3:Fin 18) ⟨33,40,9,3,15,some 16⟩:=PairRoute.start _ leaf9
private def leaf10 := (PairReceipts.route3500 15)
theorem case48: NormalRoute.Done (3:Fin 18) ⟨33,40,9,3,17,some 18⟩:=PairRoute.start _ leaf10
private def leaf11 := (PairReceipts.route3500 14)
theorem case49: NormalRoute.Done (3:Fin 18) ⟨33,40,9,3,19,some 20⟩:=PairRoute.start _ leaf11
end Research6969.HardFit4At040
end Z6969Source2907

end ZMerged_Z6969Pack0963
