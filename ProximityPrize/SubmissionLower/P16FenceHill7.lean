import ProximityPrize.SubmissionLower.P17CreditAsh0Group
import ProximityPrize.SubmissionLower.P17CreditAsh0Group
import ProximityPrize.SubmissionLower.P16CreditAsh3
import ProximityPrize.SubmissionLower.P17CreditElm0Group
import ProximityPrize.SubmissionLower.P17CreditElm0Group
import ProximityPrize.SubmissionLower.P17CreditElm0Group
import ProximityPrize.SubmissionLower.P16CreditElm4
import ProximityPrize.SubmissionLower.P16CreditToll0
import ProximityPrize.SubmissionLower.P17CreditToll1Group
import ProximityPrize.SubmissionLower.P17CreditToll1Group
import ProximityPrize.SubmissionLower.P17CreditToll1Group
import ProximityPrize.SubmissionLower.P17FenceAspen0Group
import ProximityPrize.SubmissionLower.P17FenceAspen0Group
import ProximityPrize.SubmissionLower.P17FenceAspen0Group
import ProximityPrize.SubmissionLower.P17FenceAspen6Group
import ProximityPrize.SubmissionLower.P17FenceAspen6Group
import ProximityPrize.SubmissionLower.P17FenceSoloGroup
import ProximityPrize.SubmissionLower.P17FenceTax7Group
import ProximityPrize.SubmissionLower.P17FenceTax7Group

set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 35000000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Tests Raw Layers

def rally112at65000 : Offers 32 14 65000000000000000 := book [
  ]
theorem strip112at65000 : Strip 32 14 65000000000000000 258000000000000000 :=
  Strip.prove (x:=65000000000000000) (d:=187) (I:=rally112at65000) (Spectrum.ready32_14_65000_87_37) (by decide)
    logTag112Pass (by decide +kernel)

def rally113at65000 : Offers 31 9 65000000000000000 := book [
  (10,[lone ash10,lone ash10,lone ash10]),
  (5,[lone ash10,lone ash10,lone ash10,lone ash10]),
  (2,[lone elm38,lone elm38,lone elm38])]
theorem strip113at65000 : Strip 31 9 65000000000000000 93000000000000000 :=
  Strip.prove (x:=18765000000000000) (d:=2232) (I:=rally113at65000) (Spectrum.ready31_9_18765_184_77) (by decide)
    logTag113Pass (by decide +kernel)

def rally114at65000 : Offers 31 10 65000000000000000 := book [
  (6,[lone ash10,lone ash10,lone ash10,lone ash10,lone ash10]),
  (4,[lone elm38,lone elm38])]
theorem strip114at65000 : Strip 31 10 65000000000000000 175000000000000000 :=
  Strip.prove (x:=20850000000000000) (d:=1168) (I:=rally114at65000) (Spectrum.ready31_10_20850_184_77) (by decide)
    logTag114Pass (by decide +kernel)

def rally115at65000 : Offers 28 12 65000000000000000 := book [
  (4,[lone elm24,lone elm24,lone ash52,lone ash52])]
theorem strip115at65000 : Strip 28 12 65000000000000000 224000000000000000 :=
  Strip.prove (x:=65000000000000000) (d:=620) (I:=rally115at65000) (Spectrum.ready28_12_65000_158_66) (by decide)
    logTag115Pass (by decide +kernel)

def rally116at65000 : Offers 21 14 65000000000000000 := book [
  (3,[lone stoneBid5])]
theorem strip116at65000 : Strip 21 14 65000000000000000 245000000000000000 :=
  Strip.prove (x:=65000000000000000) (d:=362) (I:=rally116at65000) (Spectrum.ready21_14_65000_130_55) (by decide)
    logTag116Pass (by decide +kernel)

def rally117at65000 : Offers 5 14 65000000000000000 := book [
  (10,[lone ash11,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (5,[lone elm12,lone elm74,lone elm74])]
theorem strip117at65000 : Strip 5 14 65000000000000000 95000000000000000 :=
  Strip.prove (x:=21041000000000000) (d:=2207) (I:=rally117at65000) (Spectrum.ready5_14_21041_184_77) (by decide)
    logTag117Pass (by decide +kernel)

def rally118at65000 : Offers 6 14 65000000000000000 := book [
  (10,[lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (5,[lone elm74,lone elm74,lone elm74])]
theorem strip118at65000 : Strip 6 14 65000000000000000 95000000000000000 :=
  Strip.prove (x:=21332000000000000) (d:=2207) (I:=rally118at65000) (Spectrum.ready6_14_21332_184_77) (by decide)
    logTag118Pass (by decide +kernel)

def rally119at65000 : Offers 7 13 65000000000000000 := book [
  (5,[lone elm35,lone elm35,lone elm35,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone ash52,lone ash52,lone ash56,lone ash56,lone ash56,lone ash52,lone ash52]),
  (2,[lone ash3,lone ash3,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone ash21,lone elm18,lone elm18]),
  (2,[duo ash3 stoneBid11,lone stoneBid51])]
theorem strip119at65000 : Strip 7 13 65000000000000000 211000000000000000 :=
  Strip.prove (x:=65000000000000000) (d:=817) (I:=rally119at65000) (Spectrum.ready7_13_65000_158_66) (by decide)
    logTag119Pass (by decide +kernel)

def rally120at65000 : Offers 7 14 65000000000000000 := book [
  (10,[lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (5,[lone elm74,lone elm74])]
theorem strip120at65000 : Strip 7 14 65000000000000000 95000000000000000 :=
  Strip.prove (x:=21623000000000000) (d:=2207) (I:=rally120at65000) (Spectrum.ready7_14_21623_184_77) (by decide)
    logTag120Pass (by decide +kernel)

def rally121at65000 : Offers 8 13 65000000000000000 := book [
  (5,[lone elm35,lone elm35,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52]),
  (2,[lone ash3,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone stoneBid42,lone stoneBid42,lone elm18,lone elm18]),
  (2,[lone stoneBid51,lone stoneBid21])]
theorem strip121at65000 : Strip 8 13 65000000000000000 211000000000000000 :=
  Strip.prove (x:=65000000000000000) (d:=817) (I:=rally121at65000) (Spectrum.ready8_13_65000_158_66) (by decide)
    logTag121Pass (by decide +kernel)

def rally122at65000 : Offers 8 14 65000000000000000 := book [
  (10,[lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (5,[lone elm74])]
theorem strip122at65000 : Strip 8 14 65000000000000000 95000000000000000 :=
  Strip.prove (x:=21914000000000000) (d:=2207) (I:=rally122at65000) (Spectrum.ready8_14_21914_184_77) (by decide)
    logTag122Pass (by decide +kernel)

def rally123at65000 : Offers 9 14 65000000000000000 := book [
  (8,[lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (4,[lone elm74])]
theorem strip123at65000 : Strip 9 14 65000000000000000 135000000000000000 :=
  Strip.prove (x:=22205000000000000) (d:=1687) (I:=rally123at65000) (Spectrum.ready9_14_22205_184_77) (by decide)
    logTag123Pass (by decide +kernel)

def rally124at65000 : Offers 10 13 65000000000000000 := book [
  (4,[lone elm74,lone ash11,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (2,[lone elm74,lone elm74,lone elm74,lone ash11,lone stoneBid42,lone stoneBid42,duo stoneBid42 stoneBid36,duo stoneBid42 stoneBid15])]
theorem strip124at65000 : Strip 10 13 65000000000000000 211000000000000000 :=
  Strip.prove (x:=21097000000000000) (d:=700) (I:=rally124at65000) (Spectrum.ready10_13_21097_184_77) (by decide)
    logTag124Pass (by decide +kernel)

def rally125at65000 : Offers 10 14 65000000000000000 := book [
  (8,[lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (4,[lone elm74])]
theorem strip125at65000 : Strip 10 14 65000000000000000 135000000000000000 :=
  Strip.prove (x:=22496000000000000) (d:=1687) (I:=rally125at65000) (Spectrum.ready10_14_22496_184_77) (by decide)
    logTag125Pass (by decide +kernel)

def rally126at65000 : Offers 11 13 65000000000000000 := book [
  (4,[lone ash11,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (2,[lone elm74,lone elm74,lone ash11,lone stoneBid42,lone stoneBid42,lone stoneBid42,duo stoneBid42 stoneBid36])]
theorem strip126at65000 : Strip 11 13 65000000000000000 211000000000000000 :=
  Strip.prove (x:=21388000000000000) (d:=700) (I:=rally126at65000) (Spectrum.ready11_13_21388_184_77) (by decide)
    logTag126Pass (by decide +kernel)

def rally127at65000 : Offers 11 14 65000000000000000 := book [
  (6,[lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42])]
theorem strip127at65000 : Strip 11 14 65000000000000000 175000000000000000 :=
  Strip.prove (x:=22787000000000000) (d:=1168) (I:=rally127at65000) (Spectrum.ready11_14_22787_184_77) (by decide)
    logTag127Pass (by decide +kernel)
end Pine71.Credits
