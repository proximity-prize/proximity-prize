import ProximityPrize.SubmissionLower.P17CreditAsh0Group
import ProximityPrize.SubmissionLower.P17CreditElm0Group
import ProximityPrize.SubmissionLower.P17FenceAspen0Group
import ProximityPrize.SubmissionLower.P17FenceAspen6Group
import ProximityPrize.SubmissionLower.P17FenceSoloGroup
import ProximityPrize.SubmissionLower.P17FenceTax0Group
import ProximityPrize.SubmissionLower.P17FenceTax7Group

section PartP16FenceHill10
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 35000000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Tests Raw Layers

def rally160at65000 : Offers 29 12 65000000000000000 := book [
  (4,[lone elm24,lone elm24,lone elm24])]
theorem strip160at65000 : Strip 29 12 65000000000000000 224000000000000000 :=
  Strip.prove (x:=65000000000000000) (d:=620) (I:=rally160at65000) (Spectrum.ready29_12_65000_158_66) (by decide)
    logTag160Pass (by decide +kernel)

def rally161at65000 : Offers 29 13 65000000000000000 := book [
  (3,[lone elm37])]
theorem strip161at65000 : Strip 29 13 65000000000000000 249000000000000000 :=
  Strip.prove (x:=65000000000000000) (d:=362) (I:=rally161at65000) (Spectrum.ready29_13_65000_105_44) (by decide)
    logTag161Pass (by decide +kernel)

def rally162at65000 : Offers 29 14 65000000000000000 := book [
  ]
theorem strip162at65000 : Strip 29 14 65000000000000000 226000000000000000 :=
  Strip.prove (x:=28025000000000000) (d:=505) (I:=rally162at65000) (Spectrum.ready29_14_28025_184_77) (by decide)
    logTag162Pass (by decide +kernel)

def rally163at226000 : Offers 29 14 226000000000000000 := book [
  ]
theorem strip163at226000 : Strip 29 14 226000000000000000 258000000000000000 :=
  Strip.prove (x:=226000000000000000) (d:=187) (I:=rally163at226000) (Spectrum.ready29_14_226000_87_37) (by decide)
    logTag163Pass (by decide +kernel)

def rally164at65000 : Offers 30 12 65000000000000000 := book [
  (4,[lone elm24,lone elm24])]
theorem strip164at65000 : Strip 30 12 65000000000000000 224000000000000000 :=
  Strip.prove (x:=65000000000000000) (d:=620) (I:=rally164at65000) (Spectrum.ready30_12_65000_158_66) (by decide)
    logTag164Pass (by decide +kernel)

def rally165at65000 : Offers 30 13 65000000000000000 := book [
  ]
theorem strip165at65000 : Strip 30 13 65000000000000000 226000000000000000 :=
  Strip.prove (x:=65000000000000000) (d:=589) (I:=rally165at65000) (Spectrum.ready30_13_65000_158_66) (by decide)
    logTag165Pass (by decide +kernel)

def rally166at226000 : Offers 30 13 226000000000000000 := book [
  ]
theorem strip166at226000 : Strip 30 13 226000000000000000 256000000000000000 :=
  Strip.prove (x:=226000000000000000) (d:=203) (I:=rally166at226000) (Spectrum.ready30_13_226000_105_44) (by decide)
    logTag166Pass (by decide +kernel)

def rally167at65000 : Offers 30 14 65000000000000000 := book [
  ]
theorem strip167at65000 : Strip 30 14 65000000000000000 226000000000000000 :=
  Strip.prove (x:=28316000000000000) (d:=505) (I:=rally167at65000) (Spectrum.ready30_14_28316_184_77) (by decide)
    logTag167Pass (by decide +kernel)

def rally168at226000 : Offers 30 14 226000000000000000 := book [
  ]
theorem strip168at226000 : Strip 30 14 226000000000000000 258000000000000000 :=
  Strip.prove (x:=226000000000000000) (d:=187) (I:=rally168at226000) (Spectrum.ready30_14_226000_87_37) (by decide)
    logTag168Pass (by decide +kernel)

def rally169at65000 : Offers 31 11 65000000000000000 := book [
  (6,[lone elm38,lone elm38])]
theorem strip169at65000 : Strip 31 11 65000000000000000 175000000000000000 :=
  Strip.prove (x:=22935000000000000) (d:=1168) (I:=rally169at65000) (Spectrum.ready31_11_22935_184_77) (by decide)
    logTag169Pass (by decide +kernel)

def rally170at65000 : Offers 31 12 65000000000000000 := book [
  (4,[lone elm24,lone elm24])]
theorem strip170at65000 : Strip 31 12 65000000000000000 224000000000000000 :=
  Strip.prove (x:=65000000000000000) (d:=620) (I:=rally170at65000) (Spectrum.ready31_12_65000_158_66) (by decide)
    logTag170Pass (by decide +kernel)

def rally171at65000 : Offers 31 13 65000000000000000 := book [
  ]
theorem strip171at65000 : Strip 31 13 65000000000000000 226000000000000000 :=
  Strip.prove (x:=65000000000000000) (d:=589) (I:=rally171at65000) (Spectrum.ready31_13_65000_158_66) (by decide)
    logTag171Pass (by decide +kernel)

def rally172at226000 : Offers 31 13 226000000000000000 := book [
  ]
theorem strip172at226000 : Strip 31 13 226000000000000000 256000000000000000 :=
  Strip.prove (x:=226000000000000000) (d:=203) (I:=rally172at226000) (Spectrum.ready31_13_226000_105_44) (by decide)
    logTag172Pass (by decide +kernel)

def rally173at65000 : Offers 31 14 65000000000000000 := book [
  ]
theorem strip173at65000 : Strip 31 14 65000000000000000 258000000000000000 :=
  Strip.prove (x:=65000000000000000) (d:=187) (I:=rally173at65000) (Spectrum.ready31_14_65000_87_37) (by decide)
    logTag173Pass (by decide +kernel)

def rally174at65000 : Offers 32 10 65000000000000000 := book [
  (6,[lone ash10,lone ash10,lone ash10,lone ash10]),
  (4,[lone elm38,lone elm38])]
theorem strip174at65000 : Strip 32 10 65000000000000000 175000000000000000 :=
  Strip.prove (x:=20850000000000000) (d:=1168) (I:=rally174at65000) (Spectrum.ready32_10_20850_184_77) (by decide)
    logTag174Pass (by decide +kernel)

def rally175at65000 : Offers 32 11 65000000000000000 := book [
  (6,[lone elm38,lone elm38])]
theorem strip175at65000 : Strip 32 11 65000000000000000 175000000000000000 :=
  Strip.prove (x:=22935000000000000) (d:=1168) (I:=rally175at65000) (Spectrum.ready32_11_22935_184_77) (by decide)
    logTag175Pass (by decide +kernel)
end Pine71.Credits
end PartP16FenceHill10

section PartP16FenceHill11
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 35000000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Tests Raw Layers

def rally176at65000 : Offers 32 12 65000000000000000 := book [
  (4,[lone elm24])]
theorem strip176at65000 : Strip 32 12 65000000000000000 224000000000000000 :=
  Strip.prove (x:=65000000000000000) (d:=620) (I:=rally176at65000) (Spectrum.ready32_12_65000_158_66) (by decide)
    logTag176Pass (by decide +kernel)

def rally177at65000 : Offers 33 10 65000000000000000 := book [
  (6,[lone ash10,lone ash10,lone ash10]),
  (4,[lone elm38])]
theorem strip177at65000 : Strip 33 10 65000000000000000 175000000000000000 :=
  Strip.prove (x:=20850000000000000) (d:=1168) (I:=rally177at65000) (Spectrum.ready33_10_20850_184_77) (by decide)
    logTag177Pass (by decide +kernel)

def rally178at65000 : Offers 33 11 65000000000000000 := book [
  (6,[lone elm38])]
theorem strip178at65000 : Strip 33 11 65000000000000000 175000000000000000 :=
  Strip.prove (x:=22935000000000000) (d:=1168) (I:=rally178at65000) (Spectrum.ready33_11_22935_184_77) (by decide)
    logTag178Pass (by decide +kernel)

def rally179at65000 : Offers 33 12 65000000000000000 := book [
  ]
theorem strip179at65000 : Strip 33 12 65000000000000000 224000000000000000 :=
  Strip.prove (x:=65000000000000000) (d:=620) (I:=rally179at65000) (Spectrum.ready33_12_65000_158_66) (by decide)
    logTag179Pass (by decide +kernel)

def rally180at65000 : Offers 33 13 65000000000000000 := book [
  ]
theorem strip180at65000 : Strip 33 13 65000000000000000 256000000000000000 :=
  Strip.prove (x:=65000000000000000) (d:=241) (I:=rally180at65000) (Spectrum.ready33_13_65000_87_37) (by decide)
    logTag180Pass (by decide +kernel)

def rally181at65000 : Offers 33 14 65000000000000000 := book [
  ]
theorem strip181at65000 : Strip 33 14 65000000000000000 210000000000000000 :=
  Strip.prove (x:=29189000000000000) (d:=713) (I:=rally181at65000) (Spectrum.ready33_14_29189_184_77) (by decide)
    logTag181Pass (by decide +kernel)

def rally182at65000 : Offers 34 10 65000000000000000 := book [
  (6,[lone ash10,lone ash10])]
theorem strip182at65000 : Strip 34 10 65000000000000000 175000000000000000 :=
  Strip.prove (x:=20850000000000000) (d:=1168) (I:=rally182at65000) (Spectrum.ready34_10_20850_184_77) (by decide)
    logTag182Pass (by decide +kernel)

def rally183at65000 : Offers 34 11 65000000000000000 := book [
  ]
theorem strip183at65000 : Strip 34 11 65000000000000000 175000000000000000 :=
  Strip.prove (x:=22935000000000000) (d:=1168) (I:=rally183at65000) (Spectrum.ready34_11_22935_184_77) (by decide)
    logTag183Pass (by decide +kernel)

def rally184at65000 : Offers 34 12 65000000000000000 := book [
  ]
theorem strip184at65000 : Strip 34 12 65000000000000000 224000000000000000 :=
  Strip.prove (x:=65000000000000000) (d:=620) (I:=rally184at65000) (Spectrum.ready34_12_65000_158_66) (by decide)
    logTag184Pass (by decide +kernel)

def rally185at65000 : Offers 34 13 65000000000000000 := book [
  ]
theorem strip185at65000 : Strip 34 13 65000000000000000 256000000000000000 :=
  Strip.prove (x:=65000000000000000) (d:=241) (I:=rally185at65000) (Spectrum.ready34_13_65000_87_37) (by decide)
    logTag185Pass (by decide +kernel)

def rally186at65000 : Offers 34 14 65000000000000000 := book [
  ]
theorem strip186at65000 : Strip 34 14 65000000000000000 210000000000000000 :=
  Strip.prove (x:=29190000000000000) (d:=713) (I:=rally186at65000) (Spectrum.ready34_14_29190_184_77) (by decide)
    logTag186Pass (by decide +kernel)

def rally187at65000 : Offers 35 12 65000000000000000 := book [
  ]
theorem strip187at65000 : Strip 35 12 65000000000000000 210000000000000000 :=
  Strip.prove (x:=25020000000000000) (d:=713) (I:=rally187at65000) (Spectrum.ready35_12_25020_184_77) (by decide)
    logTag187Pass (by decide +kernel)

def rally188at65000 : Offers 35 13 65000000000000000 := book [
  ]
theorem strip188at65000 : Strip 35 13 65000000000000000 210000000000000000 :=
  Strip.prove (x:=27105000000000000) (d:=713) (I:=rally188at65000) (Spectrum.ready35_13_27105_184_77) (by decide)
    logTag188Pass (by decide +kernel)

def rally189at65000 : Offers 35 14 65000000000000000 := book [
  ]
theorem strip189at65000 : Strip 35 14 65000000000000000 210000000000000000 :=
  Strip.prove (x:=29190000000000000) (d:=713) (I:=rally189at65000) (Spectrum.ready35_14_29190_184_77) (by decide)
    logTag189Pass (by decide +kernel)

def rally190at65000 : Offers 36 12 65000000000000000 := book [
  ]
theorem strip190at65000 : Strip 36 12 65000000000000000 135000000000000000 :=
  Strip.prove (x:=25020000000000000) (d:=1687) (I:=rally190at65000) (Spectrum.ready36_12_25020_184_77) (by decide)
    logTag190Pass (by decide +kernel)

def rally191at65000 : Offers 36 13 65000000000000000 := book [
  ]
theorem strip191at65000 : Strip 36 13 65000000000000000 210000000000000000 :=
  Strip.prove (x:=27105000000000000) (d:=713) (I:=rally191at65000) (Spectrum.ready36_13_27105_184_77) (by decide)
    logTag191Pass (by decide +kernel)
end Pine71.Credits
end PartP16FenceHill11

section PartP16FenceHill12
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 35000000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Tests Raw Layers

def rally192at65000 : Offers 36 14 65000000000000000 := book [
  ]
theorem strip192at65000 : Strip 36 14 65000000000000000 210000000000000000 :=
  Strip.prove (x:=29190000000000000) (d:=713) (I:=rally192at65000) (Spectrum.ready36_14_29190_184_77) (by decide)
    logTag192Pass (by decide +kernel)

def rally193at65000 : Offers 37 13 65000000000000000 := book [
  ]
theorem strip193at65000 : Strip 37 13 65000000000000000 210000000000000000 :=
  Strip.prove (x:=27105000000000000) (d:=713) (I:=rally193at65000) (Spectrum.ready37_13_27105_184_77) (by decide)
    logTag193Pass (by decide +kernel)

def rally194at65000 : Offers 37 14 65000000000000000 := book [
  ]
theorem strip194at65000 : Strip 37 14 65000000000000000 210000000000000000 :=
  Strip.prove (x:=29190000000000000) (d:=713) (I:=rally194at65000) (Spectrum.ready37_14_29190_184_77) (by decide)
    logTag194Pass (by decide +kernel)

def rally195at65000 : Offers 38 13 65000000000000000 := book [
  ]
theorem strip195at65000 : Strip 38 13 65000000000000000 95000000000000000 :=
  Strip.prove (x:=27105000000000000) (d:=2207) (I:=rally195at65000) (Spectrum.ready38_13_27105_184_77) (by decide)
    logTag195Pass (by decide +kernel)

def rally196at65000 : Offers 38 14 65000000000000000 := book [
  ]
theorem strip196at65000 : Strip 38 14 65000000000000000 210000000000000000 :=
  Strip.prove (x:=29190000000000000) (d:=713) (I:=rally196at65000) (Spectrum.ready38_14_29190_184_77) (by decide)
    logTag196Pass (by decide +kernel)

def rally197at65000 : Offers 39 14 65000000000000000 := book [
  ]
theorem strip197at65000 : Strip 39 14 65000000000000000 135000000000000000 :=
  Strip.prove (x:=29190000000000000) (d:=1687) (I:=rally197at65000) (Spectrum.ready39_14_29190_184_77) (by decide)
    logTag197Pass (by decide +kernel)

def rally198at65000 : Offers 40 14 65000000000000000 := book [
  ]
theorem strip198at65000 : Strip 40 14 65000000000000000 95000000000000000 :=
  Strip.prove (x:=29190000000000000) (d:=2207) (I:=rally198at65000) (Spectrum.ready40_14_29190_184_77) (by decide)
    logTag198Pass (by decide +kernel)

def rally199at65000 : Offers 41 14 65000000000000000 := book [
  ]
theorem strip199at65000 : Strip 41 14 65000000000000000 95000000000000000 :=
  Strip.prove (x:=29190000000000000) (d:=2207) (I:=rally199at65000) (Spectrum.ready41_14_29190_184_77) (by decide)
    logTag199Pass (by decide +kernel)
end Pine71.Credits
end PartP16FenceHill12
