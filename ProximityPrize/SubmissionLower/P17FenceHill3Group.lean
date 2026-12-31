import ProximityPrize.SubmissionLower.P17CreditAsh0Group
import ProximityPrize.SubmissionLower.P17CreditElm0Group
import ProximityPrize.SubmissionLower.P17CreditToll1Group
import ProximityPrize.SubmissionLower.P17CreditToll5Group
import ProximityPrize.SubmissionLower.P17FenceAspen0Group
import ProximityPrize.SubmissionLower.P17FenceSoloGroup
import ProximityPrize.SubmissionLower.P17FenceTax2Group
import ProximityPrize.SubmissionLower.P16CreditAsh3
import ProximityPrize.SubmissionLower.P16CreditElm4
import ProximityPrize.SubmissionLower.P16CreditToll0
import ProximityPrize.SubmissionLower.P17FenceAspen6Group
import ProximityPrize.SubmissionLower.P17FenceTax7Group
import ProximityPrize.SubmissionLower.P17FenceTax0Group

section PartP16FenceHill3
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 35000000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Tests Raw Layers

def rally48at25753 : Offers 26 13 25753000000000000 := book [
  (11,[lone ash12,lone ash12,lone stoneBid98,lone elm52]),
  (6,[lone ash12,lone ash12,lone ash12,lone stoneBid88,lone stoneBid88,lone stoneBid93,lone stoneBid93,lone stoneBid98,lone elm24]),
  (2,[lone stoneBid79,lone stoneBid58,lone stoneBid59,lone stoneBid59,lone stoneBid61,lone stoneBid61,lone stoneBid61,lone stoneBid61]),
  (2,[lone stoneBid56,lone stoneBid41])]
theorem strip48at25753 : Strip 26 13 25753000000000000 65000000000000000 :=
  Strip.prove (x:=25753000000000000) (d:=2596) (I:=rally48at25753) (Spectrum.ready26_13_25753_184_77) (by decide)
    logTag48Pass (by decide +kernel)

def rally49at26044 : Offers 27 13 26044000000000000 := book [
  (11,[lone ash12,lone stoneBid98,lone stoneBid98,lone stoneBid98]),
  (6,[lone ash12,lone ash12,lone stoneBid88,lone stoneBid88,lone stoneBid93,lone stoneBid93,lone stoneBid98,lone stoneBid98,lone elm52]),
  (2,[lone stoneBid58,lone stoneBid59,lone stoneBid59,lone stoneBid61,lone stoneBid61,lone stoneBid61,lone stoneBid61,lone stoneBid61]),
  (2,[lone stoneBid81,lone stoneBid59])]
theorem strip49at26044 : Strip 27 13 26044000000000000 65000000000000000 :=
  Strip.prove (x:=26044000000000000) (d:=2596) (I:=rally49at26044) (Spectrum.ready27_13_26044_184_77) (by decide)
    logTag49Pass (by decide +kernel)

def rally50at26335 : Offers 28 13 26335000000000000 := book [
  (11,[lone stoneBid98,lone stoneBid98,lone stoneBid98,lone stoneBid98]),
  (6,[lone ash12,lone stoneBid88,lone stoneBid88,lone stoneBid93,lone stoneBid93,lone stoneBid98,lone stoneBid98,lone stoneBid102,lone elm52]),
  (2,[lone stoneBid59,lone stoneBid59,lone stoneBid61,lone stoneBid61,lone stoneBid61,lone stoneBid61,lone stoneBid61,lone stoneBid61]),
  (2,[lone stoneBid59,lone stoneBid59])]
theorem strip50at26335 : Strip 28 13 26335000000000000 65000000000000000 :=
  Strip.prove (x:=26335000000000000) (d:=2596) (I:=rally50at26335) (Spectrum.ready28_13_26335_184_77) (by decide)
    logTag50Pass (by decide +kernel)

def rally51at26626 : Offers 29 13 26626000000000000 := book [
  (11,[lone stoneBid98,lone stoneBid98,lone stoneBid98,lone stoneBid105]),
  (6,[lone stoneBid88,lone stoneBid88,lone stoneBid93,lone stoneBid93,lone stoneBid98,lone stoneBid98,lone stoneBid102,lone stoneBid103,lone stoneBid105]),
  (2,[lone stoneBid83,lone stoneBid61,lone stoneBid61,lone stoneBid61,lone stoneBid61,lone stoneBid61,lone stoneBid61,lone stoneBid61]),
  (2,[lone stoneBid83,lone stoneBid61])]
theorem strip51at26626 : Strip 29 13 26626000000000000 65000000000000000 :=
  Strip.prove (x:=26626000000000000) (d:=2596) (I:=rally51at26626) (Spectrum.ready29_13_26626_184_77) (by decide)
    logTag51Pass (by decide +kernel)

def rally52at26917 : Offers 30 13 26917000000000000 := book [
  (11,[lone stoneBid98,lone stoneBid98,lone stoneBid105,lone stoneBid106]),
  (6,[lone stoneBid88,lone stoneBid93,lone stoneBid93,lone stoneBid98,lone stoneBid98,lone stoneBid102,lone stoneBid103,lone stoneBid105,lone stoneBid106]),
  (2,[lone stoneBid61,lone stoneBid61,lone stoneBid61,lone stoneBid61,lone stoneBid61,lone stoneBid61,lone stoneBid61,lone stoneBid61]),
  (2,[lone stoneBid61,lone stoneBid61])]
theorem strip52at26917 : Strip 30 13 26917000000000000 65000000000000000 :=
  Strip.prove (x:=26917000000000000) (d:=2596) (I:=rally52at26917) (Spectrum.ready30_13_26917_184_77) (by decide)
    logTag52Pass (by decide +kernel)

def rally53at27105 : Offers 31 13 27105000000000000 := book [
  (11,[lone stoneBid98,lone stoneBid98,lone stoneBid106,lone stoneBid106]),
  (6,[lone stoneBid93,lone stoneBid93,lone stoneBid98,lone stoneBid98,lone stoneBid102,lone stoneBid103,lone stoneBid105,lone stoneBid106,lone stoneBid106]),
  (2,[lone stoneBid132,lone stoneBid61,lone stoneBid61,lone stoneBid61,lone stoneBid61,lone stoneBid61,lone stoneBid61,lone stoneBid61]),
  (2,[lone stoneBid85,lone stoneBid87])]
theorem strip53at27105 : Strip 31 13 27105000000000000 65000000000000000 :=
  Strip.prove (x:=27105000000000000) (d:=2596) (I:=rally53at27105) (Spectrum.ready31_13_27105_184_77) (by decide)
    logTag53Pass (by decide +kernel)

def rally54at27105 : Offers 32 13 27105000000000000 := book [
  (11,[lone stoneBid98,lone stoneBid106,lone stoneBid106,lone stoneBid111]),
  (6,[lone stoneBid93,lone stoneBid98,lone stoneBid98,lone stoneBid102,lone stoneBid103,lone stoneBid105,lone stoneBid106,lone stoneBid106,lone stoneBid112]),
  (2,[lone stoneBid86,lone stoneBid89,lone stoneBid89,lone stoneBid61,lone stoneBid61,lone stoneBid61,lone stoneBid61,lone stoneBid61]),
  (2,[lone stoneBid87,lone stoneBid90,lone stoneBid91])]
theorem strip54at27105 : Strip 32 13 27105000000000000 65000000000000000 :=
  Strip.prove (x:=27105000000000000) (d:=2596) (I:=rally54at27105) (Spectrum.ready32_13_27105_184_77) (by decide)
    logTag54Pass (by decide +kernel)

def rally55at27105 : Offers 33 13 27105000000000000 := book [
  (11,[lone stoneBid106,lone stoneBid106,lone stoneBid111,lone stoneBid111]),
  (6,[lone stoneBid93,lone stoneBid98,lone stoneBid102,lone stoneBid103,lone stoneBid103,lone stoneBid106,lone stoneBid106,lone stoneBid112,lone stoneBid113]),
  (2,[lone stoneBid89,lone stoneBid89,lone stoneBid94,lone stoneBid96,lone stoneBid61,lone stoneBid61,lone stoneBid61,lone stoneBid61,lone stoneBid61]),
  (2,[lone stoneBid90,lone stoneBid91,lone stoneBid95])]
theorem strip55at27105 : Strip 33 13 27105000000000000 65000000000000000 :=
  Strip.prove (x:=27105000000000000) (d:=2596) (I:=rally55at27105) (Spectrum.ready33_13_27105_184_77) (by decide)
    logTag55Pass (by decide +kernel)

def rally56at27105 : Offers 34 13 27105000000000000 := book [
  (11,[lone stoneBid106,lone stoneBid111,lone stoneBid111,lone stoneBid111]),
  (6,[lone stoneBid93,lone stoneBid102,lone stoneBid103,lone stoneBid103,lone stoneBid106,lone stoneBid106,lone stoneBid112,lone stoneBid112,lone stoneBid116]),
  (2,[lone stoneBid136,lone stoneBid94,lone stoneBid96,lone stoneBid99,lone stoneBid100,lone stoneBid102,lone stoneBid61,lone stoneBid61,lone stoneBid61]),
  (2,[lone stoneBid91,lone stoneBid95,lone stoneBid97,lone stoneBid62])]
theorem strip56at27105 : Strip 34 13 27105000000000000 65000000000000000 :=
  Strip.prove (x:=27105000000000000) (d:=2596) (I:=rally56at27105) (Spectrum.ready34_13_27105_184_77) (by decide)
    logTag56Pass (by decide +kernel)

def rally57at27105 : Offers 35 13 27105000000000000 := book [
  (11,[lone stoneBid111,lone stoneBid111,lone stoneBid111,lone stoneBid111]),
  (6,[lone stoneBid102,lone stoneBid103,lone stoneBid103,lone stoneBid106,lone stoneBid106,lone stoneBid112,lone stoneBid112,lone stoneBid116,lone stoneBid116]),
  (2,[lone stoneBid94,lone stoneBid96,lone stoneBid96,lone stoneBid100,lone stoneBid102,lone stoneBid63,lone stoneBid63,lone stoneBid61,lone stoneBid61]),
  (2,[lone stoneBid95,lone stoneBid97,lone stoneBid62,lone stoneBid62])]
theorem strip57at27105 : Strip 35 13 27105000000000000 65000000000000000 :=
  Strip.prove (x:=27105000000000000) (d:=2596) (I:=rally57at27105) (Spectrum.ready35_13_27105_184_77) (by decide)
    logTag57Pass (by decide +kernel)

def rally58at27105 : Offers 36 13 27105000000000000 := book [
  (11,[lone stoneBid111,lone stoneBid111,lone stoneBid111,lone stoneBid111]),
  (6,[lone stoneBid103,lone stoneBid103,lone stoneBid103,lone stoneBid106,lone stoneBid112,lone stoneBid112,lone stoneBid116,lone stoneBid116,lone stoneBid117,lone stoneBid120]),
  (2,[lone stoneBid96,lone stoneBid96,lone stoneBid100,lone stoneBid102,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63]),
  (2,[lone stoneBid97,lone stoneBid62,lone stoneBid62,lone stoneBid62])]
theorem strip58at27105 : Strip 36 13 27105000000000000 65000000000000000 :=
  Strip.prove (x:=27105000000000000) (d:=2596) (I:=rally58at27105) (Spectrum.ready36_13_27105_184_77) (by decide)
    logTag58Pass (by decide +kernel)

def rally59at27105 : Offers 37 13 27105000000000000 := book [
  (11,[lone stoneBid111,lone stoneBid111,lone stoneBid111,lone stoneBid119]),
  (6,[lone stoneBid103,lone stoneBid103,lone stoneBid103,lone stoneBid112,lone stoneBid112,lone stoneBid116,lone stoneBid116,lone stoneBid116,lone stoneBid120,lone stoneBid120]),
  (2,[lone stoneBid139,lone stoneBid100,lone stoneBid100,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63]),
  (2,[lone stoneBid62,lone stoneBid62,lone stoneBid62,lone stoneBid63,lone stoneBid63])]
theorem strip59at27105 : Strip 37 13 27105000000000000 65000000000000000 :=
  Strip.prove (x:=27105000000000000) (d:=2596) (I:=rally59at27105) (Spectrum.ready37_13_27105_184_77) (by decide)
    logTag59Pass (by decide +kernel)

def rally60at27105 : Offers 38 13 27105000000000000 := book [
  (11,[lone stoneBid111,lone stoneBid111,lone stoneBid119,lone stoneBid119]),
  (6,[lone stoneBid103,lone stoneBid103,lone stoneBid112,lone stoneBid112,lone stoneBid116,lone stoneBid116,lone stoneBid116,lone stoneBid120,lone stoneBid120,lone stoneBid121]),
  (2,[lone stoneBid100,lone stoneBid100,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63]),
  (2,[lone stoneBid62,lone stoneBid62,lone stoneBid63,lone stoneBid63,lone stoneBid63])]
theorem strip60at27105 : Strip 38 13 27105000000000000 65000000000000000 :=
  Strip.prove (x:=27105000000000000) (d:=2596) (I:=rally60at27105) (Spectrum.ready38_13_27105_184_77) (by decide)
    logTag60Pass (by decide +kernel)

def rally61at27105 : Offers 39 13 27105000000000000 := book [
  (11,[lone stoneBid150,lone stoneBid119,lone stoneBid119,lone stoneBid121]),
  (6,[lone stoneBid145,lone stoneBid112,lone stoneBid112,lone stoneBid116,lone stoneBid116,lone stoneBid116,lone stoneBid120,lone stoneBid120,lone stoneBid121,lone stoneBid121]),
  (2,[lone stoneBid141,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63]),
  (2,[lone stoneBid62,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63])]
theorem strip61at27105 : Strip 39 13 27105000000000000 65000000000000000 :=
  Strip.prove (x:=27105000000000000) (d:=2596) (I:=rally61at27105) (Spectrum.ready39_13_27105_184_77) (by decide)
    logTag61Pass (by decide +kernel)

def rally62at27105 : Offers 40 13 27105000000000000 := book [
  (11,[lone stoneBid119,lone stoneBid119,lone stoneBid121,lone stoneBid121]),
  (6,[lone stoneBid112,lone stoneBid112,lone stoneBid116,lone stoneBid116,lone stoneBid116,lone stoneBid120,lone stoneBid120,lone stoneBid121,lone stoneBid121,lone stoneBid121]),
  (2,[lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63]),
  (2,[lone stoneBid62,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63])]
theorem strip62at27105 : Strip 40 13 27105000000000000 65000000000000000 :=
  Strip.prove (x:=27105000000000000) (d:=2596) (I:=rally62at27105) (Spectrum.ready40_13_27105_184_77) (by decide)
    logTag62Pass (by decide +kernel)

def rally63at27105 : Offers 41 13 27105000000000000 := book [
  (11,[lone stoneBid151,lone stoneBid121,lone stoneBid121,lone stoneBid121]),
  (6,[lone stoneBid146,lone stoneBid116,lone stoneBid116,lone stoneBid116,lone stoneBid120,lone stoneBid120,lone stoneBid121,lone stoneBid121,lone stoneBid121,lone stoneBid122,lone stoneBid122]),
  (2,[lone stoneBid66,lone stoneBid66,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63]),
  (2,[lone stoneBid65,lone stoneBid62,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63])]
theorem strip63at27105 : Strip 41 13 27105000000000000 65000000000000000 :=
  Strip.prove (x:=27105000000000000) (d:=2596) (I:=rally63at27105) (Spectrum.ready41_13_27105_184_77) (by decide)
    logTag63Pass (by decide +kernel)
end Pine71.Credits
end PartP16FenceHill3

section PartP16FenceHill4
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 35000000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Tests Raw Layers

def rally64at27105 : Offers 42 13 27105000000000000 := book [
  (11,[lone stoneBid121,lone stoneBid121,lone stoneBid121,lone stoneBid122]),
  (6,[lone stoneBid116,lone stoneBid116,lone stoneBid116,lone stoneBid120,lone stoneBid120,lone stoneBid121,lone stoneBid121,lone stoneBid121,lone stoneBid122,lone stoneBid122,lone stoneBid122]),
  (2,[lone stoneBid107,lone stoneBid107,lone stoneBid66,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63]),
  (2,[lone stoneBid65,lone stoneBid65,lone stoneBid62,lone stoneBid63,lone stoneBid63,lone stoneBid63])]
theorem strip64at27105 : Strip 42 13 27105000000000000 65000000000000000 :=
  Strip.prove (x:=27105000000000000) (d:=2596) (I:=rally64at27105) (Spectrum.ready42_13_27105_184_77) (by decide)
    logTag64Pass (by decide +kernel)

def rally65at27105 : Offers 45 13 27105000000000000 := book [
  (11,[lone stoneBid122,lone stoneBid122,lone stoneBid122,lone stoneBid122]),
  (6,[lone stoneBid120,lone stoneBid120,lone stoneBid120,lone stoneBid120,lone stoneBid120,lone stoneBid122,lone stoneBid122,lone stoneBid122,lone stoneBid122,lone stoneBid122,lone stoneBid122]),
  (2,[lone stoneBid125,lone stoneBid125,lone stoneBid125,lone stoneBid125,lone stoneBid107,lone stoneBid120,lone stoneBid66,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63]),
  (2,[lone stoneBid125,lone stoneBid124,lone stoneBid124,lone stoneBid123,lone stoneBid65,lone stoneBid65,lone stoneBid62]),
  (3,[lone stoneBid64,lone stoneBid64])]
theorem strip65at27105 : Strip 45 13 27105000000000000 65000000000000000 :=
  Strip.prove (x:=27105000000000000) (d:=2596) (I:=rally65at27105) (Spectrum.ready45_13_27105_184_77) (by decide)
    logTag65Pass (by decide +kernel)

def rally66at21041 : Offers 5 14 21041000000000000 := book [
  (11,[lone stoneBid73,lone stoneBid75,lone stoneBid75,lone stoneBid44]),
  (6,[lone stoneBid70,lone stoneBid71,lone stoneBid72,lone stoneBid47,lone stoneBid47,lone stoneBid47,lone stoneBid47,lone stoneBid47,lone stoneBid44,lone stoneBid44,lone stoneBid45,lone stoneBid45]),
  (2,[lone stoneBid67,lone stoneBid68,lone stoneBid50,lone stoneBid50,lone stoneBid52,lone stoneBid53,lone stoneBid54,lone stoneBid34,lone stoneBid34,lone stoneBid28,lone stoneBid28,lone stoneBid28,lone stoneBid29,lone stoneBid30,lone stoneBid31,lone stoneBid31]),
  (2,[lone stoneBid67,lone stoneBid32,lone stoneBid33,lone stoneBid33,lone stoneBid33,lone stoneBid26,lone stoneBid27,lone stoneBid23,lone stoneBid24])]
theorem strip66at21041 : Strip 5 14 21041000000000000 65000000000000000 :=
  Strip.prove (x:=21041000000000000) (d:=2596) (I:=rally66at21041) (Spectrum.ready5_14_21041_184_77) (by decide)
    logTag66Pass (by decide +kernel)

def rally67at21332 : Offers 6 14 21332000000000000 := book [
  (11,[lone stoneBid75,lone stoneBid75,lone stoneBid44,lone stoneBid44]),
  (6,[lone stoneBid71,lone stoneBid72,lone stoneBid47,lone stoneBid47,lone stoneBid47,lone stoneBid47,lone stoneBid47,lone stoneBid44,lone stoneBid44,lone stoneBid45,lone stoneBid45,lone stoneBid45]),
  (2,[lone stoneBid68,lone stoneBid50,lone stoneBid50,lone stoneBid52,lone stoneBid53,lone stoneBid54,lone stoneBid34,lone stoneBid34,lone stoneBid28,lone stoneBid28,lone stoneBid28,lone stoneBid29,lone stoneBid30,lone stoneBid31,lone stoneBid31]),
  (2,[lone stoneBid32,lone stoneBid33,lone stoneBid33,lone stoneBid33,lone stoneBid26,lone stoneBid27,lone stoneBid23,lone stoneBid24])]
theorem strip67at21332 : Strip 6 14 21332000000000000 65000000000000000 :=
  Strip.prove (x:=21332000000000000) (d:=2596) (I:=rally67at21332) (Spectrum.ready6_14_21332_184_77) (by decide)
    logTag67Pass (by decide +kernel)

def rally68at21623 : Offers 7 14 21623000000000000 := book [
  (11,[lone stoneBid75,lone stoneBid44,lone stoneBid44,lone stoneBid45]),
  (6,[lone stoneBid72,lone stoneBid47,lone stoneBid47,lone stoneBid47,lone stoneBid47,lone stoneBid47,lone stoneBid44,lone stoneBid44,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45]),
  (2,[lone stoneBid50,lone stoneBid50,lone stoneBid52,lone stoneBid53,lone stoneBid54,lone stoneBid34,lone stoneBid34,lone stoneBid28,lone stoneBid28,lone stoneBid28,lone stoneBid29,lone stoneBid30,lone stoneBid31,lone stoneBid31,lone stoneBid31]),
  (2,[lone stoneBid33,lone stoneBid33,lone stoneBid33,lone stoneBid26,lone stoneBid27,lone stoneBid23,lone stoneBid24])]
theorem strip68at21623 : Strip 7 14 21623000000000000 65000000000000000 :=
  Strip.prove (x:=21623000000000000) (d:=2596) (I:=rally68at21623) (Spectrum.ready7_14_21623_184_77) (by decide)
    logTag68Pass (by decide +kernel)

def rally69at21914 : Offers 8 14 21914000000000000 := book [
  (11,[lone stoneBid44,lone stoneBid44,lone stoneBid45,lone stoneBid45]),
  (6,[lone stoneBid47,lone stoneBid47,lone stoneBid47,lone stoneBid47,lone stoneBid47,lone stoneBid44,lone stoneBid44,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45]),
  (2,[lone stoneBid69,lone stoneBid52,lone stoneBid53,lone stoneBid54,lone stoneBid34,lone stoneBid34,lone stoneBid28,lone stoneBid28,lone stoneBid28,lone stoneBid29,lone stoneBid30,lone stoneBid31,lone stoneBid31,lone stoneBid31]),
  (2,[lone stoneBid38,lone stoneBid33,lone stoneBid26,lone stoneBid27,lone stoneBid23,lone stoneBid24,lone stoneBid17])]
theorem strip69at21914 : Strip 8 14 21914000000000000 65000000000000000 :=
  Strip.prove (x:=21914000000000000) (d:=2596) (I:=rally69at21914) (Spectrum.ready8_14_21914_184_77) (by decide)
    logTag69Pass (by decide +kernel)

def rally70at22205 : Offers 9 14 22205000000000000 := book [
  (11,[lone stoneBid76,lone stoneBid45,lone stoneBid45,lone stoneBid45]),
  (6,[lone stoneBid47,lone stoneBid73,lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid44,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45]),
  (2,[lone stoneBid52,lone stoneBid53,lone stoneBid54,lone stoneBid34,lone stoneBid34,lone stoneBid28,lone stoneBid28,lone stoneBid28,lone stoneBid29,lone stoneBid30,lone stoneBid31,lone stoneBid31,lone stoneBid31]),
  (2,[lone stoneBid39,lone stoneBid26,lone stoneBid27,lone stoneBid23,lone stoneBid24,lone stoneBid17])]
theorem strip70at22205 : Strip 9 14 22205000000000000 65000000000000000 :=
  Strip.prove (x:=22205000000000000) (d:=2596) (I:=rally70at22205) (Spectrum.ready9_14_22205_184_77) (by decide)
    logTag70Pass (by decide +kernel)

def rally71at22496 : Offers 10 14 22496000000000000 := book [
  (11,[lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45]),
  (6,[lone stoneBid73,lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45]),
  (2,[lone stoneBid53,lone stoneBid54,lone stoneBid34,lone stoneBid34,lone stoneBid28,lone stoneBid28,lone stoneBid28,lone stoneBid29,lone stoneBid30,lone stoneBid31,lone stoneBid31,lone stoneBid31,lone stoneBid31]),
  (2,[lone stoneBid26,lone stoneBid27,lone stoneBid23,lone stoneBid24,lone stoneBid17,lone stoneBid17])]
theorem strip71at22496 : Strip 10 14 22496000000000000 65000000000000000 :=
  Strip.prove (x:=22496000000000000) (d:=2596) (I:=rally71at22496) (Spectrum.ready10_14_22496_184_77) (by decide)
    logTag71Pass (by decide +kernel)

def rally72at22787 : Offers 11 14 22787000000000000 := book [
  (11,[lone ash40,lone ash40,lone ash40,lone ash40]),
  (6,[lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45]),
  (2,[lone stoneBid54,lone stoneBid34,lone stoneBid34,lone stoneBid28,lone stoneBid28,lone stoneBid28,lone stoneBid29,lone stoneBid30,lone stoneBid31,lone stoneBid31,lone stoneBid31,lone stoneBid31]),
  (2,[lone stoneBid27,lone stoneBid23,lone stoneBid24,lone stoneBid17,lone stoneBid17])]
theorem strip72at22787 : Strip 11 14 22787000000000000 65000000000000000 :=
  Strip.prove (x:=22787000000000000) (d:=2596) (I:=rally72at22787) (Spectrum.ready11_14_22787_184_77) (by decide)
    logTag72Pass (by decide +kernel)

def rally73at23078 : Offers 12 14 23078000000000000 := book [
  (11,[lone ash40,lone ash40,lone ash40,lone ash40]),
  (6,[lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45]),
  (2,[lone stoneBid34,lone stoneBid34,lone stoneBid28,lone stoneBid28,lone stoneBid28,lone stoneBid29,lone stoneBid30,lone stoneBid31,lone stoneBid31,lone stoneBid31,lone stoneBid31,lone stoneBid31]),
  (2,[lone stoneBid23,lone stoneBid24,lone stoneBid17,lone stoneBid17])]
theorem strip73at23078 : Strip 12 14 23078000000000000 65000000000000000 :=
  Strip.prove (x:=23078000000000000) (d:=2596) (I:=rally73at23078) (Spectrum.ready12_14_23078_184_77) (by decide)
    logTag73Pass (by decide +kernel)

def rally74at23369 : Offers 13 14 23369000000000000 := book [
  (11,[lone ash40,lone ash40,lone ash40,lone ash40]),
  (6,[lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45]),
  (2,[lone stoneBid55,lone stoneBid28,lone stoneBid28,lone stoneBid28,lone stoneBid29,lone stoneBid30,lone stoneBid31,lone stoneBid31,lone stoneBid31,lone stoneBid31,lone stoneBid31]),
  (2,[lone stoneBid24,lone stoneBid17,lone stoneBid17,lone stoneBid18])]
theorem strip74at23369 : Strip 13 14 23369000000000000 65000000000000000 :=
  Strip.prove (x:=23369000000000000) (d:=2596) (I:=rally74at23369) (Spectrum.ready13_14_23369_184_77) (by decide)
    logTag74Pass (by decide +kernel)

def rally75at23660 : Offers 14 14 23660000000000000 := book [
  (11,[lone ash40,lone ash40,lone ash40,lone ash12]),
  (6,[lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45]),
  (2,[lone stoneBid28,lone stoneBid28,lone stoneBid28,lone stoneBid29,lone stoneBid30,lone stoneBid31,lone stoneBid31,lone stoneBid31,lone stoneBid31,lone stoneBid31]),
  (2,[lone stoneBid17,lone stoneBid17,lone stoneBid18])]
theorem strip75at23660 : Strip 14 14 23660000000000000 65000000000000000 :=
  Strip.prove (x:=23660000000000000) (d:=2596) (I:=rally75at23660) (Spectrum.ready14_14_23660_184_77) (by decide)
    logTag75Pass (by decide +kernel)

def rally76at23951 : Offers 15 14 23951000000000000 := book [
  (11,[lone ash40,lone ash40,lone ash12,lone ash12]),
  (6,[lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45]),
  (2,[lone stoneBid35,lone stoneBid28,lone stoneBid29,lone stoneBid30,lone stoneBid31,lone stoneBid31,lone stoneBid31,lone stoneBid31,lone stoneBid31,lone stoneBid31]),
  (2,[lone stoneBid35,lone stoneBid18])]
theorem strip76at23951 : Strip 15 14 23951000000000000 65000000000000000 :=
  Strip.prove (x:=23951000000000000) (d:=2596) (I:=rally76at23951) (Spectrum.ready15_14_23951_184_77) (by decide)
    logTag76Pass (by decide +kernel)

def rally77at24242 : Offers 16 14 24242000000000000 := book [
  (11,[lone ash40,lone ash12,lone ash12,lone elm24]),
  (6,[lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45]),
  (2,[lone stoneBid40,lone stoneBid29,lone stoneBid30,lone stoneBid31,lone stoneBid31,lone stoneBid31,lone stoneBid31,lone stoneBid31,lone stoneBid31]),
  (2,[lone stoneBid18,lone stoneBid19])]
theorem strip77at24242 : Strip 16 14 24242000000000000 65000000000000000 :=
  Strip.prove (x:=24242000000000000) (d:=2596) (I:=rally77at24242) (Spectrum.ready16_14_24242_184_77) (by decide)
    logTag77Pass (by decide +kernel)

def rally78at24533 : Offers 17 14 24533000000000000 := book [
  (11,[lone ash12,lone ash12,lone ash12,lone elm24]),
  (6,[lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45]),
  (2,[lone stoneBid29,lone stoneBid30,lone stoneBid31,lone stoneBid31,lone stoneBid31,lone stoneBid31,lone stoneBid31,lone stoneBid31]),
  (2,[lone stoneBid19])]
theorem strip78at24533 : Strip 17 14 24533000000000000 65000000000000000 :=
  Strip.prove (x:=24533000000000000) (d:=2596) (I:=rally78at24533) (Spectrum.ready17_14_24533_184_77) (by decide)
    logTag78Pass (by decide +kernel)

def rally79at24824 : Offers 18 14 24824000000000000 := book [
  (11,[lone ash12,lone ash12,lone ash12,lone elm24]),
  (6,[lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45]),
  (2,[lone stoneBid30,lone stoneBid31,lone stoneBid31,lone stoneBid31,lone stoneBid31,lone stoneBid31,lone stoneBid31,lone stoneBid31]),
  (2,[lone stoneBid20])]
theorem strip79at24824 : Strip 18 14 24824000000000000 65000000000000000 :=
  Strip.prove (x:=24824000000000000) (d:=2596) (I:=rally79at24824) (Spectrum.ready18_14_24824_184_77) (by decide)
    logTag79Pass (by decide +kernel)
end Pine71.Credits
end PartP16FenceHill4

section PartP16FenceHill6
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 35000000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Tests Raw Layers

def rally96at29190 : Offers 35 14 29190000000000000 := book [
  (11,[lone stoneBid103,lone stoneBid103,lone stoneBid116,lone stoneBid116]),
  (6,[lone stoneBid100,lone stoneBid103,lone stoneBid103,lone stoneBid107,lone stoneBid107,lone stoneBid112,lone stoneBid112,lone stoneBid116,lone stoneBid116,lone stoneBid116]),
  (2,[lone stoneBid95,lone stoneBid97,lone stoneBid62,lone stoneBid62,lone stoneBid62,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63]),
  (2,[lone stoneBid95,lone stoneBid97,lone stoneBid62,lone stoneBid62])]
theorem strip96at29190 : Strip 35 14 29190000000000000 65000000000000000 :=
  Strip.prove (x:=29190000000000000) (d:=2596) (I:=rally96at29190) (Spectrum.ready35_14_29190_184_77) (by decide)
    logTag96Pass (by decide +kernel)

def rally97at29190 : Offers 36 14 29190000000000000 := book [
  (11,[lone stoneBid103,lone stoneBid116,lone stoneBid116,lone stoneBid116]),
  (6,[lone stoneBid100,lone stoneBid103,lone stoneBid107,lone stoneBid107,lone stoneBid112,lone stoneBid112,lone stoneBid116,lone stoneBid116,lone stoneBid116,lone stoneBid120,lone stoneBid120]),
  (2,[lone stoneBid97,lone stoneBid62,lone stoneBid62,lone stoneBid62,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63]),
  (2,[lone stoneBid97,lone stoneBid62,lone stoneBid62,lone stoneBid62,lone stoneBid64])]
theorem strip97at29190 : Strip 36 14 29190000000000000 65000000000000000 :=
  Strip.prove (x:=29190000000000000) (d:=2596) (I:=rally97at29190) (Spectrum.ready36_14_29190_184_77) (by decide)
    logTag97Pass (by decide +kernel)

def rally98at29190 : Offers 37 14 29190000000000000 := book [
  (11,[lone stoneBid116,lone stoneBid116,lone stoneBid116,lone stoneBid120]),
  (6,[lone stoneBid100,lone stoneBid107,lone stoneBid107,lone stoneBid112,lone stoneBid112,lone stoneBid116,lone stoneBid116,lone stoneBid116,lone stoneBid120,lone stoneBid120,lone stoneBid121]),
  (2,[lone stoneBid62,lone stoneBid62,lone stoneBid62,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63]),
  (2,[lone stoneBid128,lone stoneBid62,lone stoneBid62,lone stoneBid64,lone stoneBid64,lone stoneBid64])]
theorem strip98at29190 : Strip 37 14 29190000000000000 65000000000000000 :=
  Strip.prove (x:=29190000000000000) (d:=2596) (I:=rally98at29190) (Spectrum.ready37_14_29190_184_77) (by decide)
    logTag98Pass (by decide +kernel)

def rally99at29190 : Offers 38 14 29190000000000000 := book [
  (11,[lone stoneBid116,lone stoneBid116,lone stoneBid120,lone stoneBid120]),
  (6,[lone stoneBid107,lone stoneBid107,lone stoneBid107,lone stoneBid112,lone stoneBid116,lone stoneBid116,lone stoneBid116,lone stoneBid120,lone stoneBid120,lone stoneBid121,lone stoneBid121]),
  (2,[lone stoneBid65,lone stoneBid65,lone stoneBid62,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63]),
  (2,[lone stoneBid101,lone stoneBid65,lone stoneBid64,lone stoneBid64,lone stoneBid64,lone stoneBid64])]
theorem strip99at29190 : Strip 38 14 29190000000000000 65000000000000000 :=
  Strip.prove (x:=29190000000000000) (d:=2596) (I:=rally99at29190) (Spectrum.ready38_14_29190_184_77) (by decide)
    logTag99Pass (by decide +kernel)

def rally100at29190 : Offers 39 14 29190000000000000 := book [
  (11,[lone stoneBid116,lone stoneBid120,lone stoneBid120,lone stoneBid120]),
  (6,[lone stoneBid107,lone stoneBid107,lone stoneBid107,lone stoneBid116,lone stoneBid116,lone stoneBid116,lone stoneBid120,lone stoneBid120,lone stoneBid121,lone stoneBid121,lone stoneBid121,lone stoneBid122]),
  (2,[lone stoneBid123,lone stoneBid123,lone stoneBid65,lone stoneBid62,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63]),
  (2,[lone stoneBid129,lone stoneBid64,lone stoneBid64,lone stoneBid64,lone stoneBid64,lone stoneBid64,lone stoneBid64])]
theorem strip100at29190 : Strip 39 14 29190000000000000 65000000000000000 :=
  Strip.prove (x:=29190000000000000) (d:=2596) (I:=rally100at29190) (Spectrum.ready39_14_29190_184_77) (by decide)
    logTag100Pass (by decide +kernel)

def rally101at29190 : Offers 40 14 29190000000000000 := book [
  (11,[lone stoneBid120,lone stoneBid120,lone stoneBid120,lone stoneBid120]),
  (6,[lone stoneBid107,lone stoneBid107,lone stoneBid107,lone stoneBid116,lone stoneBid116,lone stoneBid120,lone stoneBid120,lone stoneBid120,lone stoneBid120,lone stoneBid120,lone stoneBid122,lone stoneBid122]),
  (2,[lone stoneBid124,lone stoneBid124,lone stoneBid123,lone stoneBid65,lone stoneBid62,lone stoneBid62,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63]),
  (2,[lone stoneBid64,lone stoneBid64,lone stoneBid64,lone stoneBid64,lone stoneBid64,lone stoneBid64,lone stoneBid64]),
  (3,[lone stoneBid64])]
theorem strip101at29190 : Strip 40 14 29190000000000000 65000000000000000 :=
  Strip.prove (x:=29190000000000000) (d:=2596) (I:=rally101at29190) (Spectrum.ready40_14_29190_184_77) (by decide)
    logTag101Pass (by decide +kernel)

def rally102at29190 : Offers 41 14 29190000000000000 := book [
  (11,[lone stoneBid120,lone stoneBid120,lone stoneBid120,lone stoneBid120]),
  (6,[lone stoneBid107,lone stoneBid107,lone stoneBid107,lone stoneBid107,lone stoneBid120,lone stoneBid120,lone stoneBid120,lone stoneBid120,lone stoneBid120,lone stoneBid122,lone stoneBid122,lone stoneBid122]),
  (2,[lone stoneBid126,lone stoneBid126,lone stoneBid124,lone stoneBid123,lone stoneBid65,lone stoneBid65,lone stoneBid62,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63]),
  (2,[lone stoneBid126,lone stoneBid126,lone stoneBid64,lone stoneBid64,lone stoneBid64,lone stoneBid64,lone stoneBid64,lone stoneBid64]),
  (3,[lone stoneBid126,lone stoneBid64])]
theorem strip102at29190 : Strip 41 14 29190000000000000 65000000000000000 :=
  Strip.prove (x:=29190000000000000) (d:=2596) (I:=rally102at29190) (Spectrum.ready41_14_29190_184_77) (by decide)
    logTag102Pass (by decide +kernel)

def rally103at29190 : Offers 42 14 29190000000000000 := book [
  (11,[lone stoneBid120,lone stoneBid120,lone stoneBid120,lone stoneBid120]),
  (6,[lone stoneBid125,lone stoneBid125,lone stoneBid107,lone stoneBid120,lone stoneBid120,lone stoneBid120,lone stoneBid120,lone stoneBid120,lone stoneBid120,lone stoneBid120,lone stoneBid120,lone stoneBid120]),
  (2,[lone stoneBid127,lone stoneBid127,lone stoneBid126,lone stoneBid124,lone stoneBid123,lone stoneBid123,lone stoneBid65,lone stoneBid66,lone stoneBid62,lone stoneBid63,lone stoneBid63,lone stoneBid63,lone stoneBid63]),
  (2,[lone stoneBid127,lone stoneBid127,lone stoneBid126,lone stoneBid64,lone stoneBid64,lone stoneBid64,lone stoneBid64,lone stoneBid64]),
  (3,[lone stoneBid127,lone stoneBid126])]
theorem strip103at29190 : Strip 42 14 29190000000000000 65000000000000000 :=
  Strip.prove (x:=29190000000000000) (d:=2596) (I:=rally103at29190) (Spectrum.ready42_14_29190_184_77) (by decide)
    logTag103Pass (by decide +kernel)

def rally104at65000 : Offers 5 13 65000000000000000 := book [
  (5,[lone ash3,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone ash52,lone ash52,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash3,lone ash3,lone ash3,lone ash3,lone elm35,lone elm35,lone elm35,duo elm35 stoneBid12,lone elm18,lone elm18,duo elm18 stoneBid12,⟨[elm18,stoneBid12,stoneBid7],none⟩]),
  (2,[duo ash3 stoneBid9,duo ash3 stoneBid10,lone stoneBid11,duo stoneBid51 stoneBid11])]
theorem strip104at65000 : Strip 5 13 65000000000000000 211000000000000000 :=
  Strip.prove (x:=65000000000000000) (d:=817) (I:=rally104at65000) (Spectrum.ready5_13_65000_158_66) (by decide)
    logTag104Pass (by decide +kernel)

def rally105at65000 : Offers 6 13 65000000000000000 := book [
  (5,[lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone ash52,lone ash52,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash3,lone ash3,lone ash3,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone elm18,lone elm18,duo elm18 stoneBid12]),
  (2,[duo ash3 stoneBid10,duo ash3 stoneBid11,lone stoneBid51])]
theorem strip105at65000 : Strip 6 13 65000000000000000 211000000000000000 :=
  Strip.prove (x:=65000000000000000) (d:=817) (I:=rally105at65000) (Spectrum.ready6_13_65000_158_66) (by decide)
    logTag105Pass (by decide +kernel)

def rally106at65000 : Offers 9 13 65000000000000000 := book [
  (4,[lone elm74,lone elm74,lone ash11,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (2,[lone elm74,lone elm74,lone elm74,lone elm74,lone ash11,lone stoneBid42,duo stoneBid42 stoneBid16,duo stoneBid42 stoneBid16,duo stoneBid42 stoneBid15]),
  (2,[duo stoneBid51 stoneBid21])]
theorem strip106at65000 : Strip 9 13 65000000000000000 211000000000000000 :=
  Strip.prove (x:=20806000000000000) (d:=700) (I:=rally106at65000) (Spectrum.ready9_13_20806_184_77) (by decide)
    logTag106Pass (by decide +kernel)

def rally107at65000 : Offers 25 13 65000000000000000 := book [
  (4,[duo stoneBid42 stoneBid13,lone stoneBid14])]
theorem strip107at65000 : Strip 25 13 65000000000000000 233000000000000000 :=
  Strip.prove (x:=65000000000000000) (d:=483) (I:=rally107at65000) (Spectrum.ready25_13_65000_158_66) (by decide)
    logTag107Pass (by decide +kernel)

def rally108at65000 : Offers 32 13 65000000000000000 := book [
  ]
theorem strip108at65000 : Strip 32 13 65000000000000000 226000000000000000 :=
  Strip.prove (x:=65000000000000000) (d:=589) (I:=rally108at65000) (Spectrum.ready32_13_65000_158_66) (by decide)
    logTag108Pass (by decide +kernel)

def rally109at226000 : Offers 32 13 226000000000000000 := book [
  ]
theorem strip109at226000 : Strip 32 13 226000000000000000 256000000000000000 :=
  Strip.prove (x:=226000000000000000) (d:=203) (I:=rally109at226000) (Spectrum.ready32_13_226000_105_44) (by decide)
    logTag109Pass (by decide +kernel)

def rally110at65000 : Offers 28 14 65000000000000000 := book [
  ]
theorem strip110at65000 : Strip 28 14 65000000000000000 226000000000000000 :=
  Strip.prove (x:=27734000000000000) (d:=505) (I:=rally110at65000) (Spectrum.ready28_14_27734_184_77) (by decide)
    logTag110Pass (by decide +kernel)

def rally111at226000 : Offers 28 14 226000000000000000 := book [
  ]
theorem strip111at226000 : Strip 28 14 226000000000000000 258000000000000000 :=
  Strip.prove (x:=226000000000000000) (d:=187) (I:=rally111at226000) (Spectrum.ready28_14_226000_87_37) (by decide)
    logTag111Pass (by decide +kernel)
end Pine71.Credits
end PartP16FenceHill6

section PartP16FenceHill8
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 35000000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Tests Raw Layers

def rally128at65000 : Offers 12 13 65000000000000000 := book [
  (4,[lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (2,[lone elm74,lone ash11,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42])]
theorem strip128at65000 : Strip 12 13 65000000000000000 211000000000000000 :=
  Strip.prove (x:=21679000000000000) (d:=700) (I:=rally128at65000) (Spectrum.ready12_13_21679_184_77) (by decide)
    logTag128Pass (by decide +kernel)

def rally129at65000 : Offers 12 14 65000000000000000 := book [
  (6,[lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42])]
theorem strip129at65000 : Strip 12 14 65000000000000000 175000000000000000 :=
  Strip.prove (x:=23078000000000000) (d:=1168) (I:=rally129at65000) (Spectrum.ready12_14_23078_184_77) (by decide)
    logTag129Pass (by decide +kernel)

def rally130at65000 : Offers 13 13 65000000000000000 := book [
  (4,[lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (2,[lone ash11,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42])]
theorem strip130at65000 : Strip 13 13 65000000000000000 211000000000000000 :=
  Strip.prove (x:=21970000000000000) (d:=700) (I:=rally130at65000) (Spectrum.ready13_13_21970_184_77) (by decide)
    logTag130Pass (by decide +kernel)

def rally131at65000 : Offers 13 14 65000000000000000 := book [
  (8,[lone stoneBid42,lone stoneBid42])]
theorem strip131at65000 : Strip 13 14 65000000000000000 135000000000000000 :=
  Strip.prove (x:=23369000000000000) (d:=1687) (I:=rally131at65000) (Spectrum.ready13_14_23369_184_77) (by decide)
    logTag131Pass (by decide +kernel)

def rally132at65000 : Offers 14 13 65000000000000000 := book [
  (4,[lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (2,[lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42])]
theorem strip132at65000 : Strip 14 13 65000000000000000 211000000000000000 :=
  Strip.prove (x:=22261000000000000) (d:=700) (I:=rally132at65000) (Spectrum.ready14_13_22261_184_77) (by decide)
    logTag132Pass (by decide +kernel)

def rally133at65000 : Offers 14 14 65000000000000000 := book [
  (8,[lone stoneBid42])]
theorem strip133at65000 : Strip 14 14 65000000000000000 135000000000000000 :=
  Strip.prove (x:=23660000000000000) (d:=1687) (I:=rally133at65000) (Spectrum.ready14_14_23660_184_77) (by decide)
    logTag133Pass (by decide +kernel)

def rally134at65000 : Offers 15 13 65000000000000000 := book [
  (4,[lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (2,[lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42])]
theorem strip134at65000 : Strip 15 13 65000000000000000 211000000000000000 :=
  Strip.prove (x:=22552000000000000) (d:=700) (I:=rally134at65000) (Spectrum.ready15_13_22552_184_77) (by decide)
    logTag134Pass (by decide +kernel)

def rally135at65000 : Offers 15 14 65000000000000000 := book [
  ]
theorem strip135at65000 : Strip 15 14 65000000000000000 135000000000000000 :=
  Strip.prove (x:=23951000000000000) (d:=1687) (I:=rally135at65000) (Spectrum.ready15_14_23951_184_77) (by decide)
    logTag135Pass (by decide +kernel)

def rally136at65000 : Offers 16 13 65000000000000000 := book [
  (4,[lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (2,[lone stoneBid42,lone stoneBid42,lone stoneBid42])]
theorem strip136at65000 : Strip 16 13 65000000000000000 211000000000000000 :=
  Strip.prove (x:=22843000000000000) (d:=700) (I:=rally136at65000) (Spectrum.ready16_13_22843_184_77) (by decide)
    logTag136Pass (by decide +kernel)

def rally137at65000 : Offers 16 14 65000000000000000 := book [
  (3,[lone stoneBid0,lone stoneBid1,lone stoneBid2,lone stoneBid3,lone stoneBid4])]
theorem strip137at65000 : Strip 16 14 65000000000000000 245000000000000000 :=
  Strip.prove (x:=65000000000000000) (d:=362) (I:=rally137at65000) (Spectrum.ready16_14_65000_130_55) (by decide)
    logTag137Pass (by decide +kernel)

def rally138at65000 : Offers 17 13 65000000000000000 := book [
  (4,[lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (2,[lone stoneBid42,lone stoneBid42])]
theorem strip138at65000 : Strip 17 13 65000000000000000 211000000000000000 :=
  Strip.prove (x:=23134000000000000) (d:=700) (I:=rally138at65000) (Spectrum.ready17_13_23134_184_77) (by decide)
    logTag138Pass (by decide +kernel)

def rally139at65000 : Offers 17 14 65000000000000000 := book [
  (3,[lone stoneBid1,lone stoneBid2,lone stoneBid3,lone stoneBid4])]
theorem strip139at65000 : Strip 17 14 65000000000000000 245000000000000000 :=
  Strip.prove (x:=65000000000000000) (d:=362) (I:=rally139at65000) (Spectrum.ready17_14_65000_130_55) (by decide)
    logTag139Pass (by decide +kernel)

def rally140at65000 : Offers 18 13 65000000000000000 := book [
  (4,[lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (2,[lone stoneBid42])]
theorem strip140at65000 : Strip 18 13 65000000000000000 211000000000000000 :=
  Strip.prove (x:=23425000000000000) (d:=700) (I:=rally140at65000) (Spectrum.ready18_13_23425_184_77) (by decide)
    logTag140Pass (by decide +kernel)

def rally141at65000 : Offers 18 14 65000000000000000 := book [
  (3,[lone stoneBid2,lone stoneBid3,lone stoneBid4])]
theorem strip141at65000 : Strip 18 14 65000000000000000 245000000000000000 :=
  Strip.prove (x:=65000000000000000) (d:=362) (I:=rally141at65000) (Spectrum.ready18_14_65000_130_55) (by decide)
    logTag141Pass (by decide +kernel)

def rally142at65000 : Offers 19 13 65000000000000000 := book [
  (4,[lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42]),
  (2,[lone stoneBid42])]
theorem strip142at65000 : Strip 19 13 65000000000000000 211000000000000000 :=
  Strip.prove (x:=23716000000000000) (d:=700) (I:=rally142at65000) (Spectrum.ready19_13_23716_184_77) (by decide)
    logTag142Pass (by decide +kernel)

def rally143at65000 : Offers 19 14 65000000000000000 := book [
  (3,[lone stoneBid3,lone stoneBid4])]
theorem strip143at65000 : Strip 19 14 65000000000000000 245000000000000000 :=
  Strip.prove (x:=65000000000000000) (d:=362) (I:=rally143at65000) (Spectrum.ready19_14_65000_130_55) (by decide)
    logTag143Pass (by decide +kernel)
end Pine71.Credits
end PartP16FenceHill8

section PartP16FenceHill9
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 35000000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Tests Raw Layers

def rally144at65000 : Offers 20 13 65000000000000000 := book [
  (4,[lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42])]
theorem strip144at65000 : Strip 20 13 65000000000000000 211000000000000000 :=
  Strip.prove (x:=24007000000000000) (d:=700) (I:=rally144at65000) (Spectrum.ready20_13_24007_184_77) (by decide)
    logTag144Pass (by decide +kernel)

def rally145at65000 : Offers 20 14 65000000000000000 := book [
  (3,[lone stoneBid4,lone stoneBid5])]
theorem strip145at65000 : Strip 20 14 65000000000000000 245000000000000000 :=
  Strip.prove (x:=65000000000000000) (d:=362) (I:=rally145at65000) (Spectrum.ready20_14_65000_130_55) (by decide)
    logTag145Pass (by decide +kernel)

def rally146at65000 : Offers 21 13 65000000000000000 := book [
  (4,[lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42])]
theorem strip146at65000 : Strip 21 13 65000000000000000 211000000000000000 :=
  Strip.prove (x:=24298000000000000) (d:=700) (I:=rally146at65000) (Spectrum.ready21_13_24298_184_77) (by decide)
    logTag146Pass (by decide +kernel)

def rally147at65000 : Offers 22 13 65000000000000000 := book [
  (4,[lone stoneBid42,lone stoneBid42,lone stoneBid42,lone stoneBid42])]
theorem strip147at65000 : Strip 22 13 65000000000000000 211000000000000000 :=
  Strip.prove (x:=24589000000000000) (d:=700) (I:=rally147at65000) (Spectrum.ready22_13_24589_184_77) (by decide)
    logTag147Pass (by decide +kernel)

def rally148at65000 : Offers 22 14 65000000000000000 := book [
  (3,[lone stoneBid6])]
theorem strip148at65000 : Strip 22 14 65000000000000000 245000000000000000 :=
  Strip.prove (x:=65000000000000000) (d:=362) (I:=rally148at65000) (Spectrum.ready22_14_65000_130_55) (by decide)
    logTag148Pass (by decide +kernel)

def rally149at65000 : Offers 23 13 65000000000000000 := book [
  (4,[lone stoneBid42,lone stoneBid42,lone stoneBid42])]
theorem strip149at65000 : Strip 23 13 65000000000000000 211000000000000000 :=
  Strip.prove (x:=24880000000000000) (d:=700) (I:=rally149at65000) (Spectrum.ready23_13_24880_184_77) (by decide)
    logTag149Pass (by decide +kernel)

def rally150at65000 : Offers 23 14 65000000000000000 := book [
  ]
theorem strip150at65000 : Strip 23 14 65000000000000000 245000000000000000 :=
  Strip.prove (x:=65000000000000000) (d:=362) (I:=rally150at65000) (Spectrum.ready23_14_65000_130_55) (by decide)
    logTag150Pass (by decide +kernel)

def rally151at65000 : Offers 24 13 65000000000000000 := book [
  (4,[duo stoneBid42 stoneBid8,lone stoneBid8,lone stoneBid8])]
theorem strip151at65000 : Strip 24 13 65000000000000000 233000000000000000 :=
  Strip.prove (x:=65000000000000000) (d:=483) (I:=rally151at65000) (Spectrum.ready24_13_65000_158_66) (by decide)
    logTag151Pass (by decide +kernel)

def rally152at65000 : Offers 24 14 65000000000000000 := book [
  ]
theorem strip152at65000 : Strip 24 14 65000000000000000 245000000000000000 :=
  Strip.prove (x:=65000000000000000) (d:=362) (I:=rally152at65000) (Spectrum.ready24_14_65000_130_55) (by decide)
    logTag152Pass (by decide +kernel)

def rally153at65000 : Offers 25 14 65000000000000000 := book [
  ]
theorem strip153at65000 : Strip 25 14 65000000000000000 245000000000000000 :=
  Strip.prove (x:=65000000000000000) (d:=362) (I:=rally153at65000) (Spectrum.ready25_14_65000_130_55) (by decide)
    logTag153Pass (by decide +kernel)

def rally154at65000 : Offers 26 13 65000000000000000 := book [
  (4,[lone stoneBid14,lone stoneBid14])]
theorem strip154at65000 : Strip 26 13 65000000000000000 233000000000000000 :=
  Strip.prove (x:=65000000000000000) (d:=483) (I:=rally154at65000) (Spectrum.ready26_13_65000_158_66) (by decide)
    logTag154Pass (by decide +kernel)

def rally155at65000 : Offers 26 14 65000000000000000 := book [
  ]
theorem strip155at65000 : Strip 26 14 65000000000000000 245000000000000000 :=
  Strip.prove (x:=65000000000000000) (d:=362) (I:=rally155at65000) (Spectrum.ready26_14_65000_130_55) (by decide)
    logTag155Pass (by decide +kernel)

def rally156at65000 : Offers 27 13 65000000000000000 := book [
  (3,[lone elm49,lone elm49])]
theorem strip156at65000 : Strip 27 13 65000000000000000 249000000000000000 :=
  Strip.prove (x:=65000000000000000) (d:=362) (I:=rally156at65000) (Spectrum.ready27_13_65000_105_44) (by decide)
    logTag156Pass (by decide +kernel)

def rally157at65000 : Offers 27 14 65000000000000000 := book [
  ]
theorem strip157at65000 : Strip 27 14 65000000000000000 226000000000000000 :=
  Strip.prove (x:=27443000000000000) (d:=505) (I:=rally157at65000) (Spectrum.ready27_14_27443_184_77) (by decide)
    logTag157Pass (by decide +kernel)

def rally158at226000 : Offers 27 14 226000000000000000 := book [
  ]
theorem strip158at226000 : Strip 27 14 226000000000000000 258000000000000000 :=
  Strip.prove (x:=226000000000000000) (d:=187) (I:=rally158at226000) (Spectrum.ready27_14_226000_87_37) (by decide)
    logTag158Pass (by decide +kernel)

def rally159at65000 : Offers 28 13 65000000000000000 := book [
  (3,[lone elm49,lone elm49])]
theorem strip159at65000 : Strip 28 13 65000000000000000 249000000000000000 :=
  Strip.prove (x:=65000000000000000) (d:=362) (I:=rally159at65000) (Spectrum.ready28_13_65000_105_44) (by decide)
    logTag159Pass (by decide +kernel)
end Pine71.Credits
end PartP16FenceHill9

section PartP16FenceHill5
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 35000000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Tests Raw Layers

def rally80at25115 : Offers 19 14 25115000000000000 := book [
  (11,[lone ash12,lone ash12,lone ash12,lone elm24]),
  (6,[lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid75,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45]),
  (2,[lone stoneBid31,lone stoneBid31,lone stoneBid31,lone stoneBid31,lone stoneBid31,lone stoneBid31,lone stoneBid31])]
theorem strip80at25115 : Strip 19 14 25115000000000000 65000000000000000 :=
  Strip.prove (x:=25115000000000000) (d:=2596) (I:=rally80at25115) (Spectrum.ready19_14_25115_184_77) (by decide)
    logTag80Pass (by decide +kernel)

def rally81at25406 : Offers 20 14 25406000000000000 := book [
  (11,[lone ash12,lone ash12,lone ash12,lone elm24]),
  (6,[lone stoneBid75,lone stoneBid75,lone stoneBid75,lone ash12,lone ash12,lone stoneBid45,lone stoneBid45,lone stoneBid45,lone stoneBid45]),
  (2,[lone ash40,lone stoneBid31,lone stoneBid31,lone stoneBid31,lone stoneBid31,lone stoneBid31])]
theorem strip81at25406 : Strip 20 14 25406000000000000 65000000000000000 :=
  Strip.prove (x:=25406000000000000) (d:=2596) (I:=rally81at25406) (Spectrum.ready20_14_25406_184_77) (by decide)
    logTag81Pass (by decide +kernel)

def rally82at25697 : Offers 21 14 25697000000000000 := book [
  (11,[lone ash12,lone ash12,lone ash12,lone stoneBid88]),
  (6,[lone ash40,lone ash12,lone ash12,lone ash12,lone stoneBid83,lone stoneBid83,lone stoneBid83,lone stoneBid86,lone elm24]),
  (2,[lone ash40,lone stoneBid41,lone stoneBid31,lone stoneBid31,lone stoneBid31,lone stoneBid31,lone stoneBid31])]
theorem strip82at25697 : Strip 21 14 25697000000000000 65000000000000000 :=
  Strip.prove (x:=25697000000000000) (d:=2596) (I:=rally82at25697) (Spectrum.ready21_14_25697_184_77) (by decide)
    logTag82Pass (by decide +kernel)

def rally83at25988 : Offers 22 14 25988000000000000 := book [
  (11,[lone ash12,lone ash12,lone stoneBid88,lone stoneBid88]),
  (6,[lone ash12,lone ash12,lone ash12,lone stoneBid83,lone stoneBid83,lone stoneBid83,lone stoneBid86,lone stoneBid88,lone elm52]),
  (2,[lone stoneBid41,lone stoneBid41,lone stoneBid41,lone stoneBid31,lone stoneBid31,lone stoneBid31,lone stoneBid31])]
theorem strip83at25988 : Strip 22 14 25988000000000000 65000000000000000 :=
  Strip.prove (x:=25988000000000000) (d:=2596) (I:=rally83at25988) (Spectrum.ready22_14_25988_184_77) (by decide)
    logTag83Pass (by decide +kernel)

def rally84at26279 : Offers 23 14 26279000000000000 := book [
  (11,[lone ash12,lone stoneBid88,lone stoneBid88,lone stoneBid93]),
  (6,[lone ash12,lone ash12,lone stoneBid83,lone stoneBid83,lone stoneBid83,lone stoneBid86,lone stoneBid88,lone stoneBid88,lone elm52]),
  (2,[lone stoneBid56,lone stoneBid41,lone stoneBid41,lone stoneBid41,lone stoneBid31,lone stoneBid31,lone stoneBid31]),
  (2,[lone stoneBid25])]
theorem strip84at26279 : Strip 23 14 26279000000000000 65000000000000000 :=
  Strip.prove (x:=26279000000000000) (d:=2596) (I:=rally84at26279) (Spectrum.ready23_14_26279_184_77) (by decide)
    logTag84Pass (by decide +kernel)

def rally85at26570 : Offers 24 14 26570000000000000 := book [
  (11,[lone stoneBid88,lone stoneBid88,lone stoneBid93,lone stoneBid93]),
  (6,[lone ash12,lone stoneBid83,lone stoneBid83,lone stoneBid83,lone stoneBid86,lone stoneBid88,lone stoneBid88,lone stoneBid94,lone stoneBid94]),
  (2,[lone stoneBid77,lone stoneBid78,lone stoneBid56,lone stoneBid41,lone stoneBid41,lone stoneBid31,lone stoneBid31]),
  (2,[lone stoneBid77])]
theorem strip85at26570 : Strip 24 14 26570000000000000 65000000000000000 :=
  Strip.prove (x:=26570000000000000) (d:=2596) (I:=rally85at26570) (Spectrum.ready24_14_26570_184_77) (by decide)
    logTag85Pass (by decide +kernel)

def rally86at26861 : Offers 25 14 26861000000000000 := book [
  (11,[lone stoneBid88,lone stoneBid93,lone stoneBid93,lone stoneBid98]),
  (6,[lone stoneBid83,lone stoneBid83,lone stoneBid83,lone stoneBid86,lone stoneBid88,lone stoneBid88,lone stoneBid94,lone stoneBid94,lone stoneBid98]),
  (2,[lone stoneBid78,lone stoneBid80,lone stoneBid81,lone stoneBid59,lone stoneBid41,lone stoneBid41,lone stoneBid41,lone stoneBid31]),
  (2,[lone stoneBid78])]
theorem strip86at26861 : Strip 25 14 26861000000000000 65000000000000000 :=
  Strip.prove (x:=26861000000000000) (d:=2596) (I:=rally86at26861) (Spectrum.ready25_14_26861_184_77) (by decide)
    logTag86Pass (by decide +kernel)

def rally87at27152 : Offers 26 14 27152000000000000 := book [
  (11,[lone stoneBid93,lone stoneBid93,lone stoneBid98,lone stoneBid98]),
  (6,[lone stoneBid83,lone stoneBid83,lone stoneBid86,lone stoneBid88,lone stoneBid88,lone stoneBid94,lone stoneBid94,lone stoneBid98,lone stoneBid100]),
  (2,[lone stoneBid80,lone stoneBid81,lone stoneBid82,lone stoneBid59,lone stoneBid61,lone stoneBid41,lone stoneBid41,lone stoneBid41]),
  (2,[lone stoneBid80,lone stoneBid81])]
theorem strip87at27152 : Strip 26 14 27152000000000000 65000000000000000 :=
  Strip.prove (x:=27152000000000000) (d:=2596) (I:=rally87at27152) (Spectrum.ready26_14_27152_184_77) (by decide)
    logTag87Pass (by decide +kernel)

def rally88at27443 : Offers 27 14 27443000000000000 := book [
  (11,[lone stoneBid93,lone stoneBid98,lone stoneBid98,lone stoneBid102]),
  (6,[lone stoneBid83,lone stoneBid86,lone stoneBid88,lone stoneBid88,lone stoneBid94,lone stoneBid94,lone stoneBid98,lone stoneBid100,lone stoneBid102]),
  (2,[lone stoneBid81,lone stoneBid82,lone stoneBid82,lone stoneBid61,lone stoneBid61,lone stoneBid61,lone stoneBid41,lone stoneBid41]),
  (2,[lone stoneBid81,lone stoneBid82])]
theorem strip88at27443 : Strip 27 14 27443000000000000 65000000000000000 :=
  Strip.prove (x:=27443000000000000) (d:=2596) (I:=rally88at27443) (Spectrum.ready27_14_27443_184_77) (by decide)
    logTag88Pass (by decide +kernel)

def rally89at27734 : Offers 28 14 27734000000000000 := book [
  (11,[lone stoneBid98,lone stoneBid98,lone stoneBid102,lone stoneBid103]),
  (6,[lone stoneBid86,lone stoneBid88,lone stoneBid88,lone stoneBid94,lone stoneBid94,lone stoneBid98,lone stoneBid100,lone stoneBid102,lone stoneBid103]),
  (2,[lone stoneBid82,lone stoneBid82,lone stoneBid82,lone stoneBid61,lone stoneBid61,lone stoneBid61,lone stoneBid61,lone stoneBid41]),
  (2,[lone stoneBid82,lone stoneBid48])]
theorem strip89at27734 : Strip 28 14 27734000000000000 65000000000000000 :=
  Strip.prove (x:=27734000000000000) (d:=2596) (I:=rally89at27734) (Spectrum.ready28_14_27734_184_77) (by decide)
    logTag89Pass (by decide +kernel)

def rally90at28025 : Offers 29 14 28025000000000000 := book [
  (11,[lone stoneBid93,lone stoneBid102,lone stoneBid103,lone stoneBid103]),
  (6,[lone stoneBid86,lone stoneBid88,lone stoneBid94,lone stoneBid94,lone stoneBid98,lone stoneBid100,lone stoneBid102,lone stoneBid103,lone stoneBid103]),
  (2,[lone stoneBid130,lone stoneBid82,lone stoneBid85,lone stoneBid87,lone stoneBid61,lone stoneBid61,lone stoneBid61,lone stoneBid61]),
  (2,[lone stoneBid48,lone stoneBid49])]
theorem strip90at28025 : Strip 29 14 28025000000000000 65000000000000000 :=
  Strip.prove (x:=28025000000000000) (d:=2596) (I:=rally90at28025) (Spectrum.ready29_14_28025_184_77) (by decide)
    logTag90Pass (by decide +kernel)

def rally91at28316 : Offers 30 14 28316000000000000 := book [
  (11,[lone stoneBid102,lone stoneBid103,lone stoneBid103,lone stoneBid106]),
  (6,[lone stoneBid86,lone stoneBid94,lone stoneBid94,lone stoneBid98,lone stoneBid100,lone stoneBid102,lone stoneBid103,lone stoneBid103,lone stoneBid107,lone stoneBid107]),
  (2,[lone stoneBid131,lone stoneBid85,lone stoneBid87,lone stoneBid90,lone stoneBid91,lone stoneBid61,lone stoneBid61,lone stoneBid61]),
  (2,[lone stoneBid49,lone stoneBid49,lone stoneBid49])]
theorem strip91at28316 : Strip 30 14 28316000000000000 65000000000000000 :=
  Strip.prove (x:=28316000000000000) (d:=2596) (I:=rally91at28316) (Spectrum.ready30_14_28316_184_77) (by decide)
    logTag91Pass (by decide +kernel)

def rally92at28607 : Offers 31 14 28607000000000000 := book [
  (11,[lone stoneBid103,lone stoneBid103,lone stoneBid106,lone stoneBid106]),
  (6,[lone stoneBid94,lone stoneBid94,lone stoneBid94,lone stoneBid100,lone stoneBid102,lone stoneBid103,lone stoneBid103,lone stoneBid107,lone stoneBid107]),
  (2,[lone stoneBid85,lone stoneBid87,lone stoneBid90,lone stoneBid91,lone stoneBid95,lone stoneBid97,lone stoneBid61,lone stoneBid61]),
  (2,[lone stoneBid85,lone stoneBid49,lone stoneBid49])]
theorem strip92at28607 : Strip 31 14 28607000000000000 65000000000000000 :=
  Strip.prove (x:=28607000000000000) (d:=2596) (I:=rally92at28607) (Spectrum.ready31_14_28607_184_77) (by decide)
    logTag92Pass (by decide +kernel)

def rally93at28898 : Offers 32 14 28898000000000000 := book [
  (11,[lone stoneBid103,lone stoneBid103,lone stoneBid103,lone stoneBid111]),
  (6,[lone stoneBid94,lone stoneBid94,lone stoneBid100,lone stoneBid102,lone stoneBid103,lone stoneBid103,lone stoneBid107,lone stoneBid107,lone stoneBid112]),
  (2,[lone stoneBid87,lone stoneBid90,lone stoneBid91,lone stoneBid95,lone stoneBid97,lone stoneBid62,lone stoneBid62,lone stoneBid62,lone stoneBid61]),
  (2,[lone stoneBid87,lone stoneBid90,lone stoneBid49])]
theorem strip93at28898 : Strip 32 14 28898000000000000 65000000000000000 :=
  Strip.prove (x:=28898000000000000) (d:=2596) (I:=rally93at28898) (Spectrum.ready32_14_28898_184_77) (by decide)
    logTag93Pass (by decide +kernel)

def rally94at29189 : Offers 33 14 29189000000000000 := book [
  (11,[lone stoneBid103,lone stoneBid103,lone stoneBid111,lone stoneBid111]),
  (6,[lone stoneBid94,lone stoneBid100,lone stoneBid102,lone stoneBid103,lone stoneBid103,lone stoneBid107,lone stoneBid107,lone stoneBid112,lone stoneBid112,lone stoneBid116]),
  (2,[lone stoneBid90,lone stoneBid91,lone stoneBid95,lone stoneBid97,lone stoneBid62,lone stoneBid62,lone stoneBid62,lone stoneBid63,lone stoneBid63]),
  (2,[lone stoneBid90,lone stoneBid91,lone stoneBid95])]
theorem strip94at29189 : Strip 33 14 29189000000000000 65000000000000000 :=
  Strip.prove (x:=29189000000000000) (d:=2596) (I:=rally94at29189) (Spectrum.ready33_14_29189_184_77) (by decide)
    logTag94Pass (by decide +kernel)

def rally95at29190 : Offers 34 14 29190000000000000 := book [
  (11,[lone stoneBid103,lone stoneBid103,lone stoneBid103,lone stoneBid116]),
  (6,[lone stoneBid100,lone stoneBid102,lone stoneBid103,lone stoneBid103,lone stoneBid107,lone stoneBid107,lone stoneBid112,lone stoneBid112,lone stoneBid116,lone stoneBid116]),
  (2,[lone stoneBid91,lone stoneBid95,lone stoneBid97,lone stoneBid62,lone stoneBid62,lone stoneBid62,lone stoneBid63,lone stoneBid63,lone stoneBid63]),
  (2,[lone stoneBid91,lone stoneBid95,lone stoneBid97,lone stoneBid62])]
theorem strip95at29190 : Strip 34 14 29190000000000000 65000000000000000 :=
  Strip.prove (x:=29190000000000000) (d:=2596) (I:=rally95at29190) (Spectrum.ready34_14_29190_184_77) (by decide)
    logTag95Pass (by decide +kernel)
end Pine71.Credits
end PartP16FenceHill5
