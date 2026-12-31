import ProximityPrize.SubmissionLower.P17CreditAsh0Group
import ProximityPrize.SubmissionLower.P16CreditAsh3
import ProximityPrize.SubmissionLower.P17CreditElm0Group
import ProximityPrize.SubmissionLower.P16CreditElm4
import ProximityPrize.SubmissionLower.P16CreditElm5
import ProximityPrize.SubmissionLower.P17CreditShiftGroup
import ProximityPrize.SubmissionLower.P17CreditRocksGroup
import ProximityPrize.SubmissionLower.P16CreditSurge0
import ProximityPrize.SubmissionLower.P17CreditTimber0Group
import ProximityPrize.SubmissionLower.P17CreditTimber10Group
import ProximityPrize.SubmissionLower.P17CreditTimber12Group
import ProximityPrize.SubmissionLower.P17CreditTimber15Group
import ProximityPrize.SubmissionLower.P17CreditTimber8Group
import ProximityPrize.SubmissionLower.P17CreditWood10Group

section PartP16CreditParcel5
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Tests Raw Layers

def serve280at46000 : Offers 22 12 46000000000000000 := book [
  (8,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone sur51,lone sur57,lone sur22,lone sur22,lone sur50,lone sur14,lone sur14]),
  (4,[lone ash55,lone ash55,lone ash13,lone elm9,lone elm9,lone sur38,lone sur65,lone sur6,lone sur61,lone sur61,lone sur5,lone sur51,lone sur57,lone sur22]),
  (2,[lone ash55,lone ash55,lone sur69,lone sur54,lone sur54,lone sur18,lone sur70,lone sur38,lone sur65,lone sur6]),
  (2,[lone sur37,lone sur37,lone sur69,lone sur54])]
theorem provide280at46000 : Segment 22 12 46000000000000000 112000000000000000 :=
  Segment.high (x:=23190000000000000) (d:=1680) (I:=serve280at46000) (Or.inl Spectrum.ready22_12_23190_217_91) (by decide)
    q280Pass (by decide +kernel)

def serve280at112000 : Offers 22 12 112000000000000000 := book [
  (5,[lone elm39,lone elm39,lone elm9,lone elm9,lone sur27,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22,lone sur59,lone sur50,lone sur14,lone sur32]),
  (4,[lone sur19,lone sur36,lone sur2,lone sur52,lone sur17,lone sur38,lone sur65,lone sur6,lone sur61,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22]),
  (2,[lone sur58,lone sur9,lone sur69,lone sur54,lone sur2,lone sur18,lone sur70,lone sur38,lone sur65,lone sur6]),
  (2,[lone sur37,lone sur9,lone sur69,lone sur54])]
theorem provide280at112000 : Segment 22 12 112000000000000000 175000000000000000 :=
  Segment.high (x:=23190000000000000) (d:=988) (I:=serve280at112000) (Or.inl Spectrum.ready22_12_23190_217_91) (by decide)
    q280Pass (by decide +kernel)

def serve281at23481 : Offers 23 12 23481000000000000 := book [
  (11,[lone elm2,lone elm2,lone elm2,lone elm2]),
  (5,[lone ash12,lone ash12,lone ash12,lone ash12,lone ash12,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2]),
  (2,[lone ash40,lone ash40,lone ash40,lone ash12,lone ash12,lone ash12,lone ash12,lone ash55,lone elm2,lone elm2]),
  (2,[lone ash40,lone ash40,lone ash40,lone ash12])]
theorem provide281at23481 : Segment 23 12 23481000000000000 46000000000000000 :=
  Segment.high (x:=23481000000000000) (d:=2487) (I:=serve281at23481) (Or.inl Spectrum.ready23_12_23481_210_88) (by decide)
    q281Pass (by decide +kernel)

def serve281at46000 : Offers 23 12 46000000000000000 := book [
  (8,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone sur51,lone sur57,lone sur22,lone sur22,lone sur50,lone sur14,lone sur14,lone sur14]),
  (5,[lone elm9,lone elm9,lone elm9,lone sur38,lone sur65,lone sur6,lone sur61,lone sur61,lone sur61,lone sur51,lone sur57,lone sur22]),
  (2,[lone elm9,lone elm9,lone sur54,lone sur54,lone sur18,lone sur70,lone sur70,lone sur65,lone sur6,lone sur61]),
  (2,[lone sur37,lone sur37,lone sur54,lone sur54])]
theorem provide281at46000 : Segment 23 12 46000000000000000 112000000000000000 :=
  Segment.high (x:=23481000000000000) (d:=1737) (I:=serve281at46000) (Or.inl Spectrum.ready23_12_23481_210_88) (by decide)
    q281Pass (by decide +kernel)

def serve281at112000 : Offers 23 12 112000000000000000 := book [
  (6,[lone elm9,lone elm9,lone sur27,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22,lone sur59,lone sur50,lone sur14,lone sur32,lone sur45]),
  (4,[lone sur36,lone sur2,lone sur52,lone sur17,lone sur38,lone sur65,lone sur6,lone sur61,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22]),
  (2,[lone sur9,lone sur69,lone sur54,lone sur2,lone sur18,lone sur70,lone sur38,lone sur65,lone sur6,lone sur61]),
  (2,[lone sur9,lone sur69,lone sur54,lone sur2])]
theorem provide281at112000 : Segment 23 12 112000000000000000 175000000000000000 :=
  Segment.high (x:=23481000000000000) (d:=1022) (I:=serve281at112000) (Or.inl Spectrum.ready23_12_23481_210_88) (by decide)
    q281Pass (by decide +kernel)

def serve282at23772 : Offers 24 12 23772000000000000 := book [
  (10,[lone elm2,lone elm2,lone elm2,lone elm2,lone elm2]),
  (5,[lone ash12,lone ash12,lone ash12,lone ash12,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2]),
  (2,[lone ash40,lone ash40,lone ash12,lone ash12,lone ash12,lone ash12,lone ash12,lone elm2,lone elm2,lone elm2]),
  (2,[lone ash40,lone ash40,lone ash12,lone ash12])]
theorem provide282at23772 : Segment 24 12 23772000000000000 46000000000000000 :=
  Segment.high (x:=23772000000000000) (d:=2405) (I:=serve282at23772) (Or.inl Spectrum.ready24_12_23772_217_91) (by decide)
    q282Pass (by decide +kernel)

def serve282at46000 : Offers 24 12 46000000000000000 := book [
  (8,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone sur57,lone sur22,lone sur22,lone sur22,lone sur14,lone sur14,lone sur14,lone sur14]),
  (4,[lone ash13,lone ash13,lone ash13,lone elm9,lone sur65,lone sur6,lone sur61,lone sur61,lone sur61,lone sur51,lone sur57,lone sur22,lone sur22]),
  (2,[lone ash55,lone ash55,lone sur54,lone sur18,lone sur70,lone sur70,lone sur65,lone sur6,lone sur61,lone sur61]),
  (2,[lone sur37,lone sur37,lone sur37,lone sur18])]
theorem provide282at46000 : Segment 24 12 46000000000000000 112000000000000000 :=
  Segment.high (x:=23772000000000000) (d:=1680) (I:=serve282at46000) (Or.inl Spectrum.ready24_12_23772_217_91) (by decide)
    q282Pass (by decide +kernel)

def serve282at112000 : Offers 24 12 112000000000000000 := book [
  (5,[lone elm39,lone elm39,lone sur27,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22,lone sur59,lone sur50,lone sur14,lone sur32,lone sur45,lone sur45]),
  (4,[lone sur2,lone sur52,lone sur17,lone sur38,lone sur65,lone sur6,lone sur61,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22,lone sur59]),
  (2,[lone sur69,lone sur54,lone sur2,lone sur18,lone sur70,lone sur38,lone sur65,lone sur6,lone sur61,lone sur47]),
  (2,[lone sur69,lone sur54,lone sur2,lone sur18])]
theorem provide282at112000 : Segment 24 12 112000000000000000 175000000000000000 :=
  Segment.high (x:=23772000000000000) (d:=988) (I:=serve282at112000) (Or.inl Spectrum.ready24_12_23772_217_91) (by decide)
    q282Pass (by decide +kernel)

def serve305at15501 : Offers 10 9 15501000000000000 := book [
  (11,[lone stone1,lone stone1,lone elm48,lone elm48]),
  (6,[lone stone1,lone elm45,lone elm45,duo elm3 elm28,lone ash24,lone ash24,lone elm89,lone elm29,lone elm29,lone elm29,lone ash43,lone ash43]),
  (2,[lone elm21,lone ash28,lone ash28,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone ash0,lone ash0,lone ash0,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38]),
  (2,[lone elm74,lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11])]
theorem provide305at15501 : Segment 10 9 15501000000000000 46000000000000000 :=
  Segment.high (x:=15501000000000000) (d:=2702) (I:=serve305at15501) (Or.inl Spectrum.ready10_9_15501_194_81) (by decide)
    q305Pass (by decide +kernel)

def serve305at46000 : Offers 10 9 46000000000000000 := book [
  (11,[lone ash51,lone ash51,lone elm67,lone ash15]),
  (6,[lone elm33,lone elm64,lone ash17,lone ash17,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33]),
  (2,[lone ash9,lone ash9,lone ash36,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33]),
  (2,[lone elm74,lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone sur27]),
  (3,[lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash33,lone ash33,lone ash33,lone ash11,lone ash11,lone sur7]),
  (3,[lone elm43,lone elm43,lone elm43,lone elm43,lone sur31,lone sur11])]
theorem provide305at46000 : Segment 10 9 46000000000000000 55000000000000000 :=
  Segment.high (x:=15501000000000000) (d:=2591) (I:=serve305at46000) (Or.inl Spectrum.ready10_9_15501_194_81) (by decide)
    q305Pass (by decide +kernel)

def serve307at15792 : Offers 11 9 15792000000000000 := book [
  (11,[lone stone1,lone elm48,lone elm48,lone elm7]),
  (6,[lone elm45,lone elm45,lone elm28,lone ash24,lone ash24,lone elm89,lone elm29,lone elm29,lone elm29,lone ash43,lone ash43,lone ash13]),
  (2,[lone ash28,lone ash28,lone ash28,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone ash0,lone ash0,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38]),
  (2,[lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11])]
theorem provide307at15792 : Segment 11 9 15792000000000000 46000000000000000 :=
  Segment.high (x:=15792000000000000) (d:=2702) (I:=serve307at15792) (Or.inl Spectrum.ready11_9_15792_194_81) (by decide)
    q307Pass (by decide +kernel)

def serve307at46000 : Offers 11 9 46000000000000000 := book [
  (11,[lone ash51,lone elm67,lone ash15,lone ash15]),
  (6,[lone elm64,lone ash17,lone ash17,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33]),
  (2,[lone ash9,lone ash36,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33]),
  (2,[lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash11,lone ash11,lone ash11,lone ash11,lone sur27]),
  (3,[lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash33,lone ash33,lone ash33,lone ash11,lone ash11,lone sur7]),
  (3,[lone elm43,lone elm43,lone elm43,lone sur31,lone sur11,lone sur25])]
theorem provide307at46000 : Segment 11 9 46000000000000000 55000000000000000 :=
  Segment.high (x:=15792000000000000) (d:=2591) (I:=serve307at46000) (Or.inl Spectrum.ready11_9_15792_194_81) (by decide)
    q307Pass (by decide +kernel)

def serve309at16083 : Offers 12 9 16083000000000000 := book [
  (12,[lone elm48,lone elm7,lone elm7]),
  (6,[lone elm3,lone elm3,lone ash24,lone ash24,lone elm89,lone elm29,lone elm29,lone elm29,lone ash43,lone ash43,lone ash13,lone ash13]),
  (2,[lone ash28,lone ash28,lone ash28,lone ash47,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone ash0,lone ash0,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38]),
  (2,[lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11])]
theorem provide309at16083 : Segment 12 9 16083000000000000 34000000000000000 :=
  Segment.high (x:=16083000000000000) (d:=2816) (I:=serve309at16083) (Or.inl Spectrum.ready12_9_16083_196_82) (by decide)
    q309Pass (by decide +kernel)

def serve310at34000 : Offers 12 9 34000000000000000 := book [
  (12,[lone ash15,lone ash15,lone ash49]),
  (6,[lone ash17,lone ash17,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone elm78,lone elm78]),
  (2,[lone ash36,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash33,lone ash33,lone ash33,lone ash33,lone ash11,lone ash11,lone elm78,lone elm14,lone ash56,lone ash56]),
  (3,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash33,lone ash11,lone ash11]),
  (3,[lone ash11])]
theorem provide310at34000 : Segment 12 9 34000000000000000 46000000000000000 :=
  Segment.high (x:=34000000000000000) (d:=2843) (I:=serve310at34000) (Or.inl Spectrum.ready12_9_34000_184_77) (by decide)
    q310Pass (by decide +kernel)

def serve310at46000 : Offers 12 9 46000000000000000 := book [
  (11,[lone elm67,lone ash15,lone ash15,lone ash49]),
  (6,[lone ash17,lone ash17,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone elm78,lone elm78]),
  (2,[lone ash36,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone ash56,lone ash56]),
  (3,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash33,lone ash33,lone ash33]),
  (3,[lone elm43])]
theorem provide310at46000 : Segment 12 9 46000000000000000 63500000000000000 :=
  Segment.high (x:=34000000000000000) (d:=2616) (I:=serve310at46000) (Or.inl Spectrum.ready12_9_34000_184_77) (by decide)
    q310Pass (by decide +kernel)

def serve311at63500 : Offers 12 9 63500000000000000 := book [
  (9,[lone ash51,lone ash37,lone ash37,lone ash15,lone ash15,lone ash49]),
  (5,[lone ash44,lone ash17,lone ash17,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash36,lone elm39,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone elm74,lone ash11,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (3,[lone elm35,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78])]
theorem provide311at63500 : Segment 12 9 63500000000000000 112000000000000000 :=
  Segment.high (x:=63500000000000000) (d:=2124) (I:=serve311at63500) (Or.inl Spectrum.ready12_9_63500_172_72) (by decide)
    q311Pass (by decide +kernel)

def serve312at16374 : Offers 13 9 16374000000000000 := book [
  (11,[lone elm48,lone elm7,lone elm7,lone elm70]),
  (6,[lone elm3,lone ash24,lone ash24,lone ash24,lone ash24,lone ash24,lone ash24,lone ash43,lone ash43,lone ash13,lone ash13,lone ash13]),
  (2,[lone ash28,lone ash28,lone ash47,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38]),
  (2,[lone elm1,lone elm1,lone elm1,lone elm9,lone elm9,lone elm9,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone elm12,lone elm12,lone elm9,lone elm9,lone elm9,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone elm12,lone elm12,lone elm9,lone elm9])]
theorem provide312at16374 : Segment 13 9 16374000000000000 34000000000000000 :=
  Segment.high (x:=16374000000000000) (d:=2685) (I:=serve312at16374) (Or.inl Spectrum.ready13_9_16374_206_86) (by decide)
    q312Pass (by decide +kernel)

def serve313at34000 : Offers 13 9 34000000000000000 := book [
  (12,[lone ash15,lone ash49,lone ash49]),
  (6,[lone ash17,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone elm78,lone elm78]),
  (2,[lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm38,lone elm38,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash33,lone ash33,lone ash33,lone ash11,lone ash11,lone ash11,lone ash11,lone elm14,lone elm47,lone ash56]),
  (3,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone ash11])]
theorem provide313at34000 : Segment 13 9 34000000000000000 46000000000000000 :=
  Segment.high (x:=34000000000000000) (d:=2843) (I:=serve313at34000) (Or.inl Spectrum.ready13_9_34000_184_77) (by decide)
    q313Pass (by decide +kernel)

def serve313at46000 : Offers 13 9 46000000000000000 := book [
  (11,[lone ash15,lone ash15,lone ash49,lone ash49]),
  (6,[lone ash17,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone elm78,lone elm78]),
  (2,[lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone ash56]),
  (3,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash33,lone ash33,lone ash33,lone ash33]),
  (3,[lone elm43])]
theorem provide313at46000 : Segment 13 9 46000000000000000 63500000000000000 :=
  Segment.high (x:=34000000000000000) (d:=2616) (I:=serve313at46000) (Or.inl Spectrum.ready13_9_34000_184_77) (by decide)
    q313Pass (by decide +kernel)

def serve314at63500 : Offers 13 9 63500000000000000 := book [
  (9,[lone ash37,lone ash37,lone ash15,lone ash15,lone ash49,lone ash49]),
  (5,[lone ash17,lone ash17,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone elm39,lone elm39,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash11,lone ash11,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (3,[lone elm35,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78])]
theorem provide314at63500 : Segment 13 9 63500000000000000 112000000000000000 :=
  Segment.high (x:=63500000000000000) (d:=2124) (I:=serve314at63500) (Or.inl Spectrum.ready13_9_63500_172_72) (by decide)
    q314Pass (by decide +kernel)

def serve315at16665 : Offers 14 9 16665000000000000 := book [
  (11,[lone elm7,lone elm7,lone elm70,lone ash34]),
  (6,[lone ash24,lone ash24,lone ash24,lone ash24,lone ash24,lone ash24,lone ash43,lone ash43,lone ash13,lone ash13,lone ash13,lone ash13]),
  (2,[lone elm21,lone ash47,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38]),
  (2,[lone elm1,lone elm1,lone elm9,lone elm9,lone elm9,lone elm9,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone elm12,lone elm9,lone elm9,lone elm9,lone elm9,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone elm12,lone elm9,lone elm9,lone elm9])]
theorem provide315at16665 : Segment 14 9 16665000000000000 34000000000000000 :=
  Segment.high (x:=16665000000000000) (d:=2685) (I:=serve315at16665) (Or.inl Spectrum.ready14_9_16665_206_86) (by decide)
    q315Pass (by decide +kernel)

def serve316at34000 : Offers 14 9 34000000000000000 := book [
  (12,[lone ash59,lone ash59,lone elm47]),
  (6,[lone elm57,lone ash5,lone ash5,lone ash5,lone ash5,lone ash5,lone ash5,lone ash5,lone elm78,lone elm47,lone elm47,lone elm47]),
  (2,[lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm38,lone elm38,lone elm38,lone elm47,lone elm47,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone elm47,lone elm47]),
  (3,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11])]
theorem provide316at34000 : Segment 14 9 34000000000000000 46000000000000000 :=
  Segment.high (x:=34000000000000000) (d:=2843) (I:=serve316at34000) (Or.inl Spectrum.ready14_9_34000_184_77) (by decide)
    q316Pass (by decide +kernel)

def serve316at46000 : Offers 14 9 46000000000000000 := book [
  (11,[lone ash15,lone ash49,lone ash49,lone elm47]),
  (6,[lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone elm78,lone elm78]),
  (2,[lone elm39,lone elm39,lone elm39,lone elm39,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78]),
  (3,[lone ash11,lone ash11,lone ash11,lone ash33,lone ash33,lone ash33,lone ash33])]
theorem provide316at46000 : Segment 14 9 46000000000000000 63500000000000000 :=
  Segment.high (x:=34000000000000000) (d:=2616) (I:=serve316at46000) (Or.inl Spectrum.ready14_9_34000_184_77) (by decide)
    q316Pass (by decide +kernel)

def serve317at63500 : Offers 14 9 63500000000000000 := book [
  (9,[lone elm67,lone ash15,lone ash15,lone ash49,lone ash49,lone elm47]),
  (5,[lone ash17,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone elm39,lone elm39,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash11,lone ash11,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (3,[lone elm35,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56])]
theorem provide317at63500 : Segment 14 9 63500000000000000 112000000000000000 :=
  Segment.high (x:=63500000000000000) (d:=2124) (I:=serve317at63500) (Or.inl Spectrum.ready14_9_63500_172_72) (by decide)
    q317Pass (by decide +kernel)

def serve317at112000 : Offers 14 9 112000000000000000 := book [
  (8,[lone ash37,lone ash37,lone elm73,lone elm73,lone elm73,lone elm73,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone sur16]),
  (5,[lone elm69,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone elm39,lone elm39,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash11,lone ash11,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (3,[lone elm35,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56])]
theorem provide317at112000 : Segment 14 9 112000000000000000 137200000000000000 :=
  Segment.high (x:=63500000000000000) (d:=1774) (I:=serve317at112000) (Or.inl Spectrum.ready14_9_63500_172_72) (by decide)
    q317Pass (by decide +kernel)

def serve318at16956 : Offers 15 9 16956000000000000 := book [
  (11,[lone elm7,lone elm70,lone ash34,lone ash34]),
  (6,[lone ash24,lone ash24,lone ash24,lone ash24,lone ash24,lone ash43,lone ash43,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13]),
  (2,[lone ash47,lone ash47,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38]),
  (2,[lone elm1,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone elm9,lone elm9,lone elm9])]
theorem provide318at16956 : Segment 15 9 16956000000000000 34000000000000000 :=
  Segment.high (x:=16956000000000000) (d:=2685) (I:=serve318at16956) (Or.inl Spectrum.ready15_9_16956_206_86) (by decide)
    q318Pass (by decide +kernel)

def serve319at34000 : Offers 15 9 34000000000000000 := book [
  (12,[lone ash59,lone ash34,lone elm47]),
  (6,[lone ash5,lone ash5,lone ash5,lone ash5,lone ash5,lone ash5,lone ash5,lone ash13,lone elm47,lone elm47,lone elm47,lone elm47]),
  (2,[lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm38,lone elm38,lone elm38,lone elm38,lone elm47,lone elm47,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone elm47]),
  (3,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11])]
theorem provide319at34000 : Segment 15 9 34000000000000000 46000000000000000 :=
  Segment.high (x:=34000000000000000) (d:=2843) (I:=serve319at34000) (Or.inl Spectrum.ready15_9_34000_184_77) (by decide)
    q319Pass (by decide +kernel)

def serve319at46000 : Offers 15 9 46000000000000000 := book [
  (11,[lone ash49,lone ash49,lone ash49,lone elm47]),
  (6,[lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone elm78,lone elm78]),
  (2,[lone elm39,lone elm39,lone elm39,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash11,lone ash11,lone ash11,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash11,lone elm78]),
  (3,[lone ash11,lone ash11,lone ash11,lone ash33,lone ash33,lone ash33])]
theorem provide319at46000 : Segment 15 9 46000000000000000 63500000000000000 :=
  Segment.high (x:=34000000000000000) (d:=2616) (I:=serve319at46000) (Or.inl Spectrum.ready15_9_34000_184_77) (by decide)
    q319Pass (by decide +kernel)

def serve320at63500 : Offers 15 9 63500000000000000 := book [
  (9,[lone ash15,lone ash15,lone ash49,lone ash49,lone ash49,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone sur16]),
  (5,[lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78]),
  (2,[lone elm39,lone elm39,lone elm39,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash11,lone ash11,lone ash11,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33]),
  (3,[lone ash11,lone ash11,lone ash33,lone ash33,lone ash33])]
theorem provide320at63500 : Segment 15 9 63500000000000000 112000000000000000 :=
  Segment.high (x:=63500000000000000) (d:=1986) (I:=serve320at63500) (Or.inl Spectrum.ready15_9_63500_184_77) (by decide)
    q320Pass (by decide +kernel)

def serve320at112000 : Offers 15 9 112000000000000000 := book [
  (8,[lone ash37,lone elm73,lone elm73,lone elm73,lone elm73,lone elm73,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone sur16]),
  (4,[lone ash17,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78]),
  (2,[lone elm39,lone elm39,lone elm39,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash11,lone ash11,lone ash11,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33]),
  (3,[lone ash11,lone ash11,lone ash33,lone ash33,lone ash33])]
theorem provide320at112000 : Segment 15 9 112000000000000000 137200000000000000 :=
  Segment.high (x:=63500000000000000) (d:=1658) (I:=serve320at112000) (Or.inl Spectrum.ready15_9_63500_184_77) (by decide)
    q320Pass (by decide +kernel)

def serve321at17247 : Offers 16 9 17247000000000000 := book [
  (11,[lone elm70,lone ash34,lone ash34,lone ash34]),
  (5,[lone ash24,lone ash24,lone ash24,lone ash24,lone ash24,lone ash43,lone ash43,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13]),
  (2,[lone ash47,lone ash47,lone ash47,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0]),
  (2,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone ash11,lone ash11]),
  (3,[lone elm9,lone elm9,lone elm9])]
theorem provide321at17247 : Segment 16 9 17247000000000000 46000000000000000 :=
  Segment.high (x:=17247000000000000) (d:=2516) (I:=serve321at17247) (Or.inl Spectrum.ready16_9_17247_208_87) (by decide)
    q321Pass (by decide +kernel)

def serve321at46000 : Offers 16 9 46000000000000000 := book [
  (10,[lone ash49,lone ash49,lone ash49,lone ash49,lone ash49]),
  (5,[lone ash5,lone ash5,lone ash5,lone ash5,lone ash5,lone ash49,lone ash49,lone ash49,lone ash49,lone ash49,lone ash49,lone ash49,lone ash49]),
  (2,[lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone sur8]),
  (2,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone sur27,lone sur0,lone sur42]),
  (3,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone sur7,lone sur19,lone sur36]),
  (3,[lone sur25,lone sur53,lone sur1])]
theorem provide321at46000 : Segment 16 9 46000000000000000 55000000000000000 :=
  Segment.high (x:=17247000000000000) (d:=2413) (I:=serve321at46000) (Or.inl Spectrum.ready16_9_17247_208_87) (by decide)
    q321Pass (by decide +kernel)

def serve322at55000 : Offers 16 9 55000000000000000 := book [
  (9,[lone ash15,lone ash49,lone ash49,lone ash49,lone ash49,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47]),
  (5,[lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78]),
  (2,[lone elm39,lone elm39,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash11,lone ash11,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash11]),
  (3,[lone ash11,lone ash33,lone ash33,lone ash33])]
theorem provide322at55000 : Segment 16 9 55000000000000000 112000000000000000 :=
  Segment.high (x:=55000000000000000) (d:=1986) (I:=serve322at55000) (Or.inl Spectrum.ready16_9_55000_184_77) (by decide)
    q322Pass (by decide +kernel)
end Pine71.Credits
end PartP16CreditParcel5

section PartP16CreditParcel6
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Tests Raw Layers

def serve322at112000 : Offers 16 9 112000000000000000 := book [
  (8,[lone ash15,lone ash15,lone ash49,lone ash49,lone ash49,lone ash49,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone sur16]),
  (4,[lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78]),
  (2,[lone elm39,lone elm39,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash11,lone ash11,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33]),
  (3,[lone ash11,lone ash33,lone ash33,lone ash33])]
theorem provide322at112000 : Segment 16 9 112000000000000000 137200000000000000 :=
  Segment.high (x:=55000000000000000) (d:=1658) (I:=serve322at112000) (Or.inl Spectrum.ready16_9_55000_184_77) (by decide)
    q322Pass (by decide +kernel)

def serve323at17538 : Offers 17 9 17538000000000000 := book [
  (10,[lone elm70,lone elm70,lone elm70,lone elm70,lone ash1]),
  (5,[lone elm20,lone ash24,lone ash24,lone ash24,lone ash43,lone ash43,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13]),
  (2,[lone ash47,lone ash47,lone ash47,lone ash27,lone ash27,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone elm2]),
  (2,[lone elm1,lone elm1,lone elm1,lone ash55,lone ash55,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9]),
  (3,[lone elm1,lone elm1,lone ash55,lone ash55,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9]),
  (3,[lone ash39,lone ash39])]
theorem provide323at17538 : Segment 17 9 17538000000000000 46000000000000000 :=
  Segment.high (x:=17538000000000000) (d:=2405) (I:=serve323at17538) (Or.inl Spectrum.ready17_9_17538_217_91) (by decide)
    q323Pass (by decide +kernel)

def serve323at46000 : Offers 17 9 46000000000000000 := book [
  (10,[lone ash49,lone ash49,lone ash49,lone ash49,lone ash49]),
  (5,[lone ash5,lone ash5,lone ash5,lone ash5,lone ash49,lone ash49,lone ash49,lone ash49,lone ash49,lone ash49,lone ash13,lone ash13,lone ash13]),
  (2,[lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone sur8,lone sur29]),
  (2,[lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone sur27,lone sur0,lone sur42]),
  (3,[lone elm39,lone elm39,lone elm39,lone elm39,lone elm9,lone sur7,lone sur19,lone sur36,lone sur2]),
  (3,[lone sur53,lone sur1])]
theorem provide323at46000 : Segment 17 9 46000000000000000 64000000000000000 :=
  Segment.high (x:=17538000000000000) (d:=2208) (I:=serve323at46000) (Or.inl Spectrum.ready17_9_17538_217_91) (by decide)
    q323Pass (by decide +kernel)

def serve324at64000 : Offers 17 9 64000000000000000 := book [
  (9,[lone ash49,lone ash49,lone ash49,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47]),
  (5,[lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone elm39,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash11,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33]),
  (3,[lone ash33,lone ash33,lone ash33])]
theorem provide324at64000 : Segment 17 9 64000000000000000 112000000000000000 :=
  Segment.high (x:=64000000000000000) (d:=2012) (I:=serve324at64000) (Or.inl Spectrum.ready17_9_64000_182_76) (by decide)
    q324Pass (by decide +kernel)

def serve324at112000 : Offers 17 9 112000000000000000 := book [
  (8,[lone ash15,lone ash49,lone ash49,lone ash49,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone sur16]),
  (4,[lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone elm39,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash11,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33]),
  (3,[lone ash33,lone ash33,lone ash33])]
theorem provide324at112000 : Segment 17 9 112000000000000000 137200000000000000 :=
  Segment.high (x:=64000000000000000) (d:=1680) (I:=serve324at112000) (Or.inl Spectrum.ready17_9_64000_182_76) (by decide)
    q324Pass (by decide +kernel)

def serve325at17829 : Offers 18 9 17829000000000000 := book [
  (10,[lone elm70,lone elm70,lone elm70,lone ash1,lone ash1]),
  (5,[lone elm20,lone elm20,lone elm7,lone ash43,lone ash43,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13]),
  (2,[lone ash47,lone ash47,lone ash27,lone ash27,lone ash27,lone ash27,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone elm2,lone elm2,lone elm2,lone elm2]),
  (2,[lone elm1,lone elm1,lone ash55,lone ash55,lone ash55,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9]),
  (3,[lone elm1,lone ash55,lone ash55,lone ash55,lone elm9,lone elm9,lone elm9,lone elm9]),
  (3,[lone ash39])]
theorem provide325at17829 : Segment 18 9 17829000000000000 46000000000000000 :=
  Segment.high (x:=17829000000000000) (d:=2405) (I:=serve325at17829) (Or.inl Spectrum.ready18_9_17829_217_91) (by decide)
    q325Pass (by decide +kernel)

def serve325at46000 : Offers 18 9 46000000000000000 := book [
  (10,[lone ash34,lone ash34,lone ash34,lone ash1,lone ash1]),
  (5,[lone ash5,lone ash5,lone ash5,lone ash49,lone ash49,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13]),
  (2,[lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone sur8,lone sur29,lone sur41]),
  (2,[lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone sur27,lone sur0,lone sur42,lone sur15]),
  (3,[lone elm39,lone elm39,lone elm39,lone elm39,lone sur7,lone sur19,lone sur36,lone sur2]),
  (3,[lone sur1])]
theorem provide325at46000 : Segment 18 9 46000000000000000 55000000000000000 :=
  Segment.high (x:=17829000000000000) (d:=2307) (I:=serve325at46000) (Or.inl Spectrum.ready18_9_17829_217_91) (by decide)
    q325Pass (by decide +kernel)

def serve326at55000 : Offers 18 9 55000000000000000 := book [
  (9,[lone ash49,lone ash49,lone ash49,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47]),
  (5,[lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone elm39,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash11,lone ash11,lone ash11,lone ash33,lone ash33,lone ash33,lone ash33,lone ash11,lone ash11,lone ash11]),
  (3,[lone ash11,lone ash11,lone ash11])]
theorem provide326at55000 : Segment 18 9 55000000000000000 112000000000000000 :=
  Segment.high (x:=55000000000000000) (d:=2012) (I:=serve326at55000) (Or.inl Spectrum.ready18_9_55000_182_76) (by decide)
    q326Pass (by decide +kernel)

def serve326at112000 : Offers 18 9 112000000000000000 := book [
  (8,[lone ash49,lone ash49,lone ash49,lone ash49,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone sur16]),
  (4,[lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33]),
  (3,[lone ash33,lone ash33,lone sur60])]
theorem provide326at112000 : Segment 18 9 112000000000000000 137200000000000000 :=
  Segment.high (x:=55000000000000000) (d:=1680) (I:=serve326at112000) (Or.inl Spectrum.ready18_9_55000_182_76) (by decide)
    q326Pass (by decide +kernel)

def serve327at18120 : Offers 19 9 18120000000000000 := book [
  (11,[lone elm40,lone ash1,lone ash1,lone ash1]),
  (5,[lone elm20,lone elm20,lone ash43,lone ash43,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13]),
  (2,[lone ash47,lone ash27,lone ash27,lone ash27,lone ash27,lone ash27,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38]),
  (2,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone ash11,lone ash11]),
  (3,[lone elm9])]
theorem provide327at18120 : Segment 19 9 18120000000000000 46000000000000000 :=
  Segment.high (x:=18120000000000000) (d:=2545) (I:=serve327at18120) (Or.inl Spectrum.ready19_9_18120_206_86) (by decide)
    q327Pass (by decide +kernel)

def serve327at46000 : Offers 19 9 46000000000000000 := book [
  (11,[lone ash34,lone ash1,lone ash1,lone ash1]),
  (5,[lone ash5,lone ash5,lone ash5,lone ash5,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13]),
  (2,[lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone sur8,lone sur29,lone sur41,lone sur3]),
  (2,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone ash11,lone ash11,lone ash11,lone ash11,lone sur27,lone sur0,lone sur42,lone sur15]),
  (3,[lone elm9,lone elm9,lone elm9,lone sur7,lone sur19,lone sur36,lone sur2]),
  (3,[lone sur55])]
theorem provide327at46000 : Segment 19 9 46000000000000000 55000000000000000 :=
  Segment.high (x:=18120000000000000) (d:=2441) (I:=serve327at46000) (Or.inl Spectrum.ready19_9_18120_206_86) (by decide)
    q327Pass (by decide +kernel)

def serve328at55000 : Offers 19 9 55000000000000000 := book [
  (9,[lone ash49,lone ash49,lone ash25,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47]),
  (5,[lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone elm39,lone elm39,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone ash56,lone ash56]),
  (2,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash33,lone ash11,lone ash11,lone ash11]),
  (3,[lone ash11,lone ash11])]
theorem provide328at55000 : Segment 19 9 55000000000000000 112000000000000000 :=
  Segment.high (x:=55000000000000000) (d:=2012) (I:=serve328at55000) (Or.inl Spectrum.ready19_9_55000_182_76) (by decide)
    q328Pass (by decide +kernel)

def serve328at112000 : Offers 19 9 112000000000000000 := book [
  (8,[lone ash49,lone ash49,lone ash49,lone ash25,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone sur16]),
  (4,[lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone ash56,lone ash56]),
  (2,[lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33]),
  (3,[lone ash33,lone ash33])]
theorem provide328at112000 : Segment 19 9 112000000000000000 137200000000000000 :=
  Segment.high (x:=55000000000000000) (d:=1680) (I:=serve328at112000) (Or.inl Spectrum.ready19_9_55000_182_76) (by decide)
    q328Pass (by decide +kernel)

def serve329at18411 : Offers 20 9 18411000000000000 := book [
  (11,[lone ash1,lone ash1,lone ash1,lone ash1]),
  (5,[lone elm20,lone ash43,lone ash43,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13]),
  (2,[lone ash27,lone ash27,lone ash27,lone ash27,lone ash27,lone ash27,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38]),
  (2,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone ash11,lone ash11])]
theorem provide329at18411 : Segment 20 9 18411000000000000 46000000000000000 :=
  Segment.high (x:=18411000000000000) (d:=2545) (I:=serve329at18411) (Or.inl Spectrum.ready20_9_18411_206_86) (by decide)
    q329Pass (by decide +kernel)

def serve329at46000 : Offers 20 9 46000000000000000 := book [
  (11,[lone ash1,lone ash1,lone ash1,lone ash1]),
  (5,[lone ash5,lone ash5,lone ash5,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13]),
  (2,[lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone sur8,lone sur29,lone sur41,lone sur3]),
  (2,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone ash11,lone ash11,lone ash11,lone sur27,lone sur0,lone sur42,lone sur15]),
  (3,[lone elm9,lone elm9,lone elm9,lone sur19,lone sur36,lone sur2,lone sur52])]
theorem provide329at46000 : Segment 20 9 46000000000000000 55000000000000000 :=
  Segment.high (x:=18411000000000000) (d:=2441) (I:=serve329at46000) (Or.inl Spectrum.ready20_9_18411_206_86) (by decide)
    q329Pass (by decide +kernel)

def serve330at55000 : Offers 20 9 55000000000000000 := book [
  (9,[lone ash49,lone ash25,lone ash25,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47]),
  (5,[lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone elm39,lone elm39,lone elm39,lone elm38,lone elm38,lone elm38,lone ash33,lone elm38,lone elm38,lone elm38,lone elm78,lone elm78,lone ash56]),
  (2,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone ash11])]
theorem provide330at55000 : Segment 20 9 55000000000000000 112000000000000000 :=
  Segment.high (x:=55000000000000000) (d:=2012) (I:=serve330at55000) (Or.inl Spectrum.ready20_9_55000_182_76) (by decide)
    q330Pass (by decide +kernel)

def serve330at112000 : Offers 20 9 112000000000000000 := book [
  (8,[lone ash49,lone ash49,lone ash25,lone ash25,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone sur16]),
  (4,[lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone sur23]),
  (2,[lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone ash56]),
  (2,[lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33]),
  (3,[lone sur60])]
theorem provide330at112000 : Segment 20 9 112000000000000000 137200000000000000 :=
  Segment.high (x:=55000000000000000) (d:=1680) (I:=serve330at112000) (Or.inl Spectrum.ready20_9_55000_182_76) (by decide)
    q330Pass (by decide +kernel)

def serve331at18702 : Offers 21 9 18702000000000000 := book [
  (11,[lone ash1,lone ash1,lone ash1,lone ash1]),
  (5,[lone ash43,lone ash43,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13]),
  (2,[lone ash27,lone ash27,lone ash27,lone ash27,lone ash27,lone ash13,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38]),
  (2,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone ash11])]
theorem provide331at18702 : Segment 21 9 18702000000000000 46000000000000000 :=
  Segment.high (x:=18702000000000000) (d:=2545) (I:=serve331at18702) (Or.inl Spectrum.ready21_9_18702_206_86) (by decide)
    q331Pass (by decide +kernel)

def serve331at46000 : Offers 21 9 46000000000000000 := book [
  (11,[lone ash1,lone ash1,lone ash1,lone ash4]),
  (5,[lone ash5,lone ash5,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13]),
  (2,[lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone sur8,lone sur29,lone sur41,lone sur3]),
  (2,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone ash11,lone ash11,lone sur27,lone sur0,lone sur42,lone sur15,lone sur47]),
  (3,[lone elm9,lone elm9,lone sur19,lone sur36,lone sur2,lone sur52])]
theorem provide331at46000 : Segment 21 9 46000000000000000 55000000000000000 :=
  Segment.high (x:=18702000000000000) (d:=2441) (I:=serve331at46000) (Or.inl Spectrum.ready21_9_18702_206_86) (by decide)
    q331Pass (by decide +kernel)

def serve332at55000 : Offers 21 9 55000000000000000 := book [
  (10,[lone elm47,lone elm47,lone elm47,lone elm47,lone elm47]),
  (5,[lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56])]
theorem provide332at55000 : Segment 21 9 55000000000000000 112000000000000000 :=
  Segment.high (x:=55000000000000000) (d:=2154) (I:=serve332at55000) (Or.inl Spectrum.ready21_9_55000_170_71) (by decide)
    q332Pass (by decide +kernel)

def serve332at112000 : Offers 21 9 112000000000000000 := book [
  (8,[lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone sur16]),
  (5,[lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone sur23]),
  (2,[lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone sur56])]
theorem provide332at112000 : Segment 21 9 112000000000000000 137200000000000000 :=
  Segment.high (x:=55000000000000000) (d:=1799) (I:=serve332at112000) (Or.inl Spectrum.ready21_9_55000_170_71) (by decide)
    q332Pass (by decide +kernel)

def serve333at18765 : Offers 22 9 18765000000000000 := book [
  (11,[lone ash1,lone ash1,lone ash1,lone ash1]),
  (5,[lone ash43,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13]),
  (2,[lone ash6,lone ash27,lone ash27,lone ash27,lone ash13,lone ash13,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38]),
  (2,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone ash11])]
theorem provide333at18765 : Segment 22 9 18765000000000000 46000000000000000 :=
  Segment.high (x:=18765000000000000) (d:=2545) (I:=serve333at18765) (Or.inl Spectrum.ready22_9_18765_206_86) (by decide)
    q333Pass (by decide +kernel)

def serve333at46000 : Offers 22 9 46000000000000000 := book [
  (11,[lone ash1,lone ash1,lone ash4,lone ash4]),
  (5,[lone ash5,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13]),
  (2,[lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone sur29,lone sur41,lone sur3,lone sur59]),
  (2,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone ash11,lone ash11,lone sur0,lone sur42,lone sur15,lone sur47]),
  (3,[lone elm9,lone sur19,lone sur36,lone sur2,lone sur52,lone sur17])]
theorem provide333at46000 : Segment 22 9 46000000000000000 55000000000000000 :=
  Segment.high (x:=18765000000000000) (d:=2441) (I:=serve333at46000) (Or.inl Spectrum.ready22_9_18765_206_86) (by decide)
    q333Pass (by decide +kernel)

def serve334at55000 : Offers 22 9 55000000000000000 := book [
  (10,[lone elm47,lone elm47,lone elm47,lone elm47,lone elm47]),
  (5,[lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56])]
theorem provide334at55000 : Segment 22 9 55000000000000000 112000000000000000 :=
  Segment.high (x:=55000000000000000) (d:=2154) (I:=serve334at55000) (Or.inl Spectrum.ready22_9_55000_170_71) (by decide)
    q334Pass (by decide +kernel)

def serve334at112000 : Offers 22 9 112000000000000000 := book [
  (8,[lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone sur16]),
  (5,[lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone sur23]),
  (2,[lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone sur56])]
theorem provide334at112000 : Segment 22 9 112000000000000000 137200000000000000 :=
  Segment.high (x:=55000000000000000) (d:=1799) (I:=serve334at112000) (Or.inl Spectrum.ready22_9_55000_170_71) (by decide)
    q334Pass (by decide +kernel)

def serve335at18765 : Offers 23 9 18765000000000000 := book [
  (11,[lone ash1,lone ash1,lone ash1,lone ash1]),
  (6,[lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13]),
  (2,[lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38]),
  (2,[lone elm38,lone elm38,lone elm38,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone elm38,lone elm38,lone ash11,lone ash11,lone ash11])]
theorem provide335at18765 : Segment 23 9 18765000000000000 46000000000000000 :=
  Segment.high (x:=18765000000000000) (d:=2702) (I:=serve335at18765) (Or.inl Spectrum.ready23_9_18765_194_81) (by decide)
    q335Pass (by decide +kernel)

def serve335at46000 : Offers 23 9 46000000000000000 := book [
  (11,[lone ash25,lone ash10,lone ash10,lone ash10]),
  (6,[lone ash13,lone ash25,lone ash25,lone ash25,lone ash25,lone ash25,lone ash10,lone ash10,lone ash10,lone ash10,lone ash10,lone ash10]),
  (2,[lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone sur29,lone sur41,lone sur3,lone sur59]),
  (2,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone sur0,lone sur42,lone sur15,lone sur47]),
  (3,[lone ash11,lone sur36,lone sur2,lone sur52,lone sur17])]
theorem provide335at46000 : Segment 23 9 46000000000000000 55000000000000000 :=
  Segment.high (x:=18765000000000000) (d:=2591) (I:=serve335at46000) (Or.inl Spectrum.ready23_9_18765_194_81) (by decide)
    q335Pass (by decide +kernel)

def serve336at55000 : Offers 23 9 55000000000000000 := book [
  (10,[lone elm47,lone elm47,lone elm47,lone elm47,lone elm47]),
  (5,[lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone elm54,lone elm54,lone elm54,lone elm54,lone elm54,lone elm54,lone elm54]),
  (2,[lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone elm54,lone elm54,lone elm54]),
  (2,[lone ash56,lone ash56,lone ash56,lone ash56,lone ash56])]
theorem provide336at55000 : Segment 23 9 55000000000000000 112000000000000000 :=
  Segment.high (x:=55000000000000000) (d:=2317) (I:=serve336at55000) (Or.inl Spectrum.ready23_9_55000_158_66) (by decide)
    q336Pass (by decide +kernel)

def serve336at112000 : Offers 23 9 112000000000000000 := book [
  (9,[lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone sur16]),
  (5,[lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone elm54,lone elm54,lone elm54,lone elm54,lone elm54,lone elm54,lone sur23]),
  (2,[lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone elm54,lone elm54,lone sur28]),
  (2,[lone ash56,lone ash56,lone ash56,lone ash56,lone sur56])]
theorem provide336at112000 : Segment 23 9 112000000000000000 137200000000000000 :=
  Segment.high (x:=55000000000000000) (d:=1935) (I:=serve336at112000) (Or.inl Spectrum.ready23_9_55000_158_66) (by decide)
    q336Pass (by decide +kernel)

def serve337at19228 : Offers 18 10 19228000000000000 := book [
  (11,[lone ash13,lone ash13,lone ash13,lone ash13]),
  (6,[lone ash27,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38]),
  (2,[lone elm9,lone elm9,lone elm9,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (2,[lone elm9,lone elm9,lone elm9,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone elm9,lone elm9,lone ash11,lone ash11])]
theorem provide337at19228 : Segment 18 10 19228000000000000 46000000000000000 :=
  Segment.high (x:=19228000000000000) (d:=2575) (I:=serve337at19228) (Or.inl Spectrum.ready18_10_19228_203_85) (by decide)
    q337Pass (by decide +kernel)

def serve337at46000 : Offers 18 10 46000000000000000 := book [
  (9,[lone ash5,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13]),
  (5,[lone elm39,lone elm39,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38]),
  (2,[lone elm9,lone elm9,lone elm9,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5]),
  (2,[lone elm9,lone elm9,lone elm9,lone ash11,lone ash11,lone ash11,lone sur19,lone sur36,lone sur2,lone sur52,lone sur17]),
  (3,[lone sur1,lone sur55,lone sur34,lone sur58])]
theorem provide337at46000 : Segment 18 10 46000000000000000 83500000000000000 :=
  Segment.high (x:=19228000000000000) (d:=2134) (I:=serve337at46000) (Or.inl Spectrum.ready18_10_19228_203_85) (by decide)
    q337Pass (by decide +kernel)

def serve338at83500 : Offers 18 10 83500000000000000 := book [
  (10,[lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (5,[lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone elm54,lone elm54,lone elm54,lone elm54,lone elm54,lone elm54,lone elm54]),
  (2,[lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone elm54]),
  (2,[lone elm78,lone elm78,lone ash56])]
theorem provide338at83500 : Segment 18 10 83500000000000000 112000000000000000 :=
  Segment.high (x:=83500000000000000) (d:=2317) (I:=serve338at83500) (Or.inl Spectrum.ready18_10_83500_158_66) (by decide)
    q338Pass (by decide +kernel)

def serve338at112000 : Offers 18 10 112000000000000000 := book [
  (6,[lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (4,[lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone elm54,lone elm54,lone elm54,lone elm54,lone elm54,lone elm54,lone elm54]),
  (2,[lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone elm54]),
  (2,[lone elm78,lone elm78,lone ash56])]
theorem provide338at112000 : Segment 18 10 112000000000000000 189000000000000000 :=
  Segment.high (x:=83500000000000000) (d:=1150) (I:=serve338at112000) (Or.inl Spectrum.ready18_10_83500_158_66) (by decide)
    q338Pass (by decide +kernel)
end Pine71.Credits
end PartP16CreditParcel6
