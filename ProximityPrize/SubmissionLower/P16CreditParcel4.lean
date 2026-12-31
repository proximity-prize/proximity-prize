import ProximityPrize.SubmissionLower.P17CreditAsh0Group
import ProximityPrize.SubmissionLower.P17CreditAsh0Group
import ProximityPrize.SubmissionLower.P17CreditAsh0Group
import ProximityPrize.SubmissionLower.P16CreditAsh3
import ProximityPrize.SubmissionLower.P17CreditElm0Group
import ProximityPrize.SubmissionLower.P17CreditElm0Group
import ProximityPrize.SubmissionLower.P17CreditElm0Group
import ProximityPrize.SubmissionLower.P17CreditElm0Group
import ProximityPrize.SubmissionLower.P16CreditElm4
import ProximityPrize.SubmissionLower.P17CreditShiftGroup
import ProximityPrize.SubmissionLower.P16CreditSurge0
import ProximityPrize.SubmissionLower.P17CreditTimber10Group
import ProximityPrize.SubmissionLower.P17CreditTimber15Group
import ProximityPrize.SubmissionLower.P17CreditTimber15Group
import ProximityPrize.SubmissionLower.P17CreditTimber15Group
import ProximityPrize.SubmissionLower.P17CreditTimber15Group
import ProximityPrize.SubmissionLower.P17CreditTimber8Group
import ProximityPrize.SubmissionLower.P17CreditTimber8Group
import ProximityPrize.SubmissionLower.P17CreditWood10Group
import ProximityPrize.SubmissionLower.P17CreditWood7Group

set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Tests Raw Layers

def serve269at83500 : Offers 17 10 83500000000000000 := book [
  (10,[lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (5,[lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone elm54,lone elm54,lone elm54,lone elm54,lone elm54,lone elm54,lone elm54,lone elm54]),
  (2,[lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone elm54,lone elm54]),
  (2,[lone ash52,lone elm78,lone elm78,lone ash56])]
theorem provide269at83500 : Segment 17 10 83500000000000000 112000000000000000 :=
  Segment.high (x:=83500000000000000) (d:=2317) (I:=serve269at83500) (Or.inl Spectrum.ready17_10_83500_158_66) (by decide)
    q269Pass (by decide +kernel)

def serve269at112000 : Offers 17 10 112000000000000000 := book [
  (6,[lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (4,[lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone elm54,lone elm54,lone elm54,lone elm54,lone elm54,lone elm54,lone elm54,lone elm54]),
  (2,[lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone elm54,lone elm54]),
  (2,[lone ash52,lone elm78,lone elm78,lone ash56])]
theorem provide269at112000 : Segment 17 10 112000000000000000 189000000000000000 :=
  Segment.high (x:=83500000000000000) (d:=1150) (I:=serve269at112000) (Or.inl Spectrum.ready17_10_83500_158_66) (by decide)
    q269Pass (by decide +kernel)

def serve270at20850 : Offers 25 10 20850000000000000 := book [
  (12,[lone ash16,lone ash16,lone ash16]),
  (6,[lone ash38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38]),
  (2,[lone ash55,lone ash55,lone ash38,lone ash38,lone ash38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38]),
  (2,[lone ash55,lone ash55,lone ash38,lone ash38,lone ash38,lone ash38,lone elm38,lone elm38]),
  (3,[lone ash55])]
theorem provide270at20850 : Segment 25 10 20850000000000000 46000000000000000 :=
  Segment.high (x:=20850000000000000) (d:=2736) (I:=serve270at20850) (Or.inl Spectrum.ready25_10_20850_191_80) (by decide)
    q270Pass (by decide +kernel)

def serve270at46000 : Offers 25 10 46000000000000000 := book [
  (9,[lone ash25,lone ash10,lone ash10,lone ash10,lone ash10,lone ash10,lone ash10,lone ash10,lone sur64,lone sur32,lone sur32,lone sur32,lone sur32,lone sur32]),
  (5,[lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone sur41,lone sur3,lone sur59,lone sur50,lone sur14,lone sur32]),
  (2,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22]),
  (2,[lone ash11,lone ash11,lone sur52,lone sur17,lone sur38,lone sur65,lone sur6,lone sur61]),
  (3,[lone sur54])]
theorem provide270at46000 : Segment 25 10 46000000000000000 112000000000000000 :=
  Segment.high (x:=20850000000000000) (d:=1911) (I:=serve270at46000) (Or.inl Spectrum.ready25_10_20850_191_80) (by decide)
    q270Pass (by decide +kernel)

def serve270at112000 : Offers 25 10 112000000000000000 := book [
  (5,[lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone sur23,lone sur63,lone sur10,lone sur64,lone sur32,lone sur45,lone sur45,lone sur45,lone sur45]),
  (4,[lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone sur28,lone sur8,lone sur29,lone sur41,lone sur3,lone sur59,lone sur50,lone sur14,lone sur32]),
  (2,[lone ash33,lone ash33,lone ash33,lone sur13,lone sur27,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22]),
  (2,[lone sur36,lone sur2,lone sur52,lone sur17,lone sur38,lone sur65,lone sur6,lone sur61]),
  (3,[lone sur2])]
theorem provide270at112000 : Segment 25 10 112000000000000000 189000000000000000 :=
  Segment.high (x:=20850000000000000) (d:=949) (I:=serve270at112000) (Or.inl Spectrum.ready25_10_20850_191_80) (by decide)
    q270Pass (by decide +kernel)

def serve271at20850 : Offers 26 10 20850000000000000 := book [
  (12,[lone ash16,lone ash16,lone elm59]),
  (6,[lone ash38,lone ash38,lone ash38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone ash57,lone ash57,lone ash57,lone ash57]),
  (2,[lone elm44,lone ash38,lone ash38,lone ash38,lone ash38,lone ash38,lone ash38,lone elm38,lone elm38,lone elm38,lone elm24,lone elm24,lone elm24]),
  (2,[lone elm44,lone ash38,lone ash38,lone ash38,lone ash38,lone ash38,lone ash38,lone elm38]),
  (3,[lone ash38])]
theorem provide271at20850 : Segment 26 10 20850000000000000 46000000000000000 :=
  Segment.high (x:=20850000000000000) (d:=2880) (I:=serve271at20850) (Or.inl Spectrum.ready26_10_20850_182_76) (by decide)
    q271Pass (by decide +kernel)

def serve271at46000 : Offers 26 10 46000000000000000 := book [
  (9,[lone ash10,lone ash10,lone ash10,lone elm14,lone elm14,lone elm14,lone elm14,lone elm14,lone sur32,lone sur32,lone sur32,lone sur32,lone sur32]),
  (5,[lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm14,lone sur3,lone sur59,lone sur50,lone sur14,lone sur32,lone sur32]),
  (2,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22,lone sur59]),
  (2,[lone ash11,lone ash11,lone sur17,lone sur38,lone sur65,lone sur6,lone sur61,lone sur47]),
  (3,[lone sur18])]
theorem provide271at46000 : Segment 26 10 46000000000000000 112000000000000000 :=
  Segment.high (x:=20850000000000000) (d:=2012) (I:=serve271at46000) (Or.inl Spectrum.ready26_10_20850_182_76) (by decide)
    q271Pass (by decide +kernel)

def serve271at112000 : Offers 26 10 112000000000000000 := book [
  (6,[lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone sur23,lone sur63,lone sur10,lone sur64,lone sur32,lone sur45,lone sur45,lone sur45,lone sur45]),
  (4,[lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone sur28,lone sur8,lone sur29,lone sur41,lone sur3,lone sur59,lone sur50,lone sur14,lone sur32,lone sur45]),
  (2,[lone ash33,lone ash33,lone sur13,lone sur27,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22,lone sur59]),
  (2,[lone sur2,lone sur52,lone sur17,lone sur38,lone sur65,lone sur6,lone sur61,lone sur47]),
  (3,[lone sur18])]
theorem provide271at112000 : Segment 26 10 112000000000000000 175000000000000000 :=
  Segment.high (x:=20850000000000000) (d:=1183) (I:=serve271at112000) (Or.inl Spectrum.ready26_10_20850_182_76) (by decide)
    q271Pass (by decide +kernel)

def serve272at20850 : Offers 27 10 20850000000000000 := book [
  (12,[lone ash16,lone elm59,lone elm59]),
  (6,[lone ash38,lone ash38,lone ash38,lone ash38,lone ash38,lone elm38,lone elm38,lone elm59,lone ash57,lone ash57,lone ash57,lone ash57]),
  (2,[lone elm44,lone elm44,lone ash38,lone ash38,lone ash38,lone ash38,lone ash38,lone ash38,lone ash38,lone elm38,lone elm24,lone elm24]),
  (2,[lone elm44,lone elm44,lone ash38,lone ash38,lone ash38,lone ash38,lone ash38]),
  (3,[lone elm44])]
theorem provide272at20850 : Segment 27 10 20850000000000000 46000000000000000 :=
  Segment.high (x:=20850000000000000) (d:=2880) (I:=serve272at20850) (Or.inl Spectrum.ready27_10_20850_182_76) (by decide)
    q272Pass (by decide +kernel)

def serve272at46000 : Offers 27 10 46000000000000000 := book [
  (9,[lone ash10,lone ash10,lone ash10,lone elm14,lone elm14,lone elm14,lone elm14,lone sur32,lone sur32,lone sur32,lone sur32,lone sur32,lone sur32]),
  (5,[lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone sur3,lone sur59,lone sur50,lone sur14,lone sur32,lone sur32]),
  (2,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22,lone sur59]),
  (2,[lone ash11,lone sur17,lone sur38,lone sur65,lone sur6,lone sur61,lone sur47]),
  (3,[lone sur70])]
theorem provide272at46000 : Segment 27 10 46000000000000000 112000000000000000 :=
  Segment.high (x:=20850000000000000) (d:=2012) (I:=serve272at46000) (Or.inl Spectrum.ready27_10_20850_182_76) (by decide)
    q272Pass (by decide +kernel)

def serve272at112000 : Offers 27 10 112000000000000000 := book [
  (6,[lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone sur23,lone sur63,lone sur10,lone sur64,lone sur32,lone sur45,lone sur45,lone sur45,lone sur45,lone sur45]),
  (4,[lone ash33,lone ash33,lone ash33,lone ash33,lone sur28,lone sur8,lone sur29,lone sur41,lone sur3,lone sur59,lone sur50,lone sur14,lone sur32,lone sur45]),
  (2,[lone ash33,lone sur13,lone sur27,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22,lone sur59]),
  (2,[lone sur52,lone sur17,lone sur38,lone sur65,lone sur6,lone sur61,lone sur47]),
  (3,[lone sur70])]
theorem provide272at112000 : Segment 27 10 112000000000000000 175000000000000000 :=
  Segment.high (x:=20850000000000000) (d:=1183) (I:=serve272at112000) (Or.inl Spectrum.ready27_10_20850_182_76) (by decide)
    q272Pass (by decide +kernel)

def serve273at20850 : Offers 28 10 20850000000000000 := book [
  (13,[lone ash57,lone ash57]),
  (6,[lone ash57,lone ash57,lone ash57,lone ash57,lone ash57,lone ash57,lone ash57,lone ash57,lone ash57,lone ash57,lone ash57,lone ash57]),
  (2,[lone elm24,lone elm24,lone elm24,lone elm24,lone elm24,lone elm24,lone elm24,lone elm24,lone elm24,lone elm24,lone elm24,lone elm24]),
  (2,[lone elm24,lone elm24,lone elm24,lone elm24,lone elm24,lone elm24,lone elm24]),
  (3,[lone elm24])]
theorem provide273at20850 : Segment 28 10 20850000000000000 46000000000000000 :=
  Segment.high (x:=20850000000000000) (d:=3083) (I:=serve273at20850) (Or.inl Spectrum.ready28_10_20850_170_71) (by decide)
    q273Pass (by decide +kernel)

def serve273at46000 : Offers 28 10 46000000000000000 := book [
  (10,[lone elm14,lone elm14,lone elm14,lone elm14,lone elm14]),
  (5,[lone ash52,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52,lone sur3,lone sur59,lone sur50,lone sur14,lone sur32,lone sur32,lone sur32]),
  (2,[lone elm24,lone ash52,lone ash52,lone ash52,lone ash52,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22,lone sur59,lone sur50]),
  (2,[lone elm24,lone sur38,lone sur65,lone sur6,lone sur61,lone sur47,lone sur5]),
  (3,[lone sur38])]
theorem provide273at46000 : Segment 28 10 46000000000000000 112000000000000000 :=
  Segment.high (x:=20850000000000000) (d:=2154) (I:=serve273at46000) (Or.inl Spectrum.ready28_10_20850_170_71) (by decide)
    q273Pass (by decide +kernel)

def serve273at112000 : Offers 28 10 112000000000000000 := book [
  (6,[lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone sur23,lone sur63,lone sur10,lone sur64,lone sur32,lone sur45,lone sur45,lone sur45,lone sur45,lone sur45]),
  (4,[lone ash56,lone ash56,lone ash56,lone sur28,lone sur8,lone sur29,lone sur41,lone sur3,lone sur59,lone sur50,lone sur14,lone sur32,lone sur45,lone sur45]),
  (2,[lone ash56,lone sur27,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22,lone sur59,lone sur50]),
  (2,[lone sur17,lone sur38,lone sur65,lone sur6,lone sur61,lone sur47,lone sur5]),
  (3,[lone sur38])]
theorem provide273at112000 : Segment 28 10 112000000000000000 175000000000000000 :=
  Segment.high (x:=20850000000000000) (d:=1266) (I:=serve273at112000) (Or.inl Spectrum.ready28_10_20850_170_71) (by decide)
    q273Pass (by decide +kernel)

def serve274at20850 : Offers 29 10 20850000000000000 := book [
  (13,[lone ash57,lone ash57]),
  (6,[lone elm2,lone ash57,lone ash57,lone ash57,lone ash57,lone ash57,lone ash57,lone ash57,lone ash57,lone ash57,lone ash57]),
  (2,[lone elm24,lone elm24,lone elm24,lone elm24,lone elm24,lone elm24,lone elm24,lone elm24,lone elm24,lone elm24,lone elm24]),
  (2,[lone elm24,lone elm24,lone elm24,lone elm24,lone elm24,lone elm24,lone elm24])]
theorem provide274at20850 : Segment 29 10 20850000000000000 46000000000000000 :=
  Segment.high (x:=20850000000000000) (d:=3083) (I:=serve274at20850) (Or.inl Spectrum.ready29_10_20850_170_71) (by decide)
    q274Pass (by decide +kernel)

def serve274at46000 : Offers 29 10 46000000000000000 := book [
  (10,[lone elm14,lone elm14,lone elm14,lone elm14,lone sur32]),
  (5,[lone ash52,lone ash52,lone ash52,lone ash52,lone ash52,lone sur3,lone sur59,lone sur50,lone sur14,lone sur32,lone sur32,lone sur32]),
  (2,[lone elm24,lone elm24,lone ash52,lone ash52,lone ash52,lone sur5,lone sur51,lone sur57,lone sur22,lone sur59,lone sur50]),
  (2,[lone sur38,lone sur65,lone sur6,lone sur61,lone sur61,lone sur5,lone sur51])]
theorem provide274at46000 : Segment 29 10 46000000000000000 112000000000000000 :=
  Segment.high (x:=20850000000000000) (d:=2154) (I:=serve274at46000) (Or.inl Spectrum.ready29_10_20850_170_71) (by decide)
    q274Pass (by decide +kernel)

def serve274at112000 : Offers 29 10 112000000000000000 := book [
  (6,[lone ash56,lone ash56,lone ash56,lone ash56,lone sur23,lone sur63,lone sur10,lone sur64,lone sur32,lone sur45,lone sur45,lone sur45,lone sur45,lone sur45,lone sur68]),
  (4,[lone ash56,lone ash56,lone ash56,lone sur8,lone sur29,lone sur41,lone sur3,lone sur59,lone sur50,lone sur14,lone sur32,lone sur45,lone sur45]),
  (2,[lone sur27,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22,lone sur59,lone sur50]),
  (2,[lone sur38,lone sur65,lone sur6,lone sur61,lone sur47,lone sur5,lone sur51])]
theorem provide274at112000 : Segment 29 10 112000000000000000 175000000000000000 :=
  Segment.high (x:=20850000000000000) (d:=1266) (I:=serve274at112000) (Or.inl Spectrum.ready29_10_20850_170_71) (by decide)
    q274Pass (by decide +kernel)

def serve275at20850 : Offers 30 10 20850000000000000 := book [
  (0,[]),
  (7,[lone elm2,lone ash57,lone ash31,lone ash31,lone ash31,lone ash31,lone ash31,lone ash31,lone ash31,lone ash31]),
  (2,[lone elm24,lone elm24,lone elm24,lone elm24,lone elm24,lone elm24,lone elm24,lone ash31,lone ash31,lone ash31,lone ash31]),
  (2,[lone elm24,lone elm24,lone elm24,lone elm24,lone elm24,lone elm24])]
theorem provide275at20850 : Segment 30 10 20850000000000000 46000000000000000 :=
  Segment.high (x:=20850000000000000) (d:=3589) (I:=serve275at20850) (Or.inl Spectrum.ready30_10_20850_146_61) (by decide)
    q275Pass (by decide +kernel)

def serve275at46000 : Offers 30 10 46000000000000000 := book [
  (11,[lone ash31,lone ash31,lone sur32,lone sur32]),
  (5,[lone elm72,lone ash53,lone elm66,lone elm66,lone ash31,lone sur59,lone sur50,lone sur14,lone sur32,lone sur32,lone sur32,lone sur32]),
  (2,[lone elm24,lone elm72,lone elm18,lone elm18,lone sur5,lone sur51,lone sur57,lone sur22,lone sur59,lone sur50,lone sur14]),
  (2,[lone sur65,lone sur6,lone sur61,lone sur61,lone sur5,lone sur51])]
theorem provide275at46000 : Segment 30 10 46000000000000000 112000000000000000 :=
  Segment.high (x:=20850000000000000) (d:=2507) (I:=serve275at46000) (Or.inl Spectrum.ready30_10_20850_146_61) (by decide)
    q275Pass (by decide +kernel)

def serve275at112000 : Offers 30 10 112000000000000000 := book [
  (7,[lone elm54,lone elm54,lone elm54,lone sur63,lone sur10,lone sur64,lone sur32,lone sur45,lone sur45,lone sur45,lone sur45,lone sur45,lone sur68]),
  (4,[lone elm54,lone elm54,lone sur8,lone sur29,lone sur41,lone sur3,lone sur59,lone sur50,lone sur14,lone sur32,lone sur45,lone sur45,lone sur45]),
  (2,[lone sur0,lone sur42,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22,lone sur59,lone sur50,lone sur14]),
  (2,[lone sur65,lone sur6,lone sur61,lone sur47,lone sur5,lone sur51])]
theorem provide275at112000 : Segment 30 10 112000000000000000 175000000000000000 :=
  Segment.high (x:=20850000000000000) (d:=1474) (I:=serve275at112000) (Or.inl Spectrum.ready30_10_20850_146_61) (by decide)
    q275Pass (by decide +kernel)

def serve276at22026 : Offers 18 12 22026000000000000 := book [
  (12,[lone ash38,lone ash38,lone ash38]),
  (6,[lone ash55,lone ash55,lone ash55,lone ash55,lone ash55,lone ash38,lone ash38,lone ash38,lone ash38,lone ash38,lone ash38,lone ash38]),
  (2,[lone elm27,lone ash39,lone ash55,lone ash55,lone ash55,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38]),
  (2,[lone elm27,lone ash39,lone ash55,lone ash55,lone ash55])]
theorem provide276at22026 : Segment 18 12 22026000000000000 46000000000000000 :=
  Segment.high (x:=22026000000000000) (d:=2736) (I:=serve276at22026) (Or.inl Spectrum.ready18_12_22026_191_80) (by decide)
    q276Pass (by decide +kernel)

def serve276at46000 : Offers 18 12 46000000000000000 := book [
  (9,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22,lone sur59,lone sur50]),
  (5,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone sur52,lone sur17,lone sur38,lone sur65,lone sur6,lone sur61,lone sur47,lone sur5]),
  (2,[lone ash11,lone ash11,lone ash11,lone sur34,lone sur58,lone sur9,lone sur69,lone sur54,lone sur54,lone sur18,lone sur70]),
  (2,[lone sur21,lone sur21,lone sur21,lone sur34,lone sur37])]
theorem provide276at46000 : Segment 18 12 46000000000000000 112000000000000000 :=
  Segment.high (x:=22026000000000000) (d:=1911) (I:=serve276at46000) (Or.inl Spectrum.ready18_12_22026_191_80) (by decide)
    q276Pass (by decide +kernel)

def serve276at112000 : Offers 18 12 112000000000000000 := book [
  (6,[lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone sur13,lone sur27,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22,lone sur59,lone sur50]),
  (4,[lone ash33,lone ash33,lone sur30,lone sur7,lone sur19,lone sur36,lone sur2,lone sur52,lone sur17,lone sur38,lone sur65,lone sur6,lone sur61,lone sur47,lone sur5]),
  (2,[lone sur53,lone sur1,lone sur55,lone sur34,lone sur58,lone sur9,lone sur69,lone sur54,lone sur2,lone sur18,lone sur70]),
  (2,[lone sur53,lone sur1,lone sur55,lone sur34,lone sur37])]
theorem provide276at112000 : Segment 18 12 112000000000000000 175000000000000000 :=
  Segment.high (x:=22026000000000000) (d:=1124) (I:=serve276at112000) (Or.inl Spectrum.ready18_12_22026_191_80) (by decide)
    q276Pass (by decide +kernel)

def serve277at22317 : Offers 19 12 22317000000000000 := book [
  (11,[lone ash55,lone ash55,lone ash55,lone elm2]),
  (6,[lone ash55,lone ash55,lone ash55,lone ash55,lone ash38,lone ash38,lone ash38,lone ash38,lone ash38,lone ash38,lone ash38,lone ash38]),
  (2,[lone elm27,lone ash40,lone ash55,lone ash55,lone ash55,lone ash55,lone ash55,lone ash55,lone ash38,lone ash38,lone ash38]),
  (2,[lone elm27,lone ash40,lone ash55,lone ash55,lone ash55])]
theorem provide277at22317 : Segment 19 12 22317000000000000 46000000000000000 :=
  Segment.high (x:=22317000000000000) (d:=2575) (I:=serve277at22317) (Or.inl Spectrum.ready19_12_22317_203_85) (by decide)
    q277Pass (by decide +kernel)

def serve277at46000 : Offers 19 12 46000000000000000 := book [
  (8,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22,lone sur59,lone sur50]),
  (5,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone sur17,lone sur38,lone sur65,lone sur6,lone sur61,lone sur47,lone sur5,lone sur51]),
  (2,[lone elm9,lone elm9,lone elm9,lone sur58,lone sur9,lone sur69,lone sur54,lone sur54,lone sur18,lone sur70,lone sur38]),
  (2,[lone sur21,lone sur21,lone sur21,lone sur37,lone sur9])]
theorem provide277at46000 : Segment 19 12 46000000000000000 112000000000000000 :=
  Segment.high (x:=22317000000000000) (d:=1799) (I:=serve277at46000) (Or.inl Spectrum.ready19_12_22317_203_85) (by decide)
    q277Pass (by decide +kernel)

def serve277at112000 : Offers 19 12 112000000000000000 := book [
  (6,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone sur13,lone sur27,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22,lone sur59,lone sur50]),
  (4,[lone elm9,lone sur30,lone sur7,lone sur19,lone sur36,lone sur2,lone sur52,lone sur17,lone sur38,lone sur65,lone sur6,lone sur61,lone sur47,lone sur5,lone sur51]),
  (2,[lone sur1,lone sur55,lone sur34,lone sur58,lone sur9,lone sur69,lone sur54,lone sur2,lone sur18,lone sur70,lone sur38]),
  (2,[lone sur1,lone sur55,lone sur34,lone sur37,lone sur9])]
theorem provide277at112000 : Segment 19 12 112000000000000000 175000000000000000 :=
  Segment.high (x:=22317000000000000) (d:=1058) (I:=serve277at112000) (Or.inl Spectrum.ready19_12_22317_203_85) (by decide)
    q277Pass (by decide +kernel)

def serve278at22608 : Offers 20 12 22608000000000000 := book [
  (10,[lone ash55,lone ash55,lone ash55,lone ash55,lone ash55]),
  (5,[lone ash55,lone ash55,lone ash55,lone ash55,lone ash55,lone ash55,lone ash55,lone ash55,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2]),
  (2,[lone ash40,lone ash40,lone ash40,lone ash55,lone ash55,lone ash55,lone ash55,lone ash55,lone ash55,lone ash55,lone ash55]),
  (2,[lone ash40,lone ash40,lone ash40,lone ash55,lone ash55])]
theorem provide278at22608 : Segment 20 12 22608000000000000 46000000000000000 :=
  Segment.high (x:=22608000000000000) (d:=2379) (I:=serve278at22608) (Or.inl Spectrum.ready20_12_22608_220_92) (by decide)
    q278Pass (by decide +kernel)

def serve278at46000 : Offers 20 12 46000000000000000 := book [
  (8,[lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone sur5,lone sur51,lone sur57,lone sur22,lone sur59,lone sur50,lone sur14]),
  (4,[lone ash55,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone sur17,lone sur38,lone sur65,lone sur6,lone sur61,lone sur61,lone sur5,lone sur51]),
  (2,[lone ash55,lone ash55,lone ash55,lone sur9,lone sur69,lone sur54,lone sur54,lone sur18,lone sur70,lone sur38,lone sur65]),
  (2,[lone sur21,lone sur21,lone sur37,lone sur9,lone sur69])]
theorem provide278at46000 : Segment 20 12 46000000000000000 112000000000000000 :=
  Segment.high (x:=22608000000000000) (d:=1662) (I:=serve278at46000) (Or.inl Spectrum.ready20_12_22608_220_92) (by decide)
    q278Pass (by decide +kernel)

def serve278at112000 : Offers 20 12 112000000000000000 := book [
  (5,[lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone sur27,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22,lone sur59,lone sur50,lone sur14]),
  (4,[lone elm39,lone sur7,lone sur19,lone sur36,lone sur2,lone sur52,lone sur17,lone sur38,lone sur65,lone sur6,lone sur61,lone sur47,lone sur5,lone sur51]),
  (2,[lone sur55,lone sur34,lone sur58,lone sur9,lone sur69,lone sur54,lone sur2,lone sur18,lone sur70,lone sur38,lone sur65]),
  (2,[lone sur55,lone sur34,lone sur37,lone sur9,lone sur69])]
theorem provide278at112000 : Segment 20 12 112000000000000000 175000000000000000 :=
  Segment.high (x:=22608000000000000) (d:=977) (I:=serve278at112000) (Or.inl Spectrum.ready20_12_22608_220_92) (by decide)
    q278Pass (by decide +kernel)

def serve279at22899 : Offers 21 12 22899000000000000 := book [
  (10,[lone ash12,lone ash12,lone elm2,lone elm2,lone elm2]),
  (5,[lone ash40,lone ash55,lone ash55,lone ash55,lone ash55,lone ash55,lone ash55,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2]),
  (2,[lone ash40,lone ash40,lone ash40,lone ash40,lone ash55,lone ash55,lone ash55,lone ash55,lone ash55,lone ash55,lone elm2]),
  (2,[lone ash40,lone ash40,lone ash40,lone ash40])]
theorem provide279at22899 : Segment 21 12 22899000000000000 46000000000000000 :=
  Segment.high (x:=22899000000000000) (d:=2405) (I:=serve279at22899) (Or.inl Spectrum.ready21_12_22899_217_91) (by decide)
    q279Pass (by decide +kernel)

def serve279at46000 : Offers 21 12 46000000000000000 := book [
  (8,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone sur5,lone sur51,lone sur57,lone sur22,lone sur22,lone sur50,lone sur14,lone sur14]),
  (4,[lone ash55,lone ash55,lone ash55,lone elm9,lone elm9,lone elm9,lone sur38,lone sur65,lone sur6,lone sur61,lone sur61,lone sur5,lone sur51,lone sur57]),
  (2,[lone ash55,lone ash55,lone sur9,lone sur69,lone sur54,lone sur54,lone sur18,lone sur70,lone sur38,lone sur65,lone sur6]),
  (2,[lone sur21,lone sur37,lone sur37,lone sur69])]
theorem provide279at46000 : Segment 21 12 46000000000000000 112000000000000000 :=
  Segment.high (x:=22899000000000000) (d:=1680) (I:=serve279at46000) (Or.inl Spectrum.ready21_12_22899_217_91) (by decide)
    q279Pass (by decide +kernel)

def serve279at112000 : Offers 21 12 112000000000000000 := book [
  (5,[lone elm39,lone elm39,lone elm9,lone elm9,lone elm9,lone sur27,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22,lone sur59,lone sur50,lone sur14,lone sur32]),
  (4,[lone sur7,lone sur19,lone sur36,lone sur2,lone sur52,lone sur17,lone sur38,lone sur65,lone sur6,lone sur61,lone sur47,lone sur5,lone sur51,lone sur57]),
  (2,[lone sur34,lone sur58,lone sur9,lone sur69,lone sur54,lone sur2,lone sur18,lone sur70,lone sur38,lone sur65,lone sur6]),
  (2,[lone sur34,lone sur37,lone sur9,lone sur69])]
theorem provide279at112000 : Segment 21 12 112000000000000000 175000000000000000 :=
  Segment.high (x:=22899000000000000) (d:=988) (I:=serve279at112000) (Or.inl Spectrum.ready21_12_22899_217_91) (by decide)
    q279Pass (by decide +kernel)

def serve280at23190 : Offers 22 12 23190000000000000 := book [
  (10,[lone ash12,lone elm2,lone elm2,lone elm2,lone elm2]),
  (5,[lone ash40,lone ash12,lone ash55,lone ash55,lone ash55,lone ash55,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2]),
  (2,[lone ash40,lone ash40,lone ash40,lone ash40,lone ash12,lone ash12,lone ash55,lone ash55,lone ash55,lone elm2]),
  (2,[lone ash40,lone ash40,lone ash40,lone ash40])]
theorem provide280at23190 : Segment 22 12 23190000000000000 46000000000000000 :=
  Segment.high (x:=23190000000000000) (d:=2405) (I:=serve280at23190) (Or.inl Spectrum.ready22_12_23190_217_91) (by decide)
    q280Pass (by decide +kernel)
end Pine71.Credits
