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
import ProximityPrize.SubmissionLower.P17CreditTimber10Group
import ProximityPrize.SubmissionLower.P17CreditTimber15Group
import ProximityPrize.SubmissionLower.P17CreditTimber15Group
import ProximityPrize.SubmissionLower.P17CreditTimber15Group
import ProximityPrize.SubmissionLower.P17CreditTimber15Group
import ProximityPrize.SubmissionLower.P17CreditTimber10Group
import ProximityPrize.SubmissionLower.P17CreditWood2Group
import ProximityPrize.SubmissionLower.P17CreditWood2Group
import ProximityPrize.SubmissionLower.P17CreditWood2Group

set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Tests Raw Layers

def serve86at18765 : Offers 24 9 18765000000000000 := book [
  (12,[lone ash1,lone ash1,lone ash1]),
  (6,[lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash18,lone ash18,lone ash18,lone ash18]),
  (2,[lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone ash18,lone ash18,lone ash18,lone ash18]),
  (2,[lone elm38,lone elm38,lone elm38,lone elm38,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone elm24]),
  (3,[lone elm38,lone elm38,lone elm38,lone elm38,lone ash11])]
theorem provide86at18765 : Segment 24 9 18765000000000000 46000000000000000 :=
  Segment.high (x:=18765000000000000) (d:=2880) (I:=serve86at18765) (Or.inl Spectrum.ready24_9_18765_182_76) (by decide)
    q86Pass (by decide +kernel)

def serve86at46000 : Offers 24 9 46000000000000000 := book [
  (9,[lone ash25,lone ash25,lone ash10,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone sur45,lone sur45,lone sur45,lone sur45,lone sur45]),
  (5,[lone ash13,lone ash25,lone ash25,lone ash25,lone ash25,lone ash25,lone ash10,lone elm47,lone elm47,lone ash56,lone ash56,lone ash56,lone sur10,lone sur64,lone sur32,lone sur45]),
  (2,[lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm47,lone sur29,lone sur41,lone sur3,lone sur59,lone sur50]),
  (2,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5]),
  (3,[lone sur36,lone sur2,lone sur52,lone sur17,lone sur38])]
theorem provide86at46000 : Segment 24 9 46000000000000000 112000000000000000 :=
  Segment.high (x:=18765000000000000) (d:=2012) (I:=serve86at46000) (Or.inl Spectrum.ready24_9_18765_182_76) (by decide)
    q86Pass (by decide +kernel)

def serve86at112000 : Offers 24 9 112000000000000000 := book [
  (8,[lone ash25,lone ash25,lone ash25,lone ash10,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone sur16,lone sur16,lone sur45,lone sur33,lone sur33,lone sur33,lone sur26]),
  (4,[lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone ash56,lone sur23,lone sur63,lone sur10,lone sur64,lone sur32,lone sur45]),
  (2,[lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone sur28,lone sur8,lone sur29,lone sur41,lone sur3,lone sur59,lone sur50]),
  (2,[lone ash33,lone ash33,lone ash33,lone sur56,lone sur13,lone sur27,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5]),
  (3,[lone sur36,lone sur2,lone sur52,lone sur17,lone sur38])]
theorem provide86at112000 : Segment 24 9 112000000000000000 137200000000000000 :=
  Segment.high (x:=18765000000000000) (d:=1680) (I:=serve86at112000) (Or.inl Spectrum.ready24_9_18765_182_76) (by decide)
    q86Pass (by decide +kernel)

def serve87at18765 : Offers 25 9 18765000000000000 := book [
  (12,[lone ash1,lone ash1,lone ash1]),
  (6,[lone elm40,lone ash16,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash18,lone ash18,lone ash18,lone ash18]),
  (2,[lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone ash18,lone ash18,lone ash18]),
  (2,[lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone elm38,lone elm38,lone elm38,lone elm38])]
theorem provide87at18765 : Segment 25 9 18765000000000000 46000000000000000 :=
  Segment.high (x:=18765000000000000) (d:=2880) (I:=serve87at18765) (Or.inl Spectrum.ready25_9_18765_182_76) (by decide)
    q87Pass (by decide +kernel)

def serve87at46000 : Offers 25 9 46000000000000000 := book [
  (9,[lone ash25,lone ash10,lone ash10,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone sur45,lone sur45,lone sur45,lone sur45,lone sur45]),
  (5,[lone ash25,lone ash25,lone ash25,lone ash25,lone ash25,lone ash10,lone ash10,lone elm47,lone elm47,lone ash56,lone ash56,lone sur10,lone sur64,lone sur32,lone sur32,lone sur32]),
  (2,[lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone sur29,lone sur41,lone sur3,lone sur59,lone sur50]),
  (2,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone sur42,lone sur15,lone sur47,lone sur5]),
  (3,[lone sur2,lone sur52,lone sur17,lone sur38])]
theorem provide87at46000 : Segment 25 9 46000000000000000 112000000000000000 :=
  Segment.high (x:=18765000000000000) (d:=2012) (I:=serve87at46000) (Or.inl Spectrum.ready25_9_18765_182_76) (by decide)
    q87Pass (by decide +kernel)

def serve87at112000 : Offers 25 9 112000000000000000 := book [
  (9,[lone ash25,lone ash10,lone ash10,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone sur16,lone sur16,lone sur45,lone sur33,lone sur33,lone sur33,lone sur26]),
  (5,[lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone sur23,lone sur63,lone sur10,lone sur64,lone sur32,lone sur45,lone sur45]),
  (2,[lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone sur28,lone sur8,lone sur29,lone sur41,lone sur3,lone sur59,lone sur50]),
  (2,[lone ash33,lone ash33,lone ash33,lone sur13,lone sur27,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5]),
  (3,[lone sur2,lone sur52,lone sur17,lone sur38])]
theorem provide87at112000 : Segment 25 9 112000000000000000 123200000000000000 :=
  Segment.high (x:=18765000000000000) (d:=1864) (I:=serve87at112000) (Or.inl Spectrum.ready25_9_18765_182_76) (by decide)
    q87Pass (by decide +kernel)

def serve88at18765 : Offers 26 9 18765000000000000 := book [
  (13,[lone ash30,lone elm59]),
  (6,[lone ash16,lone ash16,lone ash57,lone ash57,lone ash57,lone ash57,lone ash18,lone ash18,lone ash18,lone ash18,lone ash18,lone ash18]),
  (2,[lone elm44,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone ash57,lone ash57,lone ash57,lone ash57,lone ash18,lone ash18,lone ash18,lone ash18]),
  (2,[lone ash55,lone ash38,lone elm24,lone elm24,lone elm24,lone elm24,lone elm24,lone elm24,lone elm24,lone elm24]),
  (3,[lone ash38,lone elm24,lone elm24,lone elm24])]
theorem provide88at18765 : Segment 26 9 18765000000000000 46000000000000000 :=
  Segment.high (x:=18765000000000000) (d:=3083) (I:=serve88at18765) (Or.inl Spectrum.ready26_9_18765_170_71) (by decide)
    q88Pass (by decide +kernel)

def serve88at46000 : Offers 26 9 46000000000000000 := book [
  (10,[lone elm47,lone elm47,lone elm47,lone elm47,lone elm47]),
  (5,[lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone sur10,lone sur64,lone sur32]),
  (2,[lone ash52,lone ash52,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone sur29,lone sur41,lone sur3,lone sur59,lone sur50]),
  (2,[lone ash52,lone ash52,lone ash52,lone ash56,lone ash56,lone sur42,lone sur15,lone sur47,lone sur5,lone sur51]),
  (3,[lone sur52,lone sur17,lone sur38,lone sur65])]
theorem provide88at46000 : Segment 26 9 46000000000000000 112000000000000000 :=
  Segment.high (x:=18765000000000000) (d:=2154) (I:=serve88at46000) (Or.inl Spectrum.ready26_9_18765_170_71) (by decide)
    q88Pass (by decide +kernel)

def serve88at112000 : Offers 26 9 112000000000000000 := book [
  (9,[lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone sur16,lone sur16,lone sur45,lone sur33,lone sur33,lone sur33,lone sur26]),
  (5,[lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone sur23,lone sur63,lone sur10,lone sur64,lone sur32,lone sur45,lone sur45]),
  (2,[lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone sur28,lone sur8,lone sur29,lone sur41,lone sur3,lone sur59,lone sur50]),
  (2,[lone ash56,lone ash56,lone sur13,lone sur27,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5,lone sur51]),
  (3,[lone sur52,lone sur17,lone sur38,lone sur65])]
theorem provide88at112000 : Segment 26 9 112000000000000000 123200000000000000 :=
  Segment.high (x:=18765000000000000) (d:=1996) (I:=serve88at112000) (Or.inl Spectrum.ready26_9_18765_170_71) (by decide)
    q88Pass (by decide +kernel)

def serve89at18765 : Offers 27 9 18765000000000000 := book [
  (14,[lone elm59]),
  (6,[lone ash16,lone ash57,lone ash57,lone ash57,lone ash57,lone ash18,lone ash18,lone ash18,lone ash18,lone ash18,lone ash18,lone ash18]),
  (2,[lone ash38,lone ash38,lone ash38,lone elm38,lone elm38,lone ash57,lone ash57,lone ash57,lone ash57,lone ash57,lone ash18,lone ash18,lone ash18,lone ash18]),
  (2,[lone ash38,lone elm24,lone elm24,lone elm24,lone elm24,lone elm24,lone elm24,lone elm24,lone elm24]),
  (3,[lone elm24,lone elm24,lone elm24])]
theorem provide89at18765 : Segment 27 9 18765000000000000 46000000000000000 :=
  Segment.high (x:=18765000000000000) (d:=3317) (I:=serve89at18765) (Or.inl Spectrum.ready27_9_18765_158_66) (by decide)
    q89Pass (by decide +kernel)

def serve89at46000 : Offers 27 9 46000000000000000 := book [
  (10,[lone elm47,lone elm47,lone elm47,lone elm47,lone elm47]),
  (5,[lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone elm54,lone elm54,lone elm54,lone elm54,lone sur10,lone sur64,lone sur32,lone sur32]),
  (2,[lone ash52,lone ash52,lone ash52,lone ash52,lone ash56,lone ash56,lone ash56,lone ash56,lone elm54,lone sur41,lone sur3,lone sur59,lone sur50,lone sur14]),
  (2,[lone ash52,lone ash52,lone ash52,lone ash52,lone sur42,lone sur15,lone sur47,lone sur5,lone sur51]),
  (3,[lone sur17,lone sur38,lone sur65])]
theorem provide89at46000 : Segment 27 9 46000000000000000 112000000000000000 :=
  Segment.high (x:=18765000000000000) (d:=2317) (I:=serve89at46000) (Or.inl Spectrum.ready27_9_18765_158_66) (by decide)
    q89Pass (by decide +kernel)

def serve89at112000 : Offers 27 9 112000000000000000 := book [
  (10,[lone elm47,lone elm47,lone elm47,lone elm47,lone elm47]),
  (5,[lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone elm54,lone elm54,lone sur23,lone sur63,lone sur10,lone sur64,lone sur32,lone sur45]),
  (2,[lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone sur28,lone sur8,lone sur29,lone sur41,lone sur3,lone sur59,lone sur50,lone sur14]),
  (2,[lone ash56,lone sur13,lone sur27,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5,lone sur51]),
  (3,[lone sur17,lone sur38,lone sur65])]
theorem provide89at112000 : Segment 27 9 112000000000000000 123200000000000000 :=
  Segment.high (x:=18765000000000000) (d:=2147) (I:=serve89at112000) (Or.inl Spectrum.ready27_9_18765_158_66) (by decide)
    q89Pass (by decide +kernel)

def serve90at18765 : Offers 28 9 18765000000000000 := book [
  (0,[]),
  (7,[lone elm19,lone elm5,lone elm5,lone elm13,lone ash31,lone elm17,lone elm17,lone elm16,lone elm16,lone elm16,lone elm16]),
  (2,[lone ash38,lone elm15,lone elm15,lone elm15,lone elm6,lone elm6,lone elm6,lone elm6,lone elm6,lone elm6,lone elm6,lone elm6,lone elm6]),
  (2,[lone elm22,lone elm15,lone elm15,lone elm15,lone elm6,lone elm6,lone elm6,lone elm6,lone elm6]),
  (3,[lone elm15,lone elm15,lone elm15])]
theorem provide90at18765 : Segment 28 9 18765000000000000 46000000000000000 :=
  Segment.high (x:=18765000000000000) (d:=3980) (I:=serve90at18765) (Or.inl Spectrum.ready28_9_18765_131_55) (by decide)
    q90Pass (by decide +kernel)

def serve90at46000 : Offers 28 9 46000000000000000 := book [
  (12,[lone elm32,lone elm32,lone elm32]),
  (6,[lone elm32,lone elm32,lone elm32,lone elm32,lone elm32,lone elm32,lone elm32,lone sur10,lone sur64,lone sur32,lone sur32,lone sur32]),
  (2,[lone elm6,lone elm6,lone elm6,lone elm32,lone elm32,lone elm32,lone elm32,lone elm32,lone sur41,lone sur3,lone sur59,lone sur50,lone sur14]),
  (2,[lone elm6,lone elm6,lone elm6,lone sur42,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57]),
  (3,[lone sur38,lone sur65,lone sur6])]
theorem provide90at46000 : Segment 28 9 46000000000000000 112000000000000000 :=
  Segment.high (x:=18765000000000000) (d:=2780) (I:=serve90at46000) (Or.inl Spectrum.ready28_9_18765_131_55) (by decide)
    q90Pass (by decide +kernel)

def serve90at112000 : Offers 28 9 112000000000000000 := book [
  (11,[lone elm32,lone elm32,lone elm32,lone sur16]),
  (6,[lone elm32,lone elm32,lone elm32,lone elm32,lone elm32,lone sur23,lone sur63,lone sur10,lone sur64,lone sur32,lone sur45,lone sur45]),
  (2,[lone elm25,lone elm25,lone elm25,lone elm25,lone elm25,lone sur28,lone sur8,lone sur29,lone sur41,lone sur3,lone sur59,lone sur50,lone sur14]),
  (2,[lone sur13,lone sur27,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57]),
  (3,[lone sur38,lone sur65,lone sur6])]
theorem provide90at112000 : Segment 28 9 112000000000000000 123200000000000000 :=
  Segment.high (x:=18765000000000000) (d:=2577) (I:=serve90at112000) (Or.inl Spectrum.ready28_9_18765_131_55) (by decide)
    q90Pass (by decide +kernel)

def serve91at18765 : Offers 29 9 18765000000000000 := book [
  (0,[]),
  (7,[lone elm5,lone elm5,lone elm13,lone ash31,lone elm17,lone elm17,lone elm16,lone elm16,lone elm16,lone elm16,lone elm16]),
  (2,[lone elm15,lone elm15,lone elm15,lone elm15,lone elm15,lone elm5,lone elm6,lone elm6,lone elm6,lone elm6,lone elm6,lone elm6,lone elm6]),
  (2,[lone elm15,lone elm15,lone elm15,lone elm15,lone elm15,lone elm5,lone elm6,lone elm6]),
  (3,[lone elm15,lone elm15])]
theorem provide91at18765 : Segment 29 9 18765000000000000 46000000000000000 :=
  Segment.high (x:=18765000000000000) (d:=3980) (I:=serve91at18765) (Or.inl Spectrum.ready29_9_18765_131_55) (by decide)
    q91Pass (by decide +kernel)

def serve91at46000 : Offers 29 9 46000000000000000 := book [
  (12,[lone elm32,lone elm32,lone elm32]),
  (6,[lone elm32,lone elm32,lone elm32,lone elm32,lone elm32,lone elm32,lone sur10,lone sur64,lone sur32,lone sur32,lone sur32,lone sur32]),
  (2,[lone elm6,lone elm6,lone elm6,lone elm6,lone elm6,lone elm32,lone elm32,lone sur41,lone sur3,lone sur59,lone sur50,lone sur14,lone sur32]),
  (2,[lone elm6,lone elm6,lone elm6,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57]),
  (3,[lone sur65,lone sur6])]
theorem provide91at46000 : Segment 29 9 46000000000000000 112000000000000000 :=
  Segment.high (x:=18765000000000000) (d:=2780) (I:=serve91at46000) (Or.inl Spectrum.ready29_9_18765_131_55) (by decide)
    q91Pass (by decide +kernel)

def serve91at112000 : Offers 29 9 112000000000000000 := book [
  (11,[lone elm32,lone elm32,lone sur16,lone sur16]),
  (6,[lone elm32,lone elm32,lone elm32,lone elm32,lone sur23,lone sur63,lone sur10,lone sur64,lone sur32,lone sur45,lone sur45,lone sur45]),
  (2,[lone elm25,lone elm25,lone elm25,lone elm25,lone sur28,lone sur8,lone sur29,lone sur41,lone sur3,lone sur59,lone sur50,lone sur14,lone sur32]),
  (2,[lone sur27,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57]),
  (3,[lone sur65,lone sur6])]
theorem provide91at112000 : Segment 29 9 112000000000000000 123200000000000000 :=
  Segment.high (x:=18765000000000000) (d:=2577) (I:=serve91at112000) (Or.inl Spectrum.ready29_9_18765_131_55) (by decide)
    q91Pass (by decide +kernel)

def serve102at24063 : Offers 25 12 24063000000000000 := book [
  (11,[lone elm2,lone elm2,lone elm2,lone elm2]),
  (5,[lone ash12,lone ash12,lone ash12,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2]),
  (2,[lone ash40,lone ash12,lone ash12,lone ash12,lone ash12,lone ash12,lone elm2,lone elm2,lone elm2,lone elm2]),
  (2,[lone ash40,lone ash12,lone ash12,lone ash12])]
theorem provide102at24063 : Segment 25 12 24063000000000000 46000000000000000 :=
  Segment.high (x:=24063000000000000) (d:=2545) (I:=serve102at24063) (Or.inl Spectrum.ready25_12_24063_206_86) (by decide)
    q102Pass (by decide +kernel)

def serve102at46000 : Offers 25 12 46000000000000000 := book [
  (8,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone sur57,lone sur22,lone sur22,lone sur22,lone sur14,lone sur14,lone sur14,lone sur14]),
  (5,[lone elm9,lone elm9,lone elm9,lone sur6,lone sur61,lone sur61,lone sur61,lone sur61,lone sur57,lone sur22,lone sur22,lone sur22]),
  (2,[lone elm9,lone elm9,lone sur18,lone sur70,lone sur70,lone sur70,lone sur6,lone sur61,lone sur61,lone sur61]),
  (2,[lone sur37,lone sur37,lone sur18,lone sur70])]
theorem provide102at46000 : Segment 25 12 46000000000000000 112000000000000000 :=
  Segment.high (x:=24063000000000000) (d:=1778) (I:=serve102at46000) (Or.inl Spectrum.ready25_12_24063_206_86) (by decide)
    q102Pass (by decide +kernel)

def serve102at112000 : Offers 25 12 112000000000000000 := book [
  (5,[lone elm9,lone sur27,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22,lone sur59,lone sur50,lone sur14,lone sur32,lone sur45,lone sur45]),
  (4,[lone sur52,lone sur17,lone sur38,lone sur65,lone sur6,lone sur61,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22,lone sur59,lone sur50]),
  (2,[lone sur54,lone sur2,lone sur18,lone sur70,lone sur38,lone sur65,lone sur6,lone sur61,lone sur47,lone sur5]),
  (2,[lone sur54,lone sur2,lone sur18,lone sur70])]
theorem provide102at112000 : Segment 25 12 112000000000000000 189000000000000000 :=
  Segment.high (x:=24063000000000000) (d:=883) (I:=serve102at112000) (Or.inl Spectrum.ready25_12_24063_206_86) (by decide)
    q102Pass (by decide +kernel)

def serve103at24354 : Offers 26 12 24354000000000000 := book [
  (11,[lone elm2,lone elm2,lone elm2,lone elm2]),
  (5,[lone ash12,lone ash12,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2]),
  (2,[lone ash12,lone ash12,lone ash12,lone ash12,lone ash12,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2]),
  (2,[lone ash12,lone ash12,lone ash12,lone ash12])]
theorem provide103at24354 : Segment 26 12 24354000000000000 46000000000000000 :=
  Segment.high (x:=24354000000000000) (d:=2545) (I:=serve103at24354) (Or.inl Spectrum.ready26_12_24354_206_86) (by decide)
    q103Pass (by decide +kernel)

def serve103at46000 : Offers 26 12 46000000000000000 := book [
  (8,[lone elm9,lone elm9,lone elm9,lone elm9,lone sur57,lone sur22,lone sur22,lone sur22,lone sur22,lone sur22,lone sur22,lone sur22,lone sur22]),
  (5,[lone elm9,lone elm9,lone sur6,lone sur61,lone sur61,lone sur61,lone sur61,lone sur57,lone sur22,lone sur22,lone sur22,lone sur14]),
  (2,[lone elm9,lone sur18,lone sur70,lone sur70,lone sur70,lone sur70,lone sur61,lone sur61,lone sur61,lone sur61]),
  (2,[lone sur37,lone sur18,lone sur70,lone sur70])]
theorem provide103at46000 : Segment 26 12 46000000000000000 112000000000000000 :=
  Segment.high (x:=24354000000000000) (d:=1778) (I:=serve103at46000) (Or.inl Spectrum.ready26_12_24354_206_86) (by decide)
    q103Pass (by decide +kernel)

def serve103at112000 : Offers 26 12 112000000000000000 := book [
  (5,[lone elm9,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22,lone sur59,lone sur50,lone sur14,lone sur32,lone sur45,lone sur45,lone sur45]),
  (4,[lone sur17,lone sur38,lone sur65,lone sur6,lone sur61,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22,lone sur59,lone sur50,lone sur14]),
  (2,[lone sur2,lone sur18,lone sur70,lone sur38,lone sur65,lone sur6,lone sur61,lone sur47,lone sur5,lone sur51]),
  (2,[lone sur2,lone sur18,lone sur70,lone sur38])]
theorem provide103at112000 : Segment 26 12 112000000000000000 189000000000000000 :=
  Segment.high (x:=24354000000000000) (d:=883) (I:=serve103at112000) (Or.inl Spectrum.ready26_12_24354_206_86) (by decide)
    q103Pass (by decide +kernel)

def serve104at24645 : Offers 27 12 24645000000000000 := book [
  (11,[lone elm2,lone elm2,lone elm2,lone elm2]),
  (5,[lone ash12,lone ash12,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2]),
  (2,[lone ash12,lone ash12,lone ash12,lone ash12,lone ash12,lone elm2,lone elm2,lone elm2,lone elm2]),
  (2,[lone ash12,lone ash12,lone ash12,lone ash12])]
theorem provide104at24645 : Segment 27 12 24645000000000000 46000000000000000 :=
  Segment.high (x:=24645000000000000) (d:=2545) (I:=serve104at24645) (Or.inl Spectrum.ready27_12_24645_206_86) (by decide)
    q104Pass (by decide +kernel)

def serve104at46000 : Offers 27 12 46000000000000000 := book [
  (8,[lone elm9,lone elm9,lone elm9,lone elm9,lone sur22,lone sur22,lone sur22,lone sur22,lone sur22,lone sur22,lone sur22,lone sur22,lone sur22]),
  (5,[lone elm9,lone elm9,lone sur61,lone sur61,lone sur61,lone sur61,lone sur57,lone sur22,lone sur22,lone sur22,lone sur22]),
  (2,[lone elm9,lone sur70,lone sur70,lone sur70,lone sur70,lone sur61,lone sur61,lone sur61,lone sur61]),
  (2,[lone sur37,lone sur70,lone sur70,lone sur70])]
theorem provide104at46000 : Segment 27 12 46000000000000000 112000000000000000 :=
  Segment.high (x:=24645000000000000) (d:=1778) (I:=serve104at46000) (Or.inl Spectrum.ready27_12_24645_206_86) (by decide)
    q104Pass (by decide +kernel)

def serve104at112000 : Offers 27 12 112000000000000000 := book [
  (5,[lone sur0,lone sur42,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22,lone sur59,lone sur50,lone sur14,lone sur32,lone sur45,lone sur45,lone sur45,lone sur45]),
  (4,[lone sur38,lone sur65,lone sur6,lone sur61,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22,lone sur59,lone sur50,lone sur14]),
  (2,[lone sur18,lone sur70,lone sur38,lone sur65,lone sur6,lone sur61,lone sur47,lone sur5,lone sur51]),
  (2,[lone sur18,lone sur70,lone sur38,lone sur65])]
theorem provide104at112000 : Segment 27 12 112000000000000000 189000000000000000 :=
  Segment.high (x:=24645000000000000) (d:=883) (I:=serve104at112000) (Or.inl Spectrum.ready27_12_24645_206_86) (by decide)
    q104Pass (by decide +kernel)

def serve140at18590 : Offers 11 11 18590000000000000 := book [
  (12,[lone ash27,lone ash27,lone elm38]),
  (6,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (2,[lone ash2,lone ash2,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm24,lone elm24]),
  (2,[lone ash39,lone ash39,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone elm35,lone elm35,lone elm35]),
  (3,[lone ash39,lone ash11,lone ash11,lone ash11])]
theorem provide140at18590 : Segment 11 11 18590000000000000 46000000000000000 :=
  Segment.high (x:=18590000000000000) (d:=2880) (I:=serve140at18590) (Or.inl Spectrum.ready11_11_18590_182_76) (by decide)
    q140Pass (by decide +kernel)

def serve140at46000 : Offers 11 11 46000000000000000 := book [
  (9,[lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm14,lone elm14,lone elm14,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone sur29,lone sur41,lone sur3,lone sur59,lone sur50]),
  (5,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5]),
  (2,[lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone elm35,lone elm35,lone ash56,lone sur19,lone sur36,lone sur2,lone sur52,lone sur17,lone sur38]),
  (2,[lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone sur25,lone sur53,lone sur1,lone sur55,lone sur34,lone sur58,lone sur9]),
  (3,[lone sur71,lone sur44,lone sur67,lone sur67])]
theorem provide140at46000 : Segment 11 11 46000000000000000 112000000000000000 :=
  Segment.high (x:=18590000000000000) (d:=2012) (I:=serve140at46000) (Or.inl Spectrum.ready11_11_18590_182_76) (by decide)
    q140Pass (by decide +kernel)

def serve140at112000 : Offers 11 11 112000000000000000 := book [
  (6,[lone elm39,lone elm39,lone elm39,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone sur46,lone sur28,lone sur8,lone sur29,lone sur41,lone sur3,lone sur59,lone sur50]),
  (4,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone sur13,lone sur27,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5]),
  (2,[lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone sur7,lone sur19,lone sur36,lone sur2,lone sur52,lone sur17,lone sur38]),
  (2,[lone elm43,lone elm43,lone elm43,lone sur43,lone sur31,lone sur11,lone sur25,lone sur53,lone sur1,lone sur55,lone sur34,lone sur58,lone sur9]),
  (3,[lone sur71,lone sur44,lone sur67,lone sur31])]
theorem provide140at112000 : Segment 11 11 112000000000000000 175000000000000000 :=
  Segment.high (x:=18590000000000000) (d:=1183) (I:=serve140at112000) (Or.inl Spectrum.ready11_11_18590_182_76) (by decide)
    q140Pass (by decide +kernel)

def serve141at18881 : Offers 12 11 18881000000000000 := book [
  (11,[lone ash27,lone ash27,lone elm38,lone elm38]),
  (6,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (2,[lone ash2,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (2,[lone ash39,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone ash11,lone ash11,lone ash11,lone ash11])]
theorem provide141at18881 : Segment 12 11 18881000000000000 46000000000000000 :=
  Segment.high (x:=18881000000000000) (d:=2702) (I:=serve141at18881) (Or.inl Spectrum.ready12_11_18881_194_81) (by decide)
    q141Pass (by decide +kernel)

def serve141at46000 : Offers 12 11 46000000000000000 := book [
  (9,[lone elm39,lone elm39,lone elm39,lone elm39,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone sur29,lone sur41,lone sur3,lone sur59,lone sur50]),
  (5,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5]),
  (2,[lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone sur19,lone sur36,lone sur2,lone sur52,lone sur17,lone sur38]),
  (2,[lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone sur25,lone sur53,lone sur1,lone sur55,lone sur34,lone sur58,lone sur9]),
  (3,[lone sur44,lone sur67,lone sur67,lone sur67])]
theorem provide141at46000 : Segment 12 11 46000000000000000 112000000000000000 :=
  Segment.high (x:=18881000000000000) (d:=1888) (I:=serve141at46000) (Or.inl Spectrum.ready12_11_18881_194_81) (by decide)
    q141Pass (by decide +kernel)

def serve141at112000 : Offers 12 11 112000000000000000 := book [
  (6,[lone elm39,lone elm39,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone sur28,lone sur8,lone sur29,lone sur41,lone sur3,lone sur59,lone sur50]),
  (4,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,duo ash33 sur56,lone sur13,lone sur27,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5]),
  (2,[lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash33,lone ash33,lone ash33,lone ash33,lone sur30,lone sur7,lone sur19,lone sur36,lone sur2,lone sur52,lone sur17,lone sur38]),
  (2,[lone elm43,lone elm43,lone sur43,lone sur31,lone sur11,lone sur25,lone sur53,lone sur1,lone sur55,lone sur34,lone sur58,lone sur9]),
  (3,[lone sur44,lone sur67,lone sur67,lone sur11])]
theorem provide141at112000 : Segment 12 11 112000000000000000 175000000000000000 :=
  Segment.high (x:=18881000000000000) (d:=1110) (I:=serve141at112000) (Or.inl Spectrum.ready12_11_18881_194_81) (by decide)
    q141Pass (by decide +kernel)
end Pine71.Credits
