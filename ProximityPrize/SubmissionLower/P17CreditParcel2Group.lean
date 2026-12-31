import ProximityPrize.SubmissionLower.P17CreditAsh0Group
import ProximityPrize.SubmissionLower.P16CreditAsh3
import ProximityPrize.SubmissionLower.P17CreditElm0Group
import ProximityPrize.SubmissionLower.P16CreditElm4
import ProximityPrize.SubmissionLower.P16CreditElm5
import ProximityPrize.SubmissionLower.P16CreditGum0
import ProximityPrize.SubmissionLower.P17CreditShiftGroup
import ProximityPrize.SubmissionLower.P17CreditRocksGroup
import ProximityPrize.SubmissionLower.P16CreditSurge0
import ProximityPrize.SubmissionLower.P17CreditTimber10Group
import ProximityPrize.SubmissionLower.P17CreditTimber12Group
import ProximityPrize.SubmissionLower.P17CreditTimber15Group
import ProximityPrize.SubmissionLower.P17CreditTimber8Group
import ProximityPrize.SubmissionLower.P17CreditWood5Group
import ProximityPrize.SubmissionLower.P17CreditWood7Group

section PartP16CreditParcel2
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Tests Raw Layers

def serve177at46000 : Offers 10 10 46000000000000000 := book [
  (11,[lone ash33,lone elm78,lone elm78,lone elm78]),
  (6,[lone elm39,lone elm39,lone elm39,lone elm39,lone ash33,lone ash33,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone elm74,lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash33,lone ash33,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone elm74,lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone elm78,lone elm35,lone ash56,lone sur7,lone sur19,lone sur36,lone sur2]),
  (3,[lone elm74,lone elm43,lone elm43,lone elm43,lone sur31,lone sur11,lone sur25,lone sur53,lone sur1]),
  (3,[lone sur4])]
theorem provide177at46000 : Segment 10 10 46000000000000000 63500000000000000 :=
  Segment.high (x:=16900000000000000) (d:=2650) (I:=serve177at46000) (Or.inl Spectrum.ready10_10_16900_182_76) (by decide)
    q177Pass (by decide +kernel)

def serve178at63500 : Offers 10 10 63500000000000000 := book [
  (10,[lone elm78,lone elm78,lone ash56,lone ash56,lone ash56]),
  (5,[lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone elm74,lone elm74,lone elm74,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone elm18,lone elm54,lone elm54,lone elm54,lone elm54,lone elm54,lone elm54,lone elm54]),
  (2,[lone elm35,lone elm35,lone elm35,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone elm18]),
  (3,[lone elm35,lone elm35,lone ash21])]
theorem provide178at63500 : Segment 10 10 63500000000000000 112000000000000000 :=
  Segment.high (x:=63500000000000000) (d:=2282) (I:=serve178at63500) (Or.inl Spectrum.ready10_10_63500_160_67) (by decide)
    q178Pass (by decide +kernel)

def serve178at112000 : Offers 10 10 112000000000000000 := book [
  (7,[lone ash44,lone ash17,lone ash17,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone sur40,lone sur23]),
  (4,[lone ash36,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone elm74,lone elm74,lone elm74,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone elm18,lone elm54,lone elm54,lone elm54,lone elm54,lone elm54,lone elm54,lone elm54]),
  (2,[lone elm35,lone elm35,lone elm35,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone elm18]),
  (3,[lone elm35,lone elm35,lone ash21])]
theorem provide178at112000 : Segment 10 10 112000000000000000 175000000000000000 :=
  Segment.high (x:=63500000000000000) (d:=1342) (I:=serve178at112000) (Or.inl Spectrum.ready10_10_63500_160_67) (by decide)
    q178Pass (by decide +kernel)

def serve216at17952 : Offers 4 12 17952000000000000 := book [
  (13,[lone elm53,lone elm9]),
  (6,[lone ash2,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35]),
  (2,[lone ash39,lone ash39,lone ash39,lone ash39,lone ash39,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35]),
  (2,[lone ash39,lone ash39,lone ash39,lone ash39,lone ash39,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35]),
  (3,[lone ash39,lone ash39,lone ash39,lone ash39,lone elm35,lone elm35])]
theorem provide216at17952 : Segment 4 12 17952000000000000 46000000000000000 :=
  Segment.high (x:=17952000000000000) (d:=3267) (I:=serve216at17952) (Or.inl Spectrum.ready4_12_17952_160_67) (by decide)
    q216Pass (by decide +kernel)

def serve216at46000 : Offers 4 12 46000000000000000 := book [
  (10,[lone elm74,lone ash21,lone ash21,lone ash21,lone ash52]),
  (5,[lone ash3,lone ash3,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone ash52,lone ash52]),
  (2,[lone elm12,lone ash3,lone ash3,lone ash3,lone ash3,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone elm18,lone elm18,lone elm18,lone elm18,lone sur53,lone sur1,lone sur55,lone sur34,lone sur58]),
  (2,[lone elm12,lone ash3,lone ash3,lone ash3,lone ash3,lone elm35,lone sur49,lone sur4,lone sur71,lone sur44,lone sur67,lone sur67,lone sur67,lone sur21,lone sur21]),
  (3,[lone sur20,lone sur20,lone sur20,lone sur20,lone sur20,lone sur49])]
theorem provide216at46000 : Segment 4 12 46000000000000000 112000000000000000 :=
  Segment.high (x:=17952000000000000) (d:=2282) (I:=serve216at46000) (Or.inl Spectrum.ready4_12_17952_160_67) (by decide)
    q216Pass (by decide +kernel)

def serve216at112000 : Offers 4 12 112000000000000000 := book [
  (7,[lone elm74,lone elm74,lone elm74,lone elm74,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone sur13,lone sur27,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57]),
  (4,[lone ash3,lone ash3,lone ash3,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone sur30,lone sur7,lone sur19,lone sur36,lone sur2,lone sur52,lone sur17,lone sur38,lone sur65,lone sur6]),
  (2,[lone elm43,lone elm43,lone elm43,lone elm43,lone elm43,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone elm18,lone elm18,lone sur11,lone sur25,lone sur53,lone sur1,lone sur55,lone sur34,lone sur58,lone sur9,lone sur69,lone sur54]),
  (2,[lone elm43,lone elm43,lone sur62,lone sur48,lone sur12,lone sur66,lone sur49,lone sur4,lone sur71,lone sur44,lone sur67,lone sur67,lone sur67,lone sur21,lone sur21]),
  (3,[lone sur20,lone sur20,lone sur20,lone sur12,lone sur66,lone sur49])]
theorem provide216at112000 : Segment 4 12 112000000000000000 175000000000000000 :=
  Segment.high (x:=17952000000000000) (d:=1342) (I:=serve216at112000) (Or.inl Spectrum.ready4_12_17952_160_67) (by decide)
    q216Pass (by decide +kernel)

def serve217at18243 : Offers 5 12 18243000000000000 := book [
  (13,[lone elm9,lone elm9]),
  (6,[lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35]),
  (2,[lone ash39,lone ash39,lone ash39,lone ash39,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35]),
  (2,[lone ash39,lone ash39,lone ash39,lone ash39,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35]),
  (3,[lone ash39,lone ash39,lone ash39,lone elm35,lone elm35])]
theorem provide217at18243 : Segment 5 12 18243000000000000 46000000000000000 :=
  Segment.high (x:=18243000000000000) (d:=3267) (I:=serve217at18243) (Or.inl Spectrum.ready5_12_18243_160_67) (by decide)
    q217Pass (by decide +kernel)

def serve217at46000 : Offers 5 12 46000000000000000 := book [
  (10,[lone ash21,lone ash21,lone ash21,lone ash52,lone ash52]),
  (5,[lone ash3,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone ash52,lone ash52,lone ash56]),
  (2,[lone ash3,lone ash3,lone ash3,lone ash3,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone ash21,lone elm18,lone elm18,lone elm18,lone sur53,lone sur1,lone sur55,lone sur34,lone sur58,lone sur9]),
  (2,[lone ash3,lone ash3,lone ash3,lone ash3,lone elm35,lone sur49,lone sur4,lone sur71,lone sur44,lone sur67,lone sur67,lone sur67,lone sur21,lone sur21]),
  (3,[lone sur20,lone sur20,lone sur20,lone sur20,lone sur49])]
theorem provide217at46000 : Segment 5 12 46000000000000000 112000000000000000 :=
  Segment.high (x:=18243000000000000) (d:=2282) (I:=serve217at46000) (Or.inl Spectrum.ready5_12_18243_160_67) (by decide)
    q217Pass (by decide +kernel)

def serve217at112000 : Offers 5 12 112000000000000000 := book [
  (7,[lone elm74,lone elm74,lone elm74,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone sur13,lone sur27,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57]),
  (4,[lone ash3,lone ash3,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone sur30,lone sur7,lone sur19,lone sur36,lone sur2,lone sur52,lone sur17,lone sur38,lone sur65,lone sur6]),
  (2,[lone elm43,lone elm43,lone elm43,lone elm43,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone ash21,lone sur31,lone sur11,lone sur25,lone sur53,lone sur1,lone sur55,lone sur34,lone sur58,lone sur9,lone sur69,lone sur54]),
  (2,[lone elm43,lone sur62,lone sur48,lone sur12,lone sur66,lone sur49,lone sur4,lone sur71,lone sur44,lone sur67,lone sur67,lone sur67,lone sur21,lone sur21]),
  (3,[lone sur20,lone sur48,lone sur12,lone sur66,lone sur49])]
theorem provide217at112000 : Segment 5 12 112000000000000000 175000000000000000 :=
  Segment.high (x:=18243000000000000) (d:=1342) (I:=serve217at112000) (Or.inl Spectrum.ready5_12_18243_160_67) (by decide)
    q217Pass (by decide +kernel)

def serve218at18534 : Offers 6 12 18534000000000000 := book [
  (13,[lone elm9,lone elm9]),
  (6,[lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35]),
  (2,[lone ash39,lone ash39,lone ash39,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35]),
  (2,[lone ash39,lone ash39,lone ash39,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35]),
  (3,[lone ash39,lone ash39,lone elm35,lone elm35,lone elm35])]
theorem provide218at18534 : Segment 6 12 18534000000000000 46000000000000000 :=
  Segment.high (x:=18534000000000000) (d:=3267) (I:=serve218at18534) (Or.inl Spectrum.ready6_12_18534_160_67) (by decide)
    q218Pass (by decide +kernel)

def serve218at46000 : Offers 6 12 46000000000000000 := book [
  (10,[lone ash21,lone ash21,lone ash52,lone ash52,lone ash52]),
  (5,[lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone ash52,lone ash52,lone ash56,lone ash56]),
  (2,[lone ash3,lone ash3,lone ash3,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone ash21,lone ash21,lone elm18,lone elm18,lone sur53,lone sur1,lone sur55,lone sur34,lone sur58,lone sur9,lone sur69]),
  (2,[lone ash3,lone ash3,lone ash3,lone elm35,lone sur49,lone sur4,lone sur71,lone sur44,lone sur67,lone sur67,lone sur67,lone sur21,lone sur21]),
  (3,[lone sur20,lone sur20,lone sur20,lone sur49,lone sur4])]
theorem provide218at46000 : Segment 6 12 46000000000000000 112000000000000000 :=
  Segment.high (x:=18534000000000000) (d:=2282) (I:=serve218at46000) (Or.inl Spectrum.ready6_12_18534_160_67) (by decide)
    q218Pass (by decide +kernel)

def serve218at112000 : Offers 6 12 112000000000000000 := book [
  (7,[lone elm74,lone elm74,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone sur13,lone sur27,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57]),
  (4,[lone ash3,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone sur30,lone sur7,lone sur19,lone sur36,lone sur2,lone sur52,lone sur17,lone sur38,lone sur65,lone sur6]),
  (2,[lone elm43,lone elm43,lone elm43,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone ash21,lone sur31,lone sur11,lone sur25,lone sur53,lone sur1,lone sur55,lone sur34,lone sur58,lone sur9,lone sur69,lone sur54]),
  (2,[lone sur62,lone sur48,lone sur12,lone sur66,lone sur49,lone sur4,lone sur71,lone sur44,lone sur67,lone sur67,lone sur67,lone sur21,lone sur53]),
  (3,[lone sur48,lone sur12,lone sur66,lone sur49,lone sur4])]
theorem provide218at112000 : Segment 6 12 112000000000000000 175000000000000000 :=
  Segment.high (x:=18534000000000000) (d:=1342) (I:=serve218at112000) (Or.inl Spectrum.ready6_12_18534_160_67) (by decide)
    q218Pass (by decide +kernel)

def serve219at18825 : Offers 7 12 18825000000000000 := book [
  (13,[lone elm9,lone elm9]),
  (6,[lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35]),
  (2,[lone ash39,lone ash39,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35]),
  (2,[lone ash39,lone ash39,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35]),
  (3,[lone ash39,lone elm35,lone elm35,lone elm35])]
theorem provide219at18825 : Segment 7 12 18825000000000000 46000000000000000 :=
  Segment.high (x:=18825000000000000) (d:=3267) (I:=serve219at18825) (Or.inl Spectrum.ready7_12_18825_160_67) (by decide)
    q219Pass (by decide +kernel)

def serve219at46000 : Offers 7 12 46000000000000000 := book [
  (10,[lone ash11,lone ash52,lone ash52,lone ash52,lone ash52]),
  (5,[lone elm35,lone elm35,lone elm35,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52]),
  (2,[lone elm12,lone ash3,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone ash21,lone ash21,lone ash52,lone elm18,lone elm18,lone sur1,lone sur55,lone sur34,lone sur58,lone sur9,lone sur69,lone sur54]),
  (2,[lone elm12,lone ash3,lone elm35,lone sur49,lone sur4,lone sur71,lone sur44,lone sur67,lone sur67,lone sur67,lone sur21,lone sur21,lone sur1]),
  (3,[lone sur20,lone sur20,lone sur20,lone sur4])]
theorem provide219at46000 : Segment 7 12 46000000000000000 112000000000000000 :=
  Segment.high (x:=18825000000000000) (d:=2282) (I:=serve219at46000) (Or.inl Spectrum.ready7_12_18825_160_67) (by decide)
    q219Pass (by decide +kernel)

def serve219at112000 : Offers 7 12 112000000000000000 := book [
  (7,[lone elm74,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone sur13,lone sur27,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22]),
  (4,[lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone sur30,lone sur7,lone sur19,lone sur36,lone sur2,lone sur52,lone sur17,lone sur38,lone sur65,lone sur6]),
  (2,[lone elm43,lone elm43,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone sur43,lone sur31,lone sur11,lone sur25,lone sur53,lone sur1,lone sur55,lone sur34,lone sur58,lone sur9,lone sur69,lone sur54,lone sur2]),
  (2,[lone sur48,lone sur12,lone sur66,lone sur49,lone sur4,lone sur71,lone sur44,lone sur67,lone sur67,lone sur11,lone sur21,lone sur53,lone sur1]),
  (3,[lone sur12,lone sur66,lone sur49,lone sur4])]
theorem provide219at112000 : Segment 7 12 112000000000000000 175000000000000000 :=
  Segment.high (x:=18825000000000000) (d:=1342) (I:=serve219at112000) (Or.inl Spectrum.ready7_12_18825_160_67) (by decide)
    q219Pass (by decide +kernel)

def serve220at19116 : Offers 8 12 19116000000000000 := book [
  (13,[lone elm9,lone elm9]),
  (6,[lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35]),
  (2,[lone ash39,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35]),
  (2,[lone ash39,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35]),
  (3,[lone elm35,lone elm35,lone elm35])]
theorem provide220at19116 : Segment 8 12 19116000000000000 46000000000000000 :=
  Segment.high (x:=19116000000000000) (d:=3083) (I:=serve220at19116) (Or.inl Spectrum.ready8_12_19116_170_71) (by decide)
    q220Pass (by decide +kernel)

def serve220at46000 : Offers 8 12 46000000000000000 := book [
  (10,[lone ash52,lone ash52,lone ash52,lone ash52,lone ash52]),
  (5,[lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52]),
  (2,[lone elm12,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone ash21,lone elm35,lone ash52,lone ash52,lone ash52,lone sur1,lone sur55,lone sur34,lone sur58,lone sur9,lone sur69,lone sur54,lone sur2]),
  (2,[lone elm12,lone elm35,lone sur49,lone sur4,lone sur71,lone sur44,lone sur67,lone sur67,lone sur67,lone sur21,lone sur21,lone sur1]),
  (3,[lone sur20,lone sur20,lone sur4])]
theorem provide220at46000 : Segment 8 12 46000000000000000 112000000000000000 :=
  Segment.high (x:=19116000000000000) (d:=2154) (I:=serve220at46000) (Or.inl Spectrum.ready8_12_19116_170_71) (by decide)
    q220Pass (by decide +kernel)

def serve220at112000 : Offers 8 12 112000000000000000 := book [
  (6,[lone elm74,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone sur13,lone sur27,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22]),
  (4,[lone elm35,lone elm35,lone elm35,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone sur30,lone sur7,lone sur19,lone sur36,lone sur2,lone sur52,lone sur17,lone sur38,lone sur65,lone sur6,lone sur61]),
  (2,[lone elm43,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone ash21,lone sur31,lone sur11,lone sur25,lone sur53,lone sur1,lone sur55,lone sur34,lone sur58,lone sur9,lone sur69,lone sur54,lone sur2]),
  (2,[lone sur12,lone sur66,lone sur49,lone sur4,lone sur71,lone sur44,lone sur67,lone sur67,lone sur11,lone sur21,lone sur53,lone sur1]),
  (3,[lone sur66,lone sur49,lone sur4])]
theorem provide220at112000 : Segment 8 12 112000000000000000 175000000000000000 :=
  Segment.high (x:=19116000000000000) (d:=1266) (I:=serve220at112000) (Or.inl Spectrum.ready8_12_19116_170_71) (by decide)
    q220Pass (by decide +kernel)

def serve221at19407 : Offers 9 12 19407000000000000 := book [
  (13,[lone elm9,lone elm9]),
  (6,[lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35]),
  (2,[lone ash39,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35]),
  (2,[lone ash39,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35]),
  (3,[lone elm35,lone elm35])]
theorem provide221at19407 : Segment 9 12 19407000000000000 46000000000000000 :=
  Segment.high (x:=19407000000000000) (d:=3083) (I:=serve221at19407) (Or.inl Spectrum.ready9_12_19407_170_71) (by decide)
    q221Pass (by decide +kernel)

def serve221at46000 : Offers 9 12 46000000000000000 := book [
  (10,[lone ash52,lone ash52,lone ash52,lone ash52,lone ash52]),
  (5,[lone elm35,lone elm35,lone elm35,lone elm35,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52]),
  (2,[lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone ash21,lone elm35,lone ash52,lone ash52,lone ash52,lone sur1,lone sur55,lone sur34,lone sur58,lone sur9,lone sur69,lone sur54,lone sur2]),
  (2,[lone elm35,lone elm35,lone sur4,lone sur71,lone sur44,lone sur67,lone sur67,lone sur67,lone sur21,lone sur21,lone sur1]),
  (3,[lone sur20,lone sur4])]
theorem provide221at46000 : Segment 9 12 46000000000000000 112000000000000000 :=
  Segment.high (x:=19407000000000000) (d:=2154) (I:=serve221at46000) (Or.inl Spectrum.ready9_12_19407_170_71) (by decide)
    q221Pass (by decide +kernel)

def serve221at112000 : Offers 9 12 112000000000000000 := book [
  (6,[lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone sur13,lone sur27,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22]),
  (4,[lone elm35,lone elm35,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone sur30,lone sur7,lone sur19,lone sur36,lone sur2,lone sur52,lone sur17,lone sur38,lone sur65,lone sur6,lone sur61]),
  (2,[lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone sur43,lone sur31,lone sur11,lone sur25,lone sur53,lone sur1,lone sur55,lone sur34,lone sur58,lone sur9,lone sur69,lone sur54,lone sur2]),
  (2,[lone sur66,lone sur49,lone sur4,lone sur71,lone sur44,lone sur67,lone sur31,lone sur11,lone sur21,lone sur53,lone sur1]),
  (3,[lone sur49,lone sur4])]
theorem provide221at112000 : Segment 9 12 112000000000000000 175000000000000000 :=
  Segment.high (x:=19407000000000000) (d:=1266) (I:=serve221at112000) (Or.inl Spectrum.ready9_12_19407_170_71) (by decide)
    q221Pass (by decide +kernel)

def serve222at19698 : Offers 10 12 19698000000000000 := book [
  (12,[lone ash55,lone ash55,lone ash55]),
  (6,[lone ash2,lone ash2,lone elm9,lone elm9,lone elm9,lone elm9,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35]),
  (2,[lone ash39,lone ash39,lone ash39,lone ash39,lone ash39,lone ash39,lone elm9,lone elm9,lone elm9,lone elm9,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35]),
  (2,[lone ash39,lone ash39,lone ash39,lone ash39,lone ash39,lone ash39,lone elm9,lone elm9,lone elm9,lone elm9]),
  (3,[lone ash39,lone ash39])]
theorem provide222at19698 : Segment 10 12 19698000000000000 46000000000000000 :=
  Segment.high (x:=19698000000000000) (d:=2880) (I:=serve222at19698) (Or.inl Spectrum.ready10_12_19698_182_76) (by decide)
    q222Pass (by decide +kernel)

def serve222at46000 : Offers 10 12 46000000000000000 := book [
  (9,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone elm14,lone elm14,lone elm14,lone elm14,lone elm14,lone elm24,lone elm24,lone elm24,lone elm24,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22]),
  (5,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone elm35,lone elm35,lone ash52,lone ash52,lone ash52,lone ash52,lone sur2,lone sur52,lone sur17,lone sur38,lone sur65,lone sur6,lone sur61]),
  (2,[lone elm74,lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone sur1,lone sur55,lone sur34,lone sur58,lone sur9,lone sur69,lone sur54,lone sur2]),
  (2,[lone elm74,lone sur4,lone sur71,lone sur44,lone sur67,lone sur67,lone sur67,lone sur21,lone sur21,lone sur1]),
  (3,[lone sur20,lone sur71])]
theorem provide222at46000 : Segment 10 12 46000000000000000 112000000000000000 :=
  Segment.high (x:=19698000000000000) (d:=2012) (I:=serve222at46000) (Or.inl Spectrum.ready10_12_19698_182_76) (by decide)
    q222Pass (by decide +kernel)

def serve222at112000 : Offers 10 12 112000000000000000 := book [
  (6,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash33,lone ash33,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone sur13,lone sur27,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22]),
  (4,[lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash33,lone ash33,lone elm78,lone elm78,lone sur30,lone sur7,lone sur19,lone sur36,lone sur2,lone sur52,lone sur17,lone sur38,lone sur65,lone sur6,lone sur61]),
  (2,[lone elm43,lone elm43,lone elm43,lone elm43,lone sur43,lone sur31,lone sur11,lone sur25,lone sur53,lone sur1,lone sur55,lone sur34,lone sur58,lone sur9,lone sur69,lone sur54,lone sur2]),
  (2,[lone sur49,lone sur4,lone sur71,lone sur44,lone sur67,lone sur31,lone sur11,lone sur21,lone sur53,lone sur1]),
  (3,[lone sur4,lone sur71])]
theorem provide222at112000 : Segment 10 12 112000000000000000 175000000000000000 :=
  Segment.high (x:=19698000000000000) (d:=1183) (I:=serve222at112000) (Or.inl Spectrum.ready10_12_19698_182_76) (by decide)
    q222Pass (by decide +kernel)

def serve237at13464 : Offers 3 9 13464000000000000 := book [
  (13,[lone stone1,lone stone1]),
  (6,[lone stone2,lone stone2,lone stone2,lone stone2,lone stone2,lone stone2,lone stone2,lone gum14,lone elm45,lone elm45,lone elm28,lone elm57]),
  (0,[]),
  (23,[lone ash52]),
  (0,[]),
  (0,[]),
  (3,[lone elm12])]
theorem provide237at13464 : Segment 3 9 13464000000000000 34000000000000000 :=
  Segment.high (x:=13464000000000000) (d:=2999) (I:=serve237at13464) (Or.inl Spectrum.ready3_9_13464_184_77) (by decide)
    q237Pass (by decide +kernel)

def serve238at34000 : Offers 3 9 34000000000000000 := book [
  (13,[lone stone1,lone stone1]),
  (6,[lone stone2,lone stone2,lone stone2,lone ash58,lone ash58,lone ash58,lone ash32,lone elm33,lone elm64,lone ash17,lone ash17,lone elm78]),
  (0,[]),
  (23,[lone ash56]),
  (0,[]),
  (0,[]),
  (3,[lone elm43])]
theorem provide238at34000 : Segment 3 9 34000000000000000 46000000000000000 :=
  Segment.high (x:=34000000000000000) (d:=3040) (I:=serve238at34000) (Or.inl Spectrum.ready3_9_34000_172_72) (by decide)
    q238Pass (by decide +kernel)

def serve240at13755 : Offers 4 9 13755000000000000 := book [
  (13,[lone stone1,lone stone1]),
  (6,[lone stone2,lone stone2,lone stone2,lone stone2,lone stone2,lone stone2,lone stone1,lone elm45,lone elm45,duo elm3 elm28,lone ash24,lone ash24]),
  (2,[lone stone3,lone stone3,lone ash54,lone gum11,lone gum12,lone elm79,lone elm11,lone elm80,lone elm80,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52]),
  (2,[lone elm23,lone ash3,lone ash3,lone ash3,lone ash3,lone elm74,lone elm74,lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52]),
  (3,[lone ash3,lone ash3,lone ash3,lone ash3,lone elm74,lone elm74,lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone elm35,lone elm35,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52]),
  (3,[lone elm12,lone elm12,lone elm12,lone elm12,lone elm74,lone elm74,lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone elm35]),
  (3,[lone elm12,lone elm12])]
theorem provide240at13755 : Segment 4 9 13755000000000000 34000000000000000 :=
  Segment.high (x:=13755000000000000) (d:=2999) (I:=serve240at13755) (Or.inl Spectrum.ready4_9_13755_184_77) (by decide)
    q240Pass (by decide +kernel)

def serve241at34000 : Offers 4 9 34000000000000000 := book [
  (13,[lone stone1,lone stone1]),
  (6,[lone stone2,lone stone2,lone ash58,lone ash58,lone ash58,lone ash32,lone elm33,lone elm64,lone ash17,lone ash17,lone elm78,lone elm78]),
  (2,[lone stone3,lone stone3,lone ash54,lone elm55,lone ash9,lone ash9,lone ash9,lone ash9,lone ash36,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56]),
  (2,[lone elm23,lone ash3,lone ash3,lone ash3,lone ash3,lone elm74,lone elm74,lone elm74,lone elm74,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (3,[lone ash3,lone ash3,lone ash3,lone ash3,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone ash52,lone ash52,lone ash56]),
  (3,[lone elm43,lone elm43,lone elm43,lone elm43,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21]),
  (3,[lone elm43])]
theorem provide241at34000 : Segment 4 9 34000000000000000 46000000000000000 :=
  Segment.high (x:=34000000000000000) (d:=3040) (I:=serve241at34000) (Or.inl Spectrum.ready4_9_34000_172_72) (by decide)
    q241Pass (by decide +kernel)

def serve243at14046 : Offers 5 9 14046000000000000 := book [
  (13,[lone stone1,lone stone1]),
  (6,[lone stone2,lone stone2,lone stone2,lone stone2,lone stone2,lone stone1,lone elm45,lone elm45,lone elm28,lone elm57,lone ash24,lone elm89]),
  (2,[lone stone3,lone ash54,lone gum11,lone gum12,lone elm79,lone elm11,lone elm80,lone elm80,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52]),
  (2,[lone elm23,lone ash3,lone ash3,lone ash3,lone elm74,lone elm74,lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52]),
  (3,[lone elm12,lone ash3,lone ash3,lone elm74,lone elm74,lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone elm35,lone elm35,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52]),
  (3,[lone elm12,lone elm12,lone elm12,lone elm74,lone elm74,lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone elm12,lone elm12])]
theorem provide243at14046 : Segment 5 9 14046000000000000 27500000000000000 :=
  Segment.high (x:=14046000000000000) (d:=3083) (I:=serve243at14046) (Or.inl Spectrum.ready5_9_14046_184_77) (by decide)
    q243Pass (by decide +kernel)

def serve244at27500 : Offers 5 9 27500000000000000 := book [
  (13,[lone stone1,lone elm65]),
  (6,[lone stone2,lone ash58,lone ash58,lone ash58,lone ash32,lone elm33,lone elm64,lone ash17,lone ash17,lone elm78,lone elm78,lone ash56]),
  (2,[lone stone3,lone ash54,lone elm55,lone ash9,lone ash9,lone ash9,lone ash9,lone ash36,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash3,lone ash3,lone ash3,lone ash3,lone elm74,lone elm74,lone elm74,lone elm74,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone ash52,lone ash52,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (3,[lone ash3,lone ash3,lone ash3,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone ash52,lone ash52,lone ash56,lone ash56]),
  (3,[lone ash3,lone elm43,lone elm43,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21])]
theorem provide244at27500 : Segment 5 9 27500000000000000 46000000000000000 :=
  Segment.high (x:=27500000000000000) (d:=3040) (I:=serve244at27500) (Or.inl Spectrum.ready5_9_27500_172_72) (by decide)
    q244Pass (by decide +kernel)

def serve244at46000 : Offers 5 9 46000000000000000 := book [
  (12,[lone stone1,lone stone1,lone elm65]),
  (6,[lone stone2,lone ash58,lone ash58,lone ash58,lone ash32,lone elm33,lone elm64,lone ash17,lone ash17,lone elm78,lone elm78,lone ash56]),
  (2,[lone stone3,lone ash54,lone elm55,lone ash9,lone ash9,lone ash9,lone ash9,lone ash36,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash3,lone ash3,lone ash3,lone ash3,lone elm74,lone elm74,lone elm74,lone elm74,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (3,[lone ash3,lone ash3,lone ash3,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone ash52,lone ash52,lone ash56,lone ash56]),
  (3,[lone elm43,lone elm43,lone elm43,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21])]
theorem provide244at46000 : Segment 5 9 46000000000000000 63500000000000000 :=
  Segment.high (x:=27500000000000000) (d:=2797) (I:=serve244at46000) (Or.inl Spectrum.ready5_9_27500_172_72) (by decide)
    q244Pass (by decide +kernel)

def serve246at14337 : Offers 6 9 14337000000000000 := book [
  (13,[lone stone1,lone stone1]),
  (6,[lone stone2,lone stone2,lone stone2,lone stone2,lone gum14,lone elm45,lone elm45,lone elm28,lone elm57,lone ash24,lone elm89,lone elm29]),
  (2,[lone stone3,lone gum11,lone gum12,lone elm79,lone elm11,lone elm80,lone ash36,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52]),
  (2,[lone elm23,lone elm23,lone ash3,lone elm74,lone elm74,lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52]),
  (3,[lone elm12,lone elm12,lone elm74,lone elm74,lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone elm35,lone elm35,lone ash52,lone ash52,lone ash52,lone ash52]),
  (3,[lone elm12,lone elm12,lone elm74,lone elm74,lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone elm12,lone elm12])]
theorem provide246at14337 : Segment 6 9 14337000000000000 34000000000000000 :=
  Segment.high (x:=14337000000000000) (d:=2999) (I:=serve246at14337) (Or.inl Spectrum.ready6_9_14337_184_77) (by decide)
    q246Pass (by decide +kernel)

def serve247at34000 : Offers 6 9 34000000000000000 := book [
  (13,[lone elm65,lone elm65]),
  (6,[lone ash58,lone ash58,lone ash58,lone ash32,lone elm33,lone elm64,lone ash17,lone ash17,lone elm78,lone elm78,lone ash56,lone ash56]),
  (2,[lone ash54,lone elm55,lone ash9,lone ash9,lone ash9,lone ash9,lone ash36,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash3,lone ash3,lone ash3,lone elm74,lone elm74,lone elm74,lone elm74,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (3,[lone ash3,lone ash3,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone ash52,lone ash52,lone ash56]),
  (3,[lone elm43,lone elm43,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21])]
theorem provide247at34000 : Segment 6 9 34000000000000000 46000000000000000 :=
  Segment.high (x:=34000000000000000) (d:=3040) (I:=serve247at34000) (Or.inl Spectrum.ready6_9_34000_172_72) (by decide)
    q247Pass (by decide +kernel)
end Pine71.Credits
end PartP16CreditParcel2

section PartP16CreditParcel3
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Tests Raw Layers

def serve247at46000 : Offers 6 9 46000000000000000 := book [
  (12,[lone stone1,lone elm65,lone elm65]),
  (6,[lone ash58,lone ash58,lone ash58,lone ash32,lone elm33,lone elm64,lone ash17,lone ash17,lone elm78,lone elm78,lone ash56,lone ash56]),
  (2,[lone ash54,lone elm55,lone ash9,lone ash9,lone ash9,lone ash9,lone ash36,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash3,lone ash3,lone ash3,lone elm74,lone elm74,lone elm74,lone elm74,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (3,[lone ash3,lone ash3,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone ash52,lone ash52,lone ash56]),
  (3,[lone elm43,lone elm43,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21])]
theorem provide247at46000 : Segment 6 9 46000000000000000 63500000000000000 :=
  Segment.high (x:=34000000000000000) (d:=2797) (I:=serve247at46000) (Or.inl Spectrum.ready6_9_34000_172_72) (by decide)
    q247Pass (by decide +kernel)

def serve249at14628 : Offers 7 9 14628000000000000 := book [
  (12,[lone stone1,lone stone1,lone stone1]),
  (6,[lone stone2,lone stone2,lone stone2,lone stone1,lone elm45,lone elm45,duo elm3 elm28,lone ash24,lone ash24,lone elm89,lone elm29,lone elm29]),
  (2,[lone gum11,lone gum12,lone elm79,lone elm11,lone elm80,lone elm80,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone elm38,lone elm38,lone elm38]),
  (2,[lone elm23,lone elm23,lone elm74,lone elm74,lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone elm12,lone elm74,lone elm74,lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone elm12,lone elm74,lone elm74,lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone elm12,lone elm74])]
theorem provide249at14628 : Segment 7 9 14628000000000000 34000000000000000 :=
  Segment.high (x:=14628000000000000) (d:=2851) (I:=serve249at14628) (Or.inl Spectrum.ready7_9_14628_194_81) (by decide)
    q249Pass (by decide +kernel)

def serve250at34000 : Offers 7 9 34000000000000000 := book [
  (13,[lone elm65,lone ash51]),
  (6,[lone ash58,lone ash58,lone ash32,lone elm33,lone elm64,lone ash17,lone ash17,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56]),
  (2,[lone elm55,lone ash9,lone ash9,lone ash9,lone ash9,lone ash36,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash3,lone ash3,lone elm74,lone elm74,lone elm74,lone elm74,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (3,[lone ash3,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone ash52,lone ash56]),
  (3,[lone elm43,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21])]
theorem provide250at34000 : Segment 7 9 34000000000000000 46000000000000000 :=
  Segment.high (x:=34000000000000000) (d:=3040) (I:=serve250at34000) (Or.inl Spectrum.ready7_9_34000_172_72) (by decide)
    q250Pass (by decide +kernel)

def serve250at46000 : Offers 7 9 46000000000000000 := book [
  (12,[lone elm65,lone elm65,lone ash51]),
  (6,[lone ash58,lone ash58,lone ash32,lone elm33,lone elm64,lone ash17,lone ash17,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56]),
  (2,[lone elm55,lone ash9,lone ash9,lone ash9,lone ash9,lone ash36,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash3,lone ash3,lone elm74,lone elm74,lone elm74,lone elm74,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (3,[lone ash3,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56]),
  (3,[lone elm43,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21])]
theorem provide250at46000 : Segment 7 9 46000000000000000 63500000000000000 :=
  Segment.high (x:=34000000000000000) (d:=2797) (I:=serve250at46000) (Or.inl Spectrum.ready7_9_34000_172_72) (by decide)
    q250Pass (by decide +kernel)

def serve252at14919 : Offers 8 9 14919000000000000 := book [
  (11,[lone stone1,lone stone1,lone stone1,lone stone1]),
  (6,[lone stone2,lone stone2,duo stone1 gum14,lone elm45,lone elm45,duo elm3 elm28,lone ash24,lone ash24,lone elm89,lone elm29,lone elm29,lone elm29]),
  (2,[lone gum12,lone gum12,lone elm11,lone elm80,lone ash36,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone ash0,lone ash0,lone ash0,lone ash0,lone elm38,lone elm38,lone elm38,lone elm38]),
  (2,[lone elm23,lone elm74,lone elm74,lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone elm74,lone elm74,lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone elm74,lone elm74,lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone elm74])]
theorem provide252at14919 : Segment 8 9 14919000000000000 46000000000000000 :=
  Segment.high (x:=14919000000000000) (d:=2702) (I:=serve252at14919) (Or.inl Spectrum.ready8_9_14919_194_81) (by decide)
    q252Pass (by decide +kernel)

def serve254at15210 : Offers 9 9 15210000000000000 := book [
  (11,[lone stone1,lone stone1,lone stone1,lone elm48]),
  (6,[lone stone2,lone stone1,lone elm45,lone elm45,lone elm28,lone ash24,lone ash24,lone elm89,lone elm29,lone elm29,lone elm29,lone ash43]),
  (2,[lone elm21,lone gum12,lone elm80,lone ash36,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone ash0,lone ash0,lone ash0,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38]),
  (2,[lone elm74,lone elm74,lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone elm74,lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone elm74,lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11])]
theorem provide254at15210 : Segment 9 9 15210000000000000 46000000000000000 :=
  Segment.high (x:=15210000000000000) (d:=2702) (I:=serve254at15210) (Or.inl Spectrum.ready9_9_15210_194_81) (by decide)
    q254Pass (by decide +kernel)

def serve254at46000 : Offers 9 9 46000000000000000 := book [
  (11,[lone elm65,lone ash51,lone ash51,lone elm67]),
  (6,[lone ash32,lone elm33,lone elm64,lone ash17,lone ash17,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33]),
  (2,[lone ash9,lone ash9,lone ash9,lone ash36,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33]),
  (2,[lone elm74,lone elm74,lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone elm74,lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash33,lone ash33,lone ash11,lone ash11,lone ash11,lone sur7]),
  (3,[lone elm43,lone elm43,lone elm43,lone elm43,lone elm43,lone sur31,lone sur11])]
theorem provide254at46000 : Segment 9 9 46000000000000000 55000000000000000 :=
  Segment.high (x:=15210000000000000) (d:=2591) (I:=serve254at46000) (Or.inl Spectrum.ready9_9_15210_194_81) (by decide)
    q254Pass (by decide +kernel)

def serve256at17191 : Offers 11 10 17191000000000000 := book [
  (12,[lone elm29,lone elm29,lone elm14]),
  (6,[lone ash47,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash52,lone ash52,lone ash52,lone ash52]),
  (2,[lone elm1,lone elm1,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52,lone ash52]),
  (2,[lone elm12,lone elm12,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone elm35,lone elm35,lone ash52,lone ash52,lone ash52,lone ash52]),
  (3,[lone elm12,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone elm12])]
theorem provide256at17191 : Segment 11 10 17191000000000000 46000000000000000 :=
  Segment.high (x:=17191000000000000) (d:=2880) (I:=serve256at17191) (Or.inl Spectrum.ready11_10_17191_182_76) (by decide)
    q256Pass (by decide +kernel)

def serve256at46000 : Offers 11 10 46000000000000000 := book [
  (10,[lone ash33,lone ash33,lone elm78,lone elm78,lone elm78]),
  (5,[lone elm39,lone elm39,lone elm39,lone elm39,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash33,lone ash33,lone ash33,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone sur27]),
  (2,[lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone elm35,lone elm35,lone sur7,lone sur19,lone sur36,lone sur2]),
  (3,[lone elm74,lone ash11,lone ash11,lone sur31,lone sur11,lone sur25,lone sur53,lone sur1]),
  (3,[lone sur71])]
theorem provide256at46000 : Segment 11 10 46000000000000000 83500000000000000 :=
  Segment.high (x:=17191000000000000) (d:=2387) (I:=serve256at46000) (Or.inl Spectrum.ready11_10_17191_182_76) (by decide)
    q256Pass (by decide +kernel)

def serve257at83500 : Offers 11 10 83500000000000000 := book [
  (10,[lone elm78,lone ash56,lone ash56,lone ash56,lone ash56]),
  (5,[lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone elm74,lone elm74,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone elm54,lone elm54,lone elm54,lone elm54,lone elm54,lone elm54]),
  (2,[lone elm35,lone elm35,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56]),
  (3,[lone elm35])]
theorem provide257at83500 : Segment 11 10 83500000000000000 112000000000000000 :=
  Segment.high (x:=83500000000000000) (d:=2282) (I:=serve257at83500) (Or.inl Spectrum.ready11_10_83500_160_67) (by decide)
    q257Pass (by decide +kernel)

def serve257at112000 : Offers 11 10 112000000000000000 := book [
  (7,[lone ash17,lone ash17,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone sur40]),
  (4,[lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone elm74,lone elm74,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone elm54,lone elm54,lone elm54,lone elm54,lone elm54,lone elm54]),
  (2,[lone elm35,lone elm35,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56]),
  (3,[lone elm35])]
theorem provide257at112000 : Segment 11 10 112000000000000000 175000000000000000 :=
  Segment.high (x:=83500000000000000) (d:=1342) (I:=serve257at112000) (Or.inl Spectrum.ready11_10_83500_160_67) (by decide)
    q257Pass (by decide +kernel)

def serve258at17482 : Offers 12 10 17482000000000000 := book [
  (11,[lone elm29,lone elm29,lone elm29,lone ash43]),
  (6,[lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38]),
  (2,[lone elm1,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (2,[lone elm12,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11])]
theorem provide258at17482 : Segment 12 10 17482000000000000 46000000000000000 :=
  Segment.high (x:=17482000000000000) (d:=2702) (I:=serve258at17482) (Or.inl Spectrum.ready12_10_17482_194_81) (by decide)
    q258Pass (by decide +kernel)

def serve258at46000 : Offers 12 10 46000000000000000 := book [
  (9,[lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash33,lone ash25,lone ash25,lone ash25,lone ash25,lone ash25,lone ash10,lone ash10,lone ash10,lone ash10,lone ash10,lone sur63,lone sur10,lone sur64]),
  (5,[lone elm39,lone elm39,lone elm39,lone ash33,lone ash33,lone ash33,lone ash33,lone elm39,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone sur8,lone sur29,lone sur41]),
  (2,[lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash33,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone sur27,lone sur0,lone sur42,lone sur15]),
  (2,[lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone sur7,lone sur19,lone sur36,lone sur2]),
  (3,[lone ash11,lone ash11,lone ash11,lone sur11,lone sur25,lone sur53,lone sur1])]
theorem provide258at46000 : Segment 12 10 46000000000000000 98000000000000000 :=
  Segment.high (x:=17482000000000000) (d:=2060) (I:=serve258at46000) (Or.inl Spectrum.ready12_10_17482_194_81) (by decide)
    q258Pass (by decide +kernel)

def serve259at98000 : Offers 12 10 98000000000000000 := book [
  (10,[lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (5,[lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone elm74,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone elm54,lone elm54,lone elm54,lone elm54,lone elm54]),
  (2,[lone elm35,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78])]
theorem provide259at98000 : Segment 12 10 98000000000000000 112000000000000000 :=
  Segment.high (x:=98000000000000000) (d:=2282) (I:=serve259at98000) (Or.inl Spectrum.ready12_10_98000_160_67) (by decide)
    q259Pass (by decide +kernel)

def serve259at112000 : Offers 12 10 112000000000000000 := book [
  (7,[lone ash17,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone sur40]),
  (4,[lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone elm74,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone elm54,lone elm54,lone elm54,lone elm54,lone elm54]),
  (2,[lone elm35,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78])]
theorem provide259at112000 : Segment 12 10 112000000000000000 175000000000000000 :=
  Segment.high (x:=98000000000000000) (d:=1342) (I:=serve259at112000) (Or.inl Spectrum.ready12_10_98000_160_67) (by decide)
    q259Pass (by decide +kernel)

def serve260at17773 : Offers 13 10 17773000000000000 := book [
  (11,[lone elm29,lone elm29,lone ash43,lone ash43]),
  (6,[lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38]),
  (2,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (2,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11])]
theorem provide260at17773 : Segment 13 10 17773000000000000 46000000000000000 :=
  Segment.high (x:=17773000000000000) (d:=2702) (I:=serve260at17773) (Or.inl Spectrum.ready13_10_17773_194_81) (by decide)
    q260Pass (by decide +kernel)

def serve260at46000 : Offers 13 10 46000000000000000 := book [
  (10,[lone ash5,lone ash5,lone ash5,lone ash5,lone ash5]),
  (5,[lone elm39,lone elm39,lone ash33,lone ash33,lone ash33,lone ash33,lone elm39,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38]),
  (2,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash33,lone ash33,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone sur27,lone sur0,lone sur42]),
  (2,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone sur7,lone sur19,lone sur36,lone sur2]),
  (3,[lone ash11,lone ash11,lone sur11,lone sur25,lone sur53,lone sur1])]
theorem provide260at46000 : Segment 13 10 46000000000000000 83500000000000000 :=
  Segment.high (x:=17773000000000000) (d:=2239) (I:=serve260at46000) (Or.inl Spectrum.ready13_10_17773_194_81) (by decide)
    q260Pass (by decide +kernel)

def serve261at83500 : Offers 13 10 83500000000000000 := book [
  (10,[lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (5,[lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone elm54,lone elm54,lone elm54,lone elm54]),
  (2,[lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78])]
theorem provide261at83500 : Segment 13 10 83500000000000000 112000000000000000 :=
  Segment.high (x:=83500000000000000) (d:=2282) (I:=serve261at83500) (Or.inl Spectrum.ready13_10_83500_160_67) (by decide)
    q261Pass (by decide +kernel)

def serve261at112000 : Offers 13 10 112000000000000000 := book [
  (7,[lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone sur40]),
  (4,[lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone elm54,lone elm54,lone elm54,lone elm54]),
  (2,[lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78])]
theorem provide261at112000 : Segment 13 10 112000000000000000 175000000000000000 :=
  Segment.high (x:=83500000000000000) (d:=1342) (I:=serve261at112000) (Or.inl Spectrum.ready13_10_83500_160_67) (by decide)
    q261Pass (by decide +kernel)

def serve262at18064 : Offers 14 10 18064000000000000 := book [
  (11,[lone elm20,lone ash43,lone ash43,lone ash13]),
  (6,[lone elm75,lone elm75,lone ash27,lone ash27,lone ash27,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38]),
  (2,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (2,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11])]
theorem provide262at18064 : Segment 14 10 18064000000000000 46000000000000000 :=
  Segment.high (x:=18064000000000000) (d:=2702) (I:=serve262at18064) (Or.inl Spectrum.ready14_10_18064_194_81) (by decide)
    q262Pass (by decide +kernel)

def serve262at46000 : Offers 14 10 46000000000000000 := book [
  (10,[lone ash5,lone ash5,lone ash5,lone ash5,lone ash13]),
  (5,[lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38]),
  (2,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone sur27,lone sur0,lone sur42,lone sur15]),
  (2,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone sur7,lone sur19,lone sur36,lone sur2]),
  (3,[lone ash11,lone sur11,lone sur25,lone sur53,lone sur1,lone sur55])]
theorem provide262at46000 : Segment 14 10 46000000000000000 83500000000000000 :=
  Segment.high (x:=18064000000000000) (d:=2239) (I:=serve262at46000) (Or.inl Spectrum.ready14_10_18064_194_81) (by decide)
    q262Pass (by decide +kernel)

def serve263at83500 : Offers 14 10 83500000000000000 := book [
  (10,[lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (5,[lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone elm54,lone elm54,lone elm54]),
  (2,[lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56])]
theorem provide263at83500 : Segment 14 10 83500000000000000 112000000000000000 :=
  Segment.high (x:=83500000000000000) (d:=2282) (I:=serve263at83500) (Or.inl Spectrum.ready14_10_83500_160_67) (by decide)
    q263Pass (by decide +kernel)

def serve263at112000 : Offers 14 10 112000000000000000 := book [
  (7,[lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone sur40]),
  (4,[lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone elm54,lone elm54,lone elm54]),
  (2,[lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56])]
theorem provide263at112000 : Segment 14 10 112000000000000000 175000000000000000 :=
  Segment.high (x:=83500000000000000) (d:=1342) (I:=serve263at112000) (Or.inl Spectrum.ready14_10_83500_160_67) (by decide)
    q263Pass (by decide +kernel)

def serve264at18355 : Offers 15 10 18355000000000000 := book [
  (11,[lone ash43,lone ash43,lone ash13,lone ash13]),
  (6,[lone elm75,lone ash27,lone ash27,lone ash27,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38]),
  (2,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (2,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11])]
theorem provide264at18355 : Segment 15 10 18355000000000000 46000000000000000 :=
  Segment.high (x:=18355000000000000) (d:=2702) (I:=serve264at18355) (Or.inl Spectrum.ready15_10_18355_194_81) (by decide)
    q264Pass (by decide +kernel)

def serve264at46000 : Offers 15 10 46000000000000000 := book [
  (10,[lone ash5,lone ash5,lone ash5,lone ash13,lone ash13]),
  (5,[lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38]),
  (2,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone sur27,lone sur0,lone sur42,lone sur15]),
  (2,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone sur7,lone sur19,lone sur36,lone sur2,lone sur52]),
  (3,[lone ash11,lone sur25,lone sur53,lone sur1,lone sur55])]
theorem provide264at46000 : Segment 15 10 46000000000000000 83500000000000000 :=
  Segment.high (x:=18355000000000000) (d:=2239) (I:=serve264at46000) (Or.inl Spectrum.ready15_10_18355_194_81) (by decide)
    q264Pass (by decide +kernel)

def serve265at83500 : Offers 15 10 83500000000000000 := book [
  (10,[lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (5,[lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone elm54,lone elm54]),
  (2,[lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56])]
theorem provide265at83500 : Segment 15 10 83500000000000000 112000000000000000 :=
  Segment.high (x:=83500000000000000) (d:=2282) (I:=serve265at83500) (Or.inl Spectrum.ready15_10_83500_160_67) (by decide)
    q265Pass (by decide +kernel)

def serve265at112000 : Offers 15 10 112000000000000000 := book [
  (7,[lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone sur40]),
  (4,[lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone elm54,lone elm54]),
  (2,[lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56])]
theorem provide265at112000 : Segment 15 10 112000000000000000 175000000000000000 :=
  Segment.high (x:=83500000000000000) (d:=1342) (I:=serve265at112000) (Or.inl Spectrum.ready15_10_83500_160_67) (by decide)
    q265Pass (by decide +kernel)

def serve266at18646 : Offers 16 10 18646000000000000 := book [
  (11,[lone ash43,lone ash13,lone ash13,lone ash13]),
  (5,[lone ash47,lone ash27,lone ash27,lone ash27,lone ash27,lone ash27,lone ash27,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone elm2]),
  (2,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (2,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (3,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9])]
theorem provide266at18646 : Segment 16 10 18646000000000000 46000000000000000 :=
  Segment.high (x:=18646000000000000) (d:=2545) (I:=serve266at18646) (Or.inl Spectrum.ready16_10_18646_206_86) (by decide)
    q266Pass (by decide +kernel)

def serve266at46000 : Offers 16 10 46000000000000000 := book [
  (9,[lone ash5,lone ash5,lone ash5,lone ash13,lone ash13,lone ash13]),
  (5,[lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39]),
  (2,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone sur0,lone sur42,lone sur15,lone sur47]),
  (2,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone ash11,lone sur7,lone sur19,lone sur36,lone sur2,lone sur52]),
  (3,[lone sur25,lone sur53,lone sur1,lone sur55,lone sur34])]
theorem provide266at46000 : Segment 16 10 46000000000000000 83500000000000000 :=
  Segment.high (x:=18646000000000000) (d:=2109) (I:=serve266at46000) (Or.inl Spectrum.ready16_10_18646_206_86) (by decide)
    q266Pass (by decide +kernel)

def serve267at83500 : Offers 16 10 83500000000000000 := book [
  (10,[lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (5,[lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone elm54]),
  (2,[lone ash52,lone ash52,lone elm78,lone elm78,lone ash56])]
theorem provide267at83500 : Segment 16 10 83500000000000000 112000000000000000 :=
  Segment.high (x:=83500000000000000) (d:=2282) (I:=serve267at83500) (Or.inl Spectrum.ready16_10_83500_160_67) (by decide)
    q267Pass (by decide +kernel)

def serve267at112000 : Offers 16 10 112000000000000000 := book [
  (7,[lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (4,[lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone elm54]),
  (2,[lone ash52,lone ash52,lone elm78,lone elm78,lone ash56])]
theorem provide267at112000 : Segment 16 10 112000000000000000 175000000000000000 :=
  Segment.high (x:=83500000000000000) (d:=1342) (I:=serve267at112000) (Or.inl Spectrum.ready16_10_83500_160_67) (by decide)
    q267Pass (by decide +kernel)

def serve268at18937 : Offers 17 10 18937000000000000 := book [
  (10,[lone ash43,lone ash13,lone ash13,lone ash13,lone ash13]),
  (5,[lone ash27,lone ash27,lone ash27,lone ash27,lone ash27,lone ash27,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone elm2,lone elm2]),
  (2,[lone elm27,lone ash47,lone ash47,lone ash55,lone ash55,lone ash55,lone ash55,lone ash55,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9]),
  (2,[lone ash2,lone ash2,lone ash2,lone ash55,lone ash55,lone ash55,lone ash55,lone ash55,lone elm9,lone elm9,lone elm9,lone elm9]),
  (3,[lone ash39,lone ash39,lone ash55,lone ash55])]
theorem provide268at18937 : Segment 17 10 18937000000000000 46000000000000000 :=
  Segment.high (x:=18937000000000000) (d:=2379) (I:=serve268at18937) (Or.inl Spectrum.ready17_10_18937_220_92) (by decide)
    q268Pass (by decide +kernel)

def serve268at46000 : Offers 17 10 46000000000000000 := book [
  (9,[lone ash5,lone ash5,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone ash13,lone sur10,lone sur64,lone sur32,lone sur45]),
  (5,[lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone sur29,lone sur41,lone sur3,lone sur59]),
  (2,[lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone sur0,lone sur42,lone sur15,lone sur47]),
  (2,[lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone sur19,lone sur36,lone sur2,lone sur52,lone sur17]),
  (3,[lone sur53,lone sur1,lone sur55,lone sur34])]
theorem provide268at46000 : Segment 17 10 46000000000000000 83500000000000000 :=
  Segment.high (x:=18937000000000000) (d:=1972) (I:=serve268at46000) (Or.inl Spectrum.ready17_10_18937_220_92) (by decide)
    q268Pass (by decide +kernel)
end Pine71.Credits
end PartP16CreditParcel3
