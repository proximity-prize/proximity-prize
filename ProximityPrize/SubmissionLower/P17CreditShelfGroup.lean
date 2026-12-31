import ProximityPrize.SubmissionLower.P16SpectrumDirect
import ProximityPrize.SubmissionLower.P17SpectrumTapGroup
import ProximityPrize.SubmissionLower.P17SpectrumShelf4Group
import ProximityPrize.SubmissionLower.P17CreditAsh0Group
import ProximityPrize.SubmissionLower.P16CreditAsh3
import ProximityPrize.SubmissionLower.P17CreditElm0Group
import ProximityPrize.SubmissionLower.P16CreditElm4
import ProximityPrize.SubmissionLower.P17CreditShiftGroup
import ProximityPrize.SubmissionLower.P16CreditSurge0
import ProximityPrize.SubmissionLower.P17CreditTimber0Group
import ProximityPrize.SubmissionLower.P17CreditTimber10Group
import ProximityPrize.SubmissionLower.P17CreditTimber15Group
import ProximityPrize.SubmissionLower.P17CreditTimber8Group
import ProximityPrize.SubmissionLower.P17CreditTimber12Group
import ProximityPrize.SubmissionLower.P17CreditWood13Group

section PartP16CreditShelf
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.Spectrum
open Finset JointSeed Koala73.Geometry Koala73.Geometry.HalyardP16 Koala73.PinePivot16
open scoped Classical
set_option maxHeartbeats 9600000


def stock206_87_25_39_261_50Code : ℕ := 0x13a3e400013731b62013426cd101311de28012e16b0b012b119de01280e5c201250d50001220e2db011f1162b011c169b301191e40f01162804401133457b011042e30010d54146010a6799101077de72010496a440101b240b00fed068400fbf193c00f91567800f63c54700f36606300f092f5700edc2c5500eaf5e5b00e82c02000e56592000e2a238400dfe263500dd25be500da6cc0200d7b70a400d5050a900d2566ae00cfaba2100cd0450900ca60e3e00c7c105600c5252b400c28cf5900bff8d1700bd6867a00badc2de00b853c4000b5cf96500b34f4d400b0d35e400ae5b68500abe7d7600a97853b00a70d51b00a4a670200a24419d009fe5f5f009d8c77c009b373cd0098e6aec00969a739009452fd400920fe83008fd19cc008d97bfb008b62c1c0089323e10087069bc0084df7e60082bd55800809fbb2007e87154007c73066007a63ec0007859712007653eac0074530b600725720800705fe42006e6d9c4006c80097006a976b20068b38870066d49a40064fa6d6006325350006154c3a005f8946c005dc295c005c00d94005a43ed800588bf640056d8d3e00552aa600053815120051dcf0c00503d6cd004ea2da3004d0d277004b7c62e0049f08100048698720046e772c00456a4050043f1f5a00427e83e00410ffc2003fa6448003e4178a003ce1714003b86576003a2ff6a0038de84b003791bdd003649e71003506ada0033c865400328ea9e003159e08003029943002efe3a8002dd74b8002cb5271002b975a8002a7e819002969ea3002859f2600274e28d0026475370025449570024464a200234c028002256af500216548600207825a001f8edb3001eaa854001dc9ef9001ced6e4001c14992001b40b88001a706b60019a401c0018db17900181721e001756924001699b460015e028a00152b91600147a3230013cc52400132196b00127bcfa0011d9122001139a0d00109d25c0010059f3000f70f35000edf602000e5094d000dc6be0000d3f92b000cbb4c5000c399f4000bbce6b000b42aa4000acb1ee000a55fe20009e5d1e000977f2400090c8fc0008a369200083f3700007dd22000077d56200071f9770006c6cd400066ff0b00061b2960005c840a00057a4c600052e1650004e3c1e00049b1d80004576da0004154c90003d4d9f000395e9000035bec90003234fb0002ec2ea0002b6611000285880000255df700022780c0001fa47a0001d20300001aac0100018495e00015f63a00013f25e00011fbbb0001013a00000e383c0000cac200000b2a6e00009b44c00008482c000072b5400006162b0000509a400004047e000034ea0000029dcb00001f2b2000014c6e00000f57200000a0ef000004f48000000000
def stock206_87_25_39_261_50 : Fare := small 3360590 409132448 stock206_87_25_39_261_50Code
theorem stock206_87_25_39_261_50_ok : Valid 206 87 stock206_87_25_39_261_50 := by
  exact small_ok (l:=25) (p:=39) (R:=50) (L:=261) (cnt:=3360590) (dg:=409132448) (code:=stock206_87_25_39_261_50Code)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by rw [← Direct.eval_eq]; decide +kernel)

end Pine71.Contact.Spectrum
end
end PartP16CreditShelf

section PartP16CreditTwig
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.Spectrum
open Finset JointSeed Koala73.Geometry Koala73.Geometry.HalyardP16 Koala73.PinePivot16
open scoped Classical
set_option maxHeartbeats 9600000

theorem ready18_11_20627_206_87 : TwinPlan 18 11 20627000000000000 206 87 :=
  plan (by decide) (by decide) (join (z:=2902081) (zone stock206_87_25_39_261_50_ok (xs:=[⟨2509410,1035,448,828,4,181,2,179210607,167⟩,⟨2640300,1035,448,829,4,182,2,177867798,167⟩,⟨2771191,1035,448,833,4,183,2,177717034,167⟩,⟨2836636,1053,444,848,4,184,2,176610141,173⟩,⟨2869359,1053,444,849,4,185,2,175132842,173⟩,⟨2885720,1053,444,849,4,185,2,174559791,173⟩,⟨2902081,1053,444,850,4,186,2,173473468,173⟩]) (by decide +kernel)) (fastZone stock206_87_25_39_261_50_ok (xs:=[⟨3076601,1053,444,849,4,187,2,1000000,171760058,75099530222720890⟩,⟨3425642,996,459,793,3,189,2,1000000,200043183,78194342846853604⟩,⟨3774682,1053,444,841,3,195,2,1000000,190986449,82659617003690679⟩,⟨5170845,927,477,736,2,176,1,1000000,438408664,116030917679148120⟩]) (by decide +kernel)))
theorem ready19_11_20918_206_86 : TwinPlan 19 11 20918000000000000 206 86 :=
  plan (by decide) (by decide) (join (z:=3042877) (zone stock206_86_25_39_258_49_ok (xs:=[⟨2643714,1013,427,812,4,182,2,152606269,166⟩,⟨2776768,1013,427,816,4,183,2,152153687,166⟩,⟨2810032,1013,427,817,4,184,2,150736729,166⟩,⟨2843296,1013,427,818,4,184,2,150960929,166⟩,⟨2859928,1013,427,818,4,185,2,149018648,166⟩,⟨2876560,1017,426,822,4,185,2,148721140,158⟩,⟨2893192,1017,426,822,4,185,2,148614255,158⟩,⟨2909823,980,435,779,3,187,2,173151880,162⟩,⟨2943087,980,435,779,3,187,2,173140160,162⟩,⟨2976350,980,435,780,3,187,2,173526105,162⟩,⟨3009614,980,435,781,3,188,2,172344139,162⟩,⟨3042877,980,435,782,3,188,2,172734995,162⟩]) (by decide +kernel)) (fastZone stock206_86_25_39_258_49_ok (xs:=[⟨3220282,1013,427,804,3,189,2,1000000,170582927,67885414350855562⟩,⟨3575094,1013,427,808,3,192,2,1000000,167559556,69052573360361296⟩,⟨3929905,1013,427,815,3,195,2,1000000,165745048,70761340177770016⟩,⟨5349150,889,457,709,2,177,1,1000000,370277054,97367616821267768⟩]) (by decide +kernel)))

end Pine71.Contact.Spectrum
end
end PartP16CreditTwig

section PartP16CreditParcel8
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Tests Raw Layers

def serve354at17426 : Offers 7 11 17426000000000000 := book [
  (13,[lone ash47,lone ash47]),
  (6,[lone elm1,lone elm1,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (2,[lone ash22,lone elm12,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35]),
  (2,[lone ash39,lone elm12,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35]),
  (3,[lone elm12,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35])]
theorem provide354at17426 : Segment 7 11 17426000000000000 46000000000000000 :=
  Segment.high (x:=17426000000000000) (d:=3083) (I:=serve354at17426) (Or.inl Spectrum.ready7_11_17426_170_71) (by decide)
    q354Pass (by decide +kernel)

def serve354at46000 : Offers 7 11 46000000000000000 := book [
  (10,[lone ash21,lone ash52,lone ash52,lone ash52,lone ash52]),
  (5,[lone elm74,lone elm74,lone elm74,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone ash52,lone ash52,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash3,lone ash3,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone ash52,lone ash52,lone ash56,lone ash56,lone ash56,lone ash56,lone sur19,lone sur36]),
  (2,[lone ash3,lone ash3,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone ash21,lone ash21,lone ash52,lone sur25,lone sur53,lone sur1,lone sur55,lone sur34,lone sur58]),
  (3,[lone ash3,lone sur66,lone sur49,lone sur4,lone sur71,lone sur44,lone sur67,lone sur67])]
theorem provide354at46000 : Segment 7 11 46000000000000000 112000000000000000 :=
  Segment.high (x:=17426000000000000) (d:=2154) (I:=serve354at46000) (Or.inl Spectrum.ready7_11_17426_170_71) (by decide)
    q354Pass (by decide +kernel)

def serve354at112000 : Offers 7 11 112000000000000000 := book [
  (6,[lone ash9,lone ash36,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone sur46,lone sur28,lone sur8,lone sur29,lone sur41,lone sur3,lone sur59]),
  (4,[lone elm74,lone elm74,lone elm74,lone elm74,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone sur27,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5]),
  (2,[lone ash3,lone ash3,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone ash52,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone sur36,lone sur2,lone sur52,lone sur17,lone sur38]),
  (2,[lone elm43,lone elm43,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone ash21,lone ash21,lone sur11,lone sur25,lone sur53,lone sur1,lone sur55,lone sur34,lone sur58]),
  (3,[lone sur12,lone sur66,lone sur49,lone sur4,lone sur71,lone sur44,lone sur67,lone sur67])]
theorem provide354at112000 : Segment 7 11 112000000000000000 175000000000000000 :=
  Segment.high (x:=17426000000000000) (d:=1266) (I:=serve354at112000) (Or.inl Spectrum.ready7_11_17426_170_71) (by decide)
    q354Pass (by decide +kernel)

def serve355at17717 : Offers 8 11 17717000000000000 := book [
  (13,[lone ash47,lone ash27]),
  (6,[lone elm1,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (2,[lone ash2,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35]),
  (2,[lone ash39,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35]),
  (3,[lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35])]
theorem provide355at17717 : Segment 8 11 17717000000000000 46000000000000000 :=
  Segment.high (x:=17717000000000000) (d:=3083) (I:=serve355at17717) (Or.inl Spectrum.ready8_11_17717_170_71) (by decide)
    q355Pass (by decide +kernel)

def serve355at46000 : Offers 8 11 46000000000000000 := book [
  (10,[lone ash52,lone ash52,lone ash52,lone ash52,lone ash56]),
  (5,[lone elm74,lone elm74,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone ash52,lone ash52,lone ash56,lone ash56,lone ash56,lone ash56]),
  (2,[lone ash3,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone ash52,lone ash52,lone ash56,lone ash56,lone ash56,lone ash56,lone sur19,lone sur36,lone sur2]),
  (2,[lone ash3,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone ash21,lone ash21,lone ash52,lone sur25,lone sur53,lone sur1,lone sur55,lone sur34,lone sur58]),
  (3,[lone sur66,lone sur49,lone sur4,lone sur71,lone sur44,lone sur67,lone sur67])]
theorem provide355at46000 : Segment 8 11 46000000000000000 112000000000000000 :=
  Segment.high (x:=17717000000000000) (d:=2154) (I:=serve355at46000) (Or.inl Spectrum.ready8_11_17717_170_71) (by decide)
    q355Pass (by decide +kernel)

def serve355at112000 : Offers 8 11 112000000000000000 := book [
  (6,[lone ash36,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone sur46,lone sur28,lone sur8,lone sur29,lone sur41,lone sur3,lone sur59,lone sur50]),
  (4,[lone elm74,lone elm74,lone elm74,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone sur27,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5]),
  (2,[lone ash3,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone ash21,lone ash21,lone ash52,lone ash52,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone sur19,lone sur36,lone sur2,lone sur52,lone sur17,lone sur38]),
  (2,[lone elm43,lone elm35,lone elm35,lone elm35,lone elm35,lone ash21,lone ash21,lone sur31,lone sur11,lone sur25,lone sur53,lone sur1,lone sur55,lone sur34,lone sur58]),
  (3,[lone sur66,lone sur49,lone sur4,lone sur71,lone sur44,lone sur67,lone sur67])]
theorem provide355at112000 : Segment 8 11 112000000000000000 175000000000000000 :=
  Segment.high (x:=17717000000000000) (d:=1266) (I:=serve355at112000) (Or.inl Spectrum.ready8_11_17717_170_71) (by decide)
    q355Pass (by decide +kernel)

def serve356at18008 : Offers 9 11 18008000000000000 := book [
  (12,[lone ash47,lone ash27,lone ash27]),
  (6,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (2,[lone ash2,lone elm12,lone elm12,lone elm12,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35]),
  (2,[lone ash39,lone elm12,lone elm12,lone elm12,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone elm35,lone elm35,lone elm35,lone elm35]),
  (3,[lone ash39,lone elm12,lone elm12,lone ash11,lone ash11,lone ash11])]
theorem provide356at18008 : Segment 9 11 18008000000000000 46000000000000000 :=
  Segment.high (x:=18008000000000000) (d:=2880) (I:=serve356at18008) (Or.inl Spectrum.ready9_11_18008_182_76) (by decide)
    q356Pass (by decide +kernel)

def serve356at46000 : Offers 9 11 46000000000000000 := book [
  (9,[lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm14,lone elm14,lone elm14,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone sur29,lone sur41,lone sur3,lone sur59,lone sur50]),
  (5,[lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5]),
  (2,[lone elm74,lone elm74,lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone elm35,lone elm35,lone ash56,lone ash56,lone ash56,lone sur19,lone sur36,lone sur2,lone sur52,lone sur17,lone sur38]),
  (2,[lone elm74,lone elm74,lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone sur25,lone sur53,lone sur1,lone sur55,lone sur34,lone sur58]),
  (3,[lone sur49,lone sur4,lone sur71,lone sur44,lone sur67,lone sur67])]
theorem provide356at46000 : Segment 9 11 46000000000000000 112000000000000000 :=
  Segment.high (x:=18008000000000000) (d:=2012) (I:=serve356at46000) (Or.inl Spectrum.ready9_11_18008_182_76) (by decide)
    q356Pass (by decide +kernel)

def serve356at112000 : Offers 9 11 112000000000000000 := book [
  (6,[lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone ash33,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone sur46,lone sur28,lone sur8,lone sur29,lone sur41,lone sur3,lone sur59,lone sur50]),
  (4,[lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash33,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone sur27,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5]),
  (2,[lone elm74,lone elm74,lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash33,lone elm78,lone elm35,lone ash56,lone ash56,lone ash56,lone sur19,lone sur36,lone sur2,lone sur52,lone sur17,lone sur38]),
  (2,[lone elm43,lone elm43,lone elm43,lone elm43,lone elm43,lone sur43,lone sur31,lone sur11,lone sur25,lone sur53,lone sur1,lone sur55,lone sur34,lone sur58]),
  (3,[lone sur49,lone sur4,lone sur71,lone sur44,lone sur67,lone sur67])]
theorem provide356at112000 : Segment 9 11 112000000000000000 175000000000000000 :=
  Segment.high (x:=18008000000000000) (d:=1183) (I:=serve356at112000) (Or.inl Spectrum.ready9_11_18008_182_76) (by decide)
    q356Pass (by decide +kernel)

def serve357at18299 : Offers 10 11 18299000000000000 := book [
  (12,[lone ash27,lone ash27,lone ash27]),
  (6,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11]),
  (2,[lone ash2,lone ash2,lone elm12,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm35,lone elm24]),
  (2,[lone ash39,lone ash39,lone elm12,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone elm35,lone elm35,lone elm35]),
  (3,[lone ash39,lone elm12,lone ash11,lone ash11,lone ash11])]
theorem provide357at18299 : Segment 10 11 18299000000000000 46000000000000000 :=
  Segment.high (x:=18299000000000000) (d:=2880) (I:=serve357at18299) (Or.inl Spectrum.ready10_11_18299_182_76) (by decide)
    q357Pass (by decide +kernel)

def serve357at46000 : Offers 10 11 46000000000000000 := book [
  (9,[lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm14,lone elm14,lone elm14,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone elm47,lone sur29,lone sur41,lone sur3,lone sur59,lone sur50]),
  (5,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5]),
  (2,[lone elm74,lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone elm35,lone elm35,lone ash56,lone ash56,lone sur19,lone sur36,lone sur2,lone sur52,lone sur17,lone sur38]),
  (2,[lone elm74,lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone sur25,lone sur53,lone sur1,lone sur55,lone sur34,lone sur58]),
  (3,[lone sur4,lone sur71,lone sur44,lone sur67,lone sur67])]
theorem provide357at46000 : Segment 10 11 46000000000000000 112000000000000000 :=
  Segment.high (x:=18299000000000000) (d:=2012) (I:=serve357at46000) (Or.inl Spectrum.ready10_11_18299_182_76) (by decide)
    q357Pass (by decide +kernel)

def serve357at112000 : Offers 10 11 112000000000000000 := book [
  (6,[lone elm39,lone elm39,lone elm39,lone elm39,lone ash33,lone ash33,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone elm78,lone sur46,lone sur28,lone sur8,lone sur29,lone sur41,lone sur3,lone sur59,lone sur50]),
  (4,[lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash33,lone ash33,lone elm78,lone elm78,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone ash56,lone sur27,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5]),
  (2,[lone elm74,lone elm74,lone elm74,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash33,lone ash33,lone elm78,lone elm35,lone ash56,lone sur7,lone sur19,lone sur36,lone sur2,lone sur52,lone sur17,lone sur38]),
  (2,[lone elm43,lone elm43,lone elm43,lone elm43,lone sur43,lone sur31,lone sur11,lone sur25,lone sur53,lone sur1,lone sur55,lone sur34,lone sur58]),
  (3,[lone sur4,lone sur71,lone sur44,lone sur67,lone sur67])]
theorem provide357at112000 : Segment 10 11 112000000000000000 175000000000000000 :=
  Segment.high (x:=18299000000000000) (d:=1183) (I:=serve357at112000) (Or.inl Spectrum.ready10_11_18299_182_76) (by decide)
    q357Pass (by decide +kernel)

def serve358at20627 : Offers 18 11 20627000000000000 := book [
  (11,[lone ash6,lone ash6,lone ash6,lone ash16]),
  (5,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9]),
  (2,[lone ash2,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9]),
  (2,[lone ash39,lone ash39,lone elm9,lone elm9,lone elm9,lone elm9,lone elm38,lone ash11]),
  (3,[lone ash39])]
theorem provide358at20627 : Segment 18 11 20627000000000000 46000000000000000 :=
  Segment.high (x:=20627000000000000) (d:=2516) (I:=serve358at20627) (Or.inl Spectrum.ready18_11_20627_206_87) (by decide)
    q358Pass (by decide +kernel)

def serve358at46000 : Offers 18 11 46000000000000000 := book [
  (8,[lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone sur41,lone sur3,lone sur59,lone sur50,lone sur14,lone sur32]),
  (5,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone sur42,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57]),
  (2,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone sur36,lone sur2,lone sur52,lone sur17,lone sur38,lone sur65,lone sur6]),
  (2,[lone elm9,lone elm9,lone sur55,lone sur34,lone sur58,lone sur9,lone sur69,lone sur54]),
  (3,[lone sur21])]
theorem provide358at46000 : Segment 18 11 46000000000000000 112000000000000000 :=
  Segment.high (x:=20627000000000000) (d:=1757) (I:=serve358at46000) (Or.inl Spectrum.ready18_11_20627_206_87) (by decide)
    q358Pass (by decide +kernel)

def serve359at20918 : Offers 19 11 20918000000000000 := book [
  (11,[lone ash6,lone ash6,lone ash16,lone elm2]),
  (5,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9]),
  (2,[lone ash2,lone ash55,lone ash55,lone elm9,lone elm9,lone elm9,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38]),
  (2,[lone ash39,lone ash55,lone ash55,lone elm9,lone elm9,lone elm9,lone elm38,lone elm38])]
theorem provide359at20918 : Segment 19 11 20918000000000000 46000000000000000 :=
  Segment.high (x:=20918000000000000) (d:=2545) (I:=serve359at20918) (Or.inl Spectrum.ready19_11_20918_206_86) (by decide)
    q359Pass (by decide +kernel)

def serve359at46000 : Offers 19 11 46000000000000000 := book [
  (8,[lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone sur41,lone sur3,lone sur59,lone sur50,lone sur14,lone sur32]),
  (5,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22]),
  (2,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone ash11,lone sur2,lone sur52,lone sur17,lone sur38,lone sur65,lone sur6,lone sur61]),
  (2,[lone elm9,lone sur55,lone sur34,lone sur58,lone sur9,lone sur69,lone sur54,lone sur2])]
theorem provide359at46000 : Segment 19 11 46000000000000000 112000000000000000 :=
  Segment.high (x:=20918000000000000) (d:=1778) (I:=serve359at46000) (Or.inl Spectrum.ready19_11_20918_206_86) (by decide)
    q359Pass (by decide +kernel)

def serve359at112000 : Offers 19 11 112000000000000000 := book [
  (5,[lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone sur28,lone sur8,lone sur29,lone sur41,lone sur3,lone sur59,lone sur50,lone sur14,lone sur32]),
  (4,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,duo elm9 sur56,lone sur13,lone sur27,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22]),
  (2,[lone elm9,lone elm9,lone elm9,lone sur30,lone sur7,lone sur19,lone sur36,lone sur2,lone sur52,lone sur17,lone sur38,lone sur65,lone sur6,lone sur61]),
  (2,[lone sur1,lone sur55,lone sur34,lone sur58,lone sur9,lone sur69,lone sur54,lone sur2])]
theorem provide359at112000 : Segment 19 11 112000000000000000 189000000000000000 :=
  Segment.high (x:=20918000000000000) (d:=883) (I:=serve359at112000) (Or.inl Spectrum.ready19_11_20918_206_86) (by decide)
    q359Pass (by decide +kernel)

def serve360at21209 : Offers 20 11 21209000000000000 := book [
  (11,[lone ash6,lone ash16,lone elm2,lone elm2]),
  (5,[lone ash55,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9]),
  (2,[lone ash55,lone ash55,lone ash55,lone ash55,lone elm9,lone elm9,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38]),
  (2,[lone ash55,lone ash55,lone ash55,lone ash55,lone elm9,lone elm9,lone elm38,lone elm38])]
theorem provide360at21209 : Segment 20 11 21209000000000000 46000000000000000 :=
  Segment.high (x:=21209000000000000) (d:=2545) (I:=serve360at21209) (Or.inl Spectrum.ready20_11_21209_206_86) (by decide)
    q360Pass (by decide +kernel)

def serve360at46000 : Offers 20 11 46000000000000000 := book [
  (8,[lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone sur3,lone sur59,lone sur50,lone sur14,lone sur32,lone sur32]),
  (5,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22]),
  (2,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone sur2,lone sur52,lone sur17,lone sur38,lone sur65,lone sur6,lone sur61,lone sur47]),
  (2,[lone elm9,lone sur34,lone sur58,lone sur9,lone sur69,lone sur54,lone sur2,lone sur18])]
theorem provide360at46000 : Segment 20 11 46000000000000000 112000000000000000 :=
  Segment.high (x:=21209000000000000) (d:=1778) (I:=serve360at46000) (Or.inl Spectrum.ready20_11_21209_206_86) (by decide)
    q360Pass (by decide +kernel)

def serve360at112000 : Offers 20 11 112000000000000000 := book [
  (5,[lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone sur28,lone sur8,lone sur29,lone sur41,lone sur3,lone sur59,lone sur50,lone sur14,lone sur32,lone sur45]),
  (4,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone sur13,lone sur27,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22]),
  (2,[lone elm9,lone elm9,lone sur30,lone sur7,lone sur19,lone sur36,lone sur2,lone sur52,lone sur17,lone sur38,lone sur65,lone sur6,lone sur61,lone sur47]),
  (2,[lone sur55,lone sur34,lone sur58,lone sur9,lone sur69,lone sur54,lone sur2,lone sur18])]
theorem provide360at112000 : Segment 20 11 112000000000000000 189000000000000000 :=
  Segment.high (x:=21209000000000000) (d:=883) (I:=serve360at112000) (Or.inl Spectrum.ready20_11_21209_206_86) (by decide)
    q360Pass (by decide +kernel)

def serve361at21500 : Offers 21 11 21500000000000000 := book [
  (11,[lone ash16,lone elm2,lone elm2,lone elm2]),
  (5,[lone ash55,lone ash55,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9]),
  (2,[lone ash55,lone ash55,lone ash55,lone ash55,lone ash55,lone elm9,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38]),
  (2,[lone ash55,lone ash55,lone ash55,lone ash55,lone ash55,lone ash55,lone elm38])]
theorem provide361at21500 : Segment 21 11 21500000000000000 46000000000000000 :=
  Segment.high (x:=21500000000000000) (d:=2545) (I:=serve361at21500) (Or.inl Spectrum.ready21_11_21500_206_86) (by decide)
    q361Pass (by decide +kernel)

def serve361at46000 : Offers 21 11 46000000000000000 := book [
  (8,[lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone sur3,lone sur59,lone sur50,lone sur14,lone sur32,lone sur32]),
  (5,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22,lone sur59]),
  (2,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone sur52,lone sur17,lone sur38,lone sur65,lone sur6,lone sur61,lone sur47]),
  (2,[lone elm9,lone sur58,lone sur9,lone sur69,lone sur54,lone sur54,lone sur18])]
theorem provide361at46000 : Segment 21 11 46000000000000000 112000000000000000 :=
  Segment.high (x:=21500000000000000) (d:=1778) (I:=serve361at46000) (Or.inl Spectrum.ready21_11_21500_206_86) (by decide)
    q361Pass (by decide +kernel)

def serve361at112000 : Offers 21 11 112000000000000000 := book [
  (5,[lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone sur28,lone sur8,lone sur29,lone sur41,lone sur3,lone sur59,lone sur50,lone sur14,lone sur32,lone sur45]),
  (4,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone sur13,lone sur27,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22,lone sur59]),
  (2,[lone elm9,lone sur30,lone sur7,lone sur19,lone sur36,lone sur2,lone sur52,lone sur17,lone sur38,lone sur65,lone sur6,lone sur61,lone sur47]),
  (2,[lone sur34,lone sur58,lone sur9,lone sur69,lone sur54,lone sur2,lone sur18])]
theorem provide361at112000 : Segment 21 11 112000000000000000 189000000000000000 :=
  Segment.high (x:=21500000000000000) (d:=883) (I:=serve361at112000) (Or.inl Spectrum.ready21_11_21500_206_86) (by decide)
    q361Pass (by decide +kernel)

def serve362at21791 : Offers 22 11 21791000000000000 := book [
  (11,[lone elm2,lone elm2,lone elm2,lone elm2]),
  (6,[lone ash55,lone ash38,lone elm38,lone elm38,lone elm38,lone ash38,lone ash38,lone ash38,lone ash38,lone ash38,lone ash38,lone ash38]),
  (2,[lone ash40,lone ash55,lone ash55,lone ash55,lone ash55,lone ash38,lone ash38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38,lone elm38]),
  (2,[lone ash40,lone ash55,lone ash55,lone ash55,lone ash55,lone ash38,lone ash38])]
theorem provide362at21791 : Segment 22 11 21791000000000000 46000000000000000 :=
  Segment.high (x:=21791000000000000) (d:=2575) (I:=serve362at21791) (Or.inl Spectrum.ready22_11_21791_203_85) (by decide)
    q362Pass (by decide +kernel)

def serve362at46000 : Offers 22 11 46000000000000000 := book [
  (8,[lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone sur3,lone sur59,lone sur50,lone sur14,lone sur32,lone sur32,lone sur32]),
  (5,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22,lone sur59]),
  (2,[lone elm9,lone elm9,lone elm9,lone ash11,lone ash11,lone sur52,lone sur17,lone sur38,lone sur65,lone sur6,lone sur61,lone sur47,lone sur5]),
  (2,[lone sur58,lone sur9,lone sur69,lone sur54,lone sur54,lone sur18,lone sur70])]
theorem provide362at46000 : Segment 22 11 46000000000000000 112000000000000000 :=
  Segment.high (x:=21791000000000000) (d:=1799) (I:=serve362at46000) (Or.inl Spectrum.ready22_11_21791_203_85) (by decide)
    q362Pass (by decide +kernel)

def serve362at112000 : Offers 22 11 112000000000000000 := book [
  (5,[lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone sur28,lone sur8,lone sur29,lone sur41,lone sur3,lone sur59,lone sur50,lone sur14,lone sur32,lone sur45,lone sur45]),
  (4,[lone elm9,lone ash33,lone ash33,lone ash33,lone sur13,lone sur27,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22,lone sur59]),
  (2,[lone sur30,lone sur7,lone sur19,lone sur36,lone sur2,lone sur52,lone sur17,lone sur38,lone sur65,lone sur6,lone sur61,lone sur47,lone sur5]),
  (2,[lone sur58,lone sur9,lone sur69,lone sur54,lone sur2,lone sur18,lone sur70])]
theorem provide362at112000 : Segment 22 11 112000000000000000 189000000000000000 :=
  Segment.high (x:=21791000000000000) (d:=893) (I:=serve362at112000) (Or.inl Spectrum.ready22_11_21791_203_85) (by decide)
    q362Pass (by decide +kernel)

def serve363at22082 : Offers 23 11 22082000000000000 := book [
  (11,[lone elm2,lone elm2,lone elm2,lone elm2]),
  (6,[lone ash38,lone ash38,lone ash38,lone ash38,lone ash38,lone ash38,lone ash38,lone ash38,lone ash38,lone ash38,lone ash38,lone ash38]),
  (2,[lone ash40,lone ash40,lone ash55,lone ash55,lone ash38,lone ash38,lone ash38,lone ash38,lone elm38,lone elm38,lone elm38,lone elm38]),
  (2,[lone ash40,lone ash40,lone ash55,lone ash55,lone ash38,lone ash38])]
theorem provide363at22082 : Segment 23 11 22082000000000000 46000000000000000 :=
  Segment.high (x:=22082000000000000) (d:=2575) (I:=serve363at22082) (Or.inl Spectrum.ready23_11_22082_203_85) (by decide)
    q363Pass (by decide +kernel)

def serve363at46000 : Offers 23 11 46000000000000000 := book [
  (8,[lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone sur59,lone sur50,lone sur14,lone sur32,lone sur32,lone sur32]),
  (5,[lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone ash11,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22,lone sur59,lone sur50]),
  (2,[lone elm9,lone elm9,lone elm9,lone ash11,lone ash11,lone sur17,lone sur38,lone sur65,lone sur6,lone sur61,lone sur47,lone sur5]),
  (2,[lone sur9,lone sur69,lone sur54,lone sur54,lone sur18,lone sur70])]
theorem provide363at46000 : Segment 23 11 46000000000000000 112000000000000000 :=
  Segment.high (x:=22082000000000000) (d:=1799) (I:=serve363at46000) (Or.inl Spectrum.ready23_11_22082_203_85) (by decide)
    q363Pass (by decide +kernel)

def serve363at112000 : Offers 23 11 112000000000000000 := book [
  (5,[lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone sur28,lone sur8,lone sur29,lone sur41,lone sur3,lone sur59,lone sur50,lone sur14,lone sur32,lone sur45,lone sur45]),
  (4,[lone elm9,lone ash11,lone ash33,lone ash11,lone sur27,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22,lone sur59,lone sur50]),
  (2,[lone sur7,lone sur19,lone sur36,lone sur2,lone sur52,lone sur17,lone sur38,lone sur65,lone sur6,lone sur61,lone sur47,lone sur5]),
  (2,[lone sur9,lone sur69,lone sur54,lone sur2,lone sur18,lone sur70])]
theorem provide363at112000 : Segment 23 11 112000000000000000 189000000000000000 :=
  Segment.high (x:=22082000000000000) (d:=893) (I:=serve363at112000) (Or.inl Spectrum.ready23_11_22082_203_85) (by decide)
    q363Pass (by decide +kernel)

def serve364at22373 : Offers 24 11 22373000000000000 := book [
  (11,[lone elm2,lone elm2,lone elm2,lone elm2]),
  (5,[lone ash55,lone ash55,lone ash55,lone ash55,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2]),
  (2,[lone ash40,lone ash40,lone ash12,lone ash55,lone ash55,lone ash55,lone ash38,lone ash38,lone ash38,lone ash38,lone ash38,lone ash38]),
  (2,[lone ash40,lone ash40,lone ash12,lone ash55,lone ash55,lone ash55])]
theorem provide364at22373 : Segment 24 11 22373000000000000 46000000000000000 :=
  Segment.high (x:=22373000000000000) (d:=2545) (I:=serve364at22373) (Or.inl Spectrum.ready24_11_22373_206_86) (by decide)
    q364Pass (by decide +kernel)

def serve364at46000 : Offers 24 11 46000000000000000 := book [
  (8,[lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone ash0,lone sur59,lone sur50,lone sur14,lone sur14,lone sur14,lone sur14,lone sur14]),
  (5,[lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone elm9,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22,lone sur59,lone sur50]),
  (2,[lone elm9,lone elm9,lone elm9,lone elm9,lone sur17,lone sur38,lone sur65,lone sur6,lone sur61,lone sur47,lone sur5,lone sur51]),
  (2,[lone sur69,lone sur54,lone sur54,lone sur18,lone sur70,lone sur38])]
theorem provide364at46000 : Segment 24 11 46000000000000000 112000000000000000 :=
  Segment.high (x:=22373000000000000) (d:=1778) (I:=serve364at46000) (Or.inl Spectrum.ready24_11_22373_206_86) (by decide)
    q364Pass (by decide +kernel)

def serve364at112000 : Offers 24 11 112000000000000000 := book [
  (5,[lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone elm39,lone sur8,lone sur29,lone sur41,lone sur3,lone sur59,lone sur50,lone sur14,lone sur32,lone sur45,lone sur45,lone sur45]),
  (4,[lone elm9,lone elm9,lone elm9,lone sur27,lone sur0,lone sur42,lone sur15,lone sur47,lone sur5,lone sur51,lone sur57,lone sur22,lone sur59,lone sur50]),
  (2,[lone sur19,lone sur36,lone sur2,lone sur52,lone sur17,lone sur38,lone sur65,lone sur6,lone sur61,lone sur47,lone sur5,lone sur51]),
  (2,[lone sur69,lone sur54,lone sur2,lone sur18,lone sur70,lone sur38])]
theorem provide364at112000 : Segment 24 11 112000000000000000 189000000000000000 :=
  Segment.high (x:=22373000000000000) (d:=883) (I:=serve364at112000) (Or.inl Spectrum.ready24_11_22373_206_86) (by decide)
    q364Pass (by decide +kernel)

def serve365at22664 : Offers 25 11 22664000000000000 := book [
  (10,[lone elm2,lone elm2,lone elm2,lone elm2,lone elm2]),
  (5,[lone ash12,lone ash55,lone ash55,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2]),
  (2,[lone ash40,lone ash12,lone ash12,lone ash12,lone ash55,lone ash55,lone elm2,lone elm2,lone elm2,lone elm2,lone elm2]),
  (2,[lone ash40,lone ash12,lone ash12,lone ash12,lone ash55])]
theorem provide365at22664 : Segment 25 11 22664000000000000 46000000000000000 :=
  Segment.high (x:=22664000000000000) (d:=2405) (I:=serve365at22664) (Or.inl Spectrum.ready25_11_22664_217_91) (by decide)
    q365Pass (by decide +kernel)
end Pine71.Credits
end PartP16CreditParcel8
