import ProximityPrize.SubmissionLower.P16HingeGross
import ProximityPrize.SubmissionLower.P16ScripG1
import ProximityPrize.SubmissionLower.P16Spring1
import ProximityPrize.SubmissionLower.P16Spring6
import ProximityPrize.SubmissionLower.P16Spring38
import ProximityPrize.SubmissionLower.P16Spring13
import ProximityPrize.SubmissionLower.P16Spring12
import ProximityPrize.SubmissionLower.P16TaxChoice

set_option linter.all false
set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv Tests
theorem issue12x4p20300 : TaxBill 4 12 175000000000000000 20300000000000000 := by
  refine ⟨start12_4_20300,160,67,[⟨7,5,5605000000000000,Or.inr (Or.inl Biv.owed12_4_20300_5_7_1121)⟩,
    ⟨8,5,5605000000000000,Or.inr (Or.inl Biv.owed12_4_20300_5_8_1121)⟩,
    ⟨9,5,5605000000000000,Or.inr (Or.inl Biv.owed12_4_20300_5_9_1121)⟩],
    finalPath [1571450721733266800346939576642999505352579883277526597418974678847959319896391680,620825360720163825921520783822515133017341931003582611456,463587600679513006080],⟨by decide,by decide,Or.inl launchstart12_4_20300⟩,Passstart12_4_20300.valid,?_⟩
  decide +kernel

theorem paid12x4 : Funded 4 12 :=
  ⟨175000000000000000,(PayPath.tax PayPath.start issue12x4p20300),by decide +kernel⟩

theorem issue12x5p20500 : TaxBill 5 12 175000000000000000 20500000000000000 := by
  refine ⟨start12_5_20500,160,67,[⟨7,5,5605000000000000,Or.inr (Or.inl Biv.owed12_5_20500_5_7_1121)⟩,
    ⟨8,5,5605000000000000,Or.inr (Or.inl Biv.owed12_5_20500_5_8_1121)⟩],
    finalPath [86865274270338303380813240326481714324076472006582013577698071094390540992512,164663746475563624584439686472742608861604889086656512,463587600679513006080],⟨by decide,by decide,Or.inl launchstart12_5_20500⟩,Passstart12_5_20500.valid,?_⟩
  decide +kernel

theorem paid12x5 : Funded 5 12 :=
  ⟨175000000000000000,(PayPath.tax PayPath.start issue12x5p20500),by decide +kernel⟩

theorem issue12x6p20700 : TaxBill 6 12 175000000000000000 20700000000000000 := by
  refine ⟨start12_6_20700,160,67,[⟨7,5,5605000000000000,Or.inr (Or.inl Biv.owed12_6_20700_5_7_1121)⟩],
    finalPath [21207342351156812348831357501582449786151482423481936908469918775505846272,164663746475563624584439686472742608861604889086656512,463587600679513006080],⟨by decide,by decide,Or.inl launchstart12_6_20700⟩,Passstart12_6_20700.valid,?_⟩
  decide +kernel

theorem paid12x6 : Funded 6 12 :=
  ⟨175000000000000000,(PayPath.tax PayPath.start issue12x6p20700),by decide +kernel⟩

theorem issue12x7p20900 : TaxBill 7 12 175000000000000000 20900000000000000 := by
  refine ⟨start12_7_20900,160,67,[],
    finalPath [21207342351156812348639421414555056967709628901770972892064544466501894144,43125049885381683813034285245922093599959310925824,463587600679513006080],⟨by decide,by decide,Or.inl launchstart12_7_20900⟩,Passstart12_7_20900.valid,?_⟩
  decide +kernel

theorem paid12x7 : Funded 7 12 :=
  ⟨175000000000000000,(PayPath.tax PayPath.start issue12x7p20900),by decide +kernel⟩

theorem issue12x8p21100 : TaxBill 8 12 175000000000000000 21100000000000000 := by
  refine ⟨start12_8_21100,160,67,[],
    finalPath [5177573816200393639804546243787855705007233618596428780952332653297664,10751584120047726025582680791744520109300908032,463587600679513006080],⟨by decide,by decide,Or.inl launchstart12_8_21100⟩,Passstart12_8_21100.valid,?_⟩
  decide +kernel

theorem paid12x8 : Funded 8 12 :=
  ⟨175000000000000000,(PayPath.tax PayPath.start issue12x8p21100),by decide +kernel⟩

theorem issue12x9p21300 : TaxBill 9 12 175000000000000000 21300000000000000 := by
  refine ⟨start12_9_21300,160,67,[],
    finalPath [1264056107470799228467906797799769459230281645164995970986917494784,2624934355965671362464584328009863418347520,143273650068561920],⟨by decide,by decide,Or.inl launchstart12_9_21300⟩,Passstart12_9_21300.valid,?_⟩
  decide +kernel

theorem paid12x9 : Funded 9 12 :=
  ⟨175000000000000000,(PayPath.tax PayPath.start issue12x9p21300),by decide +kernel⟩

theorem issue12x10p21500 : TaxBill 10 12 175000000000000000 21500000000000000 := by
  refine ⟨start12_10_21500,160,67,[],
    finalPath [308607448112988092887672558056584340632392979628835981706133504,2744713749121841701603692189825845828780032,2886922838016],⟨by decide,by decide,Or.inl launchstart12_10_21500⟩,Passstart12_10_21500.valid,?_⟩
  decide +kernel

theorem paid12x10 : Funded 10 12 :=
  ⟨175000000000000000,(PayPath.tax PayPath.start issue12x10p21500),by decide +kernel⟩

end Pine71.Tests
end
