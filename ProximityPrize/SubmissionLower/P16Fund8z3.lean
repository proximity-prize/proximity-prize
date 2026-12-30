import ProximityPrize.SubmissionLower.P16Spring1
import ProximityPrize.SubmissionLower.P16Spring13
import ProximityPrize.SubmissionLower.P16Spring18
import ProximityPrize.SubmissionLower.P16Spring5
import ProximityPrize.SubmissionLower.P16Spring34
import ProximityPrize.SubmissionLower.P16Spring38
import ProximityPrize.SubmissionLower.P16Spring6
import ProximityPrize.SubmissionLower.P16TaxChoice
import ProximityPrize.SubmissionLower.P16Fund8z0
import ProximityPrize.SubmissionLower.P16Spring0

set_option linter.all false
set_option Elab.async false

section UnitFund8z3
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv Tests
theorem issue8x23p16680 : TaxBill 23 8 46000000000000000 16680000000000000 := by
  refine ⟨start8_23_16680,182,76,[],
    finalPath [1461858536387632987866754704799005808937175875584,0,0,9225624386558525440],⟨by decide,by decide,Or.inl launchstart8_23_16680⟩,Passstart8_23_16680.valid,?_⟩
  decide +kernel

theorem issue8x23p46000 : TaxBill 23 8 122400000000000000 46000000000000000 := by
  refine ⟨start8_23_46000,146,61,[],
    finalPath [2101421646077173174710942821999790544734847500288,174241182646331954522226688,14182087428787450974208,12288],⟨by decide,by decide,Or.inl launchstart8_23_46000⟩,Passstart8_23_46000.valid,?_⟩
  decide +kernel

theorem paid8x23 : Funded 23 8 :=
  ⟨122400000000000000,(PayPath.tax (PayPath.tax PayPath.start issue8x23p16680) issue8x23p46000),by decide +kernel⟩

theorem issue8x24p16680 : TaxBill 24 8 46000000000000000 16680000000000000 := by
  refine ⟨start8_24_16680,170,71,[],
    finalPath [1461858536366365339934196050832544895972690362368,0,0,9225624386558525440],⟨by decide,by decide,Or.inl launchstart8_24_16680⟩,Passstart8_24_16680.valid,?_⟩
  decide +kernel

theorem issue8x24p46000 : TaxBill 24 8 122400000000000000 46000000000000000 := by
  refine ⟨start8_24_46000,134,56,[],
    finalPath [2558252438678366815286323169346610094008633917440,11965974452030268743390738309590286336,14167099451220913385472],⟨by decide,by decide,Or.inl launchstart8_24_46000⟩,Passstart8_24_46000.valid,?_⟩
  decide +kernel

theorem paid8x24 : Funded 24 8 :=
  ⟨122400000000000000,(PayPath.tax (PayPath.tax PayPath.start issue8x24p16680) issue8x24p46000),by decide +kernel⟩

theorem issue8x25p16680 : TaxBill 25 8 46000000000000000 16680000000000000 := by
  refine ⟨start8_25_16680,146,61,[],
    finalPath [1461501637330902918203684832716283019655932542976,0,0,2252349703749632],⟨by decide,by decide,Or.inl launchstart8_25_16680⟩,Passstart8_25_16680.valid,?_⟩
  decide +kernel

theorem issue8x25p46000 : TaxBill 25 8 122400000000000000 46000000000000000 := by
  refine ⟨start8_25_46000,122,51,[],
    finalPath [5116504877359373913525211298542327945400676253696,23043036240162020492712230357303296,6476261497118720],⟨by decide,by decide,Or.inl launchstart8_25_46000⟩,Passstart8_25_46000.valid,?_⟩
  decide +kernel

theorem paid8x25 : Funded 25 8 :=
  ⟨122400000000000000,(PayPath.tax (PayPath.tax PayPath.start issue8x25p16680) issue8x25p46000),by decide +kernel⟩

theorem issue8x26p16680 : TaxBill 26 8 46000000000000000 16680000000000000 := by
  refine ⟨start8_26_16680,122,51,[],
    finalPath [0,602267158240756697061958004323524434234179584,2139682771374242154614030925824,549890064384],⟨by decide,by decide,Or.inl launchstart8_26_16680⟩,Passstart8_26_16680.valid,?_⟩
  decide +kernel

theorem issue8x26p46000 : TaxBill 26 8 122400000000000000 46000000000000000 := by
  refine ⟨start8_26_46000,110,46,[],
    finalPath [1293759003551278773103165671449301648247095296,5230180883066174110754647572480,9574135911129088],⟨by decide,by decide,Or.inl launchstart8_26_46000⟩,Passstart8_26_46000.valid,?_⟩
  decide +kernel

theorem paid8x26 : Funded 26 8 :=
  ⟨122400000000000000,(PayPath.tax (PayPath.tax PayPath.start issue8x26p16680) issue8x26p46000),by decide +kernel⟩

theorem issue8x27p16680 : TaxBill 27 8 46000000000000000 16680000000000000 := by
  refine ⟨start8_27_16680,110,46,[],
    finalPath [0,147037880429872240366107066981193151938560,2139682771374242152758336552960,549890064384],⟨by decide,by decide,Or.inl launchstart8_27_16680⟩,Passstart8_27_16680.valid,?_⟩
  decide +kernel

theorem issue8x27p46000 : TaxBill 27 8 122400000000000000 46000000000000000 := by
  refine ⟨start8_27_46000,110,46,[],
    finalPath [315782036502630894094011635696680900231168,1122157124727829580746850304,3986702966784],⟨by decide,by decide,Or.inl launchstart8_27_46000⟩,Passstart8_27_46000.valid,?_⟩
  decide +kernel

theorem paid8x27 : Funded 27 8 :=
  ⟨122400000000000000,(PayPath.tax (PayPath.tax PayPath.start issue8x27p16680) issue8x27p46000),by decide +kernel⟩

end Pine71.Tests
end
end UnitFund8z3

section UnitFunded8
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv Tests
theorem fund8 (b : ℕ) (hl : 3≤b) (hh : b≤27) : Funded b 8 := by
  interval_cases b
  · exact paid8x3
  · exact paid8x4
  · exact paid8x5
  · exact paid8x6
  · exact paid8x7
  · exact paid8x8
  · exact paid8x9
  · exact paid8x10
  · exact paid8x11
  · exact paid8x12
  · exact paid8x13
  · exact paid8x14
  · exact paid8x15
  · exact paid8x16
  · exact paid8x17
  · exact paid8x18
  · exact paid8x19
  · exact paid8x20
  · exact paid8x21
  · exact paid8x22
  · exact paid8x23
  · exact paid8x24
  · exact paid8x25
  · exact paid8x26
  · exact paid8x27
end Pine71.Tests
end
end UnitFunded8
