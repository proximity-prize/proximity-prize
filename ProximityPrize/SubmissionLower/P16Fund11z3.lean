import ProximityPrize.SubmissionLower.P16Supply9
import ProximityPrize.SubmissionLower.P16Spring24
import ProximityPrize.SubmissionLower.P16Spring10
import ProximityPrize.SubmissionLower.P16Spring32
import ProximityPrize.SubmissionLower.P16Spring13
import ProximityPrize.SubmissionLower.P16Spring14
import ProximityPrize.SubmissionLower.P16Spring38
import ProximityPrize.SubmissionLower.P16Spring1
import ProximityPrize.SubmissionLower.P16TaxChoice
import ProximityPrize.SubmissionLower.P16Fund11z0
import ProximityPrize.SubmissionLower.P16Spring6
import ProximityPrize.SubmissionLower.P16Fund11z2

set_option linter.all false
set_option Elab.async false

section UnitFund11z3
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv Tests
theorem issue11x25p22875 : TaxBill 25 11 83500000000000000 22875000000000000 := by
  refine ⟨start11_25_22875,217,91,[],
    finalPath [43566779386628811960328019846279452426240,37788157486793830170624],⟨by decide,by decide,Or.inl launchstart11_25_22875⟩,Passstart11_25_22875.valid,?_⟩
  decide +kernel

theorem issue11x25p83500 : TaxBill 25 11 175000000000000000 83500000000000000 := by
  refine ⟨start11_25_83500,134,56,[],
    finalPath [],⟨by decide,by decide,Or.inl launchstart11_25_83500⟩,Passstart11_25_83500.valid,?_⟩
  decide +kernel

theorem paid11x25 : Funded 25 11 :=
  ⟨175000000000000000,(PayPath.tax (PayPath.tax PayPath.start issue11x25p22875) issue11x25p83500),by decide +kernel⟩

theorem issue11x26p22935 : TaxBill 26 11 83500000000000000 22935000000000000 := by
  refine ⟨start11_26_22935,229,96,[],
    finalPath [43566779386628811960328019846279452426240,37788157486793830170624],⟨by decide,by decide,Or.inl launchstart11_26_22935⟩,Passstart11_26_22935.valid,?_⟩
  decide +kernel

theorem issue11x26p83500 : TaxBill 26 11 175000000000000000 83500000000000000 := by
  refine ⟨start11_26_83500,134,56,[],
    finalPath [],⟨by decide,by decide,Or.inl launchstart11_26_83500⟩,Passstart11_26_83500.valid,?_⟩
  decide +kernel

theorem paid11x26 : Funded 26 11 :=
  ⟨175000000000000000,(PayPath.tax (PayPath.tax PayPath.start issue11x26p22935) issue11x26p83500),by decide +kernel⟩

theorem issue11x27p22935 : TaxBill 27 11 83500000000000000 22935000000000000 := by
  refine ⟨start11_27_22935,217,91,[],
    finalPath [10636420748688637016070095013121359872,37788157486793830170624],⟨by decide,by decide,Or.inl launchstart11_27_22935⟩,Passstart11_27_22935.valid,?_⟩
  decide +kernel

theorem issue11x27p83500 : TaxBill 27 11 175000000000000000 83500000000000000 := by
  refine ⟨start11_27_83500,134,56,[],
    finalPath [],⟨by decide,by decide,Or.inl launchstart11_27_83500⟩,Passstart11_27_83500.valid,?_⟩
  decide +kernel

theorem paid11x27 : Funded 27 11 :=
  ⟨175000000000000000,(PayPath.tax (PayPath.tax PayPath.start issue11x27p22935) issue11x27p83500),by decide +kernel⟩

theorem issue11x28p22935 : TaxBill 28 11 175000000000000000 22935000000000000 := by
  refine ⟨start11_28_22935,206,86,[],
    finalPath [54511656337029458371666356760626593792,47281324980424409088],⟨by decide,by decide,Or.inl launchstart11_28_22935⟩,Passstart11_28_22935.valid,?_⟩
  decide +kernel

theorem paid11x28 : Funded 28 11 :=
  ⟨175000000000000000,(PayPath.tax PayPath.start issue11x28p22935),by decide +kernel⟩

theorem issue11x29p22935 : TaxBill 29 11 175000000000000000 22935000000000000 := by
  refine ⟨start11_29_22935,194,81,[],
    finalPath [54511656337029458371666356760626593792,47281324980424409088],⟨by decide,by decide,Or.inl launchstart11_29_22935⟩,Passstart11_29_22935.valid,?_⟩
  decide +kernel

theorem paid11x29 : Funded 29 11 :=
  ⟨175000000000000000,(PayPath.tax PayPath.start issue11x29p22935),by decide +kernel⟩

theorem issue11x30p22935 : TaxBill 30 11 175000000000000000 22935000000000000 := by
  refine ⟨start11_30_22935,182,76,[],
    finalPath [13308509847907582610267289132466176,47281324980424409088],⟨by decide,by decide,Or.inl launchstart11_30_22935⟩,Passstart11_30_22935.valid,?_⟩
  decide +kernel

theorem paid11x30 : Funded 30 11 :=
  ⟨175000000000000000,(PayPath.tax PayPath.start issue11x30p22935),by decide +kernel⟩

end Pine71.Tests
end
end UnitFund11z3

section UnitFunded11
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv Tests
theorem fund11 (b : ℕ) (hl : 4≤b) (hh : b≤30) : Funded b 11 := by
  interval_cases b
  · exact paid11x4
  · exact paid11x5
  · exact paid11x6
  · exact paid11x7
  · exact paid11x8
  · exact paid11x9
  · exact paid11x10
  · exact paid11x11
  · exact paid11x12
  · exact paid11x13
  · exact paid11x14
  · exact paid11x15
  · exact paid11x16
  · exact paid11x17
  · exact paid11x18
  · exact paid11x19
  · exact paid11x20
  · exact paid11x21
  · exact paid11x22
  · exact paid11x23
  · exact paid11x24
  · exact paid11x25
  · exact paid11x26
  · exact paid11x27
  · exact paid11x28
  · exact paid11x29
  · exact paid11x30
end Pine71.Tests
end
end UnitFunded11
