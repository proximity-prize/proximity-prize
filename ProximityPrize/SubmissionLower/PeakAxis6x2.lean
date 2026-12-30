import ProximityPrize.SubmissionLower.SixMoments
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Catalog
theorem peak860_52000_2350 : AxisSums860 52000 17068 2350 33295151336160150 34968825535313501040 51653686350865150169640 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem peak860_52000_4700 : AxisSums860 52000 17068 4700 49145701884431550 88147680284767702080 237006835187009726849280 :=
  peak860_52000_2350.append 2350 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peak860_52000_7050 : AxisSums860 52000 17068 7050 54289748649968466 116840990117562702366 399049246287946544297706 :=
  peak860_52000_4700.append 2350 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peak860_52000_8667 : AxisSums860 52000 17068 8667 54614512246709880 119242447687213847628 416830449774195837396972 :=
  peak860_52000_7050.append 1617 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Iris71.Geo.Radial.Quintic.Catalog
end
