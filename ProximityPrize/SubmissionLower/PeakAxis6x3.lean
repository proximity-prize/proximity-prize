import ProximityPrize.SubmissionLower.SixMoments
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Catalog
theorem peak860_37000_2350 : AxisSums860 37000 12145 2350 10615656513623250 10526492943672612840 15051171783214335369360 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem peak860_37000_4700 : AxisSums860 37000 12145 4700 13811406286257750 20799771777013424430 49301849702801958809970 :=
  peak860_37000_2350.append 2350 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peak860_37000_6167 : AxisSums860 37000 12145 6167 14000992671822720 21753048919815652818 54107137762816509036222 :=
  peak860_37000_4700.append 1467 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Iris71.Geo.Radial.Quintic.Catalog
end
