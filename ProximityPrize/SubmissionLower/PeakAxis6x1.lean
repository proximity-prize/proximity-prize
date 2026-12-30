import ProximityPrize.SubmissionLower.SixMoments
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Catalog
theorem peak860_75000_2350 : AxisSums860 75000 24618 2350 109448737606185150 119468629106684677290 180191272626044774031390 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem peak860_75000_4700 : AxisSums860 75000 24618 4700 177816244386075300 353557071717768835830 1012626606278409664479030 :=
  peak860_75000_2350.append 2350 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peak860_75000_7050 : AxisSums860 75000 24618 7050 215822553314201700 571873456696972131870 2283659749611163711061670 :=
  peak860_75000_4700.append 2350 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peak860_75000_9400 : AxisSums860 75000 24618 9400 232678046055720600 707184508533195471660 3377113772133737192560560 :=
  peak860_75000_7050.append 2350 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peak860_75000_11750 : AxisSums860 75000 24618 11750 236327633574253518 744011975147630584866 3749729490661016550394866 :=
  peak860_75000_9400.append 2350 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peak860_75000_12501 : AxisSums860 75000 24618 12501 236344704312447768 744215124904388959266 3752147323585885782858966 :=
  peak860_75000_11750.append 751 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Iris71.Geo.Radial.Quintic.Catalog
end
