import ProximityPrize.SubmissionLower.SixMoments
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Catalog
theorem peak860_88021_2350 : AxisSums860 88021 28892 2350 182360291883771000 201466612749084102840 305808406740560361372000 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem peak860_88021_4700 : AxisSums860 88021 28892 4700 305824064157102000 626528834257921435680 1825390428994411406274000 :=
  peak860_88021_2350.append 2350 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peak860_88021_7050 : AxisSums860 88021 28892 7050 383365528814774250 1074307364938229029770 4446249342592331271549750 :=
  peak860_88021_4700.append 2350 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peak860_88021_9400 : AxisSums860 88021 28892 9400 426449246542194000 1422973462919667666360 7287140707827858770605500 :=
  peak860_88021_7050.append 2350 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peak860_88021_11750 : AxisSums860 88021 28892 11750 445030126715392500 1615558221741716876700 9291073628236388705910000 :=
  peak860_88021_9400.append 2350 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peak860_88021_14100 : AxisSums860 88021 28892 14100 448367346228758118 1656861170378116403886 9803044145099694831675198 :=
  peak860_88021_11750.append 2350 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peak860_88021_14671 : AxisSums860 88021 28892 14671 448373046459551118 1656942196311316200510 9804195937650384044607582 :=
  peak860_88021_14100.append 571 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Iris71.Geo.Radial.Quintic.Catalog
end
