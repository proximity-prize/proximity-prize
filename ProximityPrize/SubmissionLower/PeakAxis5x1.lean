import ProximityPrize.SubmissionLower.PeakLane
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Catalog
theorem peak850_75000_4688 : AxisSums850 75000 24618 4688 185189751036034800 375312690506658762264 1085844044468295099169776 :=
  part850_75000_4616.append 72 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peak850_75000_5082 : AxisSums850 75000 24618 5082 194560814089198788 421069336067612262954 1309383905819457869989434 :=
  part850_75000_5017.append 65 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peak850_75000_5206 : AxisSums850 75000 24618 5206 197350491797748078 435420059231640128766 1383210794610608964159606 :=
  part850_75000_5167.append 39 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peak850_75000_5347 : AxisSums850 75000 24618 5347 200432443561249284 451682400839847279102 1469026378260004271900346 :=
  part850_75000_5294.append 53 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peak850_75000_5625 : AxisSums850 75000 24618 5625 206234503058573178 483507070362754452678 1643624095172917092603714 :=
  part850_75000_5569.append 56 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peak850_75000_6312 : AxisSums850 75000 24618 6312 219087259449980088 560107543354603620972 2100655952772864426634176 :=
  part850_75000_5859.append 453 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peak850_75000_6567 : AxisSums850 75000 24618 6567 223349572957719864 587551219027539628524 2277380107774708944133824 :=
  peak850_75000_6312.append 255 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peak850_75000_7993 : AxisSums850 75000 24618 7993 242665048648143450 727310421576491344326 3291866194741933091889186 :=
  part850_75000_6840.append 1153 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Iris71.Geo.Radial.Quintic.Catalog
end
