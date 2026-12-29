import ProximityPrize.SubmissionLower.P16Spring10
import ProximityPrize.SubmissionLower.P16Supply26
import ProximityPrize.SubmissionLower.P16Spring28
import ProximityPrize.SubmissionLower.P16Spring12
import ProximityPrize.SubmissionLower.P16Spring34
import ProximityPrize.SubmissionLower.P16Spring1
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
theorem issue11x18p21475 : TaxBill 18 11 175000000000000000 21475000000000000 := by
  refine ⟨start11_18_21475,182,76,[],
    finalPath [4493479042380027078148301979057200384456413348364288,163597688026538553623157416786919424,8541687808],⟨by decide,by decide,Or.inl launchstart11_18_21475⟩,Passstart11_18_21475.valid,?_⟩
  decide +kernel

theorem paid11x18 : Funded 18 11 :=
  ⟨175000000000000000,(PayPath.tax PayPath.start issue11x18p21475),by decide +kernel⟩

theorem issue11x19p21675 : TaxBill 19 11 175000000000000000 21675000000000000 := by
  refine ⟨start11_19_21675,182,76,[],
    finalPath [4493479042380027078148301979057200384456413348364288,40336982691483324446782416486400,8541687808],⟨by decide,by decide,Or.inl launchstart11_19_21675⟩,Passstart11_19_21675.valid,?_⟩
  decide +kernel

theorem paid11x19 : Funded 19 11 :=
  ⟨175000000000000000,(PayPath.tax PayPath.start issue11x19p21675),by decide +kernel⟩

theorem issue11x20p21875 : TaxBill 20 11 175000000000000000 21875000000000000 := by
  refine ⟨start11_20_21875,206,86,[],
    finalPath [15343667197924650352305794411028736636961358616723456,39940745089270118649046639837184,8541687808],⟨by decide,by decide,Or.inl launchstart11_20_21875⟩,Passstart11_20_21875.valid,?_⟩
  decide +kernel

theorem paid11x20 : Funded 20 11 :=
  ⟨175000000000000000,(PayPath.tax PayPath.start issue11x20p21875),by decide +kernel⟩

theorem issue11x21p22075 : TaxBill 21 11 175000000000000000 22075000000000000 := by
  refine ⟨start11_21_22075,206,86,[],
    finalPath [3746012499493322839918406838630062652690645647360,39940745089270118649046639837184,8541687808],⟨by decide,by decide,Or.inl launchstart11_21_22075⟩,Passstart11_21_22075.valid,?_⟩
  decide +kernel

theorem paid11x21 : Funded 21 11 :=
  ⟨175000000000000000,(PayPath.tax PayPath.start issue11x21p22075),by decide +kernel⟩

theorem issue11x22p22275 : TaxBill 22 11 175000000000000000 22275000000000000 := by
  refine ⟨start11_22_22275,191,80,[],
    finalPath [3746012499493322839918406838630062652690645647360,9845685539248662634685267968,2084864],⟨by decide,by decide,Or.inl launchstart11_22_22275⟩,Passstart11_22_22275.valid,?_⟩
  decide +kernel

theorem paid11x22 : Funded 22 11 :=
  ⟨175000000000000000,(PayPath.tax PayPath.start issue11x22p22275),by decide +kernel⟩

theorem issue11x23p22475 : TaxBill 23 11 175000000000000000 22475000000000000 := by
  refine ⟨start11_23_22475,191,80,[],
    finalPath [914553832884112021464454794587414822318505984,9845685539248662634685267968,2084864],⟨by decide,by decide,Or.inl launchstart11_23_22475⟩,Passstart11_23_22475.valid,?_⟩
  decide +kernel

theorem paid11x23 : Funded 23 11 :=
  ⟨175000000000000000,(PayPath.tax PayPath.start issue11x23p22475),by decide +kernel⟩

theorem issue11x24p22675 : TaxBill 24 11 175000000000000000 22675000000000000 := by
  refine ⟨start11_24_22675,206,86,[],
    finalPath [914553832884112021464454794587414822318505984,9847896146329909784649662464,2084864],⟨by decide,by decide,Or.inl launchstart11_24_22675⟩,Passstart11_24_22675.valid,?_⟩
  decide +kernel

theorem paid11x24 : Funded 24 11 :=
  ⟨175000000000000000,(PayPath.tax PayPath.start issue11x24p22675),by decide +kernel⟩

end Pine71.Tests
end
