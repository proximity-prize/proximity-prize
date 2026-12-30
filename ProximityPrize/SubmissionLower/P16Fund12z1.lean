import ProximityPrize.SubmissionLower.P16Spring1
set_option Elab.async false
set_option linter.all false

section
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv Tests
theorem issue11x4p18675 : TaxBill 4 11 175000000000000000 18675000000000000 := by
  refine ⟨start11_4_18675,160,67,[⟨7,5,5605000000000000,Or.inr (Or.inl Biv.owed11_4_18675_5_7_1121)⟩,
    ⟨8,5,5605000000000000,Or.inr (Or.inl Biv.owed11_4_18675_5_8_1121)⟩,
    ⟨9,5,5605000000000000,Or.inr (Or.inl Biv.owed11_4_18675_5_9_1121)⟩,
    ⟨10,5,5605000000000000,Or.inr (Or.inl Biv.owed11_4_18675_5_10_1121)⟩,
    ⟨11,5,5605000000000000,Or.inr (Or.inl Biv.owed11_4_18675_5_11_1121)⟩,
    ⟨12,5,5605000000000000,Or.inr (Or.inl Biv.owed11_4_18675_5_12_1121)⟩,
    ⟨13,5,5605000000000000,Or.inr (Or.inl Biv.owed11_4_18675_5_13_1121)⟩,
    ⟨2,6,6726000000000000,Or.inr (Or.inl Biv.owed11_4_18675_6_2_1121)⟩,
    ⟨3,6,6726000000000000,Or.inr (Or.inl Biv.owed11_4_18675_6_3_1121)⟩,
    ⟨4,6,6726000000000000,Or.inr (Or.inl Biv.owed11_4_18675_6_4_1121)⟩,
    ⟨5,6,6726000000000000,Or.inr (Or.inl Biv.owed11_4_18675_6_5_1121)⟩],
    finalPath [107989271313919637483722670965913329969802479470941999406443392699108995735303132833491451904,22867617690145946066263395285363693484877419604248680644854081560510464,463587600679513006080],⟨by decide,by decide,Or.inl launchstart11_4_18675⟩,Passstart11_4_18675.valid,?_⟩
  decide +kernel

theorem paid11x4 : Funded 4 11 :=
  ⟨175000000000000000,(PayPath.tax PayPath.start issue11x4p18675),by decide +kernel⟩

theorem issue11x5p18875 : TaxBill 5 11 175000000000000000 18875000000000000 := by
  refine ⟨start11_5_18875,160,67,[⟨7,5,5605000000000000,Or.inr (Or.inl Biv.owed11_5_18875_5_7_1121)⟩,
    ⟨8,5,5605000000000000,Or.inr (Or.inl Biv.owed11_5_18875_5_8_1121)⟩,
    ⟨9,5,5605000000000000,Or.inr (Or.inl Biv.owed11_5_18875_5_9_1121)⟩,
    ⟨10,5,5605000000000000,Or.inr (Or.inl Biv.owed11_5_18875_5_10_1121)⟩,
    ⟨11,5,5605000000000000,Or.inr (Or.inl Biv.owed11_5_18875_5_11_1121)⟩,
    ⟨12,5,5605000000000000,Or.inr (Or.inl Biv.owed11_5_18875_5_12_1121)⟩,
    ⟨2,6,6726000000000000,Or.inr (Or.inl Biv.owed11_5_18875_6_2_1121)⟩,
    ⟨3,6,6726000000000000,Or.inr (Or.inl Biv.owed11_5_18875_6_3_1121)⟩,
    ⟨4,6,6726000000000000,Or.inr (Or.inl Biv.owed11_5_18875_6_4_1121)⟩,
    ⟨5,6,6726000000000000,Or.inr (Or.inl Biv.owed11_5_18875_6_5_1121)⟩],
    finalPath [107989271313919637483722670965913329969802479470941999406443392699998765138539499906075197440,5582916402203520385766491571046673633121133934275180842623380226048,463587600679513006080],⟨by decide,by decide,Or.inl launchstart11_5_18875⟩,Passstart11_5_18875.valid,?_⟩
  decide +kernel

theorem paid11x5 : Funded 5 11 :=
  ⟨175000000000000000,(PayPath.tax PayPath.start issue11x5p18875),by decide +kernel⟩

theorem issue11x6p19075 : TaxBill 6 11 175000000000000000 19075000000000000 := by
  refine ⟨start11_6_19075,160,67,[⟨7,5,5605000000000000,Or.inr (Or.inl Biv.owed11_6_19075_5_7_1121)⟩,
    ⟨8,5,5605000000000000,Or.inr (Or.inl Biv.owed11_6_19075_5_8_1121)⟩,
    ⟨9,5,5605000000000000,Or.inr (Or.inl Biv.owed11_6_19075_5_9_1121)⟩,
    ⟨10,5,5605000000000000,Or.inr (Or.inl Biv.owed11_6_19075_5_10_1121)⟩,
    ⟨11,5,5605000000000000,Or.inr (Or.inl Biv.owed11_6_19075_5_11_1121)⟩,
    ⟨12,5,5605000000000000,Or.inr (Or.inl Biv.owed11_6_19075_5_12_1121)⟩,
    ⟨2,6,6726000000000000,Or.inr (Or.inl Biv.owed11_6_19075_6_2_1121)⟩,
    ⟨3,6,6726000000000000,Or.inr (Or.inl Biv.owed11_6_19075_6_3_1121)⟩,
    ⟨4,6,6726000000000000,Or.inr (Or.inl Biv.owed11_6_19075_6_4_1121)⟩],
    finalPath [26364568191874911495049480216287434074654606647628570550002694925882523651936263438598144,5582916402203520385766491571046673633121133934275180842623380226048,463587600679513006080],⟨by decide,by decide,Or.inl launchstart11_6_19075⟩,Passstart11_6_19075.valid,?_⟩
  decide +kernel

theorem paid11x6 : Funded 6 11 :=
  ⟨175000000000000000,(PayPath.tax PayPath.start issue11x6p19075),by decide +kernel⟩

theorem issue11x7p19275 : TaxBill 7 11 175000000000000000 19275000000000000 := by
  refine ⟨start11_7_19275,160,67,[⟨7,5,5605000000000000,Or.inr (Or.inl Biv.owed11_7_19275_5_7_1121)⟩,
    ⟨8,5,5605000000000000,Or.inr (Or.inl Biv.owed11_7_19275_5_8_1121)⟩,
    ⟨9,5,5605000000000000,Or.inr (Or.inl Biv.owed11_7_19275_5_9_1121)⟩,
    ⟨10,5,5605000000000000,Or.inr (Or.inl Biv.owed11_7_19275_5_10_1121)⟩,
    ⟨11,5,5605000000000000,Or.inr (Or.inl Biv.owed11_7_19275_5_11_1121)⟩,
    ⟨2,6,6726000000000000,Or.inr (Or.inl Biv.owed11_7_19275_6_2_1121)⟩,
    ⟨3,6,6726000000000000,Or.inr (Or.inl Biv.owed11_7_19275_6_3_1121)⟩],
    finalPath [6436662156219460814221064505929549330431681203481802554574767318317461610608621256704,1364943769989490776836103812140720219693878046077946144898416640,463587600679513006080],⟨by decide,by decide,Or.inl launchstart11_7_19275⟩,Passstart11_7_19275.valid,?_⟩
  decide +kernel

theorem paid11x7 : Funded 7 11 :=
  ⟨175000000000000000,(PayPath.tax PayPath.start issue11x7p19275),by decide +kernel⟩

theorem issue11x8p19475 : TaxBill 8 11 175000000000000000 19475000000000000 := by
  refine ⟨start11_8_19475,160,67,[⟨7,5,5605000000000000,Or.inr (Or.inl Biv.owed11_8_19475_5_7_1121)⟩,
    ⟨8,5,5605000000000000,Or.inr (Or.inl Biv.owed11_8_19475_5_8_1121)⟩,
    ⟨9,5,5605000000000000,Or.inr (Or.inl Biv.owed11_8_19475_5_9_1121)⟩,
    ⟨10,5,5605000000000000,Or.inr (Or.inl Biv.owed11_8_19475_5_10_1121)⟩,
    ⟨2,6,6726000000000000,Or.inr (Or.inl Biv.owed11_8_19475_6_2_1121)⟩],
    finalPath [1571450721733266800346939576642952635427810787512480220258508910611634685793533952,2260308457867479895781623742576271406560131188581463041769472,463587600679513006080],⟨by decide,by decide,Or.inl launchstart11_8_19475⟩,Passstart11_8_19475.valid,?_⟩
  decide +kernel

theorem paid11x8 : Funded 8 11 :=
  ⟨175000000000000000,(PayPath.tax PayPath.start issue11x8p19475),by decide +kernel⟩

theorem issue11x9p19675 : TaxBill 9 11 175000000000000000 19675000000000000 := by
  refine ⟨start11_9_19675,160,67,[⟨7,5,5605000000000000,Or.inr (Or.inl Biv.owed11_9_19675_5_7_1121)⟩,
    ⟨8,5,5605000000000000,Or.inr (Or.inl Biv.owed11_9_19675_5_8_1121)⟩,
    ⟨9,5,5605000000000000,Or.inr (Or.inl Biv.owed11_9_19675_5_9_1121)⟩,
    ⟨2,6,6726000000000000,Or.inr (Or.inl Biv.owed11_9_19675_6_2_1121)⟩],
    finalPath [383654961360660839928452045075101674643635569072691866624066951798645860597760,620825359167318336257440649198634706022314391568455303168,463587600679513006080],⟨by decide,by decide,Or.inl launchstart11_9_19675⟩,Passstart11_9_19675.valid,?_⟩
  decide +kernel

theorem paid11x9 : Funded 9 11 :=
  ⟨175000000000000000,(PayPath.tax PayPath.start issue11x9p19675),by decide +kernel⟩

theorem issue11x10p19875 : TaxBill 10 11 175000000000000000 19875000000000000 := by
  refine ⟨start11_10_19875,160,67,[⟨7,5,5605000000000000,Or.inr (Or.inl Biv.owed11_10_19875_5_7_1121)⟩,
    ⟨8,5,5605000000000000,Or.inr (Or.inl Biv.owed11_10_19875_5_8_1121)⟩],
    finalPath [93665762050942587873157233822979879678744867757498243363704772433618665472,164665116700370637298851242523232919404808151024795648,463587600679513006080],⟨by decide,by decide,Or.inl launchstart11_10_19875⟩,Passstart11_10_19875.valid,?_⟩
  decide +kernel

theorem paid11x10 : Funded 10 11 :=
  ⟨175000000000000000,(PayPath.tax PayPath.start issue11x10p19875),by decide +kernel⟩

end Pine71.Tests
end
end

section
section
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
end

section
section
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
end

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
end

section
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
end

section UnitFund12z1
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv Tests
theorem issue12x11p21700 : TaxBill 11 12 175000000000000000 21700000000000000 := by
  refine ⟨start12_11_21700,160,67,[],
    finalPath [75343615261959983615154433119283286287205169517833511501824,676742271393932235039355496066971598848,704815104],⟨by decide,by decide,Or.inl launchstart12_11_21700⟩,Passstart12_11_21700.valid,?_⟩
  decide +kernel

theorem paid12x11 : Funded 11 12 :=
  ⟨175000000000000000,(PayPath.tax PayPath.start issue12x11p21700),by decide +kernel⟩

theorem issue12x12p21900 : TaxBill 12 12 175000000000000000 21900000000000000 := by
  refine ⟨start12_12_21900,172,72,[],
    finalPath [75343615261959983615154266641265259514294329758794955882496,165220281102034237070155149702332416,8810188800],⟨by decide,by decide,Or.inl launchstart12_12_21900⟩,Passstart12_12_21900.valid,?_⟩
  decide +kernel

theorem paid12x12 : Funded 12 12 :=
  ⟨175000000000000000,(PayPath.tax PayPath.start issue12x12p21900),by decide +kernel⟩

theorem issue12x13p22100 : TaxBill 13 12 175000000000000000 22100000000000000 := by
  refine ⟨start12_13_22100,160,67,[],
    finalPath [18394437319814449124793522129215151248459239738495205376,41595597916527385075969802895360,172032],⟨by decide,by decide,Or.inl launchstart12_13_22100⟩,Passstart12_13_22100.valid,?_⟩
  decide +kernel

theorem paid12x13 : Funded 13 12 :=
  ⟨175000000000000000,(PayPath.tax PayPath.start issue12x13p22100),by decide +kernel⟩

theorem issue12x14p22300 : TaxBill 14 12 175000000000000000 22300000000000000 := by
  refine ⟨start12_14_22300,160,67,[],
    finalPath [4490829423782824493357793488577917637494006303686656,41595597916527385075969802895360],⟨by decide,by decide,Or.inl launchstart12_14_22300⟩,Passstart12_14_22300.valid,?_⟩
  decide +kernel

theorem paid12x14 : Funded 14 12 :=
  ⟨175000000000000000,(PayPath.tax PayPath.start issue12x14p22300),by decide +kernel⟩

theorem issue12x15p22500 : TaxBill 15 12 175000000000000000 22500000000000000 := by
  refine ⟨start12_15_22500,160,67,[],
    finalPath [1096393902290728636073680050922195398853537038336,812454867613353269872558080],⟨by decide,by decide,Or.inl launchstart12_15_22500⟩,Passstart12_15_22500.valid,?_⟩
  decide +kernel

theorem paid12x15 : Funded 15 12 :=
  ⟨175000000000000000,(PayPath.tax PayPath.start issue12x15p22500),by decide +kernel⟩

theorem issue12x16p22700 : TaxBill 16 12 175000000000000000 22700000000000000 := by
  refine ⟨start12_16_22700,160,67,[],
    finalPath [267674292551447420916425793534402248275132416,56682244677326264598528],⟨by decide,by decide,Or.inl launchstart12_16_22700⟩,Passstart12_16_22700.valid,?_⟩
  decide +kernel

theorem paid12x16 : Funded 16 12 :=
  ⟨175000000000000000,(PayPath.tax PayPath.start issue12x16p22700),by decide +kernel⟩

theorem issue12x17p22900 : TaxBill 17 12 175000000000000000 22900000000000000 := by
  refine ⟨start12_17_22900,170,71,[],
    finalPath [267674292551447420916425793534402248275132416,48426083779426123776],⟨by decide,by decide,Or.inl launchstart12_17_22900⟩,Passstart12_17_22900.valid,?_⟩
  decide +kernel

theorem paid12x17 : Funded 17 12 :=
  ⟨175000000000000000,(PayPath.tax PayPath.start issue12x17p22900),by decide +kernel⟩

end Pine71.Tests
end
end UnitFund12z1

section UnitFunded12
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv Tests
theorem fund12 (b : ℕ) (hl : 4≤b) (hh : b≤27) : Funded b 12 := by
  interval_cases b
  · exact paid12x4
  · exact paid12x5
  · exact paid12x6
  · exact paid12x7
  · exact paid12x8
  · exact paid12x9
  · exact paid12x10
  · exact paid12x11
  · exact paid12x12
  · exact paid12x13
  · exact paid12x14
  · exact paid12x15
  · exact paid12x16
  · exact paid12x17
  · exact paid12x18
  · exact paid12x19
  · exact paid12x20
  · exact paid12x21
  · exact paid12x22
  · exact paid12x23
  · exact paid12x24
  · exact paid12x25
  · exact paid12x26
  · exact paid12x27
end Pine71.Tests
end
end UnitFunded12

section UnitPaid
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable {p q : ℕ}

variable {D : Polynomial k} {S : Banner.Axis k}


theorem wide_funded {b u : ℕ} (hg : wideGarden b u) : Funded b u := by
  unfold wideGarden garden at hg
  have hl : 5 ≤ u := by omega
  have hu : u ≤ 12 := by omega
  interval_cases u
  · exact fund5 _ (by omega) (by omega)
  · exact fund6 _ (by omega) (by omega)
  · exact fund7 _ (by omega) (by omega)
  · exact fund8 _ (by omega) (by omega)
  · exact fund9 _ (by omega) (by omega)
  · exact fund10 _ (by omega) (by omega)
  · exact fund11 _ (by omega) (by omega)
  · exact fund12 _ (by omega) (by omega)

theorem into_core {b u : ℕ} (hg : wideGarden b u) (htall : u=5 → 15≤b) : core b u := by
  have hl := hg.2
  have hu : u ≤ 12 := by unfold wideGarden garden at hg;omega
  interval_cases u <;> simp [wideGarden,garden,core,narrow] at hg htall ⊢ <;> omega

theorem settle (src : Source ρ fam R E) (fit : Fits fam 132102)
    (τ : Swell.Trace ρ fam D S)
    (h : First15 fam jets R H) (pick : Ranked fam jets R H)
    (hg : wideGarden H.totalDegree (Raw.index H)) :
    ∃ G, PrimeCase fam jets R G := by
  by_contra halt
  obtain ⟨n,bill,rule,gr,ht⟩ := wide_funded hg
  have hr : Rich fam jets R H n := by
    clear gr rule
    induction bill with
    | start => exact h.toRich
    | tax _ z ih => exact advanceTax src fit τ ih pick halt z
    | split _ z ih => exact advanceSplit src fit τ ih pick halt z
  by_cases hs : H.totalDegree=20 ∧ Raw.index H=5
  · have known : n=145000000000000000 := by
      have he := rule.resolve_left (by omega)
      rw [he,hs.1,hs.2]
      decide +kernel
    have hc : Solo H.totalDegree (Raw.index H) n := by
      rw [hs.1,hs.2,known];exact degreeTwenty
    exact hc.reject src hr fit τ
  obtain ⟨q⟩ := src.table
  have htall : Raw.index H = 5 → 15 ≤ H.totalDegree := by
    intro hu
    by_contra! hs
    have hv := gr hu (by omega)
    rw [decide_eq_true (by omega : H.totalDegree ≤ 14)] at hv
    exact hr.reject q src.seed (graph_sound hv)
  have he : n=yield15 H.totalDegree (Raw.index H) := rule.resolve_left (by omega)
  have hm : Raw.index H = 5 → mixedLead E H := by
    intro hu
    by_contra hx
    exact hr.large.not_ge (hr.graph q src.seed (graph_sound (gr hu (by omega))) (fun he => (hx he).elim))
  rw [he] at hr
  have hr' : Rich fam jets R H (income H.totalDegree (Raw.index H)) :=
    ⟨hr.toAtom,hr.full,lt_of_le_of_lt (yield15_ge _ _) hr.large⟩
  have hcase := into_core hg htall
  exact halt ⟨H,hr',hcase,hm,ht.sound⟩

end Pine71.Contact
end
end UnitPaid
end
