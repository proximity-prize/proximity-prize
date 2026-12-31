import ProximityPrize.SubmissionLower.P16Fund10z2

section PackP16Fund11z0
set_option linter.all false
set_option Elab.async false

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
end PackP16Fund11z0

section PackP16Fund11z2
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

theorem smallstart11_23_22475 : Taxed start11_23_22475 191 80 := by
  have h := Passstart11_23_22475.valid
  refine ⟨h.rate,by decide +kernel,?_,?_⟩
  · intro e u hu he hb ht ha hw
    exact h.foreign e u hu he hb ht (ha.trans (by decide)) (hw.trans (by decide))
  · intro e u hu he ha hw hl
    exact h.charge e u hu he (ha.trans (by decide)) (hw.trans (by decide)) hl
theorem smallerstart11_23_22475 : Contact.TwinPlan 23 11 22475000000000000 191 80 :=
  clipTest.sound (xs:=[⟨3133268,901,379,722,3,177,2,1000000,129649881,40104062399615755,24⟩,⟨3227776,901,379,722,3,178,2,1000000,128357112,40195736356134296,23⟩,⟨3416792,901,379,725,3,179,2,1000000,127952688,40622239659044960,23⟩,⟨3794824,855,387,695,3,182,2,1000000,122610492,39360160388051348,21⟩,⟨4550888,808,396,669,3,187,2,1000000,114096227,38541172428710533,18⟩,⟨6063016,808,396,658,2,198,2,1000000,131795905,43947875297723965,11⟩]) (by decide +kernel)
theorem issue11x23p22475 : TaxBill 23 11 175000000000000000 22475000000000000 := by
  refine ⟨start11_23_22475,191,80,[],
    finalPath [914553832884112021464454794587414822318505984,9845685539248662634685267968,2084864],⟨by decide,by decide,Or.inl smallerstart11_23_22475⟩,smallstart11_23_22475,?_⟩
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
end PackP16Fund11z2

section PackP16Fund11z3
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

theorem smallstart11_26_22935 : Taxed start11_26_22935 229 96 := by
  have h := Passstart11_26_22935.valid
  refine ⟨h.rate,by decide +kernel,?_,?_⟩
  · intro e u hu he hb ht ha hw
    exact h.foreign e u hu he hb ht (ha.trans (by decide)) (hw.trans (by decide))
  · intro e u hu he ha hw hl
    exact h.charge e u hu he (ha.trans (by decide)) (hw.trans (by decide)) hl
theorem smallerstart11_26_22935 : Contact.TwinPlan 26 11 22935000000000000 229 96 :=
  clipTest.sound (xs:=[⟨3830478,787,346,607,1,190,1,1000000,111324171,45192347802995093,42⟩,⟨4225837,787,346,606,1,192,1,1000000,108754591,45316029842061601,0⟩,⟨5016554,715,358,555,1,194,1,1000000,101155644,42210270896644484,0⟩,⟨6597988,715,358,561,1,200,1,1000000,97535494,43796158027809066,0⟩]) (by decide +kernel)
theorem issue11x26p22935 : TaxBill 26 11 83500000000000000 22935000000000000 := by
  refine ⟨start11_26_22935,229,96,[],
    finalPath [43566779386628811960328019846279452426240,37788157486793830170624],⟨by decide,by decide,Or.inl smallerstart11_26_22935⟩,smallstart11_26_22935,?_⟩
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
end PackP16Fund11z3

section PackP16Fund12z1
set_option linter.all false
set_option Elab.async false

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
end PackP16Fund12z1
