import ProximityPrize.SubmissionLower.GradPrep

set_option Elab.async false
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
namespace Koala6978.Jet4.Row4Bank24000.Rem
open Finset
open K1_13_2 (denominator cumulative cappedCount Flag oldCount targetCount kernelLower residualFlag)
open K1_13_2_3 (Powers)
open Contact83Wide50EulerPrimary (cappedCountI oldCountI targetCountI kernelLowerI cumulative_eq cappedCount_eq oldCount_eq targetCount_eq)
open Koala6978.Jet4.Row4Bank24000
open scoped BigOperators
def headRemAll : SP := sumSP_rem headGradeSP 0 13920
private theorem headSlice0_1 : spv (sumSP_rem headGradeSP 0 290) = 171612419781792 := by decide +kernel

private theorem headSlice1_2 : spv (sumSP_rem headGradeSP 290 290) = 2519569660958592 := by decide +kernel

private theorem headSlice2_3 : spv (sumSP_rem headGradeSP 580 290) = 10752353980159392 := by decide +kernel

private theorem headSlice1_3 : spv (sumSP_rem headGradeSP 290 580) = 13271923641117984 := 
  add_rem_slices headGradeSP 290 290 290 2519569660958592 10752353980159392 headSlice1_2 headSlice2_3

private theorem headSlice0_3 : spv (sumSP_rem headGradeSP 0 870) = 13443536060899776 := 
  add_rem_slices headGradeSP 0 290 580 171612419781792 13271923641117984 headSlice0_1 headSlice1_3

private theorem headSlice3_4 : spv (sumSP_rem headGradeSP 870 290) = 28549410886824192 := by decide +kernel

private theorem headSlice4_5 : spv (sumSP_rem headGradeSP 1160 290) = 59393278859992992 := by decide +kernel

private theorem headSlice5_6 : spv (sumSP_rem headGradeSP 1450 290) = 106569589348305792 := by decide +kernel

private theorem headSlice4_6 : spv (sumSP_rem headGradeSP 1160 580) = 165962868208298784 := 
  add_rem_slices headGradeSP 1160 290 290 59393278859992992 106569589348305792 headSlice4_5 headSlice5_6

private theorem headSlice3_6 : spv (sumSP_rem headGradeSP 870 870) = 194512279095122976 := 
  add_rem_slices headGradeSP 870 290 580 28549410886824192 165962868208298784 headSlice3_4 headSlice4_6

private theorem headSlice0_6 : spv (sumSP_rem headGradeSP 0 1740) = 207955815156022752 := 
  add_rem_slices headGradeSP 0 870 870 13443536060899776 194512279095122976 headSlice0_3 headSlice3_6

private theorem headSlice6_7 : spv (sumSP_rem headGradeSP 1740 290) = 173167066770002592 := by decide +kernel

private theorem headSlice7_8 : spv (sumSP_rem headGradeSP 2030 290) = 262077528512923392 := by decide +kernel

private theorem headSlice8_9 : spv (sumSP_rem headGradeSP 2320 290) = 375995884934508192 := by decide +kernel

private theorem headSlice7_9 : spv (sumSP_rem headGradeSP 2030 580) = 638073413447431584 := 
  add_rem_slices headGradeSP 2030 290 290 262077528512923392 375995884934508192 headSlice7_8 headSlice8_9

private theorem headSlice6_9 : spv (sumSP_rem headGradeSP 1740 870) = 811240480217434176 := 
  add_rem_slices headGradeSP 1740 290 580 173167066770002592 638073413447431584 headSlice6_7 headSlice7_9

private theorem headSlice9_10 : spv (sumSP_rem headGradeSP 2610 290) = 517420139361796992 := by decide +kernel

private theorem headSlice10_11 : spv (sumSP_rem headGradeSP 2900 290) = 688651388091429792 := by decide +kernel

private theorem headSlice11_12 : spv (sumSP_rem headGradeSP 3190 290) = 891793820389646592 := by decide +kernel

private theorem headSlice10_12 : spv (sumSP_rem headGradeSP 2900 580) = 1580445208481076384 := 
  add_rem_slices headGradeSP 2900 290 290 688651388091429792 891793820389646592 headSlice10_11 headSlice11_12

private theorem headSlice9_12 : spv (sumSP_rem headGradeSP 2610 870) = 2097865347842873376 := 
  add_rem_slices headGradeSP 2610 290 580 517420139361796992 1580445208481076384 headSlice9_10 headSlice10_12

private theorem headSlice6_12 : spv (sumSP_rem headGradeSP 1740 1740) = 2909105828060307552 := 
  add_rem_slices headGradeSP 1740 870 870 811240480217434176 2097865347842873376 headSlice6_9 headSlice9_12

private theorem headSlice0_12 : spv (sumSP_rem headGradeSP 0 3480) = 3117061643216330304 := 
  add_rem_slices headGradeSP 0 1740 1740 207955815156022752 2909105828060307552 headSlice0_6 headSlice6_12

private theorem headSlice12_13 : spv (sumSP_rem headGradeSP 3480 290) = 1128754718492287392 := by decide +kernel

private theorem headSlice13_14 : spv (sumSP_rem headGradeSP 3770 290) = 1401244457604792192 := by decide +kernel

private theorem headSlice14_15 : spv (sumSP_rem headGradeSP 4060 290) = 1710776488941151368 := by decide +kernel

private theorem headSlice13_15 : spv (sumSP_rem headGradeSP 3770 580) = 3112020946545943560 := 
  add_rem_slices headGradeSP 3770 290 290 1401244457604792192 1710776488941151368 headSlice13_14 headSlice14_15

private theorem headSlice12_15 : spv (sumSP_rem headGradeSP 3480 870) = 4240775665038230952 := 
  add_rem_slices headGradeSP 3480 290 580 1128754718492287392 3112020946545943560 headSlice12_13 headSlice13_15

private theorem headSlice15_16 : spv (sumSP_rem headGradeSP 4350 290) = 2058462860576949696 := by decide +kernel

private theorem headSlice16_17 : spv (sumSP_rem headGradeSP 4640 290) = 2443562318828222784 := by decide +kernel

private theorem headSlice17_18 : spv (sumSP_rem headGradeSP 4930 290) = 2861701896475888440 := by decide +kernel

private theorem headSlice16_18 : spv (sumSP_rem headGradeSP 4640 580) = 5305264215304111224 := 
  add_rem_slices headGradeSP 4640 290 290 2443562318828222784 2861701896475888440 headSlice16_17 headSlice17_18

private theorem headSlice15_18 : spv (sumSP_rem headGradeSP 4350 870) = 7363727075881060920 := 
  add_rem_slices headGradeSP 4350 290 580 2058462860576949696 5305264215304111224 headSlice15_16 headSlice16_18

private theorem headSlice12_18 : spv (sumSP_rem headGradeSP 3480 1740) = 11604502740919291872 := 
  add_rem_slices headGradeSP 3480 870 870 4240775665038230952 7363727075881060920 headSlice12_15 headSlice15_18

private theorem headSlice18_19 : spv (sumSP_rem headGradeSP 5220 290) = 3301002711104406552 := by decide +kernel

private theorem headSlice19_20 : spv (sumSP_rem headGradeSP 5510 290) = 3747988879334723640 := by decide +kernel

private theorem headSlice20_21 : spv (sumSP_rem headGradeSP 5800 290) = 4190723787143670168 := by decide +kernel

private theorem headSlice19_21 : spv (sumSP_rem headGradeSP 5510 580) = 7938712666478393808 := 
  add_rem_slices headGradeSP 5510 290 290 3747988879334723640 4190723787143670168 headSlice19_20 headSlice20_21

private theorem headSlice18_21 : spv (sumSP_rem headGradeSP 5220 870) = 11239715377582800360 := 
  add_rem_slices headGradeSP 5220 290 580 3301002711104406552 7938712666478393808 headSlice18_19 headSlice19_21

private theorem headSlice21_22 : spv (sumSP_rem headGradeSP 6090 290) = 4618100369959336368 := by decide +kernel

private theorem headSlice22_23 : spv (sumSP_rem headGradeSP 6380 290) = 5019700026172625568 := by decide +kernel

private theorem headSlice23_24 : spv (sumSP_rem headGradeSP 6670 290) = 5385792535464717744 := by decide +kernel

private theorem headSlice22_24 : spv (sumSP_rem headGradeSP 6380 580) = 10405492561637343312 := 
  add_rem_slices headGradeSP 6380 290 290 5019700026172625568 5385792535464717744 headSlice22_23 headSlice23_24

private theorem headSlice21_24 : spv (sumSP_rem headGradeSP 6090 870) = 15023592931596679680 := 
  add_rem_slices headGradeSP 6090 290 580 4618100369959336368 10405492561637343312 headSlice21_22 headSlice22_24

private theorem headSlice18_24 : spv (sumSP_rem headGradeSP 5220 1740) = 26263308309179480040 := 
  add_rem_slices headGradeSP 5220 870 870 11239715377582800360 15023592931596679680 headSlice18_21 headSlice21_24

private theorem headSlice12_24 : spv (sumSP_rem headGradeSP 3480 3480) = 37867811050098771912 := 
  add_rem_slices headGradeSP 3480 1740 1740 11604502740919291872 26263308309179480040 headSlice12_18 headSlice18_24

private theorem headSlice0_24 : spv (sumSP_rem headGradeSP 0 6960) = 40984872693315102216 := 
  add_rem_slices headGradeSP 0 3480 3480 3117061643216330304 37867811050098771912 headSlice0_12 headSlice12_24

private theorem headSlice24_25 : spv (sumSP_rem headGradeSP 6960 290) = 5707810736669560656 := by decide +kernel

private theorem headSlice25_26 : spv (sumSP_rem headGradeSP 7250 290) = 5982997738844069856 := by decide +kernel

private theorem headSlice26_27 : spv (sumSP_rem headGradeSP 7540 290) = 6213983711459230056 := by decide +kernel

private theorem headSlice25_27 : spv (sumSP_rem headGradeSP 7250 580) = 12196981450303299912 := 
  add_rem_slices headGradeSP 7250 290 290 5982997738844069856 6213983711459230056 headSlice25_26 headSlice26_27

private theorem headSlice24_27 : spv (sumSP_rem headGradeSP 6960 870) = 17904792186972860568 := 
  add_rem_slices headGradeSP 6960 290 580 5707810736669560656 12196981450303299912 headSlice24_25 headSlice25_27

private theorem headSlice27_28 : spv (sumSP_rem headGradeSP 7830 290) = 6403790710626221256 := by decide +kernel

private theorem headSlice28_29 : spv (sumSP_rem headGradeSP 8120 290) = 6555342338941023456 := by decide +kernel

private theorem headSlice29_30 : spv (sumSP_rem headGradeSP 8410 290) = 6671463745484416656 := by decide +kernel

private theorem headSlice28_30 : spv (sumSP_rem headGradeSP 8120 580) = 13226806084425440112 := 
  add_rem_slices headGradeSP 8120 290 290 6555342338941023456 6671463745484416656 headSlice28_29 headSlice29_30

private theorem headSlice27_30 : spv (sumSP_rem headGradeSP 7830 870) = 19630596795051661368 := 
  add_rem_slices headGradeSP 7830 290 580 6403790710626221256 13226806084425440112 headSlice27_28 headSlice28_30

private theorem headSlice24_30 : spv (sumSP_rem headGradeSP 6960 1740) = 37535388982024521936 := 
  add_rem_slices headGradeSP 6960 870 870 17904792186972860568 19630596795051661368 headSlice24_27 headSlice27_30

private theorem headSlice30_31 : spv (sumSP_rem headGradeSP 8700 290) = 6754881625821980856 := by decide +kernel

private theorem headSlice31_32 : spv (sumSP_rem headGradeSP 8990 290) = 6808224222004096056 := by decide +kernel

private theorem headSlice32_33 : spv (sumSP_rem headGradeSP 9280 290) = 6834021322565942256 := by decide +kernel

private theorem headSlice31_33 : spv (sumSP_rem headGradeSP 8990 580) = 13642245544570038312 := 
  add_rem_slices headGradeSP 8990 290 290 6808224222004096056 6834021322565942256 headSlice31_32 headSlice32_33

private theorem headSlice30_33 : spv (sumSP_rem headGradeSP 8700 870) = 20397127170392019168 := 
  add_rem_slices headGradeSP 8700 290 580 6754881625821980856 13642245544570038312 headSlice30_31 headSlice31_33

private theorem headSlice33_34 : spv (sumSP_rem headGradeSP 9570 290) = 6834704262527499456 := by decide +kernel

private theorem headSlice34_35 : spv (sumSP_rem headGradeSP 9860 290) = 6812605923443668584 := by decide +kernel

private theorem headSlice35_36 : spv (sumSP_rem headGradeSP 10150 290) = 6769960930471515096 := by decide +kernel

private theorem headSlice34_36 : spv (sumSP_rem headGradeSP 9860 580) = 13582566853915183680 := 
  add_rem_slices headGradeSP 9860 290 290 6812605923443668584 6769960930471515096 headSlice34_35 headSlice35_36

private theorem headSlice33_36 : spv (sumSP_rem headGradeSP 9570 870) = 20417271116442683136 := 
  add_rem_slices headGradeSP 9570 290 580 6834704262527499456 13582566853915183680 headSlice33_34 headSlice34_36

private theorem headSlice30_36 : spv (sumSP_rem headGradeSP 8700 1740) = 40814398286834702304 := 
  add_rem_slices headGradeSP 8700 870 870 20397127170392019168 20417271116442683136 headSlice30_33 headSlice33_36

private theorem headSlice24_36 : spv (sumSP_rem headGradeSP 6960 3480) = 78349787268859224240 := 
  add_rem_slices headGradeSP 6960 1740 1740 37535388982024521936 40814398286834702304 headSlice24_30 headSlice30_36

private theorem headSlice36_37 : spv (sumSP_rem headGradeSP 10440 290) = 6708908291999828496 := by decide +kernel

private theorem headSlice37_38 : spv (sumSP_rem headGradeSP 10730 290) = 6631495689164651232 := by decide +kernel

private theorem headSlice38_39 : spv (sumSP_rem headGradeSP 11020 290) = 6539680536279103296 := by decide +kernel

private theorem headSlice37_39 : spv (sumSP_rem headGradeSP 10730 580) = 13171176225443754528 := 
  add_rem_slices headGradeSP 10730 290 290 6631495689164651232 6539680536279103296 headSlice37_38 headSlice38_39

private theorem headSlice36_39 : spv (sumSP_rem headGradeSP 10440 870) = 19880084517443583024 := 
  add_rem_slices headGradeSP 10440 290 580 6708908291999828496 13171176225443754528 headSlice36_37 headSlice37_39

private theorem headSlice39_40 : spv (sumSP_rem headGradeSP 11310 290) = 6435329908826185440 := by decide +kernel

private theorem headSlice40_41 : spv (sumSP_rem headGradeSP 11600 290) = 6320219386375873752 := by decide +kernel

private theorem headSlice41_42 : spv (sumSP_rem headGradeSP 11890 290) = 6196035428051650344 := by decide +kernel

private theorem headSlice40_42 : spv (sumSP_rem headGradeSP 11600 580) = 12516254814427524096 := 
  add_rem_slices headGradeSP 11600 290 290 6320219386375873752 6196035428051650344 headSlice40_41 headSlice41_42

private theorem headSlice39_42 : spv (sumSP_rem headGradeSP 11310 870) = 18951584723253709536 := 
  add_rem_slices headGradeSP 11310 290 580 6435329908826185440 12516254814427524096 headSlice39_40 headSlice40_42

private theorem headSlice36_42 : spv (sumSP_rem headGradeSP 10440 1740) = 38831669240697292560 := 
  add_rem_slices headGradeSP 10440 870 870 19880084517443583024 18951584723253709536 headSlice36_39 headSlice39_42

private theorem headSlice42_43 : spv (sumSP_rem headGradeSP 12180 290) = 6064370795425159824 := by decide +kernel

private theorem headSlice43_44 : spv (sumSP_rem headGradeSP 12470 290) = 5926726192185624264 := by decide +kernel

private theorem headSlice44_45 : spv (sumSP_rem headGradeSP 12760 290) = 5784510931270187064 := by decide +kernel

private theorem headSlice43_45 : spv (sumSP_rem headGradeSP 12470 580) = 11711237123455811328 := 
  add_rem_slices headGradeSP 12470 290 290 5926726192185624264 5784510931270187064 headSlice43_44 headSlice44_45

private theorem headSlice42_45 : spv (sumSP_rem headGradeSP 12180 870) = 17775607918880971152 := 
  add_rem_slices headGradeSP 12180 290 580 6064370795425159824 11711237123455811328 headSlice42_43 headSlice43_45

private theorem headSlice45_46 : spv (sumSP_rem headGradeSP 13050 290) = 5639043040325065776 := by decide +kernel

private theorem headSlice46_47 : spv (sumSP_rem headGradeSP 13340 290) = 5491549229270967096 := by decide +kernel

private theorem headSlice47_48 : spv (sumSP_rem headGradeSP 13630 290) = 5343164836071897144 := by decide +kernel

private theorem headSlice46_48 : spv (sumSP_rem headGradeSP 13340 580) = 10834714065342864240 := 
  add_rem_slices headGradeSP 13340 290 290 5491549229270967096 5343164836071897144 headSlice46_47 headSlice47_48

private theorem headSlice45_48 : spv (sumSP_rem headGradeSP 13050 870) = 16473757105667930016 := 
  add_rem_slices headGradeSP 13050 290 580 5639043040325065776 10834714065342864240 headSlice45_46 headSlice46_48

private theorem headSlice42_48 : spv (sumSP_rem headGradeSP 12180 1740) = 34249365024548901168 := 
  add_rem_slices headGradeSP 12180 870 870 17775607918880971152 16473757105667930016 headSlice42_45 headSlice45_48

private theorem headSlice36_48 : spv (sumSP_rem headGradeSP 10440 3480) = 73081034265246193728 := 
  add_rem_slices headGradeSP 10440 1740 1740 38831669240697292560 34249365024548901168 headSlice36_42 headSlice42_48

private theorem headSlice24_48 : spv (sumSP_rem headGradeSP 6960 6960) = 151430821534105417968 := 
  add_rem_slices headGradeSP 6960 3480 3480 78349787268859224240 73081034265246193728 headSlice24_36 headSlice36_48

private theorem headSlice0_48 : spv (sumSP_rem headGradeSP 0 13920) = 192415694227420520184 := 
  add_rem_slices headGradeSP 0 6960 6960 40984872693315102216 151430821534105417968 headSlice0_24 headSlice24_48

theorem headRemAll_check : spv headRemAll = 192415694227420520184 := headSlice0_48
theorem sum_fin_prod_prefix {M N K : ℕ} (hKM : K ≤ M)
    (f : Fin M × Fin N → ℕ) (g : ℕ → ℕ → ℕ) (cut : ℕ → ℕ) (hcut : ∀ q < K, cut q ≤ N)
    (hmatch : ∀ (x : Fin M) (y : Fin N), x.val < K → f (x, y) = g x.val y.val)
    (hzero : ∀ q < K, ∀ a, cut q ≤ a → a < N → g q a = 0) :
    (∑ i : Fin M × Fin N, if i.1.val < K then f i else 0) =
      ∑ q ∈ Ico 0 K, ∑ a ∈ range (cut q), g q a := by
  rw [Fintype.sum_prod_type]
  have hrow (x : Fin M) :
      (∑ y : Fin N, if x.val < K then f (x, y) else 0) =
        if x.val < K then ∑ a ∈ range (cut x.val), g x.val a else 0 := by
    by_cases hx : x.val < K
    · simp only [hx, ite_true]
      have h1 : (∑ y : Fin N, f (x, y)) = ∑ y : Fin N, g x.val y.val :=
        sum_congr rfl fun y _ => hmatch x y hx
      rw [h1, Fin.sum_univ_eq_sum_range (g x.val) N, range_eq_Ico,
        ← sum_Ico_consecutive _ (Nat.zero_le (cut x.val)) (hcut x.val hx)]
      have hz : ∑ a ∈ Ico (cut x.val) N, g x.val a = 0 :=
        sum_eq_zero fun a ha => hzero x.val hx a (mem_Ico.mp ha).1 (mem_Ico.mp ha).2
      rw [hz, add_zero, ← range_eq_Ico]
    · simp only [hx, ite_false, sum_const_zero]
  have houter : (∑ x : Fin M, ∑ y : Fin N, if (x, y).1.val < K then f (x, y) else 0) =
      ∑ x : Fin M, if x.val < K then ∑ a ∈ range (cut x.val), g x.val a else 0 :=
    sum_congr rfl fun x _ => hrow x
  rw [houter, Fin.sum_univ_eq_sum_range (fun q => if q < K then ∑ a ∈ range (cut q), g q a else 0) M,
    range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le K) hKM]
  have htail : ∑ q ∈ Ico K M, (if q < K then ∑ a ∈ range (cut q), g q a else 0) = 0 :=
    sum_eq_zero fun q hq => ite_eq_right (by have := (mem_Ico.mp hq).1; omega)
  rw [htail, add_zero]
  exact sum_congr rfl fun q hq => ite_eq_left (mem_Ico.mp hq).2
end Koala6978.Jet4.Row4Bank24000.Rem
end
