import ProximityPrize.SubmissionLower.Deep7101

/- Full-support interpolation at the small-range endpoint. These are
   interpolation inequalities only. The quotient allocation still depends
   on the chosen support. -/
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxHeartbeats 99000000
set_option maxRecDepth 75000
set_option Elab.async false
noncomputable section
namespace Koala73.Pivot7101.Tail.Short
open Finset Geometry Slices.Orbit Slices ProximityPrize.Benchmark Koala73.Protocol Filtration
open scoped Classical
def U (d v : ℕ) : ℕ :=
  let n := if v ≤ 6900 then v else 0
  match d with
  | 0 => v
  | 1 => n*(n+1)/2
  | 2 => (((2*n+9)*n+10)*n+23)/24
  | 3 => ((((n+12)*n+46)*n+60)*n+143)/144
  | _ => 0

theorem valid : TableOK U 3 3300 := tableOK_of_check (by decide +kernel)

def massRow (i : ℕ) := fastCard U 3 i 3299 * (1-0*i)
theorem massAt510 : sumNat massRow 510 = 2852115840 := by decide +kernel
theorem massAt1020 : sumNat massRow 1020 = 45367119105 :=
  combine massRow 510 510 1020 2852115840 42515003265 45367119105 rfl massAt510 (by decide +kernel) rfl
theorem massAt1530 : sumNat massRow 1530 = 222771949695 :=
  combine massRow 1020 510 1530 45367119105 177404830590 222771949695 rfl massAt1020 (by decide +kernel) rfl
theorem massAt2040 : sumNat massRow 2040 = 580805417095 :=
  combine massRow 1530 510 2040 222771949695 358033467400 580805417095 rfl massAt1530 (by decide +kernel) rfl
theorem massAt2550 : sumNat massRow 2550 = 1045021023300 :=
  combine massRow 2040 510 2550 580805417095 464215606205 1045021023300 rfl massAt2040 (by decide +kernel) rfl
theorem massAt3060 : sumNat massRow 3060 = 1548729584930 :=
  combine massRow 2550 510 3060 1045021023300 503708561630 1548729584930 rfl massAt2550 (by decide +kernel) rfl
theorem massAt3570 : sumNat massRow 3570 = 2058924574300 :=
  combine massRow 3060 510 3570 1548729584930 510194989370 2058924574300 rfl massAt3060 (by decide +kernel) rfl
theorem massAt4080 : sumNat massRow 4080 = 2569189838050 :=
  combine massRow 3570 510 4080 2058924574300 510265263750 2569189838050 rfl massAt3570 (by decide +kernel) rfl
theorem massAt4590 : sumNat massRow 4590 = 3079455101800 :=
  combine massRow 4080 510 4590 2569189838050 510265263750 3079455101800 rfl massAt4080 (by decide +kernel) rfl
theorem massAt5100 : sumNat massRow 5100 = 3589720365550 :=
  combine massRow 4590 510 5100 3079455101800 510265263750 3589720365550 rfl massAt4590 (by decide +kernel) rfl
theorem massAt5610 : sumNat massRow 5610 = 4099985629300 :=
  combine massRow 5100 510 5610 3589720365550 510265263750 4099985629300 rfl massAt5100 (by decide +kernel) rfl
theorem massAt6120 : sumNat massRow 6120 = 4610250893050 :=
  combine massRow 5610 510 6120 4099985629300 510265263750 4610250893050 rfl massAt5610 (by decide +kernel) rfl
theorem massAt6630 : sumNat massRow 6630 = 5120516156800 :=
  combine massRow 6120 510 6630 4610250893050 510265263750 5120516156800 rfl massAt6120 (by decide +kernel) rfl
theorem massAt7140 : sumNat massRow 7140 = 5630781420550 :=
  combine massRow 6630 510 7140 5120516156800 510265263750 5630781420550 rfl massAt6630 (by decide +kernel) rfl
theorem massAt7650 : sumNat massRow 7650 = 6141046684300 :=
  combine massRow 7140 510 7650 5630781420550 510265263750 6141046684300 rfl massAt7140 (by decide +kernel) rfl
theorem massAt7653 : sumNat massRow 7653 = 6144048244675 :=
  combine massRow 7650 3 7653 6141046684300 3001560375 6144048244675 rfl massAt7650 (by decide +kernel) rfl
theorem mass : srcCost 3 3299 7652 1 0 = 6144048244675 := by
  rw [← fastSource_eq valid (by decide)]
  unfold fastSource
  exact massAt7653
def sizeRow (i : ℕ) := fastCard U 3 i 3299 * (1019006600-132011*i)
theorem sizeAt510 : sumNat sizeRow 510 = 2753009722480937472 := by decide +kernel
theorem sizeAt1020 : sumNat sizeRow 1020 = 41347194609690382644 :=
  combine sizeRow 510 510 1020 2753009722480937472 38594184887209445172 41347194609690382644 rfl sizeAt510 (by decide +kernel) rfl
theorem sizeAt1530 : sumNat sizeRow 1530 = 191221262654681930184 :=
  combine sizeRow 1020 510 1530 41347194609690382644 149874068044991547540 191221262654681930184 rfl sizeAt1020 (by decide +kernel) rfl
theorem sizeAt2040 : sumNat sizeRow 2040 = 470874338573830146794 :=
  combine sizeRow 1530 510 2040 191221262654681930184 279653075919148216610 470874338573830146794 rfl sizeAt1530 (by decide +kernel) rfl
theorem sizeAt2550 : sumNat sizeRow 2550 = 802928596606247487350 :=
  combine sizeRow 2040 510 2550 470874338573830146794 332054258032417340556 802928596606247487350 rfl sizeAt2040 (by decide +kernel) rfl
theorem sizeAt3060 : sumNat sizeRow 3060 = 1129631023371701419481 :=
  combine sizeRow 2550 510 3060 802928596606247487350 326702426765453932131 1129631023371701419481 rfl sizeAt2550 (by decide +kernel) rfl
theorem sizeAt3570 : sumNat sizeRow 3570 = 1426285114303745352800 :=
  combine sizeRow 3060 510 3570 1129631023371701419481 296654090932043933319 1426285114303745352800 rfl sizeAt3060 (by decide +kernel) rfl
theorem sizeAt4080 : sumNat sizeRow 4080 = 1688628065051255272175 :=
  combine sizeRow 3570 510 4080 1426285114303745352800 262342950747509919375 1688628065051255272175 rfl sizeAt3570 (by decide +kernel) rfl
theorem sizeAt4590 : sumNat sizeRow 4590 = 1916617095654985554050 :=
  combine sizeRow 4080 510 4590 1688628065051255272175 227989030603730281875 1916617095654985554050 rfl sizeAt4080 (by decide +kernel) rfl
theorem sizeAt5100 : sumNat sizeRow 5100 = 2110252206114936198425 :=
  combine sizeRow 4590 510 5100 1916617095654985554050 193635110459950644375 2110252206114936198425 rfl sizeAt4590 (by decide +kernel) rfl
theorem sizeAt5610 : sumNat sizeRow 5610 = 2269533396431107205300 :=
  combine sizeRow 5100 510 5610 2110252206114936198425 159281190316171006875 2269533396431107205300 rfl sizeAt5100 (by decide +kernel) rfl
theorem sizeAt6120 : sumNat sizeRow 6120 = 2394460666603498574675 :=
  combine sizeRow 5610 510 6120 2269533396431107205300 124927270172391369375 2394460666603498574675 rfl sizeAt5610 (by decide +kernel) rfl
theorem sizeAt6630 : sumNat sizeRow 6630 = 2485034016632110306550 :=
  combine sizeRow 6120 510 6630 2394460666603498574675 90573350028611731875 2485034016632110306550 rfl sizeAt6120 (by decide +kernel) rfl
theorem sizeAt7140 : sumNat sizeRow 7140 = 2541253446516942400925 :=
  combine sizeRow 6630 510 7140 2485034016632110306550 56219429884832094375 2541253446516942400925 rfl sizeAt6630 (by decide +kernel) rfl
theorem sizeAt7650 : sumNat sizeRow 7650 = 2563118956257994857800 :=
  combine sizeRow 7140 510 7650 2541253446516942400925 21865509741052456875 2563118956257994857800 rfl sizeAt7140 (by decide +kernel) rfl
theorem sizeAt7653 : sumNat sizeRow 7653 = 2563145941603451112425 :=
  combine sizeRow 7650 3 7653 2563118956257994857800 26985345456254625 2563145941603451112425 rfl sizeAt7650 (by decide +kernel) rfl
theorem size : srcCost 3 3299 7652 1019006600 132011 = 2563145941603451112425 := by
  rw [← fastSource_eq valid (by decide)]
  unfold fastSource
  exact sizeAt7653
def netRow (i : ℕ) := Fee.levels 3299 i * Fee.payout 5710 i
theorem netAt200 : sumNat netRow 200 = 1076331933537674 := by decide +kernel
theorem netAt400 : sumNat netRow 400 = 2039918151636763 :=
  combine netRow 200 200 400 1076331933537674 963586218099089 2039918151636763 rfl netAt200 (by decide +kernel) rfl
theorem netAt600 : sumNat netRow 600 = 2889797290862193 :=
  combine netRow 400 200 600 2039918151636763 849879139225430 2889797290862193 rfl netAt400 (by decide +kernel) rfl
theorem netAt800 : sumNat netRow 800 = 3631370263514189 :=
  combine netRow 600 200 800 2889797290862193 741572972651996 3631370263514189 rfl netAt600 (by decide +kernel) rfl
theorem netAt1000 : sumNat netRow 1000 = 4270597467758023 :=
  combine netRow 800 200 1000 3631370263514189 639227204243834 4270597467758023 rfl netAt800 (by decide +kernel) rfl
theorem netAt1200 : sumNat netRow 1200 = 4813927895515424 :=
  combine netRow 1000 200 1200 4270597467758023 543330427757401 4813927895515424 rfl netAt1000 (by decide +kernel) rfl
theorem netAt1400 : sumNat netRow 1400 = 5268234191383689 :=
  combine netRow 1200 200 1400 4813927895515424 454306295868265 5268234191383689 rfl netAt1200 (by decide +kernel) rfl
theorem netAt1600 : sumNat netRow 1600 = 5640729085039283 :=
  combine netRow 1400 200 1600 5268234191383689 372494893655594 5640729085039283 rfl netAt1400 (by decide +kernel) rfl
theorem netAt1800 : sumNat netRow 1800 = 5938893880861055 :=
  combine netRow 1600 200 1800 5640729085039283 298164795821772 5938893880861055 rfl netAt1600 (by decide +kernel) rfl
theorem netAt2000 : sumNat netRow 2000 = 6170409621149004 :=
  combine netRow 1800 200 2000 5938893880861055 231515740287949 6170409621149004 rfl netAt1800 (by decide +kernel) rfl
theorem netAt2200 : sumNat netRow 2200 = 6343077655480543 :=
  combine netRow 2000 200 2200 6170409621149004 172668034331539 6343077655480543 rfl netAt2000 (by decide +kernel) rfl
theorem netAt2400 : sumNat netRow 2400 = 6464747550899923 :=
  combine netRow 2200 200 2400 6343077655480543 121669895419380 6464747550899923 rfl netAt2200 (by decide +kernel) rfl
theorem netAt2600 : sumNat netRow 2600 = 6543262899158619 :=
  combine netRow 2400 200 2600 6464747550899923 78515348258696 6543262899158619 rfl netAt2400 (by decide +kernel) rfl
theorem netAt2800 : sumNat netRow 2800 = 6587042870339387 :=
  combine netRow 2600 200 2800 6543262899158619 43779971180768 6587042870339387 rfl netAt2600 (by decide +kernel) rfl
theorem netAt3000 : sumNat netRow 3000 = 6606038434357610 :=
  combine netRow 2800 200 3000 6587042870339387 18995564018223 6606038434357610 rfl netAt2800 (by decide +kernel) rfl
theorem netAt3200 : sumNat netRow 3200 = 6610815862982369 :=
  combine netRow 3000 200 3200 6606038434357610 4777428624759 6610815862982369 rfl netAt3000 (by decide +kernel) rfl
theorem netAt3300 : sumNat netRow 3300 = 6610993592593335 :=
  combine netRow 3200 100 3300 6610815862982369 177729610966 6610993592593335 rfl netAt3200 (by decide +kernel) rfl
def omitRow (i : ℕ) := Tail.f (1356-4*i)
theorem omitAt200 : sumNat omitRow 200 = 4789028586720 := by decide +kernel
theorem omitAt400 : sumNat omitRow 400 = 4846392821424 :=
  combine omitRow 200 200 400 4789028586720 57364234704 4846392821424 rfl omitAt200 (by decide +kernel) rfl
theorem omitAt600 : sumNat omitRow 600 = 4846392821424 :=
  combine omitRow 400 200 600 4846392821424 0 4846392821424 rfl omitAt400 (by decide +kernel) rfl
theorem omitAt800 : sumNat omitRow 800 = 4846392821424 :=
  combine omitRow 600 200 800 4846392821424 0 4846392821424 rfl omitAt600 (by decide +kernel) rfl
theorem omitAt1000 : sumNat omitRow 1000 = 4846392821424 :=
  combine omitRow 800 200 1000 4846392821424 0 4846392821424 rfl omitAt800 (by decide +kernel) rfl
theorem omitAt1200 : sumNat omitRow 1200 = 4846392821424 :=
  combine omitRow 1000 200 1200 4846392821424 0 4846392821424 rfl omitAt1000 (by decide +kernel) rfl
theorem omitAt1356 : sumNat omitRow 1356 = 4846392821424 :=
  combine omitRow 1200 156 1356 4846392821424 0 4846392821424 rfl omitAt1200 (by decide +kernel) rfl

theorem full : Pivot7101.bill 3299 5710 = 9702391996119790 := by
  have ht := Fee.total 3299 5710 (by decide)
  have he : Fee.levels 3299 0 = 1000520125 := by decide +kernel
  have hn : ∑ i ∈ range 3300, Fee.levels 3299 i * Fee.payout 5710 i = 6610993592593335 := by
    rw [← sumNat_eq]
    exact netAt3300
  rw [show 3299+1 = (3300 : ℕ) by decide, hn, he] at ht
  exact (show ∀ x : ℕ, x + 6610993592593335 = 16313385588713125 → x = 9702391996119790 by intros; omega) _ ht
theorem loss : (Tail.shape 1356).card = 4846392821424 := by
  simp only [Tail.shape,card_sigma,four_cost]
  rw [← sumNat_eq]
  exact omitAt1356
theorem new_reduced : (low 3299 5710 7652).card ≤ 9697545603298366 := by
  have h := bound (W:=3299) (m:=5710) (B:=7652) (n:=1356) (by decide) (by decide) (by decide)
  rw [full,loss] at h
  exact (show ∀ x : ℕ, x + 4846392821424 ≤ 9702391996119790 → x ≤ 9697545603298366 by intros; omega) _ h
attribute [local irreducible] srcCost low
theorem surplus :
    262144*(low 3299 5710 7652).card + 20902232864693281473 + 90314107710974248 ≤
      srcCost 3 3299 7652 (5710*178460) 132011 := by
  rw [show 5710*178460=(1019006600:ℕ) by decide,size]
  have h := new_reduced
  exact (show ∀ x : ℕ, x ≤ 9697545603298366 → 262144*x + 20902232864693281473 + 90314107710974248 ≤ 2563145941603451112425 by intros; omega) _ h
theorem interpolant {r : I → K} {g : Decoders} {t : Finset K}
    (hg : Sprig7101 r g t 132011) (hm : ∀ z ∈ t, 178460 ≤ (marks r (g z)).card) :
    ∃ f : Third7101.Forms, f ≠ 0 ∧ cap 3299 7652 f ∧
      ∀ x ∈ strand 3 g '' (t : Set K), f ∈ thick x 74 := by
  apply deep_form (m:=5710) (B:=7652) (W:=3299) (M:=73) (g:=46449)
    pins_away (hg.exactSample71 hm) (by decide)
  rw [show Fintype.card I = 262144 from IRSProfile.card_index, mass]
  have h := surplus
  exact (show ∀ x z : ℕ, 262144*x + 20902232864693281473 + 90314107710974248 ≤ z →
    262144*x + 46449*(73*6144048244675) < z by intros; omega) _ _ h
end Koala73.Pivot7101.Tail.Short
end
