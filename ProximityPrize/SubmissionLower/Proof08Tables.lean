import ProximityPrize.SubmissionLower.Proof08Pricing
import ProximityPrize.SubmissionLower.Proof08Prefix

/-!
Retained prices at order 15146. Each comparison uses the actual
Frobenius root box of the first layer beyond the certified prefix.
-/
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace Koala6979.Proof08
noncomputable section

private theorem checked {p:Plan} {a i b j:ℕ} (e n:ℕ)
    (eq:fee p (cap p b j) e = n)
    (h:0 < a ∧ p.v ≤ 66 ∧ 10 < e ∧ (e ≤ 11 ∨ e ≤ corner a i ∨
      allowance < (a+5*i)*(Part28.mass-(e-1)*Part28.supportSize) +
        p.v*(Part28.mass-10*Part28.supportSize)))
    (hf:Allows p a i n):Covers p a i b j:=
  tile e h (by rw [eq]; exact hf)

private theorem checkedLow {p:Plan} {a i b j:ℕ} (n:ℕ)
    (eq:lowerFee b j = n) (hf:Allows p a i n):LowCovers p a i b j:=
  lowTile (by rw [eq]; exact hf)

def prefixPlan (b j n limit:ℕ):Plan:=
  let s:=Part27.rootBox b j n
  pref b j s.b s.j s.t limit

/-- A single certified prefix, its root degree guard and two tables of
charges, for positive and zero last-coordinate degree respectively. -/
def Priced (b j limit:ℕ):Prop:=
  ∃ n,Part27.prefixBound b j n < Part27.mass ∧
    (Part27.rootBox b j n).b < K1.p ∧
    Certified (prefixPlan b j n limit) ∧ LowCertified (prefixPlan b j n limit)

private def case28_3:=pref 28 3 82 53 16 253777976675168429
private theorem case28_3_1:Covers case28_3 1 3 21 4:=
  checked 11 8615055008828824 rfl (by decide) (by unfold Allows; decide)
private theorem case28_3_2:Covers case28_3 22 3 41 4:=
  checked 123 1095068480407024 rfl (by decide) (by unfold Allows; decide)
private theorem case28_3_3:Covers case28_3 1 3 41 4:=
  byTotal 21 case28_3_1 case28_3_2
private theorem case28_3_4:Covers case28_3 42 3 82 4:=
  checked 192 1374726552384421 rfl (by decide) (by unfold Allows; decide)
private theorem case28_3_5:Covers case28_3 1 3 82 4:=
  byTotal 41 case28_3_3 case28_3_4
private theorem case28_3_6:Covers case28_3 1 5 41 6:=
  checked 39 15242549548971044 rfl (by decide) (by unfold Allows; decide)
private theorem case28_3_7:Covers case28_3 42 5 82 6:=
  checked 211 5038503996244929 rfl (by decide) (by unfold Allows; decide)
private theorem case28_3_8:Covers case28_3 1 5 82 6:=
  byTotal 41 case28_3_6 case28_3_7
private theorem case28_3_9:Covers case28_3 1 3 82 6:=
  byIndex 4 case28_3_5 case28_3_8
private theorem case28_3_10:Covers case28_3 1 7 82 9:=
  checked 117 21279807104194608 rfl (by decide) (by unfold Allows; decide)
private theorem case28_3_11:Covers case28_3 1 3 82 9:=
  byIndex 6 case28_3_9 case28_3_10
private theorem case28_3_12:Covers case28_3 1 10 82 15:=
  checked 177 38275517307145719 rfl (by decide) (by unfold Allows; decide)
private theorem case28_3_13:Covers case28_3 1 3 82 15:=
  byIndex 9 case28_3_11 case28_3_12
private theorem case28_3_14:Covers case28_3 1 16 41 28:=
  checked 230 48379760108998355 rfl (by decide) (by unfold Allows; decide)
private theorem case28_3_15:Covers case28_3 42 16 62 28:=
  checked 260 63513557835600137 rfl (by decide) (by unfold Allows; decide)
private theorem case28_3_16:Covers case28_3 63 16 82 22:=
  checked 269 49185476075923709 rfl (by decide) (by unfold Allows; decide)
private theorem case28_3_17:Covers case28_3 63 23 82 28:=
  checked 279 77626977435112240 rfl (by decide) (by unfold Allows; decide)
private theorem case28_3_18:Covers case28_3 63 16 82 28:=
  byIndex 22 case28_3_16 case28_3_17
private theorem case28_3_19:Covers case28_3 42 16 82 28:=
  byTotal 62 case28_3_15 case28_3_18
private theorem case28_3_20:Covers case28_3 1 16 82 28:=
  byTotal 41 case28_3_14 case28_3_19
private theorem case28_3_21:Covers case28_3 1 3 82 28:=
  byIndex 15 case28_3_13 case28_3_20
private theorem case28_3_22:Covers case28_3 1 29 41 41:=
  checked 270 86924746705647922 rfl (by decide) (by unfold Allows; decide)
private theorem case28_3_23:Covers case28_3 1 42 41 53:=
  checked 285 171445910825839621 rfl (by decide) (by unfold Allows; decide)
private theorem case28_3_24:Covers case28_3 1 29 41 53:=
  byIndex 41 case28_3_22 case28_3_23
private theorem case28_3_25:Covers case28_3 42 29 62 41:=
  checked 281 122734891564596863 rfl (by decide) (by unfold Allows; decide)
private theorem case28_3_26:Covers case28_3 63 29 82 35:=
  checked 285 115033284068012103 rfl (by decide) (by unfold Allows; decide)
private theorem case28_3_27:Covers case28_3 63 36 82 41:=
  checked 290 156672506755517004 rfl (by decide) (by unfold Allows; decide)
private theorem case28_3_28:Covers case28_3 63 29 82 41:=
  byIndex 35 case28_3_26 case28_3_27
private theorem case28_3_29:Covers case28_3 42 29 82 41:=
  byTotal 62 case28_3_25 case28_3_28
private theorem case28_3_30:Covers case28_3 42 42 62 53:=
  checked 291 194851728752686704 rfl (by decide) (by unfold Allows; decide)
private theorem case28_3_31:Covers case28_3 63 42 72 47:=
  checked 293 180139131257185293 rfl (by decide) (by unfold Allows; decide)
private theorem case28_3_32:Covers case28_3 73 42 82 44:=
  checked 294 178466701463166791 rfl (by decide) (by unfold Allows; decide)
private theorem case28_3_33:Covers case28_3 73 45 82 47:=
  checked 296 202885791519171145 rfl (by decide) (by unfold Allows; decide)
private theorem case28_3_34:Covers case28_3 73 42 82 47:=
  byIndex 44 case28_3_32 case28_3_33
private theorem case28_3_35:Covers case28_3 63 42 82 47:=
  byTotal 72 case28_3_31 case28_3_34
private theorem case28_3_36:Covers case28_3 63 48 72 53:=
  checked 296 221903569089658022 rfl (by decide) (by unfold Allows; decide)
private theorem case28_3_37:Covers case28_3 73 48 82 50:=
  checked 297 229557629445428584 rfl (by decide) (by unfold Allows; decide)
private theorem case28_3_38:Covers case28_3 73 51 77 53:=
  checked 298 235530184981078418 rfl (by decide) (by unfold Allows; decide)
private theorem case28_3_39:Covers case28_3 78 51 82 52:=
  checked 298 241244440732362644 rfl (by decide) (by unfold Allows; decide)
private theorem case28_3_40:Covers case28_3 78 53 82 53:=
  checked 299 249947556115421049 rfl (by decide) (by unfold Allows; decide)
private theorem case28_3_41:Covers case28_3 78 51 82 53:=
  byIndex 52 case28_3_39 case28_3_40
private theorem case28_3_42:Covers case28_3 73 51 82 53:=
  byTotal 77 case28_3_38 case28_3_41
private theorem case28_3_43:Covers case28_3 73 48 82 53:=
  byIndex 50 case28_3_37 case28_3_42
private theorem case28_3_44:Covers case28_3 63 48 82 53:=
  byTotal 72 case28_3_36 case28_3_43
private theorem case28_3_45:Covers case28_3 63 42 82 53:=
  byIndex 47 case28_3_35 case28_3_44
private theorem case28_3_46:Covers case28_3 42 42 82 53:=
  byTotal 62 case28_3_30 case28_3_45
private theorem case28_3_47:Covers case28_3 42 29 82 53:=
  byIndex 41 case28_3_29 case28_3_46
private theorem case28_3_48:Covers case28_3 1 29 82 53:=
  byTotal 41 case28_3_24 case28_3_47
private theorem case28_3_49:Covers case28_3 1 3 82 53:=
  byIndex 28 case28_3_21 case28_3_48
private theorem case28_3_50:LowCovers case28_3 1 2 82 27:=
  checkedLow 5514963849777858 rfl (by unfold Allows; decide)
private theorem case28_3_51:LowCovers case28_3 1 28 82 53:=
  checkedLow 18092378448521957 rfl (by unfold Allows; decide)
private theorem case28_3_52:LowCovers case28_3 1 2 82 53:=
  lowIndex 27 case28_3_50 case28_3_51
theorem prefix_28_3:Priced 28 3 253777976675168429:=by
  refine ⟨460,?_,by decide,case28_3_49,case28_3_52⟩
  exact projected_short 460 460 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case29_3:=pref 29 3 77 52 16 253592436264109339
private theorem case29_3_1:Covers case29_3 1 3 20 4:=
  checked 11 8199691230956822 rfl (by decide) (by unfold Allows; decide)
private theorem case29_3_2:Covers case29_3 21 3 39 4:=
  checked 126 1014557330358924 rfl (by decide) (by unfold Allows; decide)
private theorem case29_3_3:Covers case29_3 1 3 39 4:=
  byTotal 20 case29_3_1 case29_3_2
private theorem case29_3_4:Covers case29_3 40 3 77 4:=
  checked 193 1282905856506860 rfl (by decide) (by unfold Allows; decide)
private theorem case29_3_5:Covers case29_3 1 3 77 4:=
  byTotal 39 case29_3_3 case29_3_4
private theorem case29_3_6:Covers case29_3 1 5 77 6:=
  checked 51 21376961892410172 rfl (by decide) (by unfold Allows; decide)
private theorem case29_3_7:Covers case29_3 1 3 77 6:=
  byIndex 4 case29_3_5 case29_3_6
private theorem case29_3_8:Covers case29_3 1 7 77 9:=
  checked 126 18469228570917759 rfl (by decide) (by unfold Allows; decide)
private theorem case29_3_9:Covers case29_3 1 3 77 9:=
  byIndex 6 case29_3_7 case29_3_8
private theorem case29_3_10:Covers case29_3 1 10 77 15:=
  checked 183 34654161878765584 rfl (by decide) (by unfold Allows; decide)
private theorem case29_3_11:Covers case29_3 1 3 77 15:=
  byIndex 9 case29_3_9 case29_3_10
private theorem case29_3_12:Covers case29_3 1 16 39 27:=
  checked 234 43878331261713312 rfl (by decide) (by unfold Allows; decide)
private theorem case29_3_13:Covers case29_3 40 16 77 27:=
  checked 262 76181435646563664 rfl (by decide) (by unfold Allows; decide)
private theorem case29_3_14:Covers case29_3 1 16 77 27:=
  byTotal 39 case29_3_12 case29_3_13
private theorem case29_3_15:Covers case29_3 1 3 77 27:=
  byIndex 15 case29_3_11 case29_3_14
private theorem case29_3_16:Covers case29_3 1 28 39 40:=
  checked 270 84281483952277435 rfl (by decide) (by unfold Allows; decide)
private theorem case29_3_17:Covers case29_3 1 41 39 52:=
  checked 286 159903711581829886 rfl (by decide) (by unfold Allows; decide)
private theorem case29_3_18:Covers case29_3 1 28 39 52:=
  byIndex 40 case29_3_16 case29_3_17
private theorem case29_3_19:Covers case29_3 40 28 58 40:=
  checked 281 112369760924716040 rfl (by decide) (by unfold Allows; decide)
private theorem case29_3_20:Covers case29_3 59 28 77 34:=
  checked 285 105580150355508456 rfl (by decide) (by unfold Allows; decide)
private theorem case29_3_21:Covers case29_3 59 35 77 40:=
  checked 290 144122271854823148 rfl (by decide) (by unfold Allows; decide)
private theorem case29_3_22:Covers case29_3 59 28 77 40:=
  byIndex 34 case29_3_20 case29_3_21
private theorem case29_3_23:Covers case29_3 40 28 77 40:=
  byTotal 58 case29_3_19 case29_3_22
private theorem case29_3_24:Covers case29_3 40 41 58 52:=
  checked 291 174060053911451297 rfl (by decide) (by unfold Allows; decide)
private theorem case29_3_25:Covers case29_3 59 41 77 46:=
  checked 294 188403107469646822 rfl (by decide) (by unfold Allows; decide)
private theorem case29_3_26:Covers case29_3 59 47 77 52:=
  checked 296 227160481646058878 rfl (by decide) (by unfold Allows; decide)
private theorem case29_3_27:Covers case29_3 59 41 77 52:=
  byIndex 46 case29_3_25 case29_3_26
private theorem case29_3_28:Covers case29_3 40 41 77 52:=
  byTotal 58 case29_3_24 case29_3_27
private theorem case29_3_29:Covers case29_3 40 28 77 52:=
  byIndex 40 case29_3_23 case29_3_28
private theorem case29_3_30:Covers case29_3 1 28 77 52:=
  byTotal 39 case29_3_18 case29_3_29
private theorem case29_3_31:Covers case29_3 1 3 77 52:=
  byIndex 27 case29_3_15 case29_3_30
private theorem case29_3_32:LowCovers case29_3 1 2 77 27:=
  checkedLow 5115602943252123 rfl (by unfold Allows; decide)
private theorem case29_3_33:LowCovers case29_3 1 28 77 52:=
  checkedLow 16002600881865105 rfl (by unfold Allows; decide)
private theorem case29_3_34:LowCovers case29_3 1 2 77 52:=
  lowIndex 27 case29_3_32 case29_3_33
theorem prefix_29_3:Priced 29 3 253592436264109339:=by
  refine ⟨470,?_,by decide,case29_3_31,case29_3_34⟩
  exact projected_short 470 470 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case30_3:=pref 30 3 72 51 15 253406891920779464
private theorem case30_3_1:Covers case30_3 1 3 36 4:=
  checked 11 14844913671702927 rfl (by decide) (by unfold Allows; decide)
private theorem case30_3_2:Covers case30_3 37 3 72 4:=
  checked 192 1205314134703082 rfl (by decide) (by unfold Allows; decide)
private theorem case30_3_3:Covers case30_3 1 3 72 4:=
  byTotal 36 case30_3_1 case30_3_2
private theorem case30_3_4:Covers case30_3 1 5 72 6:=
  checked 63 15939684448982612 rfl (by decide) (by unfold Allows; decide)
private theorem case30_3_5:Covers case30_3 1 3 72 6:=
  byIndex 4 case30_3_3 case30_3_4
private theorem case30_3_6:Covers case30_3 1 7 72 9:=
  checked 135 16045465544490745 rfl (by decide) (by unfold Allows; decide)
private theorem case30_3_7:Covers case30_3 1 3 72 9:=
  byIndex 6 case30_3_5 case30_3_6
private theorem case30_3_8:Covers case30_3 1 10 72 15:=
  checked 189 31270332760604520 rfl (by decide) (by unfold Allows; decide)
private theorem case30_3_9:Covers case30_3 1 3 72 15:=
  byIndex 9 case30_3_7 case30_3_8
private theorem case30_3_10:Covers case30_3 1 16 72 27:=
  checked 238 79167270797373505 rfl (by decide) (by unfold Allows; decide)
private theorem case30_3_11:Covers case30_3 1 3 72 27:=
  byIndex 15 case30_3_9 case30_3_10
private theorem case30_3_12:Covers case30_3 1 28 36 39:=
  checked 273 80557985893643788 rfl (by decide) (by unfold Allows; decide)
private theorem case30_3_13:Covers case30_3 1 40 36 51:=
  checked 287 148782100684352184 rfl (by decide) (by unfold Allows; decide)
private theorem case30_3_14:Covers case30_3 1 28 36 51:=
  byIndex 39 case30_3_12 case30_3_13
private theorem case30_3_15:Covers case30_3 37 28 72 39:=
  checked 282 136319503329883386 rfl (by decide) (by unfold Allows; decide)
private theorem case30_3_16:Covers case30_3 37 40 54 51:=
  checked 292 153672486480232548 rfl (by decide) (by unfold Allows; decide)
private theorem case30_3_17:Covers case30_3 55 40 72 45:=
  checked 294 172696084738565226 rfl (by decide) (by unfold Allows; decide)
private theorem case30_3_18:Covers case30_3 55 46 72 51:=
  checked 297 201832990142471993 rfl (by decide) (by unfold Allows; decide)
private theorem case30_3_19:Covers case30_3 55 40 72 51:=
  byIndex 45 case30_3_17 case30_3_18
private theorem case30_3_20:Covers case30_3 37 40 72 51:=
  byTotal 54 case30_3_16 case30_3_19
private theorem case30_3_21:Covers case30_3 37 28 72 51:=
  byIndex 39 case30_3_15 case30_3_20
private theorem case30_3_22:Covers case30_3 1 28 72 51:=
  byTotal 36 case30_3_14 case30_3_21
private theorem case30_3_23:Covers case30_3 1 3 72 51:=
  byIndex 27 case30_3_11 case30_3_22
private theorem case30_3_24:LowCovers case30_3 1 2 72 26:=
  checkedLow 4393662312807813 rfl (by unfold Allows; decide)
private theorem case30_3_25:LowCovers case30_3 1 27 72 51:=
  checkedLow 14035407712193556 rfl (by unfold Allows; decide)
private theorem case30_3_26:LowCovers case30_3 1 2 72 51:=
  lowIndex 26 case30_3_24 case30_3_25
theorem prefix_30_3:Priced 30 3 253406891920779464:=by
  refine ⟨480,?_,by decide,case30_3_23,case30_3_26⟩
  exact projected_short 480 480 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case31_3:=pref 31 3 67 49 15 253221343369312005
private theorem case31_3_1:Covers case31_3 1 3 17 5:=
  checked 11 8082747321121455 rfl (by decide) (by unfold Allows; decide)
private theorem case31_3_2:Covers case31_3 18 3 34 5:=
  checked 127 1019648232860059 rfl (by decide) (by unfold Allows; decide)
private theorem case31_3_3:Covers case31_3 1 3 34 5:=
  byTotal 17 case31_3_1 case31_3_2
private theorem case31_3_4:Covers case31_3 35 3 67 5:=
  checked 193 1300509966594587 rfl (by decide) (by unfold Allows; decide)
private theorem case31_3_5:Covers case31_3 1 3 67 5:=
  byTotal 34 case31_3_3 case31_3_4
private theorem case31_3_6:Covers case31_3 1 6 67 8:=
  checked 115 9515140563295094 rfl (by decide) (by unfold Allows; decide)
private theorem case31_3_7:Covers case31_3 1 3 67 8:=
  byIndex 5 case31_3_5 case31_3_6
private theorem case31_3_8:Covers case31_3 1 9 67 14:=
  checked 182 21448255180002937 rfl (by decide) (by unfold Allows; decide)
private theorem case31_3_9:Covers case31_3 1 3 67 14:=
  byIndex 8 case31_3_7 case31_3_8
private theorem case31_3_10:Covers case31_3 1 15 67 26:=
  checked 236 61790912134123459 rfl (by decide) (by unfold Allows; decide)
private theorem case31_3_11:Covers case31_3 1 3 67 26:=
  byIndex 14 case31_3_9 case31_3_10
private theorem case31_3_12:Covers case31_3 1 27 34 49:=
  checked 273 139094242939160127 rfl (by decide) (by unfold Allows; decide)
private theorem case31_3_13:Covers case31_3 35 27 67 38:=
  checked 283 111064516164760410 rfl (by decide) (by unfold Allows; decide)
private theorem case31_3_14:Covers case31_3 35 39 67 49:=
  checked 292 175410120320523926 rfl (by decide) (by unfold Allows; decide)
private theorem case31_3_15:Covers case31_3 35 27 67 49:=
  byIndex 38 case31_3_13 case31_3_14
private theorem case31_3_16:Covers case31_3 1 27 67 49:=
  byTotal 34 case31_3_12 case31_3_15
private theorem case31_3_17:Covers case31_3 1 3 67 49:=
  byIndex 26 case31_3_11 case31_3_16
private theorem case31_3_18:LowCovers case31_3 1 2 67 25:=
  checkedLow 3739792365304466 rfl (by unfold Allows; decide)
private theorem case31_3_19:LowCovers case31_3 1 26 67 49:=
  checkedLow 11829960490650338 rfl (by unfold Allows; decide)
private theorem case31_3_20:LowCovers case31_3 1 2 67 49:=
  lowIndex 25 case31_3_18 case31_3_19
theorem prefix_31_3:Priced 31 3 253221343369312005:=by
  refine ⟨491,?_,by decide,case31_3_17,case31_3_20⟩
  exact projected_short 491 491 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case32_3:=pref 32 3 62 48 14 253035790324488749
private theorem case32_3_1:Covers case32_3 1 3 31 5:=
  checked 11 14880154030470575 rfl (by decide) (by unfold Allows; decide)
private theorem case32_3_2:Covers case32_3 32 3 62 5:=
  checked 191 1215465032938141 rfl (by decide) (by unfold Allows; decide)
private theorem case32_3_3:Covers case32_3 1 3 62 5:=
  byTotal 31 case32_3_1 case32_3_2
private theorem case32_3_4:Covers case32_3 1 6 62 8:=
  checked 125 8054967675536794 rfl (by decide) (by unfold Allows; decide)
private theorem case32_3_5:Covers case32_3 1 3 62 8:=
  byIndex 5 case32_3_3 case32_3_4
private theorem case32_3_6:Covers case32_3 1 9 62 14:=
  checked 188 19143244964665113 rfl (by decide) (by unfold Allows; decide)
private theorem case32_3_7:Covers case32_3 1 3 62 14:=
  byIndex 8 case32_3_5 case32_3_6
private theorem case32_3_8:Covers case32_3 1 15 62 25:=
  checked 240 54502008267661701 rfl (by decide) (by unfold Allows; decide)
private theorem case32_3_9:Covers case32_3 1 3 62 25:=
  byIndex 14 case32_3_7 case32_3_8
private theorem case32_3_10:Covers case32_3 1 26 31 48:=
  checked 274 128918183891475223 rfl (by decide) (by unfold Allows; decide)
private theorem case32_3_11:Covers case32_3 32 26 62 37:=
  checked 283 100412070804037656 rfl (by decide) (by unfold Allows; decide)
private theorem case32_3_12:Covers case32_3 32 38 62 48:=
  checked 293 153606959553865885 rfl (by decide) (by unfold Allows; decide)
private theorem case32_3_13:Covers case32_3 32 26 62 48:=
  byIndex 37 case32_3_11 case32_3_12
private theorem case32_3_14:Covers case32_3 1 26 62 48:=
  byTotal 31 case32_3_10 case32_3_13
private theorem case32_3_15:Covers case32_3 1 3 62 48:=
  byIndex 25 case32_3_9 case32_3_14
private theorem case32_3_16:LowCovers case32_3 1 2 62 48:=
  checkedLow 10154007444095094 rfl (by unfold Allows; decide)
theorem prefix_32_3:Priced 32 3 253035790324488749:=by
  refine ⟨504,?_,by decide,case32_3_15,case32_3_16⟩
  exact projected_short 504 504 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case33_3:=pref 33 3 56 46 14 252850232491740066
private theorem case33_3_1:Covers case33_3 1 3 28 5:=
  checked 11 13423515349639962 rfl (by decide) (by unfold Allows; decide)
private theorem case33_3_2:Covers case33_3 29 3 56 5:=
  checked 189 1108436319615623 rfl (by decide) (by unfold Allows; decide)
private theorem case33_3_3:Covers case33_3 1 3 56 5:=
  byTotal 28 case33_3_1 case33_3_2
private theorem case33_3_4:Covers case33_3 1 6 56 8:=
  checked 135 6697827006452038 rfl (by decide) (by unfold Allows; decide)
private theorem case33_3_5:Covers case33_3 1 3 56 8:=
  byIndex 5 case33_3_3 case33_3_4
private theorem case33_3_6:Covers case33_3 1 9 56 13:=
  checked 195 15777481410588738 rfl (by decide) (by unfold Allows; decide)
private theorem case33_3_7:Covers case33_3 1 3 56 13:=
  byIndex 8 case33_3_5 case33_3_6
private theorem case33_3_8:Covers case33_3 1 14 56 24:=
  checked 239 47981861265621100 rfl (by decide) (by unfold Allows; decide)
private theorem case33_3_9:Covers case33_3 1 3 56 24:=
  byIndex 13 case33_3_7 case33_3_8
private theorem case33_3_10:Covers case33_3 1 25 56 46:=
  checked 274 136892040397832122 rfl (by decide) (by unfold Allows; decide)
private theorem case33_3_11:Covers case33_3 1 3 56 46:=
  byIndex 24 case33_3_9 case33_3_10
private theorem case33_3_12:LowCovers case33_3 1 2 56 46:=
  checkedLow 8096663831757045 rfl (by unfold Allows; decide)
theorem prefix_33_3:Priced 33 3 252850232491740066:=by
  refine ⟨519,?_,by decide,case33_3_11,case33_3_12⟩
  exact projected_short 519 519 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case34_3:=pref 34 3 50 45 13 252664669567144907
private theorem case34_3_1:Covers case34_3 1 3 25 5:=
  checked 11 11966876668809349 rfl (by decide) (by unfold Allows; decide)
private theorem case34_3_2:Covers case34_3 26 3 50 5:=
  checked 187 998977574532561 rfl (by decide) (by unfold Allows; decide)
private theorem case34_3_3:Covers case34_3 1 3 50 5:=
  byTotal 25 case34_3_1 case34_3_2
private theorem case34_3_4:Covers case34_3 1 6 50 8:=
  checked 145 5534475272680442 rfl (by decide) (by unfold Allows; decide)
private theorem case34_3_5:Covers case34_3 1 3 50 8:=
  byIndex 5 case34_3_3 case34_3_4
private theorem case34_3_6:Covers case34_3 1 9 50 13:=
  checked 202 13528391862295047 rfl (by decide) (by unfold Allows; decide)
private theorem case34_3_7:Covers case34_3 1 3 50 13:=
  byIndex 8 case34_3_5 case34_3_6
private theorem case34_3_8:Covers case34_3 1 14 50 24:=
  checked 243 41860423391126976 rfl (by decide) (by unfold Allows; decide)
private theorem case34_3_9:Covers case34_3 1 3 50 24:=
  byIndex 13 case34_3_7 case34_3_8
private theorem case34_3_10:Covers case34_3 1 25 50 45:=
  checked 277 113997314742966722 rfl (by decide) (by unfold Allows; decide)
private theorem case34_3_11:Covers case34_3 1 3 50 45:=
  byIndex 24 case34_3_9 case34_3_10
private theorem case34_3_12:LowCovers case34_3 1 2 50 45:=
  checkedLow 6469841891626413 rfl (by unfold Allows; decide)
theorem prefix_34_3:Priced 34 3 252664669567144907:=by
  refine ⟨537,?_,by decide,case34_3_11,case34_3_12⟩
  exact projected_short 537 537 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case35_3:=pref 35 3 44 43 13 252479101237430808
private theorem case35_3_1:Covers case35_3 1 3 22 5:=
  checked 11 10510237987978737 rfl (by decide) (by unfold Allows; decide)
private theorem case35_3_2:Covers case35_3 23 3 44 5:=
  checked 185 887008686751794 rfl (by decide) (by unfold Allows; decide)
private theorem case35_3_3:Covers case35_3 1 3 44 5:=
  byTotal 22 case35_3_1 case35_3_2
private theorem case35_3_4:Covers case35_3 1 6 44 8:=
  checked 155 4526664658041779 rfl (by decide) (by unfold Allows; decide)
private theorem case35_3_5:Covers case35_3 1 3 44 8:=
  byIndex 5 case35_3_3 case35_3_4
private theorem case35_3_6:Covers case35_3 1 9 44 13:=
  checked 209 11436003566667802 rfl (by decide) (by unfold Allows; decide)
private theorem case35_3_7:Covers case35_3 1 3 44 13:=
  byIndex 8 case35_3_5 case35_3_6
private theorem case35_3_8:Covers case35_3 1 14 44 23:=
  checked 248 29113220119195375 rfl (by decide) (by unfold Allows; decide)
private theorem case35_3_9:Covers case35_3 1 3 44 23:=
  byIndex 13 case35_3_7 case35_3_8
private theorem case35_3_10:Covers case35_3 1 24 44 43:=
  checked 278 89902847656389655 rfl (by decide) (by unfold Allows; decide)
private theorem case35_3_11:Covers case35_3 1 3 44 43:=
  byIndex 23 case35_3_9 case35_3_10
private theorem case35_3_12:LowCovers case35_3 1 2 44 43:=
  checkedLow 4841224291958304 rfl (by unfold Allows; decide)
theorem prefix_35_3:Priced 35 3 252479101237430808:=by
  refine ⟨560,?_,by decide,case35_3_11,case35_3_12⟩
  exact projected_short 560 560 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case36_3:=pref 36 3 36 40 12 252293527179973888
private theorem case36_3_1:Covers case36_3 1 3 36 5:=
  checked 19 8633771653906638 rfl (by decide) (by unfold Allows; decide)
private theorem case36_3_2:Covers case36_3 1 6 36 7:=
  checked 165 3148578412083758 rfl (by decide) (by unfold Allows; decide)
private theorem case36_3_3:Covers case36_3 1 3 36 7:=
  byIndex 5 case36_3_1 case36_3_2
private theorem case36_3_4:Covers case36_3 1 8 36 12:=
  checked 202 9177334903238548 rfl (by decide) (by unfold Allows; decide)
private theorem case36_3_5:Covers case36_3 1 3 36 12:=
  byIndex 7 case36_3_3 case36_3_4
private theorem case36_3_6:Covers case36_3 1 13 36 21:=
  checked 247 22338237452905396 rfl (by decide) (by unfold Allows; decide)
private theorem case36_3_7:Covers case36_3 1 3 36 21:=
  byIndex 12 case36_3_5 case36_3_6
private theorem case36_3_8:Covers case36_3 1 22 36 40:=
  checked 277 70272253785511842 rfl (by decide) (by unfold Allows; decide)
private theorem case36_3_9:Covers case36_3 1 3 36 40:=
  byIndex 21 case36_3_7 case36_3_8
private theorem case36_3_10:LowCovers case36_3 1 2 36 40:=
  checkedLow 3738237236781700 rfl (by unfold Allows; decide)
theorem prefix_36_3:Priced 36 3 252293527179973888:=by
  refine ⟨587,?_,by decide,case36_3_9,case36_3_10⟩
  exact projected_short 552 552 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case37_3:=pref 37 3 30 38 11 252107947062798849
private theorem case37_3_1:Covers case37_3 1 3 30 7:=
  checked 38 12692355264909946 rfl (by decide) (by unfold Allows; decide)
private theorem case37_3_2:Covers case37_3 1 8 30 11:=
  checked 210 4676973824715058 rfl (by decide) (by unfold Allows; decide)
private theorem case37_3_3:Covers case37_3 1 3 30 11:=
  byIndex 7 case37_3_1 case37_3_2
private theorem case37_3_4:Covers case37_3 1 12 30 20:=
  checked 246 14604561266476769 rfl (by decide) (by unfold Allows; decide)
private theorem case37_3_5:Covers case37_3 1 3 30 20:=
  byIndex 11 case37_3_3 case37_3_4
private theorem case37_3_6:Covers case37_3 1 21 30 38:=
  checked 277 59414599360759421 rfl (by decide) (by unfold Allows; decide)
private theorem case37_3_7:Covers case37_3 1 3 30 38:=
  byIndex 20 case37_3_5 case37_3_6
private theorem case37_3_8:LowCovers case37_3 1 2 30 38:=
  checkedLow 3199451908001700 rfl (by unfold Allows; decide)
theorem prefix_37_3:Priced 37 3 252107947062798849:=by
  refine ⟨613,?_,by decide,case37_3_7,case37_3_8⟩
  exact projected_short 536 536 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case38_3:=pref 38 3 24 37 11 251922360544578975
private theorem case38_3_1:Covers case38_3 1 3 24 11:=
  checked 57 15436941037341775 rfl (by decide) (by unfold Allows; decide)
private theorem case38_3_2:Covers case38_3 1 12 24 20:=
  checked 251 11224390179722535 rfl (by decide) (by unfold Allows; decide)
private theorem case38_3_3:Covers case38_3 1 3 24 20:=
  byIndex 11 case38_3_1 case38_3_2
private theorem case38_3_4:Covers case38_3 1 21 24 37:=
  checked 280 53561895232966367 rfl (by decide) (by unfold Allows; decide)
private theorem case38_3_5:Covers case38_3 1 3 24 37:=
  byIndex 20 case38_3_3 case38_3_4
private theorem case38_3_6:LowCovers case38_3 1 2 24 37:=
  checkedLow 2950642594421286 rfl (by unfold Allows; decide)
theorem prefix_38_3:Priced 38 3 251922360544578975:=by
  refine ⟨639,?_,by decide,case38_3_5,case38_3_6⟩
  exact projected_short 521 521 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case39_3:=pref 39 3 18 35 10 251736767274636135
private theorem case39_3_1:Covers case39_3 1 3 18 11:=
  checked 77 8374036149669693 rfl (by decide) (by unfold Allows; decide)
private theorem case39_3_2:Covers case39_3 1 12 18 19:=
  checked 256 8928308483759702 rfl (by decide) (by unfold Allows; decide)
private theorem case39_3_3:Covers case39_3 1 3 18 19:=
  byIndex 11 case39_3_1 case39_3_2
private theorem case39_3_4:Covers case39_3 1 20 18 35:=
  checked 281 44432673206224953 rfl (by decide) (by unfold Allows; decide)
private theorem case39_3_5:Covers case39_3 1 3 18 35:=
  byIndex 19 case39_3_3 case39_3_4
private theorem case39_3_6:LowCovers case39_3 1 2 18 35:=
  checkedLow 2492381585448956 rfl (by unfold Allows; decide)
theorem prefix_39_3:Priced 39 3 251736767274636135:=by
  refine ⟨665,?_,by decide,case39_3_5,case39_3_6⟩
  exact projected_short 506 506 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case25_4:=pref 25 4 85 50 16 241321863026641844
private theorem case25_4_1:Covers case25_4 1 3 22 5:=
  checked 11 10510131063374104 rfl (by decide) (by unfold Allows; decide)
private theorem case25_4_2:Covers case25_4 23 3 43 5:=
  checked 144 1126362640695225 rfl (by decide) (by unfold Allows; decide)
private theorem case25_4_3:Covers case25_4 1 3 43 5:=
  byTotal 22 case25_4_1 case25_4_2
private theorem case25_4_4:Covers case25_4 44 3 85 5:=
  checked 207 1518872053571589 rfl (by decide) (by unfold Allows; decide)
private theorem case25_4_5:Covers case25_4 1 3 85 5:=
  byTotal 43 case25_4_3 case25_4_4
private theorem case25_4_6:Covers case25_4 1 6 85 8:=
  checked 105 13237453167870539 rfl (by decide) (by unfold Allows; decide)
private theorem case25_4_7:Covers case25_4 1 3 85 8:=
  byIndex 5 case25_4_5 case25_4_6
private theorem case25_4_8:Covers case25_4 1 9 85 14:=
  checked 175 28189270046429798 rfl (by decide) (by unfold Allows; decide)
private theorem case25_4_9:Covers case25_4 1 3 85 14:=
  byIndex 8 case25_4_7 case25_4_8
private theorem case25_4_10:Covers case25_4 1 15 43 26:=
  checked 232 40711344904949396 rfl (by decide) (by unfold Allows; decide)
private theorem case25_4_11:Covers case25_4 44 15 85 26:=
  checked 264 68923729151203568 rfl (by decide) (by unfold Allows; decide)
private theorem case25_4_12:Covers case25_4 1 15 85 26:=
  byTotal 43 case25_4_10 case25_4_11
private theorem case25_4_13:Covers case25_4 1 3 85 26:=
  byIndex 14 case25_4_9 case25_4_12
private theorem case25_4_14:Covers case25_4 1 27 43 38:=
  checked 271 76369085234830640 rfl (by decide) (by unfold Allows; decide)
private theorem case25_4_15:Covers case25_4 1 39 43 50:=
  checked 286 150422365124625586 rfl (by decide) (by unfold Allows; decide)
private theorem case25_4_16:Covers case25_4 1 27 43 50:=
  byIndex 38 case25_4_14 case25_4_15
private theorem case25_4_17:Covers case25_4 44 27 64 38:=
  checked 283 107155098659052999 rfl (by decide) (by unfold Allows; decide)
private theorem case25_4_18:Covers case25_4 65 27 85 32:=
  checked 287 97270554216769143 rfl (by decide) (by unfold Allows; decide)
private theorem case25_4_19:Covers case25_4 65 33 85 38:=
  checked 291 137315861880566057 rfl (by decide) (by unfold Allows; decide)
private theorem case25_4_20:Covers case25_4 65 27 85 38:=
  byIndex 32 case25_4_18 case25_4_19
private theorem case25_4_21:Covers case25_4 44 27 85 38:=
  byTotal 64 case25_4_17 case25_4_20
private theorem case25_4_22:Covers case25_4 44 39 64 50:=
  checked 292 183466776778168378 rfl (by decide) (by unfold Allows; decide)
private theorem case25_4_23:Covers case25_4 65 39 85 44:=
  checked 294 184307071284477290 rfl (by decide) (by unfold Allows; decide)
private theorem case25_4_24:Covers case25_4 65 45 75 50:=
  checked 297 210090756987915739 rfl (by decide) (by unfold Allows; decide)
private theorem case25_4_25:Covers case25_4 76 45 85 47:=
  checked 298 208132545670739144 rfl (by decide) (by unfold Allows; decide)
private theorem case25_4_26:Covers case25_4 76 48 80 50:=
  checked 299 222104047882640101 rfl (by decide) (by unfold Allows; decide)
private theorem case25_4_27:Covers case25_4 81 48 83 49:=
  checked 299 227188660961212930 rfl (by decide) (by unfold Allows; decide)
private theorem case25_4_28:Covers case25_4 84 48 85 48:=
  checked 299 229389080973437251 rfl (by decide) (by unfold Allows; decide)
private theorem case25_4_29:Covers case25_4 84 49 85 49:=
  checked 300 231673909903147821 rfl (by decide) (by unfold Allows; decide)
private theorem case25_4_30:Covers case25_4 84 48 85 49:=
  byIndex 48 case25_4_28 case25_4_29
private theorem case25_4_31:Covers case25_4 81 48 85 49:=
  byTotal 83 case25_4_27 case25_4_30
private theorem case25_4_32:Covers case25_4 81 50 85 50:=
  checked 300 234859908070358496 rfl (by decide) (by unfold Allows; decide)
private theorem case25_4_33:Covers case25_4 81 48 85 50:=
  byIndex 49 case25_4_31 case25_4_32
private theorem case25_4_34:Covers case25_4 76 48 85 50:=
  byTotal 80 case25_4_26 case25_4_33
private theorem case25_4_35:Covers case25_4 76 45 85 50:=
  byIndex 47 case25_4_25 case25_4_34
private theorem case25_4_36:Covers case25_4 65 45 85 50:=
  byTotal 75 case25_4_24 case25_4_35
private theorem case25_4_37:Covers case25_4 65 39 85 50:=
  byIndex 44 case25_4_23 case25_4_36
private theorem case25_4_38:Covers case25_4 44 39 85 50:=
  byTotal 64 case25_4_22 case25_4_37
private theorem case25_4_39:Covers case25_4 44 27 85 50:=
  byIndex 38 case25_4_21 case25_4_38
private theorem case25_4_40:Covers case25_4 1 27 85 50:=
  byTotal 43 case25_4_16 case25_4_39
private theorem case25_4_41:Covers case25_4 1 3 85 50:=
  byIndex 26 case25_4_13 case25_4_40
private theorem case25_4_42:LowCovers case25_4 1 2 85 26:=
  checkedLow 5352852137614832 rfl (by unfold Allows; decide)
private theorem case25_4_43:LowCovers case25_4 1 27 85 50:=
  checkedLow 17344155049165040 rfl (by unfold Allows; decide)
private theorem case25_4_44:LowCovers case25_4 1 2 85 50:=
  lowIndex 26 case25_4_42 case25_4_43
theorem prefix_25_4:Priced 25 4 241321863026641844:=by
  refine ⟨468,?_,by decide,case25_4_41,case25_4_44⟩
  exact projected_short 468 468 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case26_4:=pref 26 4 81 49 15 240614690327257517
private theorem case26_4_1:Covers case26_4 1 3 21 5:=
  checked 11 10024585022465789 rfl (by decide) (by unfold Allows; decide)
private theorem case26_4_2:Covers case26_4 22 3 41 5:=
  checked 148 1042012567102190 rfl (by decide) (by unfold Allows; decide)
private theorem case26_4_3:Covers case26_4 1 3 41 5:=
  byTotal 21 case26_4_1 case26_4_2
private theorem case26_4_4:Covers case26_4 42 3 81 5:=
  checked 208 1439016119875019 rfl (by decide) (by unfold Allows; decide)
private theorem case26_4_5:Covers case26_4 1 3 81 5:=
  byTotal 41 case26_4_3 case26_4_4
private theorem case26_4_6:Covers case26_4 1 6 81 8:=
  checked 115 11447877538040360 rfl (by decide) (by unfold Allows; decide)
private theorem case26_4_7:Covers case26_4 1 3 81 8:=
  byIndex 5 case26_4_5 case26_4_6
private theorem case26_4_8:Covers case26_4 1 9 81 14:=
  checked 182 25734162633775512 rfl (by decide) (by unfold Allows; decide)
private theorem case26_4_9:Covers case26_4 1 3 81 14:=
  byIndex 8 case26_4_7 case26_4_8
private theorem case26_4_10:Covers case26_4 1 15 41 26:=
  checked 236 37974721812818617 rfl (by decide) (by unfold Allows; decide)
private theorem case26_4_11:Covers case26_4 42 15 81 26:=
  checked 266 65014250335915853 rfl (by decide) (by unfold Allows; decide)
private theorem case26_4_12:Covers case26_4 1 15 81 26:=
  byTotal 41 case26_4_10 case26_4_11
private theorem case26_4_13:Covers case26_4 1 3 81 26:=
  byIndex 14 case26_4_9 case26_4_12
private theorem case26_4_14:Covers case26_4 1 27 41 38:=
  checked 273 71839043288160610 rfl (by decide) (by unfold Allows; decide)
private theorem case26_4_15:Covers case26_4 1 39 41 49:=
  checked 288 133465299022607525 rfl (by decide) (by unfold Allows; decide)
private theorem case26_4_16:Covers case26_4 1 27 41 49:=
  byIndex 38 case26_4_14 case26_4_15
private theorem case26_4_17:Covers case26_4 42 27 61 38:=
  checked 284 101353449008111062 rfl (by decide) (by unfold Allows; decide)
private theorem case26_4_18:Covers case26_4 62 27 81 38:=
  checked 288 132066964169691186 rfl (by decide) (by unfold Allows; decide)
private theorem case26_4_19:Covers case26_4 42 27 81 38:=
  byTotal 61 case26_4_17 case26_4_18
private theorem case26_4_20:Covers case26_4 42 39 61 49:=
  checked 293 161396834147388501 rfl (by decide) (by unfold Allows; decide)
private theorem case26_4_21:Covers case26_4 62 39 81 44:=
  checked 295 174361879998632997 rfl (by decide) (by unfold Allows; decide)
private theorem case26_4_22:Covers case26_4 62 45 81 49:=
  checked 298 209340965604814389 rfl (by decide) (by unfold Allows; decide)
private theorem case26_4_23:Covers case26_4 62 39 81 49:=
  byIndex 44 case26_4_21 case26_4_22
private theorem case26_4_24:Covers case26_4 42 39 81 49:=
  byTotal 61 case26_4_20 case26_4_23
private theorem case26_4_25:Covers case26_4 42 27 81 49:=
  byIndex 38 case26_4_19 case26_4_24
private theorem case26_4_26:Covers case26_4 1 27 81 49:=
  byTotal 41 case26_4_16 case26_4_25
private theorem case26_4_27:Covers case26_4 1 3 81 49:=
  byIndex 26 case26_4_13 case26_4_26
private theorem case26_4_28:LowCovers case26_4 1 2 81 25:=
  checkedLow 4690906097738632 rfl (by unfold Allows; decide)
private theorem case26_4_29:LowCovers case26_4 1 26 81 49:=
  checkedLow 15677752207775848 rfl (by unfold Allows; decide)
private theorem case26_4_30:LowCovers case26_4 1 2 81 49:=
  lowIndex 25 case26_4_28 case26_4_29
theorem prefix_26_4:Priced 26 4 240614690327257517:=by
  refine ⟨477,?_,by decide,case26_4_27,case26_4_30⟩
  exact projected_short 477 477 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case27_4:=pref 27 4 76 48 15 239907514467094295
private theorem case27_4_1:Covers case27_4 1 3 19 5:=
  checked 11 9053535376153936 rfl (by decide) (by unfold Allows; decide)
private theorem case27_4_2:Covers case27_4 20 3 38 5:=
  checked 147 971402595424869 rfl (by decide) (by unfold Allows; decide)
private theorem case27_4_3:Covers case27_4 1 3 38 5:=
  byTotal 19 case27_4_1 case27_4_2
private theorem case27_4_4:Covers case27_4 39 3 76 5:=
  checked 208 1349128346498485 rfl (by decide) (by unfold Allows; decide)
private theorem case27_4_5:Covers case27_4 1 3 76 5:=
  byTotal 38 case27_4_3 case27_4_4
private theorem case27_4_6:Covers case27_4 1 6 76 8:=
  checked 125 9824621220347016 rfl (by decide) (by unfold Allows; decide)
private theorem case27_4_7:Covers case27_4 1 3 76 8:=
  byIndex 5 case27_4_5 case27_4_6
private theorem case27_4_8:Covers case27_4 1 9 76 14:=
  checked 188 23297516981548164 rfl (by decide) (by unfold Allows; decide)
private theorem case27_4_9:Covers case27_4 1 3 76 14:=
  byIndex 8 case27_4_7 case27_4_8
private theorem case27_4_10:Covers case27_4 1 15 76 25:=
  checked 240 66599815567912815 rfl (by decide) (by unfold Allows; decide)
private theorem case27_4_11:Covers case27_4 1 3 76 25:=
  byIndex 14 case27_4_9 case27_4_10
private theorem case27_4_12:Covers case27_4 1 26 38 37:=
  checked 274 66278885035373603 rfl (by decide) (by unfold Allows; decide)
private theorem case27_4_13:Covers case27_4 1 38 38 48:=
  checked 288 124377989262059058 rfl (by decide) (by unfold Allows; decide)
private theorem case27_4_14:Covers case27_4 1 26 38 48:=
  byIndex 37 case27_4_12 case27_4_13
private theorem case27_4_15:Covers case27_4 39 26 76 37:=
  checked 284 123340437921435904 rfl (by decide) (by unfold Allows; decide)
private theorem case27_4_16:Covers case27_4 39 38 57 48:=
  checked 294 143097241026752527 rfl (by decide) (by unfold Allows; decide)
private theorem case27_4_17:Covers case27_4 58 38 76 48:=
  checked 296 188874645925555775 rfl (by decide) (by unfold Allows; decide)
private theorem case27_4_18:Covers case27_4 39 38 76 48:=
  byTotal 57 case27_4_16 case27_4_17
private theorem case27_4_19:Covers case27_4 39 26 76 48:=
  byIndex 37 case27_4_15 case27_4_18
private theorem case27_4_20:Covers case27_4 1 26 76 48:=
  byTotal 38 case27_4_14 case27_4_19
private theorem case27_4_21:Covers case27_4 1 3 76 48:=
  byIndex 25 case27_4_11 case27_4_20
private theorem case27_4_22:LowCovers case27_4 1 2 76 25:=
  checkedLow 4351222621869287 rfl (by unfold Allows; decide)
private theorem case27_4_23:LowCovers case27_4 1 26 76 48:=
  checkedLow 13842269254213308 rfl (by unfold Allows; decide)
private theorem case27_4_24:LowCovers case27_4 1 2 76 48:=
  lowIndex 25 case27_4_22 case27_4_23
theorem prefix_27_4:Priced 27 4 239907514467094295:=by
  refine ⟨487,?_,by decide,case27_4_21,case27_4_24⟩
  exact projected_short 487 487 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case28_4:=pref 28 4 72 47 15 239200335198339631
private theorem case28_4_1:Covers case28_4 1 3 18 5:=
  checked 11 8567989335245621 rfl (by decide) (by unfold Allows; decide)
private theorem case28_4_2:Covers case28_4 19 3 36 5:=
  checked 151 893114315751645 rfl (by decide) (by unfold Allows; decide)
private theorem case28_4_3:Covers case28_4 1 3 36 5:=
  byTotal 18 case28_4_1 case28_4_2
private theorem case28_4_4:Covers case28_4 37 3 72 5:=
  checked 209 1270547053093182 rfl (by decide) (by unfold Allows; decide)
private theorem case28_4_5:Covers case28_4 1 3 72 5:=
  byTotal 36 case28_4_3 case28_4_4
private theorem case28_4_6:Covers case28_4 1 6 72 8:=
  checked 135 8569926219134333 rfl (by decide) (by unfold Allows; decide)
private theorem case28_4_7:Covers case28_4 1 3 72 8:=
  byIndex 5 case28_4_5 case28_4_6
private theorem case28_4_8:Covers case28_4 1 9 72 14:=
  checked 195 21194673170323987 rfl (by decide) (by unfold Allows; decide)
private theorem case28_4_9:Covers case28_4 1 3 72 14:=
  byIndex 8 case28_4_7 case28_4_8
private theorem case28_4_10:Covers case28_4 1 15 72 25:=
  checked 244 61829375311786685 rfl (by decide) (by unfold Allows; decide)
private theorem case28_4_11:Covers case28_4 1 3 72 25:=
  byIndex 14 case28_4_9 case28_4_10
private theorem case28_4_12:Covers case28_4 1 26 36 47:=
  checked 276 127514651585181466 rfl (by decide) (by unfold Allows; decide)
private theorem case28_4_13:Covers case28_4 37 26 72 36:=
  checked 286 113414058452357334 rfl (by decide) (by unfold Allows; decide)
private theorem case28_4_14:Covers case28_4 37 37 72 47:=
  checked 294 177057082984901184 rfl (by decide) (by unfold Allows; decide)
private theorem case28_4_15:Covers case28_4 37 26 72 47:=
  byIndex 36 case28_4_13 case28_4_14
private theorem case28_4_16:Covers case28_4 1 26 72 47:=
  byTotal 36 case28_4_12 case28_4_15
private theorem case28_4_17:Covers case28_4 1 3 72 47:=
  byIndex 25 case28_4_11 case28_4_16
private theorem case28_4_18:LowCovers case28_4 1 2 72 24:=
  checkedLow 3774044438510520 rfl (by unfold Allows; decide)
private theorem case28_4_19:LowCovers case28_4 1 25 72 47:=
  checkedLow 12373221798210648 rfl (by unfold Allows; decide)
private theorem case28_4_20:LowCovers case28_4 1 2 72 47:=
  lowIndex 24 case28_4_18 case28_4_19
theorem prefix_28_4:Priced 28 4 239200335198339631:=by
  refine ⟨497,?_,by decide,case28_4_17,case28_4_20⟩
  exact projected_short 497 497 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case29_4:=pref 29 4 66 45 14 238493152263829562
private theorem case29_4_1:Covers case29_4 1 3 33 5:=
  checked 11 15850500980793905 rfl (by decide) (by unfold Allows; decide)
private theorem case29_4_2:Covers case29_4 34 3 66 5:=
  checked 209 1163300310038776 rfl (by decide) (by unfold Allows; decide)
private theorem case29_4_3:Covers case29_4 1 3 66 5:=
  byTotal 33 case29_4_1 case29_4_2
private theorem case29_4_4:Covers case29_4 1 6 66 8:=
  checked 145 7272684909298216 rfl (by decide) (by unfold Allows; decide)
private theorem case29_4_5:Covers case29_4 1 3 66 8:=
  byIndex 5 case29_4_3 case29_4_4
private theorem case29_4_6:Covers case29_4 1 9 66 13:=
  checked 202 17754753648738184 rfl (by decide) (by unfold Allows; decide)
private theorem case29_4_7:Covers case29_4 1 3 66 13:=
  byIndex 8 case29_4_5 case29_4_6
private theorem case29_4_8:Covers case29_4 1 14 66 24:=
  checked 243 55311367039725412 rfl (by decide) (by unfold Allows; decide)
private theorem case29_4_9:Covers case29_4 1 3 66 24:=
  byIndex 13 case29_4_7 case29_4_8
private theorem case29_4_10:Covers case29_4 1 25 33 45:=
  checked 277 105408479068559051 rfl (by decide) (by unfold Allows; decide)
private theorem case29_4_11:Covers case29_4 34 25 66 35:=
  checked 286 90452623587374788 rfl (by decide) (by unfold Allows; decide)
private theorem case29_4_12:Covers case29_4 34 36 66 45:=
  checked 295 142458002530318066 rfl (by decide) (by unfold Allows; decide)
private theorem case29_4_13:Covers case29_4 34 25 66 45:=
  byIndex 35 case29_4_11 case29_4_12
private theorem case29_4_14:Covers case29_4 1 25 66 45:=
  byTotal 33 case29_4_10 case29_4_13
private theorem case29_4_15:Covers case29_4 1 3 66 45:=
  byIndex 24 case29_4_9 case29_4_14
private theorem case29_4_16:LowCovers case29_4 1 2 66 45:=
  checkedLow 10161194832791997 rfl (by unfold Allows; decide)
theorem prefix_29_4:Priced 29 4 238493152263829562:=by
  refine ⟨510,?_,by decide,case29_4_15,case29_4_16⟩
  exact projected_short 510 510 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case30_4:=pref 30 4 61 44 14 237785965397048706
private theorem case30_4_1:Covers case30_4 1 3 31 5:=
  checked 11 14879451334482052 rfl (by decide) (by unfold Allows; decide)
private theorem case30_4_2:Covers case30_4 32 3 61 5:=
  checked 211 1062851343547591 rfl (by decide) (by unfold Allows; decide)
private theorem case30_4_3:Covers case30_4 1 3 61 5:=
  byTotal 31 case30_4_1 case30_4_2
private theorem case30_4_4:Covers case30_4 1 6 61 8:=
  checked 155 6252613294319354 rfl (by decide) (by unfold Allows; decide)
private theorem case30_4_5:Covers case30_4 1 3 61 8:=
  byIndex 5 case30_4_3 case30_4_4
private theorem case30_4_6:Covers case30_4 1 9 61 13:=
  checked 209 15789755595467266 rfl (by decide) (by unfold Allows; decide)
private theorem case30_4_7:Covers case30_4 1 3 61 13:=
  byIndex 8 case30_4_5 case30_4_6
private theorem case30_4_8:Covers case30_4 1 14 61 23:=
  checked 248 40498616146660633 rfl (by decide) (by unfold Allows; decide)
private theorem case30_4_9:Covers case30_4 1 3 61 23:=
  byIndex 13 case30_4_7 case30_4_8
private theorem case30_4_10:Covers case30_4 1 24 31 44:=
  checked 278 101934703291116888 rfl (by decide) (by unfold Allows; decide)
private theorem case30_4_11:Covers case30_4 32 24 61 34:=
  checked 286 81641418079541196 rfl (by decide) (by unfold Allows; decide)
private theorem case30_4_12:Covers case30_4 32 35 61 44:=
  checked 295 128959690224367871 rfl (by decide) (by unfold Allows; decide)
private theorem case30_4_13:Covers case30_4 32 24 61 44:=
  byIndex 34 case30_4_11 case30_4_12
private theorem case30_4_14:Covers case30_4 1 24 61 44:=
  byTotal 31 case30_4_10 case30_4_13
private theorem case30_4_15:Covers case30_4 1 3 61 44:=
  byIndex 23 case30_4_9 case30_4_14
private theorem case30_4_16:LowCovers case30_4 1 2 61 44:=
  checkedLow 8710591064440265 rfl (by unfold Allows; decide)
theorem prefix_30_4:Priced 30 4 237785965397048706:=by
  refine ⟨524,?_,by decide,case30_4_15,case30_4_16⟩
  exact projected_short 524 524 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case31_4:=pref 31 4 56 42 13 237078774322130268
private theorem case31_4_1:Covers case31_4 1 3 56 5:=
  checked 19 13474812574370180 rfl (by decide) (by unfold Allows; decide)
private theorem case31_4_2:Covers case31_4 1 6 56 7:=
  checked 165 4887158867526125 rfl (by decide) (by unfold Allows; decide)
private theorem case31_4_3:Covers case31_4 1 3 56 7:=
  byIndex 5 case31_4_1 case31_4_2
private theorem case31_4_4:Covers case31_4 1 8 56 12:=
  checked 202 14251565303257797 rfl (by decide) (by unfold Allows; decide)
private theorem case31_4_5:Covers case31_4 1 3 56 12:=
  byIndex 7 case31_4_3 case31_4_4
private theorem case31_4_6:Covers case31_4 1 13 56 22:=
  checked 247 36154709098632745 rfl (by decide) (by unfold Allows; decide)
private theorem case31_4_7:Covers case31_4 1 3 56 22:=
  byIndex 12 case31_4_5 case31_4_6
private theorem case31_4_8:Covers case31_4 1 23 56 42:=
  checked 278 111128309632834574 rfl (by decide) (by unfold Allows; decide)
private theorem case31_4_9:Covers case31_4 1 3 56 42:=
  byIndex 22 case31_4_7 case31_4_8
private theorem case31_4_10:LowCovers case31_4 1 2 56 42:=
  checkedLow 7113808893302853 rfl (by unfold Allows; decide)
theorem prefix_31_4:Priced 31 4 237078774322130268:=by
  refine ⟨540,?_,by decide,case31_4_9,case31_4_10⟩
  exact projected_short 540 540 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case32_4:=pref 32 4 50 41 13 236371578753856032
private theorem case32_4_1:Covers case32_4 1 3 50 5:=
  checked 38 5462217553999911 rfl (by decide) (by unfold Allows; decide)
private theorem case32_4_2:Covers case32_4 1 6 50 7:=
  checked 175 4089056622745023 rfl (by decide) (by unfold Allows; decide)
private theorem case32_4_3:Covers case32_4 1 3 50 7:=
  byIndex 5 case32_4_1 case32_4_2
private theorem case32_4_4:Covers case32_4 1 8 50 12:=
  checked 210 12170830187146979 rfl (by decide) (by unfold Allows; decide)
private theorem case32_4_5:Covers case32_4 1 3 50 12:=
  byIndex 7 case32_4_3 case32_4_4
private theorem case32_4_6:Covers case32_4 1 13 50 22:=
  checked 252 31443734488300757 rfl (by decide) (by unfold Allows; decide)
private theorem case32_4_7:Covers case32_4 1 3 50 22:=
  byIndex 12 case32_4_5 case32_4_6
private theorem case32_4_8:Covers case32_4 1 23 50 41:=
  checked 281 95690710435818125 rfl (by decide) (by unfold Allows; decide)
private theorem case32_4_9:Covers case32_4 1 3 50 41:=
  byIndex 22 case32_4_7 case32_4_8
private theorem case32_4_10:LowCovers case32_4 1 2 50 41:=
  checkedLow 5721435254543365 rfl (by unfold Allows; decide)
theorem prefix_32_4:Priced 32 4 236371578753856032:=by
  refine ⟨559,?_,by decide,case32_4_9,case32_4_10⟩
  exact projected_short 559 559 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case33_4:=pref 33 4 43 39 12 235664378397656369
private theorem case33_4_1:Covers case33_4 1 3 43 7:=
  checked 57 11692050081810643 rfl (by decide) (by unfold Allows; decide)
private theorem case33_4_2:Covers case33_4 1 8 43 12:=
  checked 218 10015688160827384 rfl (by decide) (by unfold Allows; decide)
private theorem case33_4_3:Covers case33_4 1 3 43 12:=
  byIndex 7 case33_4_1 case33_4_2
private theorem case33_4_4:Covers case33_4 1 13 43 21:=
  checked 256 25625214735961453 rfl (by decide) (by unfold Allows; decide)
private theorem case33_4_5:Covers case33_4 1 3 43 21:=
  byIndex 12 case33_4_3 case33_4_4
private theorem case33_4_6:Covers case33_4 1 22 43 39:=
  checked 282 70598540427103986 rfl (by decide) (by unfold Allows; decide)
private theorem case33_4_7:Covers case33_4 1 3 43 39:=
  byIndex 21 case33_4_5 case33_4_6
private theorem case33_4_8:LowCovers case33_4 1 2 43 39:=
  checkedLow 4129512985218093 rfl (by unfold Allows; decide)
theorem prefix_33_4:Priced 33 4 235664378397656369:=by
  refine ⟨583,?_,by decide,case33_4_7,case33_4_8⟩
  exact projected_short 583 583 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case34_4:=pref 34 4 36 36 11 234957172949610231
private theorem case34_4_1:Covers case34_4 1 3 36 11:=
  checked 77 16648620591363989 rfl (by decide) (by unfold Allows; decide)
private theorem case34_4_2:Covers case34_4 1 12 36 19:=
  checked 256 16225051106418393 rfl (by decide) (by unfold Allows; decide)
private theorem case34_4_3:Covers case34_4 1 3 36 19:=
  byIndex 11 case34_4_1 case34_4_2
private theorem case34_4_4:Covers case34_4 1 20 36 36:=
  checked 281 49876843548581188 rfl (by decide) (by unfold Allows; decide)
private theorem case34_4_5:Covers case34_4 1 3 36 36:=
  byIndex 19 case34_4_3 case34_4_4
private theorem case34_4_6:LowCovers case34_4 1 2 36 36:=
  checkedLow 2715073092465750 rfl (by unfold Allows; decide)
theorem prefix_34_4:Priced 34 4 234957172949610231:=by
  refine ⟨615,?_,by decide,case34_4_5,case34_4_6⟩
  exact projected_short 608 608 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case35_4:=pref 35 4 28 34 11 234249962096445153
private theorem case35_4_1:Covers case35_4 1 3 28 10:=
  checked 96 9574698828707154 rfl (by decide) (by unfold Allows; decide)
private theorem case35_4_2:Covers case35_4 1 11 28 18:=
  checked 256 12054126734460253 rfl (by decide) (by unfold Allows; decide)
private theorem case35_4_3:Covers case35_4 1 3 28 18:=
  byIndex 10 case35_4_1 case35_4_2
private theorem case35_4_4:Covers case35_4 1 19 28 34:=
  checked 283 46362817663949269 rfl (by decide) (by unfold Allows; decide)
private theorem case35_4_5:Covers case35_4 1 3 28 34:=
  byIndex 18 case35_4_3 case35_4_4
private theorem case35_4_6:LowCovers case35_4 1 2 28 34:=
  checkedLow 2282206256684770 rfl (by unfold Allows; decide)
theorem prefix_35_4:Priced 35 4 234249962096445153:=by
  refine ⟨651,?_,by decide,case35_4_5,case35_4_6⟩
  exact projected_short 588 588 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case36_4:=pref 36 4 21 32 10 233542745515537253
private theorem case36_4_1:Covers case36_4 1 3 21 17:=
  checked 116 16903599746851832 rfl (by decide) (by unfold Allows; decide)
private theorem case36_4_2:Covers case36_4 1 18 21 32:=
  checked 284 35794216221675822 rfl (by decide) (by unfold Allows; decide)
private theorem case36_4_3:Covers case36_4 1 3 21 32:=
  byIndex 17 case36_4_1 case36_4_2
private theorem case36_4_4:LowCovers case36_4 1 2 21 32:=
  checkedLow 1897956867169680 rfl (by unfold Allows; decide)
theorem prefix_36_4:Priced 36 4 233542745515537253:=by
  refine ⟨688,?_,by decide,case36_4_3,case36_4_4⟩
  exact projected_short 570 570 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case37_4:=pref 37 4 14 30 9 232835522874911234
private theorem case37_4_1:Covers case37_4 1 3 14 16:=
  checked 135 11452274439762416 rfl (by decide) (by unfold Allows; decide)
private theorem case37_4_2:Covers case37_4 1 17 14 30:=
  checked 286 26876600749739837 rfl (by decide) (by unfold Allows; decide)
private theorem case37_4_3:Covers case37_4 1 3 14 30:=
  byIndex 16 case37_4_1 case37_4_2
private theorem case37_4_4:LowCovers case37_4 1 2 14 30:=
  checkedLow 1559430390431400 rfl (by unfold Allows; decide)
theorem prefix_37_4:Priced 37 4 232835522874911234:=by
  refine ⟨724,?_,by decide,case37_4_3,case37_4_4⟩
  exact projected_short 552 552 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case22_5:=pref 22 5 88 47 15 220694927340769782
private theorem case22_5_1:Covers case22_5 1 3 22 5:=
  checked 11 10509727090236027 rfl (by decide) (by unfold Allows; decide)
private theorem case22_5_2:Covers case22_5 23 3 44 5:=
  checked 161 1015329604751340 rfl (by decide) (by unfold Allows; decide)
private theorem case22_5_3:Covers case22_5 1 3 44 5:=
  byTotal 22 case22_5_1 case22_5_2
private theorem case22_5_4:Covers case22_5 45 3 88 5:=
  checked 219 1462285649174706 rfl (by decide) (by unfold Allows; decide)
private theorem case22_5_5:Covers case22_5 1 3 88 5:=
  byTotal 44 case22_5_3 case22_5_4
private theorem case22_5_6:Covers case22_5 1 6 88 8:=
  checked 125 11308662049397008 rfl (by decide) (by unfold Allows; decide)
private theorem case22_5_7:Covers case22_5 1 3 88 8:=
  byIndex 5 case22_5_5 case22_5_6
private theorem case22_5_8:Covers case22_5 1 9 88 14:=
  checked 188 26735398723516196 rfl (by decide) (by unfold Allows; decide)
private theorem case22_5_9:Covers case22_5 1 3 88 14:=
  byIndex 8 case22_5_7 case22_5_8
private theorem case22_5_10:Covers case22_5 1 15 44 25:=
  checked 240 38942801884841005 rfl (by decide) (by unfold Allows; decide)
private theorem case22_5_11:Covers case22_5 45 15 88 25:=
  checked 270 66994814914180148 rfl (by decide) (by unfold Allows; decide)
private theorem case22_5_12:Covers case22_5 1 15 88 25:=
  byTotal 44 case22_5_10 case22_5_11
private theorem case22_5_13:Covers case22_5 1 3 88 25:=
  byIndex 14 case22_5_9 case22_5_12
private theorem case22_5_14:Covers case22_5 1 26 22 36:=
  checked 274 65467304881879702 rfl (by decide) (by unfold Allows; decide)
private theorem case22_5_15:Covers case22_5 1 37 22 47:=
  checked 287 125419911553934675 rfl (by decide) (by unfold Allows; decide)
private theorem case22_5_16:Covers case22_5 1 26 22 47:=
  byIndex 36 case22_5_14 case22_5_15
private theorem case22_5_17:Covers case22_5 23 26 44 36:=
  checked 280 72909833299435694 rfl (by decide) (by unfold Allows; decide)
private theorem case22_5_18:Covers case22_5 23 37 44 47:=
  checked 291 123343695856394590 rfl (by decide) (by unfold Allows; decide)
private theorem case22_5_19:Covers case22_5 23 26 44 47:=
  byIndex 36 case22_5_17 case22_5_18
private theorem case22_5_20:Covers case22_5 1 26 44 47:=
  byTotal 22 case22_5_16 case22_5_19
private theorem case22_5_21:Covers case22_5 45 26 66 36:=
  checked 285 105384757336074712 rfl (by decide) (by unfold Allows; decide)
private theorem case22_5_22:Covers case22_5 45 37 66 47:=
  checked 294 165278083575233775 rfl (by decide) (by unfold Allows; decide)
private theorem case22_5_23:Covers case22_5 45 26 66 47:=
  byIndex 36 case22_5_21 case22_5_22
private theorem case22_5_24:Covers case22_5 67 26 77 36:=
  checked 289 120410984517704137 rfl (by decide) (by unfold Allows; decide)
private theorem case22_5_25:Covers case22_5 78 26 88 31:=
  checked 291 96073645639940799 rfl (by decide) (by unfold Allows; decide)
private theorem case22_5_26:Covers case22_5 78 32 88 36:=
  checked 295 133905193207264370 rfl (by decide) (by unfold Allows; decide)
private theorem case22_5_27:Covers case22_5 78 26 88 36:=
  byIndex 31 case22_5_25 case22_5_26
private theorem case22_5_28:Covers case22_5 67 26 88 36:=
  byTotal 77 case22_5_24 case22_5_27
private theorem case22_5_29:Covers case22_5 67 37 77 42:=
  checked 296 160328779987723699 rfl (by decide) (by unfold Allows; decide)
private theorem case22_5_30:Covers case22_5 67 43 77 47:=
  checked 299 187900052960688415 rfl (by decide) (by unfold Allows; decide)
private theorem case22_5_31:Covers case22_5 67 37 77 47:=
  byIndex 42 case22_5_29 case22_5_30
private theorem case22_5_32:Covers case22_5 78 37 88 39:=
  checked 297 156328604009059529 rfl (by decide) (by unfold Allows; decide)
private theorem case22_5_33:Covers case22_5 78 40 88 42:=
  checked 298 181063562856062654 rfl (by decide) (by unfold Allows; decide)
private theorem case22_5_34:Covers case22_5 78 37 88 42:=
  byIndex 39 case22_5_32 case22_5_33
private theorem case22_5_35:Covers case22_5 78 43 83 45:=
  checked 299 196137832817091552 rfl (by decide) (by unfold Allows; decide)
private theorem case22_5_36:Covers case22_5 78 46 83 47:=
  checked 300 201236192494288284 rfl (by decide) (by unfold Allows; decide)
private theorem case22_5_37:Covers case22_5 78 43 83 47:=
  byIndex 45 case22_5_35 case22_5_36
private theorem case22_5_38:Covers case22_5 84 43 88 44:=
  checked 300 185417671754457191 rfl (by decide) (by unfold Allows; decide)
private theorem case22_5_39:Covers case22_5 84 45 88 45:=
  checked 300 206761010732918540 rfl (by decide) (by unfold Allows; decide)
private theorem case22_5_40:Covers case22_5 84 43 88 45:=
  byIndex 44 case22_5_38 case22_5_39
private theorem case22_5_41:Covers case22_5 84 46 88 47:=
  checked 301 212134196005238439 rfl (by decide) (by unfold Allows; decide)
private theorem case22_5_42:Covers case22_5 84 43 88 47:=
  byIndex 45 case22_5_40 case22_5_41
private theorem case22_5_43:Covers case22_5 78 43 88 47:=
  byTotal 83 case22_5_37 case22_5_42
private theorem case22_5_44:Covers case22_5 78 37 88 47:=
  byIndex 42 case22_5_34 case22_5_43
private theorem case22_5_45:Covers case22_5 67 37 88 47:=
  byTotal 77 case22_5_31 case22_5_44
private theorem case22_5_46:Covers case22_5 67 26 88 47:=
  byIndex 36 case22_5_28 case22_5_45
private theorem case22_5_47:Covers case22_5 45 26 88 47:=
  byTotal 66 case22_5_23 case22_5_46
private theorem case22_5_48:Covers case22_5 1 26 88 47:=
  byTotal 44 case22_5_20 case22_5_47
private theorem case22_5_49:Covers case22_5 1 3 88 47:=
  byIndex 25 case22_5_13 case22_5_48
private theorem case22_5_50:LowCovers case22_5 1 2 88 24:=
  checkedLow 4771336739220360 rfl (by unfold Allows; decide)
private theorem case22_5_51:LowCovers case22_5 1 25 88 47:=
  checkedLow 16409917636894280 rfl (by unfold Allows; decide)
private theorem case22_5_52:LowCovers case22_5 1 2 88 47:=
  lowIndex 24 case22_5_50 case22_5_51
theorem prefix_22_5:Priced 22 5 220694927340769782:=by
  refine ⟨478,?_,by decide,case22_5_49,case22_5_52⟩
  exact projected_short 478 478 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case23_5:=pref 23 5 84 46 15 218963233104325036
private theorem case23_5_1:Covers case23_5 1 3 21 5:=
  checked 11 10024209525699453 rfl (by decide) (by unfold Allows; decide)
private theorem case23_5_2:Covers case23_5 22 3 42 5:=
  checked 165 942968756773875 rfl (by decide) (by unfold Allows; decide)
private theorem case23_5_3:Covers case23_5 1 3 42 5:=
  byTotal 21 case23_5_1 case23_5_2
private theorem case23_5_4:Covers case23_5 43 3 84 5:=
  checked 221 1381221991805144 rfl (by decide) (by unfold Allows; decide)
private theorem case23_5_5:Covers case23_5 1 3 84 5:=
  byTotal 42 case23_5_3 case23_5_4
private theorem case23_5_6:Covers case23_5 1 6 84 8:=
  checked 135 9935615719974879 rfl (by decide) (by unfold Allows; decide)
private theorem case23_5_7:Covers case23_5 1 3 84 8:=
  byIndex 5 case23_5_5 case23_5_6
private theorem case23_5_8:Covers case23_5 1 9 84 13:=
  checked 195 23290901400494882 rfl (by decide) (by unfold Allows; decide)
private theorem case23_5_9:Covers case23_5 1 3 84 13:=
  byIndex 8 case23_5_7 case23_5_8
private theorem case23_5_10:Covers case23_5 1 14 42 24:=
  checked 239 36269275218978028 rfl (by decide) (by unfold Allows; decide)
private theorem case23_5_11:Covers case23_5 43 14 84 24:=
  checked 269 62403827998145487 rfl (by decide) (by unfold Allows; decide)
private theorem case23_5_12:Covers case23_5 1 14 84 24:=
  byTotal 42 case23_5_10 case23_5_11
private theorem case23_5_13:Covers case23_5 1 3 84 24:=
  byIndex 13 case23_5_9 case23_5_12
private theorem case23_5_14:Covers case23_5 1 25 42 35:=
  checked 274 61927400827797759 rfl (by decide) (by unfold Allows; decide)
private theorem case23_5_15:Covers case23_5 1 36 42 46:=
  checked 288 121430595015410261 rfl (by decide) (by unfold Allows; decide)
private theorem case23_5_16:Covers case23_5 1 25 42 46:=
  byIndex 35 case23_5_14 case23_5_15
private theorem case23_5_17:Covers case23_5 43 25 84 35:=
  checked 286 115347797405142590 rfl (by decide) (by unfold Allows; decide)
private theorem case23_5_18:Covers case23_5 43 36 63 46:=
  checked 294 154948138517143170 rfl (by decide) (by unfold Allows; decide)
private theorem case23_5_19:Covers case23_5 64 36 84 41:=
  checked 296 154635318201394240 rfl (by decide) (by unfold Allows; decide)
private theorem case23_5_20:Covers case23_5 64 42 74 46:=
  checked 299 177380502554003096 rfl (by decide) (by unfold Allows; decide)
private theorem case23_5_21:Covers case23_5 75 42 84 46:=
  checked 300 199801499076176184 rfl (by decide) (by unfold Allows; decide)
private theorem case23_5_22:Covers case23_5 64 42 84 46:=
  byTotal 74 case23_5_20 case23_5_21
private theorem case23_5_23:Covers case23_5 64 36 84 46:=
  byIndex 41 case23_5_19 case23_5_22
private theorem case23_5_24:Covers case23_5 43 36 84 46:=
  byTotal 63 case23_5_18 case23_5_23
private theorem case23_5_25:Covers case23_5 43 25 84 46:=
  byIndex 35 case23_5_17 case23_5_24
private theorem case23_5_26:Covers case23_5 1 25 84 46:=
  byTotal 42 case23_5_16 case23_5_25
private theorem case23_5_27:Covers case23_5 1 3 84 46:=
  byIndex 24 case23_5_13 case23_5_26
private theorem case23_5_28:LowCovers case23_5 1 2 84 24:=
  checkedLow 4522013664042900 rfl (by unfold Allows; decide)
private theorem case23_5_29:LowCovers case23_5 1 25 84 46:=
  checkedLow 14855329558387849 rfl (by unfold Allows; decide)
private theorem case23_5_30:LowCovers case23_5 1 2 84 46:=
  lowIndex 24 case23_5_28 case23_5_29
theorem prefix_23_5:Priced 23 5 218963233104325036:=by
  refine ⟨487,?_,by decide,case23_5_27,case23_5_30⟩
  exact projected_short 487 487 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case24_5:=pref 24 5 80 45 15 217231536394430532
private theorem case24_5_1:Covers case24_5 1 3 20 5:=
  checked 11 9538691961162879 rfl (by decide) (by unfold Allows; decide)
private theorem case24_5_2:Covers case24_5 21 3 40 5:=
  checked 169 874204536189271 rfl (by decide) (by unfold Allows; decide)
private theorem case24_5_3:Covers case24_5 1 3 40 5:=
  byTotal 20 case24_5_1 case24_5_2
private theorem case24_5_4:Covers case24_5 41 3 80 5:=
  checked 223 1301720906840247 rfl (by decide) (by unfold Allows; decide)
private theorem case24_5_5:Covers case24_5 1 3 80 5:=
  byTotal 40 case24_5_3 case24_5_4
private theorem case24_5_6:Covers case24_5 1 6 80 8:=
  checked 145 8758807432928916 rfl (by decide) (by unfold Allows; decide)
private theorem case24_5_7:Covers case24_5 1 3 80 8:=
  byIndex 5 case24_5_5 case24_5_6
private theorem case24_5_8:Covers case24_5 1 9 80 13:=
  checked 202 21326977454106887 rfl (by decide) (by unfold Allows; decide)
private theorem case24_5_9:Covers case24_5 1 3 80 13:=
  byIndex 8 case24_5_7 case24_5_8
private theorem case24_5_10:Covers case24_5 1 14 80 24:=
  checked 243 66642807144351196 rfl (by decide) (by unfold Allows; decide)
private theorem case24_5_11:Covers case24_5 1 3 80 24:=
  byIndex 13 case24_5_9 case24_5_10
private theorem case24_5_12:Covers case24_5 1 25 40 35:=
  checked 277 58008168545648893 rfl (by decide) (by unfold Allows; decide)
private theorem case24_5_13:Covers case24_5 1 36 40 45:=
  checked 290 117006742127515412 rfl (by decide) (by unfold Allows; decide)
private theorem case24_5_14:Covers case24_5 1 25 40 45:=
  byIndex 35 case24_5_12 case24_5_13
private theorem case24_5_15:Covers case24_5 41 25 80 35:=
  checked 287 109187566675248403 rfl (by decide) (by unfold Allows; decide)
private theorem case24_5_16:Covers case24_5 41 36 60 45:=
  checked 295 144267884582258358 rfl (by decide) (by unfold Allows; decide)
private theorem case24_5_17:Covers case24_5 61 36 70 45:=
  checked 297 166142950455085852 rfl (by decide) (by unfold Allows; decide)
private theorem case24_5_18:Covers case24_5 71 36 80 40:=
  checked 298 143310746825897773 rfl (by decide) (by unfold Allows; decide)
private theorem case24_5_19:Covers case24_5 71 41 80 45:=
  checked 300 186940771594853373 rfl (by decide) (by unfold Allows; decide)
private theorem case24_5_20:Covers case24_5 71 36 80 45:=
  byIndex 40 case24_5_18 case24_5_19
private theorem case24_5_21:Covers case24_5 61 36 80 45:=
  byTotal 70 case24_5_17 case24_5_20
private theorem case24_5_22:Covers case24_5 41 36 80 45:=
  byTotal 60 case24_5_16 case24_5_21
private theorem case24_5_23:Covers case24_5 41 25 80 45:=
  byIndex 35 case24_5_15 case24_5_22
private theorem case24_5_24:Covers case24_5 1 25 80 45:=
  byTotal 40 case24_5_14 case24_5_23
private theorem case24_5_25:Covers case24_5 1 3 80 45:=
  byIndex 24 case24_5_11 case24_5_24
private theorem case24_5_26:LowCovers case24_5 1 2 80 23:=
  checkedLow 3933458349815680 rfl (by unfold Allows; decide)
private theorem case24_5_27:LowCovers case24_5 1 24 80 45:=
  checkedLow 13391128656311883 rfl (by unfold Allows; decide)
private theorem case24_5_28:LowCovers case24_5 1 2 80 45:=
  lowIndex 23 case24_5_26 case24_5_27
theorem prefix_24_5:Priced 24 5 217231536394430532:=by
  refine ⟨497,?_,by decide,case24_5_25,case24_5_28⟩
  exact projected_short 497 497 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case25_5:=pref 25 5 75 44 14 215499836991327976
private theorem case25_5_1:Covers case25_5 1 3 19 5:=
  checked 11 9053174396626305 rfl (by decide) (by unfold Allows; decide)
private theorem case25_5_2:Covers case25_5 20 3 38 5:=
  checked 173 808783063416856 rfl (by decide) (by unfold Allows; decide)
private theorem case25_5_3:Covers case25_5 1 3 38 5:=
  byTotal 19 case25_5_1 case25_5_2
private theorem case25_5_4:Covers case25_5 39 3 75 5:=
  checked 225 1207502887797212 rfl (by decide) (by unfold Allows; decide)
private theorem case25_5_5:Covers case25_5 1 3 75 5:=
  byTotal 38 case25_5_3 case25_5_4
private theorem case25_5_6:Covers case25_5 1 6 75 8:=
  checked 155 7637363495316217 rfl (by decide) (by unfold Allows; decide)
private theorem case25_5_7:Covers case25_5 1 3 75 8:=
  byIndex 5 case25_5_5 case25_5_6
private theorem case25_5_8:Covers case25_5 1 9 75 13:=
  checked 209 19245305506941439 rfl (by decide) (by unfold Allows; decide)
private theorem case25_5_9:Covers case25_5 1 3 75 13:=
  byIndex 8 case25_5_7 case25_5_8
private theorem case25_5_10:Covers case25_5 1 14 75 23:=
  checked 248 49513249312001318 rfl (by decide) (by unfold Allows; decide)
private theorem case25_5_11:Covers case25_5 1 3 75 23:=
  byIndex 13 case25_5_9 case25_5_10
private theorem case25_5_12:Covers case25_5 1 24 38 44:=
  checked 278 104459115885737161 rfl (by decide) (by unfold Allows; decide)
private theorem case25_5_13:Covers case25_5 39 24 75 34:=
  checked 288 99753039863050744 rfl (by decide) (by unfold Allows; decide)
private theorem case25_5_14:Covers case25_5 39 35 75 44:=
  checked 296 159299271952543543 rfl (by decide) (by unfold Allows; decide)
private theorem case25_5_15:Covers case25_5 39 24 75 44:=
  byIndex 34 case25_5_13 case25_5_14
private theorem case25_5_16:Covers case25_5 1 24 75 44:=
  byTotal 38 case25_5_12 case25_5_15
private theorem case25_5_17:Covers case25_5 1 3 75 44:=
  byIndex 23 case25_5_11 case25_5_16
private theorem case25_5_18:LowCovers case25_5 1 2 75 23:=
  checkedLow 3648628082120925 rfl (by unfold Allows; decide)
private theorem case25_5_19:LowCovers case25_5 1 24 75 44:=
  checkedLow 11794502803901895 rfl (by unfold Allows; decide)
private theorem case25_5_20:LowCovers case25_5 1 2 75 44:=
  lowIndex 23 case25_5_18 case25_5_19
theorem prefix_25_5:Priced 25 5 215499836991327976:=by
  refine ⟨508,?_,by decide,case25_5_17,case25_5_20⟩
  exact projected_short 508 508 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case26_5:=pref 26 5 70 42 14 213768134665907653
private theorem case26_5_1:Covers case26_5 1 3 35 5:=
  checked 19 8385226311010339 rfl (by decide) (by unfold Allows; decide)
private theorem case26_5_2:Covers case26_5 36 3 70 5:=
  checked 226 1120508269696352 rfl (by decide) (by unfold Allows; decide)
private theorem case26_5_3:Covers case26_5 1 3 70 5:=
  byTotal 35 case26_5_1 case26_5_2
private theorem case26_5_4:Covers case26_5 1 6 70 7:=
  checked 165 6065861312480623 rfl (by decide) (by unfold Allows; decide)
private theorem case26_5_5:Covers case26_5 1 3 70 7:=
  byIndex 5 case26_5_3 case26_5_4
private theorem case26_5_6:Covers case26_5 1 8 70 12:=
  checked 202 17669682194620071 rfl (by decide) (by unfold Allows; decide)
private theorem case26_5_7:Covers case26_5 1 3 70 12:=
  byIndex 7 case26_5_5 case26_5_6
private theorem case26_5_8:Covers case26_5 1 13 70 22:=
  checked 247 44990160635917233 rfl (by decide) (by unfold Allows; decide)
private theorem case26_5_9:Covers case26_5 1 3 70 22:=
  byIndex 12 case26_5_7 case26_5_8
private theorem case26_5_10:Covers case26_5 1 23 35 42:=
  checked 278 99074655776815579 rfl (by decide) (by unfold Allows; decide)
private theorem case26_5_11:Covers case26_5 36 23 70 32:=
  checked 288 78417476722237241 rfl (by decide) (by unfold Allows; decide)
private theorem case26_5_12:Covers case26_5 36 33 70 42:=
  checked 296 143636221281585299 rfl (by decide) (by unfold Allows; decide)
private theorem case26_5_13:Covers case26_5 36 23 70 42:=
  byIndex 32 case26_5_11 case26_5_12
private theorem case26_5_14:Covers case26_5 1 23 70 42:=
  byTotal 35 case26_5_10 case26_5_13
private theorem case26_5_15:Covers case26_5 1 3 70 42:=
  byIndex 22 case26_5_9 case26_5_14
private theorem case26_5_16:LowCovers case26_5 1 2 70 42:=
  checkedLow 9915807331859751 rfl (by unfold Allows; decide)
theorem prefix_26_5:Priced 26 5 213768134665907653:=by
  refine ⟨520,?_,by decide,case26_5_15,case26_5_16⟩
  exact projected_short 520 520 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case27_5:=pref 27 5 65 41 13 212036429179708435
private theorem case27_5_1:Covers case27_5 1 3 65 5:=
  checked 38 7104465561850979 rfl (by decide) (by unfold Allows; decide)
private theorem case27_5_2:Covers case27_5 1 6 65 7:=
  checked 175 5279978856338687 rfl (by decide) (by unfold Allows; decide)
private theorem case27_5_3:Covers case27_5 1 3 65 7:=
  byIndex 5 case27_5_1 case27_5_2
private theorem case27_5_4:Covers case27_5 1 8 65 12:=
  checked 210 15705490512834869 rfl (by decide) (by unfold Allows; decide)
private theorem case27_5_5:Covers case27_5 1 3 65 12:=
  byIndex 7 case27_5_3 case27_5_4
private theorem case27_5_6:Covers case27_5 1 13 65 22:=
  checked 252 40776271409338580 rfl (by decide) (by unfold Allows; decide)
private theorem case27_5_7:Covers case27_5 1 3 65 22:=
  byIndex 12 case27_5_5 case27_5_6
private theorem case27_5_8:Covers case27_5 1 23 33 41:=
  checked 281 81945315695267633 rfl (by decide) (by unfold Allows; decide)
private theorem case27_5_9:Covers case27_5 34 23 65 32:=
  checked 290 72034197955173524 rfl (by decide) (by unfold Allows; decide)
private theorem case27_5_10:Covers case27_5 34 33 65 41:=
  checked 297 117832921317840713 rfl (by decide) (by unfold Allows; decide)
private theorem case27_5_11:Covers case27_5 34 23 65 41:=
  byIndex 32 case27_5_9 case27_5_10
private theorem case27_5_12:Covers case27_5 1 23 65 41:=
  byTotal 33 case27_5_8 case27_5_11
private theorem case27_5_13:Covers case27_5 1 3 65 41:=
  byIndex 22 case27_5_7 case27_5_12
private theorem case27_5_14:LowCovers case27_5 1 2 65 41:=
  checkedLow 8577978706375960 rfl (by unfold Allows; decide)
theorem prefix_27_5:Priced 27 5 212036429179708435:=by
  refine ⟨533,?_,by decide,case27_5_13,case27_5_14⟩
  exact projected_short 533 533 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case28_5:=pref 28 5 60 40 13 210304720284917775
private theorem case28_5_1:Covers case28_5 1 3 60 5:=
  checked 57 4218816030180790 rfl (by decide) (by unfold Allows; decide)
private theorem case28_5_2:Covers case28_5 1 6 60 7:=
  checked 185 4583083225949604 rfl (by decide) (by unfold Allows; decide)
private theorem case28_5_3:Covers case28_5 1 3 60 7:=
  byIndex 5 case28_5_1 case28_5_2
private theorem case28_5_4:Covers case28_5 1 8 60 12:=
  checked 218 13893476669553311 rfl (by decide) (by unfold Allows; decide)
private theorem case28_5_5:Covers case28_5 1 3 60 12:=
  byIndex 7 case28_5_3 case28_5_4
private theorem case28_5_6:Covers case28_5 1 13 60 21:=
  checked 256 35770810608734757 rfl (by decide) (by unfold Allows; decide)
private theorem case28_5_7:Covers case28_5 1 3 60 21:=
  byIndex 12 case28_5_5 case28_5_6
private theorem case28_5_8:Covers case28_5 1 22 60 40:=
  checked 282 113482664664303233 rfl (by decide) (by unfold Allows; decide)
private theorem case28_5_9:Covers case28_5 1 3 60 40:=
  byIndex 21 case28_5_7 case28_5_8
private theorem case28_5_10:LowCovers case28_5 1 2 60 40:=
  checkedLow 7337286704285980 rfl (by unfold Allows; decide)
theorem prefix_28_5:Priced 28 5 210304720284917775:=by
  refine ⟨549,?_,by decide,case28_5_9,case28_5_10⟩
  exact projected_short 549 549 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case29_5:=pref 29 5 54 38 13 208573007724371709
private theorem case29_5_1:Covers case29_5 1 3 54 7:=
  checked 77 10603619928634485 rfl (by decide) (by unfold Allows; decide)
private theorem case29_5_2:Covers case29_5 1 8 54 11:=
  checked 225 7742539368460701 rfl (by decide) (by unfold Allows; decide)
private theorem case29_5_3:Covers case29_5 1 3 54 11:=
  byIndex 7 case29_5_1 case29_5_2
private theorem case29_5_4:Covers case29_5 1 12 54 20:=
  checked 256 25281051012326812 rfl (by decide) (by unfold Allows; decide)
private theorem case29_5_5:Covers case29_5 1 3 54 20:=
  byIndex 11 case29_5_3 case29_5_4
private theorem case29_5_6:Covers case29_5 1 21 54 38:=
  checked 283 87859993825064128 rfl (by decide) (by unfold Allows; decide)
private theorem case29_5_7:Covers case29_5 1 3 54 38:=
  byIndex 20 case29_5_5 case29_5_6
private theorem case29_5_8:LowCovers case29_5 1 2 54 38:=
  checkedLow 5785342971185031 rfl (by unfold Allows; decide)
theorem prefix_29_5:Priced 29 5 208573007724371709:=by
  refine ⟨567,?_,by decide,case29_5_7,case29_5_8⟩
  exact projected_short 567 567 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case30_5:=pref 30 5 48 36 12 206841291231554857
private theorem case30_5_1:Covers case30_5 1 3 48 7:=
  checked 96 7437548418465363 rfl (by decide) (by unfold Allows; decide)
private theorem case30_5_2:Covers case30_5 1 8 48 11:=
  checked 233 6605301924574999 rfl (by decide) (by unfold Allows; decide)
private theorem case30_5_3:Covers case30_5 1 3 48 11:=
  byIndex 7 case30_5_1 case30_5_2
private theorem case30_5_4:Covers case30_5 1 12 48 19:=
  checked 261 21168280880612984 rfl (by decide) (by unfold Allows; decide)
private theorem case30_5_5:Covers case30_5 1 3 48 19:=
  byIndex 11 case30_5_3 case30_5_4
private theorem case30_5_6:Covers case30_5 1 20 48 36:=
  checked 285 74317647924046980 rfl (by decide) (by unfold Allows; decide)
private theorem case30_5_7:Covers case30_5 1 3 48 36:=
  byIndex 19 case30_5_5 case30_5_6
private theorem case30_5_8:LowCovers case30_5 1 2 48 36:=
  checkedLow 4444932482666676 rfl (by unfold Allows; decide)
theorem prefix_30_5:Priced 30 5 206841291231554857:=by
  refine ⟨588,?_,by decide,case30_5_7,case30_5_8⟩
  exact projected_short 588 588 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case31_5:=pref 31 5 41 34 11 205109570530600422
private theorem case31_5_1:Covers case31_5 1 3 41 10:=
  checked 116 11371817334767227 rfl (by decide) (by unfold Allows; decide)
private theorem case31_5_2:Covers case31_5 1 11 41 18:=
  checked 262 17305237950786789 rfl (by decide) (by unfold Allows; decide)
private theorem case31_5_3:Covers case31_5 1 3 41 18:=
  byIndex 10 case31_5_1 case31_5_2
private theorem case31_5_4:Covers case31_5 1 19 41 34:=
  checked 286 53776619802159972 rfl (by decide) (by unfold Allows; decide)
private theorem case31_5_5:Covers case31_5 1 3 41 34:=
  byIndex 18 case31_5_3 case31_5_4
private theorem case31_5_6:LowCovers case31_5 1 2 41 34:=
  checkedLow 3172338038112060 rfl (by unfold Allows; decide)
theorem prefix_31_5:Priced 31 5 205109570530600422:=by
  refine ⟨615,?_,by decide,case31_5_5,case31_5_6⟩
  exact projected_short 615 615 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case32_5:=pref 32 5 34 32 11 203377845336290190
private theorem case32_5_1:Covers case32_5 1 3 34 10:=
  checked 135 7995472918797843 rfl (by decide) (by unfold Allows; decide)
private theorem case32_5_2:Covers case32_5 1 11 34 17:=
  checked 267 10524409738290221 rfl (by decide) (by unfold Allows; decide)
private theorem case32_5_3:Covers case32_5 1 3 34 17:=
  byIndex 10 case32_5_1 case32_5_2
private theorem case32_5_4:Covers case32_5 1 18 34 32:=
  checked 287 37204402941774324 rfl (by decide) (by unfold Allows; decide)
private theorem case32_5_5:Covers case32_5 1 3 34 32:=
  byIndex 17 case32_5_3 case32_5_4
private theorem case32_5_6:LowCovers case32_5 1 2 34 32:=
  checkedLow 2112956386986314 rfl (by unfold Allows; decide)
theorem prefix_32_5:Priced 32 5 203377845336290190:=by
  refine ⟨652,?_,by decide,case32_5_5,case32_5_6⟩
  exact projected_short 652 652 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case33_5:=pref 33 5 24 29 10 201646115354054531
private theorem case33_5_1:Covers case33_5 1 3 24 16:=
  checked 154 13455136512129801 rfl (by decide) (by unfold Allows; decide)
private theorem case33_5_2:Covers case33_5 1 17 24 29:=
  checked 289 26122868412324475 rfl (by decide) (by unfold Allows; decide)
private theorem case33_5_3:Covers case33_5 1 3 24 29:=
  byIndex 16 case33_5_1 case33_5_2
private theorem case33_5_4:LowCovers case33_5 1 2 24 29:=
  checkedLow 1406408702638226 rfl (by unfold Allows; decide)
theorem prefix_33_5:Priced 33 5 201646115354054531:=by
  refine ⟨704,?_,by decide,case33_5_3,case33_5_4⟩
  exact projected_short 651 651 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case34_5:=pref 34 5 16 26 9 199914380279972396
private theorem case34_5_1:Covers case34_5 1 3 16 14:=
  checked 174 5248133378685059 rfl (by decide) (by unfold Allows; decide)
private theorem case34_5_2:Covers case34_5 1 15 16 26:=
  checked 289 18489352204560872 rfl (by decide) (by unfold Allows; decide)
private theorem case34_5_3:Covers case34_5 1 3 16 26:=
  byIndex 14 case34_5_1 case34_5_2
private theorem case34_5_4:LowCovers case34_5 1 2 16 26:=
  checkedLow 1007968041328950 rfl (by unfold Allows; decide)
theorem prefix_34_5:Priced 34 5 199914380279972396:=by
  refine ⟨759,?_,by decide,case34_5_3,case34_5_4⟩
  exact projected_short 628 628 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case19_6:=pref 19 6 91 43 15 192823491149817995
private theorem case19_6_1:Covers case19_6 1 3 23 5:=
  checked 11 10994769769758007 rfl (by decide) (by unfold Allows; decide)
private theorem case19_6_2:Covers case19_6 24 3 46 5:=
  checked 181 927221284359085 rfl (by decide) (by unfold Allows; decide)
private theorem case19_6_3:Covers case19_6 1 3 46 5:=
  byTotal 23 case19_6_1 case19_6_2
private theorem case19_6_4:Covers case19_6 47 3 91 5:=
  checked 232 1401303856039218 rfl (by decide) (by unfold Allows; decide)
private theorem case19_6_5:Covers case19_6 1 3 91 5:=
  byTotal 46 case19_6_3 case19_6_4
private theorem case19_6_6:Covers case19_6 1 6 91 8:=
  checked 145 9890240835079330 rfl (by decide) (by unfold Allows; decide)
private theorem case19_6_7:Covers case19_6 1 3 91 8:=
  byIndex 5 case19_6_5 case19_6_6
private theorem case19_6_8:Covers case19_6 1 9 91 13:=
  checked 202 24006809011667491 rfl (by decide) (by unfold Allows; decide)
private theorem case19_6_9:Covers case19_6 1 3 91 13:=
  byIndex 8 case19_6_7 case19_6_8
private theorem case19_6_10:Covers case19_6 1 14 91 23:=
  checked 243 60955884074040006 rfl (by decide) (by unfold Allows; decide)
private theorem case19_6_11:Covers case19_6 1 3 91 23:=
  byIndex 13 case19_6_9 case19_6_10
private theorem case19_6_12:Covers case19_6 1 24 23 43:=
  checked 275 106575529782419356 rfl (by decide) (by unfold Allows; decide)
private theorem case19_6_13:Covers case19_6 24 24 46 43:=
  checked 282 106490486952422794 rfl (by decide) (by unfold Allows; decide)
private theorem case19_6_14:Covers case19_6 1 24 46 43:=
  byTotal 23 case19_6_12 case19_6_13
private theorem case19_6_15:Covers case19_6 47 24 69 33:=
  checked 287 90952794073495638 rfl (by decide) (by unfold Allows; decide)
private theorem case19_6_16:Covers case19_6 47 34 69 43:=
  checked 295 147120795235918505 rfl (by decide) (by unfold Allows; decide)
private theorem case19_6_17:Covers case19_6 47 24 69 43:=
  byIndex 33 case19_6_15 case19_6_16
private theorem case19_6_18:Covers case19_6 70 24 80 33:=
  checked 291 103127169445661352 rfl (by decide) (by unfold Allows; decide)
private theorem case19_6_19:Covers case19_6 81 24 91 28:=
  checked 293 78876615011994055 rfl (by decide) (by unfold Allows; decide)
private theorem case19_6_20:Covers case19_6 81 29 91 33:=
  checked 296 114460386628998092 rfl (by decide) (by unfold Allows; decide)
private theorem case19_6_21:Covers case19_6 81 24 91 33:=
  byIndex 28 case19_6_19 case19_6_20
private theorem case19_6_22:Covers case19_6 70 24 91 33:=
  byTotal 80 case19_6_18 case19_6_21
private theorem case19_6_23:Covers case19_6 70 34 80 38:=
  checked 297 124879726364364358 rfl (by decide) (by unfold Allows; decide)
private theorem case19_6_24:Covers case19_6 70 39 80 43:=
  checked 299 166544640443133047 rfl (by decide) (by unfold Allows; decide)
private theorem case19_6_25:Covers case19_6 70 34 80 43:=
  byIndex 38 case19_6_23 case19_6_24
private theorem case19_6_26:Covers case19_6 81 34 91 38:=
  checked 298 140763053889678637 rfl (by decide) (by unfold Allows; decide)
private theorem case19_6_27:Covers case19_6 81 39 86 41:=
  checked 300 155426433809062923 rfl (by decide) (by unfold Allows; decide)
private theorem case19_6_28:Covers case19_6 81 42 86 43:=
  checked 301 177010200401345460 rfl (by decide) (by unfold Allows; decide)
private theorem case19_6_29:Covers case19_6 81 39 86 43:=
  byIndex 41 case19_6_27 case19_6_28
private theorem case19_6_30:Covers case19_6 87 39 91 41:=
  checked 301 163429384265929906 rfl (by decide) (by unfold Allows; decide)
private theorem case19_6_31:Covers case19_6 87 42 91 43:=
  checked 302 186091029255199840 rfl (by decide) (by unfold Allows; decide)
private theorem case19_6_32:Covers case19_6 87 39 91 43:=
  byIndex 41 case19_6_30 case19_6_31
private theorem case19_6_33:Covers case19_6 81 39 91 43:=
  byTotal 86 case19_6_29 case19_6_32
private theorem case19_6_34:Covers case19_6 81 34 91 43:=
  byIndex 38 case19_6_26 case19_6_33
private theorem case19_6_35:Covers case19_6 70 34 91 43:=
  byTotal 80 case19_6_25 case19_6_34
private theorem case19_6_36:Covers case19_6 70 24 91 43:=
  byIndex 33 case19_6_22 case19_6_35
private theorem case19_6_37:Covers case19_6 47 24 91 43:=
  byTotal 69 case19_6_17 case19_6_36
private theorem case19_6_38:Covers case19_6 1 24 91 43:=
  byTotal 46 case19_6_14 case19_6_37
private theorem case19_6_39:Covers case19_6 1 3 91 43:=
  byIndex 23 case19_6_11 case19_6_38
private theorem case19_6_40:LowCovers case19_6 1 2 91 22:=
  checkedLow 4175902545585518 rfl (by unfold Allows; decide)
private theorem case19_6_41:LowCovers case19_6 1 23 91 43:=
  checkedLow 14715476486501861 rfl (by unfold Allows; decide)
private theorem case19_6_42:LowCovers case19_6 1 2 91 43:=
  lowIndex 22 case19_6_40 case19_6_41
theorem prefix_19_6:Priced 19 6 192823491149817995:=by
  refine ⟨492,?_,by decide,case19_6_39,case19_6_42⟩
  exact projected_short 492 492 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case20_6:=pref 20 6 86 42 15 189387034515421521
private theorem case20_6_1:Covers case20_6 1 3 22 5:=
  checked 11 10509280681593174 rfl (by decide) (by unfold Allows; decide)
private theorem case20_6_2:Covers case20_6 23 3 43 5:=
  checked 185 845314033662641 rfl (by decide) (by unfold Allows; decide)
private theorem case20_6_3:Covers case20_6 1 3 43 5:=
  byTotal 22 case20_6_1 case20_6_2
private theorem case20_6_4:Covers case20_6 44 3 86 5:=
  checked 233 1317238125474575 rfl (by decide) (by unfold Allows; decide)
private theorem case20_6_5:Covers case20_6 1 3 86 5:=
  byTotal 43 case20_6_3 case20_6_4
private theorem case20_6_6:Covers case20_6 1 6 86 7:=
  checked 155 7914375555633402 rfl (by decide) (by unfold Allows; decide)
private theorem case20_6_7:Covers case20_6 1 3 86 7:=
  byIndex 5 case20_6_5 case20_6_6
private theorem case20_6_8:Covers case20_6 1 8 86 12:=
  checked 195 22355305709163523 rfl (by decide) (by unfold Allows; decide)
private theorem case20_6_9:Covers case20_6 1 3 86 12:=
  byIndex 7 case20_6_7 case20_6_8
private theorem case20_6_10:Covers case20_6 1 13 86 22:=
  checked 242 56122983859206476 rfl (by decide) (by unfold Allows; decide)
private theorem case20_6_11:Covers case20_6 1 3 86 22:=
  byIndex 12 case20_6_9 case20_6_10
private theorem case20_6_12:Covers case20_6 1 23 22 42:=
  checked 276 103009979234047979 rfl (by decide) (by unfold Allows; decide)
private theorem case20_6_13:Covers case20_6 23 23 43 42:=
  checked 283 100669159393685571 rfl (by decide) (by unfold Allows; decide)
private theorem case20_6_14:Covers case20_6 1 23 43 42:=
  byTotal 22 case20_6_12 case20_6_13
private theorem case20_6_15:Covers case20_6 44 23 65 32:=
  checked 288 73273529118969866 rfl (by decide) (by unfold Allows; decide)
private theorem case20_6_16:Covers case20_6 44 33 65 42:=
  checked 295 136206424517977469 rfl (by decide) (by unfold Allows; decide)
private theorem case20_6_17:Covers case20_6 44 23 65 42:=
  byIndex 32 case20_6_15 case20_6_16
private theorem case20_6_18:Covers case20_6 66 23 86 32:=
  checked 292 94479926581136861 rfl (by decide) (by unfold Allows; decide)
private theorem case20_6_19:Covers case20_6 66 33 76 37:=
  checked 298 115857236534146694 rfl (by decide) (by unfold Allows; decide)
private theorem case20_6_20:Covers case20_6 66 38 76 42:=
  checked 300 154834887857236422 rfl (by decide) (by unfold Allows; decide)
private theorem case20_6_21:Covers case20_6 66 33 76 42:=
  byIndex 37 case20_6_19 case20_6_20
private theorem case20_6_22:Covers case20_6 77 33 86 37:=
  checked 299 129964384438845381 rfl (by decide) (by unfold Allows; decide)
private theorem case20_6_23:Covers case20_6 77 38 81 42:=
  checked 301 163881174426267889 rfl (by decide) (by unfold Allows; decide)
private theorem case20_6_24:Covers case20_6 82 38 86 40:=
  checked 301 151678883375762051 rfl (by decide) (by unfold Allows; decide)
private theorem case20_6_25:Covers case20_6 82 41 86 42:=
  checked 302 172857466971324397 rfl (by decide) (by unfold Allows; decide)
private theorem case20_6_26:Covers case20_6 82 38 86 42:=
  byIndex 40 case20_6_24 case20_6_25
private theorem case20_6_27:Covers case20_6 77 38 86 42:=
  byTotal 81 case20_6_23 case20_6_26
private theorem case20_6_28:Covers case20_6 77 33 86 42:=
  byIndex 37 case20_6_22 case20_6_27
private theorem case20_6_29:Covers case20_6 66 33 86 42:=
  byTotal 76 case20_6_21 case20_6_28
private theorem case20_6_30:Covers case20_6 66 23 86 42:=
  byIndex 32 case20_6_18 case20_6_29
private theorem case20_6_31:Covers case20_6 44 23 86 42:=
  byTotal 65 case20_6_17 case20_6_30
private theorem case20_6_32:Covers case20_6 1 23 86 42:=
  byTotal 43 case20_6_14 case20_6_31
private theorem case20_6_33:Covers case20_6 1 3 86 42:=
  byIndex 22 case20_6_11 case20_6_32
private theorem case20_6_34:LowCovers case20_6 1 2 86 22:=
  checkedLow 3916689798547383 rfl (by unfold Allows; decide)
private theorem case20_6_35:LowCovers case20_6 1 23 86 42:=
  checkedLow 13118091261639063 rfl (by unfold Allows; decide)
private theorem case20_6_36:LowCovers case20_6 1 2 86 42:=
  lowIndex 22 case20_6_34 case20_6_35
theorem prefix_20_6:Priced 20 6 189387034515421521:=by
  refine ⟨501,?_,by decide,case20_6_33,case20_6_36⟩
  exact projected_short 501 501 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case21_6:=pref 21 6 82 41 14 185950576010741677
private theorem case21_6_1:Covers case21_6 1 3 41 5:=
  checked 19 9833868027049603 rfl (by decide) (by unfold Allows; decide)
private theorem case21_6_2:Covers case21_6 42 3 82 5:=
  checked 235 1243360763973566 rfl (by decide) (by unfold Allows; decide)
private theorem case21_6_3:Covers case21_6 1 3 82 5:=
  byTotal 41 case21_6_1 case21_6_2
private theorem case21_6_4:Covers case21_6 1 6 82 7:=
  checked 165 7045811440246508 rfl (by decide) (by unfold Allows; decide)
private theorem case21_6_5:Covers case21_6 1 3 82 7:=
  byIndex 5 case21_6_3 case21_6_4
private theorem case21_6_6:Covers case21_6 1 8 82 12:=
  checked 202 20489032385542080 rfl (by decide) (by unfold Allows; decide)
private theorem case21_6_7:Covers case21_6 1 3 82 12:=
  byIndex 7 case21_6_5 case21_6_6
private theorem case21_6_8:Covers case21_6 1 13 82 22:=
  checked 247 52246518275686070 rfl (by decide) (by unfold Allows; decide)
private theorem case21_6_9:Covers case21_6 1 3 82 22:=
  byIndex 12 case21_6_7 case21_6_8
private theorem case21_6_10:Covers case21_6 1 23 41 41:=
  checked 278 85609496611559451 rfl (by decide) (by unfold Allows; decide)
private theorem case21_6_11:Covers case21_6 42 23 62 32:=
  checked 289 69487952635608223 rfl (by decide) (by unfold Allows; decide)
private theorem case21_6_12:Covers case21_6 42 33 62 41:=
  checked 297 114208651252495152 rfl (by decide) (by unfold Allows; decide)
private theorem case21_6_13:Covers case21_6 42 23 62 41:=
  byIndex 32 case21_6_11 case21_6_12
private theorem case21_6_14:Covers case21_6 63 23 82 32:=
  checked 293 89603371518781133 rfl (by decide) (by unfold Allows; decide)
private theorem case21_6_15:Covers case21_6 63 33 82 41:=
  checked 299 148008599328391196 rfl (by decide) (by unfold Allows; decide)
private theorem case21_6_16:Covers case21_6 63 23 82 41:=
  byIndex 32 case21_6_14 case21_6_15
private theorem case21_6_17:Covers case21_6 42 23 82 41:=
  byTotal 62 case21_6_13 case21_6_16
private theorem case21_6_18:Covers case21_6 1 23 82 41:=
  byTotal 41 case21_6_10 case21_6_17
private theorem case21_6_19:Covers case21_6 1 3 82 41:=
  byIndex 22 case21_6_9 case21_6_18
private theorem case21_6_20:LowCovers case21_6 1 2 82 21:=
  checkedLow 3383501375210181 rfl (by unfold Allows; decide)
private theorem case21_6_21:LowCovers case21_6 1 22 82 41:=
  checkedLow 11815394618452901 rfl (by unfold Allows; decide)
private theorem case21_6_22:LowCovers case21_6 1 2 82 41:=
  lowIndex 21 case21_6_20 case21_6_21
theorem prefix_21_6:Priced 21 6 185950576010741677:=by
  refine ⟨511,?_,by decide,case21_6_19,case21_6_22⟩
  exact projected_short 511 511 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case22_6:=pref 22 6 77 40 14 182514115444074417
private theorem case22_6_1:Covers case22_6 1 3 77 5:=
  checked 38 8411914207207284 rfl (by decide) (by unfold Allows; decide)
private theorem case22_6_2:Covers case22_6 1 6 77 7:=
  checked 175 6200266718794165 rfl (by decide) (by unfold Allows; decide)
private theorem case22_6_3:Covers case22_6 1 3 77 7:=
  byIndex 5 case22_6_1 case22_6_2
private theorem case22_6_4:Covers case22_6 1 8 77 12:=
  checked 210 18417510646748438 rfl (by decide) (by unfold Allows; decide)
private theorem case22_6_5:Covers case22_6 1 3 77 12:=
  byIndex 7 case22_6_3 case22_6_4
private theorem case22_6_6:Covers case22_6 1 13 77 21:=
  checked 252 46441361446882358 rfl (by decide) (by unfold Allows; decide)
private theorem case22_6_7:Covers case22_6 1 3 77 21:=
  byIndex 12 case22_6_5 case22_6_6
private theorem case22_6_8:Covers case22_6 1 22 39 40:=
  checked 279 82636120892790175 rfl (by decide) (by unfold Allows; decide)
private theorem case22_6_9:Covers case22_6 40 22 58 31:=
  checked 290 63260251110313023 rfl (by decide) (by unfold Allows; decide)
private theorem case22_6_10:Covers case22_6 40 32 58 40:=
  checked 297 104867148782063404 rfl (by decide) (by unfold Allows; decide)
private theorem case22_6_11:Covers case22_6 40 22 58 40:=
  byIndex 31 case22_6_9 case22_6_10
private theorem case22_6_12:Covers case22_6 59 22 77 31:=
  checked 293 82235956933713911 rfl (by decide) (by unfold Allows; decide)
private theorem case22_6_13:Covers case22_6 59 32 77 40:=
  checked 299 136455317199721181 rfl (by decide) (by unfold Allows; decide)
private theorem case22_6_14:Covers case22_6 59 22 77 40:=
  byIndex 31 case22_6_12 case22_6_13
private theorem case22_6_15:Covers case22_6 40 22 77 40:=
  byTotal 58 case22_6_11 case22_6_14
private theorem case22_6_16:Covers case22_6 1 22 77 40:=
  byTotal 39 case22_6_8 case22_6_15
private theorem case22_6_17:Covers case22_6 1 3 77 40:=
  byIndex 21 case22_6_7 case22_6_16
private theorem case22_6_18:LowCovers case22_6 1 2 77 21:=
  checkedLow 3148700093208216 rfl (by unfold Allows; decide)
private theorem case22_6_19:LowCovers case22_6 1 22 77 40:=
  checkedLow 10413792442158873 rfl (by unfold Allows; decide)
private theorem case22_6_20:LowCovers case22_6 1 2 77 40:=
  lowIndex 21 case22_6_18 case22_6_19
theorem prefix_22_6:Priced 22 6 182514115444074417:=by
  refine ⟨522,?_,by decide,case22_6_17,case22_6_20⟩
  exact projected_short 522 522 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case23_6:=pref 23 6 73 39 13 179077652614364280
private theorem case23_6_1:Covers case23_6 1 3 73 5:=
  checked 57 5127026778887365 rfl (by decide) (by unfold Allows; decide)
private theorem case23_6_2:Covers case23_6 1 6 73 7:=
  checked 185 5526656385125898 rfl (by decide) (by unfold Allows; decide)
private theorem case23_6_3:Covers case23_6 1 3 73 7:=
  byIndex 5 case23_6_1 case23_6_2
private theorem case23_6_4:Covers case23_6 1 8 73 12:=
  checked 218 16735160424468892 rfl (by decide) (by unfold Allows; decide)
private theorem case23_6_5:Covers case23_6 1 3 73 12:=
  byIndex 7 case23_6_3 case23_6_4
private theorem case23_6_6:Covers case23_6 1 13 73 21:=
  checked 256 43201042439426106 rfl (by decide) (by unfold Allows; decide)
private theorem case23_6_7:Covers case23_6 1 3 73 21:=
  byIndex 12 case23_6_5 case23_6_6
private theorem case23_6_8:Covers case23_6 1 22 37 39:=
  checked 282 79021618648648036 rfl (by decide) (by unfold Allows; decide)
private theorem case23_6_9:Covers case23_6 38 22 55 39:=
  checked 292 99500554778160963 rfl (by decide) (by unfold Allows; decide)
private theorem case23_6_10:Covers case23_6 56 22 73 30:=
  checked 295 75513818542319752 rfl (by decide) (by unfold Allows; decide)
private theorem case23_6_11:Covers case23_6 56 31 73 39:=
  checked 300 126385474139637321 rfl (by decide) (by unfold Allows; decide)
private theorem case23_6_12:Covers case23_6 56 22 73 39:=
  byIndex 30 case23_6_10 case23_6_11
private theorem case23_6_13:Covers case23_6 38 22 73 39:=
  byTotal 55 case23_6_9 case23_6_12
private theorem case23_6_14:Covers case23_6 1 22 73 39:=
  byTotal 37 case23_6_8 case23_6_13
private theorem case23_6_15:Covers case23_6 1 3 73 39:=
  byIndex 21 case23_6_7 case23_6_14
private theorem case23_6_16:LowCovers case23_6 1 2 73 20:=
  checkedLow 2689425025804397 rfl (by unfold Allows; decide)
private theorem case23_6_17:LowCovers case23_6 1 21 73 39:=
  checkedLow 9281917960709343 rfl (by unfold Allows; decide)
private theorem case23_6_18:LowCovers case23_6 1 2 73 39:=
  lowIndex 20 case23_6_16 case23_6_17
theorem prefix_23_6:Priced 23 6 179077652614364280:=by
  refine ⟨535,?_,by decide,case23_6_15,case23_6_18⟩
  exact projected_short 535 535 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case24_6:=pref 24 6 68 38 13 175641187311204385
private theorem case24_6_1:Covers case24_6 1 3 68 7:=
  checked 77 13307798330444611 rfl (by decide) (by unfold Allows; decide)
private theorem case24_6_2:Covers case24_6 1 8 68 11:=
  checked 225 9657252993568948 rfl (by decide) (by unfold Allows; decide)
private theorem case24_6_3:Covers case24_6 1 3 68 11:=
  byIndex 7 case24_6_1 case24_6_2
private theorem case24_6_4:Covers case24_6 1 12 68 20:=
  checked 256 31611231741345208 rfl (by decide) (by unfold Allows; decide)
private theorem case24_6_5:Covers case24_6 1 3 68 20:=
  byIndex 11 case24_6_3 case24_6_4
private theorem case24_6_6:Covers case24_6 1 21 34 38:=
  checked 283 65065221901156083 rfl (by decide) (by unfold Allows; decide)
private theorem case24_6_7:Covers case24_6 35 21 68 29:=
  checked 292 60244395064377367 rfl (by decide) (by unfold Allows; decide)
private theorem case24_6_8:Covers case24_6 35 30 68 38:=
  checked 299 103952445190521716 rfl (by decide) (by unfold Allows; decide)
private theorem case24_6_9:Covers case24_6 35 21 68 38:=
  byIndex 29 case24_6_7 case24_6_8
private theorem case24_6_10:Covers case24_6 1 21 68 38:=
  byTotal 34 case24_6_6 case24_6_9
private theorem case24_6_11:Covers case24_6 1 3 68 38:=
  byIndex 20 case24_6_5 case24_6_10
private theorem case24_6_12:LowCovers case24_6 1 2 68 38:=
  checkedLow 8064038276779585 rfl (by unfold Allows; decide)
theorem prefix_24_6:Priced 24 6 175641187311204385:=by
  refine ⟨549,?_,by decide,case24_6_11,case24_6_12⟩
  exact projected_short 549 549 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case25_6:=pref 25 6 63 36 13 172204719314836437
private theorem case25_6_1:Covers case25_6 1 3 63 7:=
  checked 96 9723606652078810 rfl (by decide) (by unfold Allows; decide)
private theorem case25_6_2:Covers case25_6 1 8 63 11:=
  checked 233 8593997327519471 rfl (by decide) (by unfold Allows; decide)
private theorem case25_6_3:Covers case25_6 1 3 63 11:=
  byIndex 7 case25_6_1 case25_6_2
private theorem case25_6_4:Covers case25_6 1 12 63 19:=
  checked 261 27623984790973518 rfl (by decide) (by unfold Allows; decide)
private theorem case25_6_5:Covers case25_6 1 3 63 19:=
  byIndex 11 case25_6_3 case25_6_4
private theorem case25_6_6:Covers case25_6 1 20 32 36:=
  checked 285 60709704784343744 rfl (by decide) (by unfold Allows; decide)
private theorem case25_6_7:Covers case25_6 33 20 63 36:=
  checked 293 94942109358194156 rfl (by decide) (by unfold Allows; decide)
private theorem case25_6_8:Covers case25_6 1 20 63 36:=
  byTotal 32 case25_6_6 case25_6_7
private theorem case25_6_9:Covers case25_6 1 3 63 36:=
  byIndex 19 case25_6_5 case25_6_8
private theorem case25_6_10:LowCovers case25_6 1 2 63 36:=
  checkedLow 6627759775741971 rfl (by unfold Allows; decide)
theorem prefix_25_6:Priced 25 6 172204719314836437:=by
  refine ⟨564,?_,by decide,case25_6_9,case25_6_10⟩
  exact projected_short 564 564 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case26_6:=pref 26 6 57 35 12 168768248396150723
private theorem case26_6_1:Covers case26_6 1 3 57 7:=
  checked 116 7170703180384074 rfl (by decide) (by unfold Allows; decide)
private theorem case26_6_2:Covers case26_6 1 8 57 11:=
  checked 240 7510827541323685 rfl (by decide) (by unfold Allows; decide)
private theorem case26_6_3:Covers case26_6 1 3 57 11:=
  byIndex 7 case26_6_1 case26_6_2
private theorem case26_6_4:Covers case26_6 1 12 57 19:=
  checked 266 24422250092705354 rfl (by decide) (by unfold Allows; decide)
private theorem case26_6_5:Covers case26_6 1 3 57 19:=
  byIndex 11 case26_6_3 case26_6_4
private theorem case26_6_6:Covers case26_6 1 20 57 35:=
  checked 288 76324239628355375 rfl (by decide) (by unfold Allows; decide)
private theorem case26_6_7:Covers case26_6 1 3 57 35:=
  byIndex 19 case26_6_5 case26_6_6
private theorem case26_6_8:LowCovers case26_6 1 2 57 35:=
  checkedLow 5496680346075591 rfl (by unfold Allows; decide)
theorem prefix_26_6:Priced 26 6 168768248396150723:=by
  refine ⟨582,?_,by decide,case26_6_7,case26_6_8⟩
  exact projected_short 582 582 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case27_6:=pref 27 6 51 33 12 165331774316686114
private theorem case27_6_1:Covers case27_6 1 3 51 10:=
  checked 135 11925333308025891 rfl (by decide) (by unfold Allows; decide)
private theorem case27_6_2:Covers case27_6 1 11 51 18:=
  checked 267 20952762087165841 rfl (by decide) (by unfold Allows; decide)
private theorem case27_6_3:Covers case27_6 1 3 51 18:=
  byIndex 10 case27_6_1 case27_6_2
private theorem case27_6_4:Covers case27_6 1 19 51 33:=
  checked 289 65212279171006081 rfl (by decide) (by unfold Allows; decide)
private theorem case27_6_5:Covers case27_6 1 3 51 33:=
  byIndex 18 case27_6_3 case27_6_4
private theorem case27_6_6:LowCovers case27_6 1 2 51 33:=
  checkedLow 4256895103570386 rfl (by unfold Allows; decide)
theorem prefix_27_6:Priced 27 6 165331774316686114:=by
  refine ⟨604,?_,by decide,case27_6_5,case27_6_6⟩
  exact projected_short 604 604 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case28_6:=pref 28 6 45 31 11 161895296828630062
private theorem case28_6_1:Covers case28_6 1 3 45 10:=
  checked 154 9106618039361726 rfl (by decide) (by unfold Allows; decide)
private theorem case28_6_2:Covers case28_6 1 11 45 17:=
  checked 273 13536232919357214 rfl (by decide) (by unfold Allows; decide)
private theorem case28_6_3:Covers case28_6 1 3 45 17:=
  byIndex 10 case28_6_1 case28_6_2
private theorem case28_6_4:Covers case28_6 1 18 45 31:=
  checked 291 47924708330885120 rfl (by decide) (by unfold Allows; decide)
private theorem case28_6_5:Covers case28_6 1 3 45 31:=
  byIndex 17 case28_6_3 case28_6_4
private theorem case28_6_6:LowCovers case28_6 1 2 45 31:=
  checkedLow 3204039570990595 rfl (by unfold Allows; decide)
theorem prefix_28_6:Priced 28 6 161895296828630062:=by
  refine ⟨630,?_,by decide,case28_6_5,case28_6_6⟩
  exact projected_short 630 630 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case29_6:=pref 29 6 38 29 10 158458815674818605
private theorem case29_6_1:Covers case29_6 1 3 38 9:=
  checked 174 6258739485675935 rfl (by decide) (by unfold Allows; decide)
private theorem case29_6_2:Covers case29_6 1 10 38 16:=
  checked 274 10891954380063298 rfl (by decide) (by unfold Allows; decide)
private theorem case29_6_3:Covers case29_6 1 3 38 16:=
  byIndex 9 case29_6_1 case29_6_2
private theorem case29_6_4:Covers case29_6 1 17 38 29:=
  checked 293 33153045468204583 rfl (by decide) (by unfold Allows; decide)
private theorem case29_6_5:Covers case29_6 1 3 38 29:=
  byIndex 16 case29_6_3 case29_6_4
private theorem case29_6_6:LowCovers case29_6 1 2 38 29:=
  checkedLow 2230868568958033 rfl (by unfold Allows; decide)
theorem prefix_29_6:Priced 29 6 158458815674818605:=by
  refine ⟨664,?_,by decide,case29_6_5,case29_6_6⟩
  exact projected_short 664 664 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case30_6:=pref 30 6 29 26 10 155022330588736362
private theorem case30_6_1:Covers case30_6 1 3 29 14:=
  checked 193 8447380474006689 rfl (by decide) (by unfold Allows; decide)
private theorem case30_6_2:Covers case30_6 1 15 29 26:=
  checked 293 19948201901415732 rfl (by decide) (by unfold Allows; decide)
private theorem case30_6_3:Covers case30_6 1 3 29 26:=
  byIndex 14 case30_6_1 case30_6_2
private theorem case30_6_4:LowCovers case30_6 1 2 29 26:=
  checkedLow 1220957507676904 rfl (by unfold Allows; decide)
theorem prefix_30_6:Priced 30 6 155022330588736362:=by
  refine ⟨712,?_,by decide,case30_6_3,case30_6_4⟩
  exact projected_short 712 712 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case31_6:=pref 31 6 18 22 8 151585841294516536
private theorem case31_6_1:Covers case31_6 1 3 18 22:=
  checked 212 17967098015347701 rfl (by decide) (by unfold Allows; decide)
private theorem case31_6_2:LowCovers case31_6 1 2 18 22:=
  checkedLow 604662941464780 rfl (by unfold Allows; decide)
theorem prefix_31_6:Priced 31 6 151585841294516536:=by
  refine ⟨793,?_,by decide,case31_6_1,case31_6_2⟩
  exact projected_short 729 729 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case32_6:=pref 32 6 7 18 7 148149347506940914
private theorem case32_6_1:Covers case32_6 1 3 7 18:=
  checked 232 9728355360931988 rfl (by decide) (by unfold Allows; decide)
private theorem case32_6_2:LowCovers case32_6 1 2 7 18:=
  checkedLow 326358822926250 rfl (by unfold Allows; decide)
theorem prefix_32_6:Priced 32 6 148149347506940914:=by
  refine ⟨896,?_,by decide,case32_6_1,case32_6_2⟩
  exact projected_short 701 701 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case15_7:=pref 15 7 96 40 15 171990742046918476
private theorem case15_7_1:Covers case15_7 1 3 24 5:=
  checked 11 11479797932041281 rfl (by decide) (by unfold Allows; decide)
private theorem case15_7_2:Covers case15_7 25 3 48 5:=
  checked 192 898739826641230 rfl (by decide) (by unfold Allows; decide)
private theorem case15_7_3:Covers case15_7 1 3 48 5:=
  byTotal 24 case15_7_1 case15_7_2
private theorem case15_7_4:Covers case15_7 49 3 96 5:=
  checked 240 1404608635422524 rfl (by decide) (by unfold Allows; decide)
private theorem case15_7_5:Covers case15_7 1 3 96 5:=
  byTotal 48 case15_7_3 case15_7_4
private theorem case15_7_6:Covers case15_7 1 6 96 7:=
  checked 155 8758373715753504 rfl (by decide) (by unfold Allows; decide)
private theorem case15_7_7:Covers case15_7 1 3 96 7:=
  byIndex 5 case15_7_5 case15_7_6
private theorem case15_7_8:Covers case15_7 1 8 96 12:=
  checked 195 24682325742184110 rfl (by decide) (by unfold Allows; decide)
private theorem case15_7_9:Covers case15_7 1 3 96 12:=
  byIndex 7 case15_7_7 case15_7_8
private theorem case15_7_10:Covers case15_7 1 13 48 21:=
  checked 242 30847924051942257 rfl (by decide) (by unfold Allows; decide)
private theorem case15_7_11:Covers case15_7 49 13 96 21:=
  checked 275 51780566902323795 rfl (by decide) (by unfold Allows; decide)
private theorem case15_7_12:Covers case15_7 1 13 96 21:=
  byTotal 48 case15_7_10 case15_7_11
private theorem case15_7_13:Covers case15_7 1 3 96 21:=
  byIndex 12 case15_7_9 case15_7_12
private theorem case15_7_14:Covers case15_7 1 22 24 40:=
  checked 274 87490112580886790 rfl (by decide) (by unfold Allows; decide)
private theorem case15_7_15:Covers case15_7 25 22 48 31:=
  checked 282 55547941670546362 rfl (by decide) (by unfold Allows; decide)
private theorem case15_7_16:Covers case15_7 25 32 48 40:=
  checked 292 92263467059496829 rfl (by decide) (by unfold Allows; decide)
private theorem case15_7_17:Covers case15_7 25 22 48 40:=
  byIndex 31 case15_7_15 case15_7_16
private theorem case15_7_18:Covers case15_7 1 22 48 40:=
  byTotal 24 case15_7_14 case15_7_17
private theorem case15_7_19:Covers case15_7 49 22 72 31:=
  checked 288 79061092475997559 rfl (by decide) (by unfold Allows; decide)
private theorem case15_7_20:Covers case15_7 49 32 72 40:=
  checked 295 131803253727129397 rfl (by decide) (by unfold Allows; decide)
private theorem case15_7_21:Covers case15_7 49 22 72 40:=
  byIndex 31 case15_7_19 case15_7_20
private theorem case15_7_22:Covers case15_7 73 22 84 31:=
  checked 292 90021237344859169 rfl (by decide) (by unfold Allows; decide)
private theorem case15_7_23:Covers case15_7 85 22 96 26:=
  checked 294 66386151838596638 rfl (by decide) (by unfold Allows; decide)
private theorem case15_7_24:Covers case15_7 85 27 96 31:=
  checked 297 100225530420094832 rfl (by decide) (by unfold Allows; decide)
private theorem case15_7_25:Covers case15_7 85 22 96 31:=
  byIndex 26 case15_7_23 case15_7_24
private theorem case15_7_26:Covers case15_7 73 22 96 31:=
  byTotal 84 case15_7_22 case15_7_25
private theorem case15_7_27:Covers case15_7 73 32 84 36:=
  checked 298 125157612970773816 rfl (by decide) (by unfold Allows; decide)
private theorem case15_7_28:Covers case15_7 73 37 84 40:=
  checked 300 149136087295152317 rfl (by decide) (by unfold Allows; decide)
private theorem case15_7_29:Covers case15_7 73 32 84 40:=
  byIndex 36 case15_7_27 case15_7_28
private theorem case15_7_30:Covers case15_7 85 32 90 36:=
  checked 299 133040393203437926 rfl (by decide) (by unfold Allows; decide)
private theorem case15_7_31:Covers case15_7 91 32 96 34:=
  checked 300 120205388344163034 rfl (by decide) (by unfold Allows; decide)
private theorem case15_7_32:Covers case15_7 91 35 96 36:=
  checked 301 140306891075331312 rfl (by decide) (by unfold Allows; decide)
private theorem case15_7_33:Covers case15_7 91 32 96 36:=
  byIndex 34 case15_7_31 case15_7_32
private theorem case15_7_34:Covers case15_7 85 32 96 36:=
  byTotal 90 case15_7_30 case15_7_33
private theorem case15_7_35:Covers case15_7 85 37 90 40:=
  checked 301 158471163671748499 rfl (by decide) (by unfold Allows; decide)
private theorem case15_7_36:Covers case15_7 91 37 96 38:=
  checked 301 145632574333193774 rfl (by decide) (by unfold Allows; decide)
private theorem case15_7_37:Covers case15_7 91 39 93 40:=
  checked 302 162791335181145018 rfl (by decide) (by unfold Allows; decide)
private theorem case15_7_38:Covers case15_7 94 39 96 39:=
  checked 302 164837397110038136 rfl (by decide) (by unfold Allows; decide)
private theorem case15_7_39:Covers case15_7 94 40 96 40:=
  checked 303 167076958643097807 rfl (by decide) (by unfold Allows; decide)
private theorem case15_7_40:Covers case15_7 94 39 96 40:=
  byIndex 39 case15_7_38 case15_7_39
private theorem case15_7_41:Covers case15_7 91 39 96 40:=
  byTotal 93 case15_7_37 case15_7_40
private theorem case15_7_42:Covers case15_7 91 37 96 40:=
  byIndex 38 case15_7_36 case15_7_41
private theorem case15_7_43:Covers case15_7 85 37 96 40:=
  byTotal 90 case15_7_35 case15_7_42
private theorem case15_7_44:Covers case15_7 85 32 96 40:=
  byIndex 36 case15_7_34 case15_7_43
private theorem case15_7_45:Covers case15_7 73 32 96 40:=
  byTotal 84 case15_7_29 case15_7_44
private theorem case15_7_46:Covers case15_7 73 22 96 40:=
  byIndex 31 case15_7_26 case15_7_45
private theorem case15_7_47:Covers case15_7 49 22 96 40:=
  byTotal 72 case15_7_21 case15_7_46
private theorem case15_7_48:Covers case15_7 1 22 96 40:=
  byTotal 48 case15_7_18 case15_7_47
private theorem case15_7_49:Covers case15_7 1 3 96 40:=
  byIndex 21 case15_7_13 case15_7_48
private theorem case15_7_50:LowCovers case15_7 1 2 96 21:=
  checkedLow 4040944964815683 rfl (by unfold Allows; decide)
private theorem case15_7_51:LowCovers case15_7 1 22 96 40:=
  checkedLow 13852240031546224 rfl (by unfold Allows; decide)
private theorem case15_7_52:LowCovers case15_7 1 2 96 40:=
  lowIndex 21 case15_7_50 case15_7_51
theorem prefix_15_7:Priced 15 7 171990742046918476:=by
  refine ⟨501,?_,by decide,case15_7_49,case15_7_52⟩
  exact projected_short 501 501 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case16_7:=pref 16 7 92 39 14 166380527137856069
private theorem case16_7_1:Covers case16_7 1 3 46 5:=
  checked 19 11039142905460278 rfl (by decide) (by unfold Allows; decide)
private theorem case16_7_2:Covers case16_7 47 3 92 5:=
  checked 242 1332927374982574 rfl (by decide) (by unfold Allows; decide)
private theorem case16_7_3:Covers case16_7 1 3 92 5:=
  byTotal 46 case16_7_1 case16_7_2
private theorem case16_7_4:Covers case16_7 1 6 92 7:=
  checked 165 7832753294151882 rfl (by decide) (by unfold Allows; decide)
private theorem case16_7_5:Covers case16_7 1 3 92 7:=
  byIndex 5 case16_7_3 case16_7_4
private theorem case16_7_6:Covers case16_7 1 8 92 12:=
  checked 202 22731750601181270 rfl (by decide) (by unfold Allows; decide)
private theorem case16_7_7:Covers case16_7 1 3 92 12:=
  byIndex 7 case16_7_5 case16_7_6
private theorem case16_7_8:Covers case16_7 1 13 46 21:=
  checked 247 28863614197323862 rfl (by decide) (by unfold Allows; decide)
private theorem case16_7_9:Covers case16_7 47 13 92 21:=
  checked 277 49183268370400619 rfl (by decide) (by unfold Allows; decide)
private theorem case16_7_10:Covers case16_7 1 13 92 21:=
  byTotal 46 case16_7_8 case16_7_9
private theorem case16_7_11:Covers case16_7 1 3 92 21:=
  byIndex 12 case16_7_7 case16_7_10
private theorem case16_7_12:Covers case16_7 1 22 46 39:=
  checked 277 92293939543636471 rfl (by decide) (by unfold Allows; decide)
private theorem case16_7_13:Covers case16_7 47 22 69 30:=
  checked 289 73721000921037984 rfl (by decide) (by unfold Allows; decide)
private theorem case16_7_14:Covers case16_7 47 31 69 39:=
  checked 296 123502909899421320 rfl (by decide) (by unfold Allows; decide)
private theorem case16_7_15:Covers case16_7 47 22 69 39:=
  byIndex 30 case16_7_13 case16_7_14
private theorem case16_7_16:Covers case16_7 70 22 81 30:=
  checked 293 84452580853912756 rfl (by decide) (by unfold Allows; decide)
private theorem case16_7_17:Covers case16_7 82 22 92 26:=
  checked 295 63327683372764148 rfl (by decide) (by unfold Allows; decide)
private theorem case16_7_18:Covers case16_7 82 27 92 30:=
  checked 298 93486717638414472 rfl (by decide) (by unfold Allows; decide)
private theorem case16_7_19:Covers case16_7 82 22 92 30:=
  byIndex 26 case16_7_17 case16_7_18
private theorem case16_7_20:Covers case16_7 70 22 92 30:=
  byTotal 81 case16_7_16 case16_7_19
private theorem case16_7_21:Covers case16_7 70 31 81 35:=
  checked 299 104481594241066238 rfl (by decide) (by unfold Allows; decide)
private theorem case16_7_22:Covers case16_7 70 36 81 39:=
  checked 301 140583506289345359 rfl (by decide) (by unfold Allows; decide)
private theorem case16_7_23:Covers case16_7 70 31 81 39:=
  byIndex 35 case16_7_21 case16_7_22
private theorem case16_7_24:Covers case16_7 82 31 92 35:=
  checked 300 117442205605818264 rfl (by decide) (by unfold Allows; decide)
private theorem case16_7_25:Covers case16_7 82 36 87 39:=
  checked 302 149746579365225483 rfl (by decide) (by unfold Allows; decide)
private theorem case16_7_26:Covers case16_7 88 36 92 37:=
  checked 302 136370035307031953 rfl (by decide) (by unfold Allows; decide)
private theorem case16_7_27:Covers case16_7 88 38 92 39:=
  checked 303 157224285359771185 rfl (by decide) (by unfold Allows; decide)
private theorem case16_7_28:Covers case16_7 88 36 92 39:=
  byIndex 37 case16_7_26 case16_7_27
private theorem case16_7_29:Covers case16_7 82 36 92 39:=
  byTotal 87 case16_7_25 case16_7_28
private theorem case16_7_30:Covers case16_7 82 31 92 39:=
  byIndex 35 case16_7_24 case16_7_29
private theorem case16_7_31:Covers case16_7 70 31 92 39:=
  byTotal 81 case16_7_23 case16_7_30
private theorem case16_7_32:Covers case16_7 70 22 92 39:=
  byIndex 30 case16_7_20 case16_7_31
private theorem case16_7_33:Covers case16_7 47 22 92 39:=
  byTotal 69 case16_7_15 case16_7_32
private theorem case16_7_34:Covers case16_7 1 22 92 39:=
  byTotal 46 case16_7_12 case16_7_33
private theorem case16_7_35:Covers case16_7 1 3 92 39:=
  byIndex 21 case16_7_11 case16_7_34
private theorem case16_7_36:LowCovers case16_7 1 2 92 20:=
  checkedLow 3493489341632128 rfl (by unfold Allows; decide)
private theorem case16_7_37:LowCovers case16_7 1 21 92 39:=
  checkedLow 12545107778520468 rfl (by unfold Allows; decide)
private theorem case16_7_38:LowCovers case16_7 1 2 92 39:=
  lowIndex 20 case16_7_36 case16_7_37
theorem prefix_16_7:Priced 16 7 166380527137856069:=by
  refine ⟨510,?_,by decide,case16_7_35,case16_7_38⟩
  exact projected_short 510 510 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case17_7:=pref 17 7 88 38 14 160770311031812305
private theorem case17_7_1:Covers case17_7 1 3 88 5:=
  checked 38 9605393830936484 rfl (by decide) (by unfold Allows; decide)
private theorem case17_7_2:Covers case17_7 1 6 88 7:=
  checked 175 7017865019576914 rfl (by decide) (by unfold Allows; decide)
private theorem case17_7_3:Covers case17_7 1 3 88 7:=
  byIndex 5 case17_7_1 case17_7_2
private theorem case17_7_4:Covers case17_7 1 8 88 11:=
  checked 210 13365283323170098 rfl (by decide) (by unfold Allows; decide)
private theorem case17_7_5:Covers case17_7 1 3 88 11:=
  byIndex 7 case17_7_3 case17_7_4
private theorem case17_7_6:Covers case17_7 1 12 88 20:=
  checked 246 42411445360867882 rfl (by decide) (by unfold Allows; decide)
private theorem case17_7_7:Covers case17_7 1 3 88 20:=
  byIndex 11 case17_7_5 case17_7_6
private theorem case17_7_8:Covers case17_7 1 21 44 38:=
  checked 277 77329751990190643 rfl (by decide) (by unfold Allows; decide)
private theorem case17_7_9:Covers case17_7 45 21 66 29:=
  checked 290 59315735607913588 rfl (by decide) (by unfold Allows; decide)
private theorem case17_7_10:Covers case17_7 45 30 66 38:=
  checked 297 103311140313452176 rfl (by decide) (by unfold Allows; decide)
private theorem case17_7_11:Covers case17_7 45 21 66 38:=
  byIndex 29 case17_7_9 case17_7_10
private theorem case17_7_12:Covers case17_7 67 21 88 29:=
  checked 294 76858719767554069 rfl (by decide) (by unfold Allows; decide)
private theorem case17_7_13:Covers case17_7 67 30 77 38:=
  checked 299 118416263733344894 rfl (by decide) (by unfold Allows; decide)
private theorem case17_7_14:Covers case17_7 78 30 88 34:=
  checked 300 110022020051028807 rfl (by decide) (by unfold Allows; decide)
private theorem case17_7_15:Covers case17_7 78 35 88 38:=
  checked 302 132755986534136057 rfl (by decide) (by unfold Allows; decide)
private theorem case17_7_16:Covers case17_7 78 30 88 38:=
  byIndex 34 case17_7_14 case17_7_15
private theorem case17_7_17:Covers case17_7 67 30 88 38:=
  byTotal 77 case17_7_13 case17_7_16
private theorem case17_7_18:Covers case17_7 67 21 88 38:=
  byIndex 29 case17_7_12 case17_7_17
private theorem case17_7_19:Covers case17_7 45 21 88 38:=
  byTotal 66 case17_7_11 case17_7_18
private theorem case17_7_20:Covers case17_7 1 21 88 38:=
  byTotal 44 case17_7_8 case17_7_19
private theorem case17_7_21:Covers case17_7 1 3 88 38:=
  byIndex 20 case17_7_7 case17_7_20
private theorem case17_7_22:LowCovers case17_7 1 2 88 20:=
  checkedLow 3324212643563132 rfl (by unfold Allows; decide)
private theorem case17_7_23:LowCovers case17_7 1 21 88 38:=
  checkedLow 11319317284771805 rfl (by unfold Allows; decide)
private theorem case17_7_24:LowCovers case17_7 1 2 88 38:=
  lowIndex 20 case17_7_22 case17_7_23
theorem prefix_17_7:Priced 17 7 160770311031812305:=by
  refine ⟨520,?_,by decide,case17_7_21,case17_7_24⟩
  exact projected_short 520 520 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case18_7:=pref 18 7 83 37 14 155160093574488806
private theorem case18_7_1:Covers case18_7 1 3 83 5:=
  checked 57 5818838485846998 rfl (by decide) (by unfold Allows; decide)
private theorem case18_7_2:Covers case18_7 1 6 83 7:=
  checked 185 6220576929447909 rfl (by decide) (by unfold Allows; decide)
private theorem case18_7_3:Covers case18_7 1 3 83 7:=
  byIndex 5 case18_7_1 case18_7_2
private theorem case18_7_4:Covers case18_7 1 8 83 11:=
  checked 218 12080814337182587 rfl (by decide) (by unfold Allows; decide)
private theorem case18_7_5:Covers case18_7 1 3 83 11:=
  byIndex 7 case18_7_3 case18_7_4
private theorem case18_7_6:Covers case18_7 1 12 83 20:=
  checked 251 39079963544840676 rfl (by decide) (by unfold Allows; decide)
private theorem case18_7_7:Covers case18_7 1 3 83 20:=
  byIndex 11 case18_7_5 case18_7_6
private theorem case18_7_8:Covers case18_7 1 21 42 37:=
  checked 280 71439820770225593 rfl (by decide) (by unfold Allows; decide)
private theorem case18_7_9:Covers case18_7 43 21 63 29:=
  checked 292 56107916727463611 rfl (by decide) (by unfold Allows; decide)
private theorem case18_7_10:Covers case18_7 43 30 63 37:=
  checked 298 96304341575898265 rfl (by decide) (by unfold Allows; decide)
private theorem case18_7_11:Covers case18_7 43 21 63 37:=
  byIndex 29 case18_7_9 case18_7_10
private theorem case18_7_12:Covers case18_7 64 21 83 29:=
  checked 295 72178443748823797 rfl (by decide) (by unfold Allows; decide)
private theorem case18_7_13:Covers case18_7 64 30 83 37:=
  checked 300 123865259539024939 rfl (by decide) (by unfold Allows; decide)
private theorem case18_7_14:Covers case18_7 64 21 83 37:=
  byIndex 29 case18_7_12 case18_7_13
private theorem case18_7_15:Covers case18_7 43 21 83 37:=
  byTotal 63 case18_7_11 case18_7_14
private theorem case18_7_16:Covers case18_7 1 21 83 37:=
  byTotal 42 case18_7_8 case18_7_15
private theorem case18_7_17:Covers case18_7 1 3 83 37:=
  byIndex 20 case18_7_7 case18_7_16
private theorem case18_7_18:LowCovers case18_7 1 2 83 19:=
  checkedLow 2807989385109573 rfl (by unfold Allows; decide)
private theorem case18_7_19:LowCovers case18_7 1 20 83 37:=
  checkedLow 10018313554090350 rfl (by unfold Allows; decide)
private theorem case18_7_20:LowCovers case18_7 1 2 83 37:=
  lowIndex 19 case18_7_18 case18_7_19
theorem prefix_18_7:Priced 18 7 155160093574488806:=by
  refine ⟨531,?_,by decide,case18_7_17,case18_7_20⟩
  exact projected_short 531 531 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case19_7:=pref 19 7 79 36 13 149549874602235777
private theorem case19_7_1:Covers case19_7 1 3 79 5:=
  checked 77 4002654658296791 rfl (by decide) (by unfold Allows; decide)
private theorem case19_7_2:Covers case19_7 1 6 79 7:=
  checked 194 5612723317369616 rfl (by decide) (by unfold Allows; decide)
private theorem case19_7_3:Covers case19_7 1 3 79 7:=
  byIndex 5 case19_7_1 case19_7_2
private theorem case19_7_4:Covers case19_7 1 8 79 11:=
  checked 225 11088765976830346 rfl (by decide) (by unfold Allows; decide)
private theorem case19_7_5:Covers case19_7 1 3 79 11:=
  byIndex 7 case19_7_3 case19_7_4
private theorem case19_7_6:Covers case19_7 1 12 79 19:=
  checked 256 35078193467667292 rfl (by decide) (by unfold Allows; decide)
private theorem case19_7_7:Covers case19_7 1 3 79 19:=
  byIndex 11 case19_7_5 case19_7_6
private theorem case19_7_8:Covers case19_7 1 20 40 36:=
  checked 281 66376142426655570 rfl (by decide) (by unfold Allows; decide)
private theorem case19_7_9:Covers case19_7 41 20 60 28:=
  checked 292 52100117145096494 rfl (by decide) (by unfold Allows; decide)
private theorem case19_7_10:Covers case19_7 41 29 60 36:=
  checked 299 89526929642920853 rfl (by decide) (by unfold Allows; decide)
private theorem case19_7_11:Covers case19_7 41 20 60 36:=
  byIndex 28 case19_7_9 case19_7_10
private theorem case19_7_12:Covers case19_7 61 20 79 28:=
  checked 296 66735012216928894 rfl (by decide) (by unfold Allows; decide)
private theorem case19_7_13:Covers case19_7 61 29 79 36:=
  checked 301 115130464137305095 rfl (by decide) (by unfold Allows; decide)
private theorem case19_7_14:Covers case19_7 61 20 79 36:=
  byIndex 28 case19_7_12 case19_7_13
private theorem case19_7_15:Covers case19_7 41 20 79 36:=
  byTotal 60 case19_7_11 case19_7_14
private theorem case19_7_16:Covers case19_7 1 20 79 36:=
  byTotal 40 case19_7_8 case19_7_15
private theorem case19_7_17:Covers case19_7 1 3 79 36:=
  byIndex 19 case19_7_7 case19_7_16
private theorem case19_7_18:LowCovers case19_7 1 2 79 19:=
  checkedLow 2656312170076793 rfl (by unfold Allows; decide)
private theorem case19_7_19:LowCovers case19_7 1 20 79 36:=
  checkedLow 8956108888355619 rfl (by unfold Allows; decide)
private theorem case19_7_20:LowCovers case19_7 1 2 79 36:=
  lowIndex 19 case19_7_18 case19_7_19
theorem prefix_19_7:Priced 19 7 149549874602235777:=by
  refine ⟨543,?_,by decide,case19_7_17,case19_7_20⟩
  exact projected_short 543 543 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case20_7:=pref 20 7 74 35 13 143939653942052007
private theorem case20_7_1:Covers case20_7 1 3 74 7:=
  checked 96 11368088127968443 rfl (by decide) (by unfold Allows; decide)
private theorem case20_7_2:Covers case20_7 1 8 74 11:=
  checked 233 9977065952813843 rfl (by decide) (by unfold Allows; decide)
private theorem case20_7_3:Covers case20_7 1 3 74 11:=
  byIndex 7 case20_7_1 case20_7_2
private theorem case20_7_4:Covers case20_7 1 12 74 19:=
  checked 261 32119331963434056 rfl (by decide) (by unfold Allows; decide)
private theorem case20_7_5:Covers case20_7 1 3 74 19:=
  byIndex 11 case20_7_3 case20_7_4
private theorem case20_7_6:Covers case20_7 1 20 37 35:=
  checked 285 52403711075412981 rfl (by decide) (by unfold Allows; decide)
private theorem case20_7_7:Covers case20_7 38 20 56 35:=
  checked 294 74128563301487162 rfl (by decide) (by unfold Allows; decide)
private theorem case20_7_8:Covers case20_7 57 20 74 27:=
  checked 297 60710677636363291 rfl (by decide) (by unfold Allows; decide)
private theorem case20_7_9:Covers case20_7 57 28 74 35:=
  checked 302 93477678381565253 rfl (by decide) (by unfold Allows; decide)
private theorem case20_7_10:Covers case20_7 57 20 74 35:=
  byIndex 27 case20_7_8 case20_7_9
private theorem case20_7_11:Covers case20_7 38 20 74 35:=
  byTotal 56 case20_7_7 case20_7_10
private theorem case20_7_12:Covers case20_7 1 20 74 35:=
  byTotal 37 case20_7_6 case20_7_11
private theorem case20_7_13:Covers case20_7 1 3 74 35:=
  byIndex 19 case20_7_5 case20_7_12
private theorem case20_7_14:LowCovers case20_7 1 2 74 35:=
  checkedLow 7830144049571194 rfl (by unfold Allows; decide)
theorem prefix_20_7:Priced 20 7 143939653942052007:=by
  refine ⟨556,?_,by decide,case20_7_13,case20_7_14⟩
  exact projected_short 556 556 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case21_7:=pref 21 7 69 34 12 138329431411584866
private theorem case21_7_1:Covers case21_7 1 3 69 6:=
  checked 116 7787486026119179 rfl (by decide) (by unfold Allows; decide)
private theorem case21_7_2:Covers case21_7 1 7 69 10:=
  checked 229 8876771201305447 rfl (by decide) (by unfold Allows; decide)
private theorem case21_7_3:Covers case21_7 1 3 69 10:=
  byIndex 6 case21_7_1 case21_7_2
private theorem case21_7_4:Covers case21_7 1 11 69 18:=
  checked 262 28736739595317848 rfl (by decide) (by unfold Allows; decide)
private theorem case21_7_5:Covers case21_7 1 3 69 18:=
  byIndex 10 case21_7_3 case21_7_4
private theorem case21_7_6:Covers case21_7 1 19 35 34:=
  checked 286 49408657622951926 rfl (by decide) (by unfold Allows; decide)
private theorem case21_7_7:Covers case21_7 36 19 52 34:=
  checked 295 67168072983784273 rfl (by decide) (by unfold Allows; decide)
private theorem case21_7_8:Covers case21_7 53 19 69 26:=
  checked 298 46794150102031020 rfl (by decide) (by unfold Allows; decide)
private theorem case21_7_9:Covers case21_7 53 27 69 34:=
  checked 303 85048805254758789 rfl (by decide) (by unfold Allows; decide)
private theorem case21_7_10:Covers case21_7 53 19 69 34:=
  byIndex 26 case21_7_8 case21_7_9
private theorem case21_7_11:Covers case21_7 36 19 69 34:=
  byTotal 52 case21_7_7 case21_7_10
private theorem case21_7_12:Covers case21_7 1 19 69 34:=
  byTotal 35 case21_7_6 case21_7_11
private theorem case21_7_13:Covers case21_7 1 3 69 34:=
  byIndex 18 case21_7_5 case21_7_12
private theorem case21_7_14:LowCovers case21_7 1 2 69 34:=
  checkedLow 6791184966968800 rfl (by unfold Allows; decide)
theorem prefix_21_7:Priced 21 7 138329431411584866:=by
  refine ⟨571,?_,by decide,case21_7_13,case21_7_14⟩
  exact projected_short 571 571 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case22_7:=pref 22 7 64 32 12 132719206819130310
private theorem case22_7_1:Covers case22_7 1 3 64 6:=
  checked 135 6119838303725468 rfl (by decide) (by unfold Allows; decide)
private theorem case22_7_2:Covers case22_7 1 7 64 10:=
  checked 238 7873505894036313 rfl (by decide) (by unfold Allows; decide)
private theorem case22_7_3:Covers case22_7 1 3 64 10:=
  byIndex 6 case22_7_1 case22_7_2
private theorem case22_7_4:Covers case22_7 1 11 64 17:=
  checked 267 19607898344930843 rfl (by decide) (by unfold Allows; decide)
private theorem case22_7_5:Covers case22_7 1 3 64 17:=
  byIndex 10 case22_7_3 case22_7_4
private theorem case22_7_6:Covers case22_7 1 18 64 32:=
  checked 287 70893946673707814 rfl (by decide) (by unfold Allows; decide)
private theorem case22_7_7:Covers case22_7 1 3 64 32:=
  byIndex 17 case22_7_5 case22_7_6
private theorem case22_7_8:LowCovers case22_7 1 2 64 32:=
  checkedLow 5530919126133824 rfl (by unfold Allows; decide)
theorem prefix_22_7:Priced 22 7 132719206819130310:=by
  refine ⟨588,?_,by decide,case22_7_7,case22_7_8⟩
  exact projected_short 588 588 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case23_7:=pref 23 7 58 31 12 127108979963632876
private theorem case23_7_1:Covers case23_7 1 3 58 10:=
  checked 154 11651111055974660 rfl (by decide) (by unfold Allows; decide)
private theorem case23_7_2:Covers case23_7 1 11 58 17:=
  checked 273 17304069795763571 rfl (by decide) (by unfold Allows; decide)
private theorem case23_7_3:Covers case23_7 1 3 58 17:=
  byIndex 10 case23_7_1 case23_7_2
private theorem case23_7_4:Covers case23_7 1 18 58 31:=
  checked 291 61829291219364009 rfl (by decide) (by unfold Allows; decide)
private theorem case23_7_5:Covers case23_7 1 3 58 31:=
  byIndex 17 case23_7_3 case23_7_4
private theorem case23_7_6:LowCovers case23_7 1 2 58 31:=
  checkedLow 4590329502728774 rfl (by unfold Allows; decide)
theorem prefix_23_7:Priced 23 7 127108979963632876:=by
  refine ⟨608,?_,by decide,case23_7_5,case23_7_6⟩
  exact projected_short 608 608 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case24_7:=pref 24 7 53 29 11 121498750634685684
private theorem case24_7_1:Covers case24_7 1 3 53 9:=
  checked 174 8659750372438464 rfl (by decide) (by unfold Allows; decide)
private theorem case24_7_2:Covers case24_7 1 10 53 16:=
  checked 274 15089681902693736 rfl (by decide) (by unfold Allows; decide)
private theorem case24_7_3:Covers case24_7 1 3 53 16:=
  byIndex 9 case24_7_1 case24_7_2
private theorem case24_7_4:Covers case24_7 1 17 53 29:=
  checked 293 46332337325931001 rfl (by decide) (by unfold Allows; decide)
private theorem case24_7_5:Covers case24_7 1 3 53 29:=
  byIndex 16 case24_7_3 case24_7_4
private theorem case24_7_6:LowCovers case24_7 1 2 53 29:=
  checkedLow 3622456247949808 rfl (by unfold Allows; decide)
theorem prefix_24_7:Priced 24 7 121498750634685684:=by
  refine ⟨631,?_,by decide,case24_7_5,case24_7_6⟩
  exact projected_short 631 631 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case25_7:=pref 25 7 46 27 10 115888518612530440
private theorem case25_7_1:Covers case25_7 1 3 46 9:=
  checked 193 6689550355781198 rfl (by decide) (by unfold Allows; decide)
private theorem case25_7_2:Covers case25_7 1 10 46 15:=
  checked 280 12214969214966878 rfl (by decide) (by unfold Allows; decide)
private theorem case25_7_3:Covers case25_7 1 3 46 15:=
  byIndex 9 case25_7_1 case25_7_2
private theorem case25_7_4:Covers case25_7 1 16 46 27:=
  checked 295 38000288890723654 rfl (by decide) (by unfold Allows; decide)
private theorem case25_7_5:Covers case25_7 1 3 46 27:=
  byIndex 15 case25_7_3 case25_7_4
private theorem case25_7_6:LowCovers case25_7 1 2 46 27:=
  checkedLow 2639565322792566 rfl (by unfold Allows; decide)
theorem prefix_25_7:Priced 25 7 115888518612530440:=by
  refine ⟨659,?_,by decide,case25_7_5,case25_7_6⟩
  exact projected_short 659 659 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case26_7:=pref 26 7 39 25 10 110278283668057430
private theorem case26_7_1:Covers case26_7 1 3 39 14:=
  checked 212 10137187006324588 rfl (by decide) (by unfold Allows; decide)
private theorem case26_7_2:Covers case26_7 1 15 39 25:=
  checked 297 25817060166781308 rfl (by decide) (by unfold Allows; decide)
private theorem case26_7_3:Covers case26_7 1 3 39 25:=
  byIndex 14 case26_7_1 case26_7_2
private theorem case26_7_4:LowCovers case26_7 1 2 39 25:=
  checkedLow 1837564900436134 rfl (by unfold Allows; decide)
theorem prefix_26_7:Priced 26 7 110278283668057430:=by
  refine ⟨696,?_,by decide,case26_7_3,case26_7_4⟩
  exact projected_short 696 696 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case27_7:=pref 27 7 31 23 9 104668045562805524
private theorem case27_7_1:Covers case27_7 1 3 31 13:=
  checked 232 6900359756173820 rfl (by decide) (by unfold Allows; decide)
private theorem case27_7_2:Covers case27_7 1 14 31 23:=
  checked 300 15967844987226120 rfl (by decide) (by unfold Allows; decide)
private theorem case27_7_3:Covers case27_7 1 3 31 23:=
  byIndex 13 case27_7_1 case27_7_2
private theorem case27_7_4:LowCovers case27_7 1 2 31 23:=
  checkedLow 1142121726407081 rfl (by unfold Allows; decide)
theorem prefix_27_7:Priced 27 7 104668045562805524:=by
  refine ⟨747,?_,by decide,case27_7_3,case27_7_4⟩
  exact projected_short 747 747 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case28_7:=pref 28 7 20 18 8 99057804048962176
private theorem case28_7_1:Covers case28_7 1 3 20 18:=
  checked 251 9239551158833799 rfl (by decide) (by unfold Allows; decide)
private theorem case28_7_2:LowCovers case28_7 1 2 20 18:=
  checkedLow 390020710931217 rfl (by unfold Allows; decide)
theorem prefix_28_7:Priced 28 7 99057804048962176:=by
  refine ⟨839,?_,by decide,case28_7_1,case28_7_2⟩
  exact projected_short 839 839 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case29_7:=pref 29 7 1 11 5 93447558869363422
private theorem case29_7_1:Covers case29_7 1 3 1 11:=
  checked 270 1321361808393060 rfl (by decide) (by unfold Allows; decide)
private theorem case29_7_2:LowCovers case29_7 1 2 1 11:=
  checkedLow 70460514717656 rfl (by unfold Allows; decide)
theorem prefix_29_7:Priced 29 7 93447558869363422:=by
  refine ⟨1077,?_,by decide,case29_7_1,case29_7_2⟩
  exact projected_short 829 829 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case10_8:=pref 10 8 105 38 14 169333225649661876
private theorem case10_8_1:Covers case10_8 1 3 27 5:=
  checked 11 12935590976918999 rfl (by decide) (by unfold Allows; decide)
private theorem case10_8_2:Covers case10_8 28 3 53 5:=
  checked 201 934421696631314 rfl (by decide) (by unfold Allows; decide)
private theorem case10_8_3:Covers case10_8 1 3 53 5:=
  byTotal 27 case10_8_1 case10_8_2
private theorem case10_8_4:Covers case10_8 54 3 105 5:=
  checked 246 1468271039133542 rfl (by decide) (by unfold Allows; decide)
private theorem case10_8_5:Covers case10_8 1 3 105 5:=
  byTotal 53 case10_8_3 case10_8_4
private theorem case10_8_6:Covers case10_8 1 6 105 7:=
  checked 155 9493151752521766 rfl (by decide) (by unfold Allows; decide)
private theorem case10_8_7:Covers case10_8 1 3 105 7:=
  byIndex 5 case10_8_5 case10_8_6
private theorem case10_8_8:Covers case10_8 1 8 105 11:=
  checked 195 17143125875353403 rfl (by decide) (by unfold Allows; decide)
private theorem case10_8_9:Covers case10_8 1 3 105 11:=
  byIndex 7 case10_8_7 case10_8_8
private theorem case10_8_10:Covers case10_8 1 12 105 20:=
  checked 236 52438622161895190 rfl (by decide) (by unfold Allows; decide)
private theorem case10_8_11:Covers case10_8 1 3 105 20:=
  byIndex 11 case10_8_9 case10_8_10
private theorem case10_8_12:Covers case10_8 1 21 27 38:=
  checked 272 73195296518150229 rfl (by decide) (by unfold Allows; decide)
private theorem case10_8_13:Covers case10_8 28 21 53 38:=
  checked 281 92011089354855198 rfl (by decide) (by unfold Allows; decide)
private theorem case10_8_14:Covers case10_8 1 21 53 38:=
  byTotal 27 case10_8_12 case10_8_13
private theorem case10_8_15:Covers case10_8 54 21 79 29:=
  checked 288 71066364373264768 rfl (by decide) (by unfold Allows; decide)
private theorem case10_8_16:Covers case10_8 54 30 79 38:=
  checked 295 124312955351825808 rfl (by decide) (by unfold Allows; decide)
private theorem case10_8_17:Covers case10_8 54 21 79 38:=
  byIndex 29 case10_8_15 case10_8_16
private theorem case10_8_18:Covers case10_8 80 21 105 29:=
  checked 292 91435320911984157 rfl (by decide) (by unfold Allows; decide)
private theorem case10_8_19:Covers case10_8 80 30 92 34:=
  checked 298 115908494292418981 rfl (by decide) (by unfold Allows; decide)
private theorem case10_8_20:Covers case10_8 80 35 92 38:=
  checked 300 140165992948243803 rfl (by decide) (by unfold Allows; decide)
private theorem case10_8_21:Covers case10_8 80 30 92 38:=
  byIndex 34 case10_8_19 case10_8_20
private theorem case10_8_22:Covers case10_8 93 30 105 34:=
  checked 299 130630320151117697 rfl (by decide) (by unfold Allows; decide)
private theorem case10_8_23:Covers case10_8 93 35 99 38:=
  checked 301 149423436805188868 rfl (by decide) (by unfold Allows; decide)
private theorem case10_8_24:Covers case10_8 100 35 105 36:=
  checked 301 152020114678012068 rfl (by decide) (by unfold Allows; decide)
private theorem case10_8_25:Covers case10_8 100 37 105 38:=
  checked 302 157209729522112275 rfl (by decide) (by unfold Allows; decide)
private theorem case10_8_26:Covers case10_8 100 35 105 38:=
  byIndex 36 case10_8_24 case10_8_25
private theorem case10_8_27:Covers case10_8 93 35 105 38:=
  byTotal 99 case10_8_23 case10_8_26
private theorem case10_8_28:Covers case10_8 93 30 105 38:=
  byIndex 34 case10_8_22 case10_8_27
private theorem case10_8_29:Covers case10_8 80 30 105 38:=
  byTotal 92 case10_8_21 case10_8_28
private theorem case10_8_30:Covers case10_8 80 21 105 38:=
  byIndex 29 case10_8_18 case10_8_29
private theorem case10_8_31:Covers case10_8 54 21 105 38:=
  byTotal 79 case10_8_17 case10_8_30
private theorem case10_8_32:Covers case10_8 1 21 105 38:=
  byTotal 53 case10_8_14 case10_8_31
private theorem case10_8_33:Covers case10_8 1 3 105 38:=
  byIndex 20 case10_8_11 case10_8_32
private theorem case10_8_34:LowCovers case10_8 1 2 105 20:=
  checkedLow 4043638610356365 rfl (by unfold Allows; decide)
private theorem case10_8_35:LowCovers case10_8 1 21 105 38:=
  checkedLow 14086304441565192 rfl (by unfold Allows; decide)
private theorem case10_8_36:LowCovers case10_8 1 2 105 38:=
  lowIndex 20 case10_8_34 case10_8_35
theorem prefix_10_8:Priced 10 8 169333225649661876:=by
  refine ⟨506,?_,by decide,case10_8_33,case10_8_36⟩
  exact projected_short 506 506 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case11_8:=pref 11 8 101 37 14 160972248497260151
private theorem case11_8_1:Covers case11_8 1 3 51 5:=
  checked 19 12243136347142608 rfl (by decide) (by unfold Allows; decide)
private theorem case11_8_2:Covers case11_8 52 3 101 5:=
  checked 248 1398570383882634 rfl (by decide) (by unfold Allows; decide)
private theorem case11_8_3:Covers case11_8 1 3 101 5:=
  byTotal 51 case11_8_1 case11_8_2
private theorem case11_8_4:Covers case11_8 1 6 101 7:=
  checked 165 8516489627244216 rfl (by decide) (by unfold Allows; decide)
private theorem case11_8_5:Covers case11_8 1 3 101 7:=
  byIndex 5 case11_8_3 case11_8_4
private theorem case11_8_6:Covers case11_8 1 8 101 11:=
  checked 202 15841406331623062 rfl (by decide) (by unfold Allows; decide)
private theorem case11_8_7:Covers case11_8 1 3 101 11:=
  byIndex 7 case11_8_5 case11_8_6
private theorem case11_8_8:Covers case11_8 1 12 101 20:=
  checked 241 49230237851281987 rfl (by decide) (by unfold Allows; decide)
private theorem case11_8_9:Covers case11_8 1 3 101 20:=
  byIndex 11 case11_8_7 case11_8_8
private theorem case11_8_10:Covers case11_8 1 21 51 37:=
  checked 275 89062014540583469 rfl (by decide) (by unfold Allows; decide)
private theorem case11_8_11:Covers case11_8 52 21 76 29:=
  checked 289 68077870904996093 rfl (by decide) (by unfold Allows; decide)
private theorem case11_8_12:Covers case11_8 52 30 76 37:=
  checked 296 116887378791635594 rfl (by decide) (by unfold Allows; decide)
private theorem case11_8_13:Covers case11_8 52 21 76 37:=
  byIndex 29 case11_8_11 case11_8_12
private theorem case11_8_14:Covers case11_8 77 21 101 29:=
  checked 294 87227895815743905 rfl (by decide) (by unfold Allows; decide)
private theorem case11_8_15:Covers case11_8 77 30 89 33:=
  checked 299 109341423059973727 rfl (by decide) (by unfold Allows; decide)
private theorem case11_8_16:Covers case11_8 77 34 89 37:=
  checked 300 133011728027644163 rfl (by decide) (by unfold Allows; decide)
private theorem case11_8_17:Covers case11_8 77 30 89 37:=
  byIndex 33 case11_8_15 case11_8_16
private theorem case11_8_18:Covers case11_8 90 30 101 33:=
  checked 300 122588508521047682 rfl (by decide) (by unfold Allows; decide)
private theorem case11_8_19:Covers case11_8 90 34 95 37:=
  checked 301 140744537639333587 rfl (by decide) (by unfold Allows; decide)
private theorem case11_8_20:Covers case11_8 96 34 101 35:=
  checked 302 126676350746899649 rfl (by decide) (by unfold Allows; decide)
private theorem case11_8_21:Covers case11_8 96 36 101 37:=
  checked 303 147830155156418391 rfl (by decide) (by unfold Allows; decide)
private theorem case11_8_22:Covers case11_8 96 34 101 37:=
  byIndex 35 case11_8_20 case11_8_21
private theorem case11_8_23:Covers case11_8 90 34 101 37:=
  byTotal 95 case11_8_19 case11_8_22
private theorem case11_8_24:Covers case11_8 90 30 101 37:=
  byIndex 33 case11_8_18 case11_8_23
private theorem case11_8_25:Covers case11_8 77 30 101 37:=
  byTotal 89 case11_8_17 case11_8_24
private theorem case11_8_26:Covers case11_8 77 21 101 37:=
  byIndex 29 case11_8_14 case11_8_25
private theorem case11_8_27:Covers case11_8 52 21 101 37:=
  byTotal 76 case11_8_13 case11_8_26
private theorem case11_8_28:Covers case11_8 1 21 101 37:=
  byTotal 51 case11_8_10 case11_8_27
private theorem case11_8_29:Covers case11_8 1 3 101 37:=
  byIndex 20 case11_8_9 case11_8_28
private theorem case11_8_30:LowCovers case11_8 1 2 101 19:=
  checkedLow 3490536852757083 rfl (by unfold Allows; decide)
private theorem case11_8_31:LowCovers case11_8 1 20 101 37:=
  checkedLow 12790714583415216 rfl (by unfold Allows; decide)
private theorem case11_8_32:LowCovers case11_8 1 2 101 37:=
  lowIndex 19 case11_8_30 case11_8_31
theorem prefix_11_8:Priced 11 8 160972248497260151:=by
  refine ⟨515,?_,by decide,case11_8_29,case11_8_32⟩
  exact projected_short 515 515 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case12_8:=pref 12 8 97 36 14 152611270779097707
private theorem case12_8_1:Covers case12_8 1 3 97 5:=
  checked 38 10576038377227460 rfl (by decide) (by unfold Allows; decide)
private theorem case12_8_2:Covers case12_8 1 6 97 7:=
  checked 175 7656960114671643 rfl (by decide) (by unfold Allows; decide)
private theorem case12_8_3:Covers case12_8 1 3 97 7:=
  byIndex 5 case12_8_1 case12_8_2
private theorem case12_8_4:Covers case12_8 1 8 97 11:=
  checked 210 14551208227538441 rfl (by decide) (by unfold Allows; decide)
private theorem case12_8_5:Covers case12_8 1 3 97 11:=
  byIndex 7 case12_8_3 case12_8_4
private theorem case12_8_6:Covers case12_8 1 12 97 19:=
  checked 246 44554951814071868 rfl (by decide) (by unfold Allows; decide)
private theorem case12_8_7:Covers case12_8 1 3 97 19:=
  byIndex 11 case12_8_5 case12_8_6
private theorem case12_8_8:Covers case12_8 1 20 49 36:=
  checked 275 83930812433236612 rfl (by decide) (by unfold Allows; decide)
private theorem case12_8_9:Covers case12_8 50 20 73 28:=
  checked 290 63537611511335364 rfl (by decide) (by unfold Allows; decide)
private theorem case12_8_10:Covers case12_8 50 29 73 36:=
  checked 297 109692672659642348 rfl (by decide) (by unfold Allows; decide)
private theorem case12_8_11:Covers case12_8 50 20 73 36:=
  byIndex 28 case12_8_9 case12_8_10
private theorem case12_8_12:Covers case12_8 74 20 97 28:=
  checked 294 81747542275975155 rfl (by decide) (by unfold Allows; decide)
private theorem case12_8_13:Covers case12_8 74 29 85 32:=
  checked 299 89640305989081759 rfl (by decide) (by unfold Allows; decide)
private theorem case12_8_14:Covers case12_8 74 33 85 36:=
  checked 301 124180841360799666 rfl (by decide) (by unfold Allows; decide)
private theorem case12_8_15:Covers case12_8 74 29 85 36:=
  byIndex 32 case12_8_13 case12_8_14
private theorem case12_8_16:Covers case12_8 86 29 97 32:=
  checked 300 101092633304204469 rfl (by decide) (by unfold Allows; decide)
private theorem case12_8_17:Covers case12_8 86 33 97 36:=
  checked 302 139840581609960936 rfl (by decide) (by unfold Allows; decide)
private theorem case12_8_18:Covers case12_8 86 29 97 36:=
  byIndex 32 case12_8_16 case12_8_17
private theorem case12_8_19:Covers case12_8 74 29 97 36:=
  byTotal 85 case12_8_15 case12_8_18
private theorem case12_8_20:Covers case12_8 74 20 97 36:=
  byIndex 28 case12_8_12 case12_8_19
private theorem case12_8_21:Covers case12_8 50 20 97 36:=
  byTotal 73 case12_8_11 case12_8_20
private theorem case12_8_22:Covers case12_8 1 20 97 36:=
  byTotal 49 case12_8_8 case12_8_21
private theorem case12_8_23:Covers case12_8 1 3 97 36:=
  byIndex 19 case12_8_7 case12_8_22
private theorem case12_8_24:LowCovers case12_8 1 2 97 19:=
  checkedLow 3338859637724303 rfl (by unfold Allows; decide)
private theorem case12_8_25:LowCovers case12_8 1 20 97 36:=
  checkedLow 11575501640045973 rfl (by unfold Allows; decide)
private theorem case12_8_26:LowCovers case12_8 1 2 97 36:=
  lowIndex 19 case12_8_24 case12_8_25
theorem prefix_12_8:Priced 12 8 152611270779097707:=by
  refine ⟨524,?_,by decide,case12_8_23,case12_8_26⟩
  exact projected_short 524 524 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case13_8:=pref 13 8 92 35 13 144250292387633250
private theorem case13_8_1:Covers case13_8 1 3 92 5:=
  checked 57 6436468286366211 rfl (by decide) (by unfold Allows; decide)
private theorem case13_8_2:Covers case13_8 1 6 92 7:=
  checked 185 6821338322032680 rfl (by decide) (by unfold Allows; decide)
private theorem case13_8_3:Covers case13_8 1 3 92 7:=
  byIndex 5 case13_8_1 case13_8_2
private theorem case13_8_4:Covers case13_8 1 8 92 11:=
  checked 218 13220269689327253 rfl (by decide) (by unfold Allows; decide)
private theorem case13_8_5:Covers case13_8 1 3 92 11:=
  byIndex 7 case13_8_3 case13_8_4
private theorem case13_8_6:Covers case13_8 1 12 92 19:=
  checked 251 41288482989605867 rfl (by decide) (by unfold Allows; decide)
private theorem case13_8_7:Covers case13_8 1 3 92 19:=
  byIndex 11 case13_8_5 case13_8_6
private theorem case13_8_8:Covers case13_8 1 20 46 35:=
  checked 278 67559602846972830 rfl (by decide) (by unfold Allows; decide)
private theorem case13_8_9:Covers case13_8 47 20 69 27:=
  checked 291 58370802285965426 rfl (by decide) (by unfold Allows; decide)
private theorem case13_8_10:Covers case13_8 47 28 69 35:=
  checked 298 89776653953741308 rfl (by decide) (by unfold Allows; decide)
private theorem case13_8_11:Covers case13_8 47 20 69 35:=
  byIndex 27 case13_8_9 case13_8_10
private theorem case13_8_12:Covers case13_8 70 20 92 27:=
  checked 295 75345240329048565 rfl (by decide) (by unfold Allows; decide)
private theorem case13_8_13:Covers case13_8 70 28 81 35:=
  checked 300 103297634762733608 rfl (by decide) (by unfold Allows; decide)
private theorem case13_8_14:Covers case13_8 82 28 92 31:=
  checked 301 93455818360895718 rfl (by decide) (by unfold Allows; decide)
private theorem case13_8_15:Covers case13_8 82 32 92 35:=
  checked 303 114965512233604296 rfl (by decide) (by unfold Allows; decide)
private theorem case13_8_16:Covers case13_8 82 28 92 35:=
  byIndex 31 case13_8_14 case13_8_15
private theorem case13_8_17:Covers case13_8 70 28 92 35:=
  byTotal 81 case13_8_13 case13_8_16
private theorem case13_8_18:Covers case13_8 70 20 92 35:=
  byIndex 27 case13_8_12 case13_8_17
private theorem case13_8_19:Covers case13_8 47 20 92 35:=
  byTotal 69 case13_8_11 case13_8_18
private theorem case13_8_20:Covers case13_8 1 20 92 35:=
  byTotal 46 case13_8_8 case13_8_19
private theorem case13_8_21:Covers case13_8 1 3 92 35:=
  byIndex 19 case13_8_7 case13_8_20
private theorem case13_8_22:LowCovers case13_8 1 2 92 18:=
  checkedLow 2820787087803849 rfl (by unfold Allows; decide)
private theorem case13_8_23:LowCovers case13_8 1 19 92 35:=
  checkedLow 10300870323860656 rfl (by unfold Allows; decide)
private theorem case13_8_24:LowCovers case13_8 1 2 92 35:=
  lowIndex 18 case13_8_22 case13_8_23
theorem prefix_13_8:Priced 13 8 144250292387633250:=by
  refine ⟨535,?_,by decide,case13_8_21,case13_8_24⟩
  exact projected_short 535 535 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case14_8:=pref 14 8 88 34 13 135889313205974069
private theorem case14_8_1:Covers case14_8 1 3 88 4:=
  checked 77 3802398152923137 rfl (by decide) (by unfold Allows; decide)
private theorem case14_8_2:Covers case14_8 1 5 88 6:=
  checked 170 6464938388597028 rfl (by decide) (by unfold Allows; decide)
private theorem case14_8_3:Covers case14_8 1 3 88 6:=
  byIndex 4 case14_8_1 case14_8_2
private theorem case14_8_4:Covers case14_8 1 7 88 10:=
  checked 212 12215456028237374 rfl (by decide) (by unfold Allows; decide)
private theorem case14_8_5:Covers case14_8 1 3 88 10:=
  byIndex 6 case14_8_3 case14_8_4
private theorem case14_8_6:Covers case14_8 1 11 88 18:=
  checked 251 38066710558943031 rfl (by decide) (by unfold Allows; decide)
private theorem case14_8_7:Covers case14_8 1 3 88 18:=
  byIndex 10 case14_8_5 case14_8_6
private theorem case14_8_8:Covers case14_8 1 19 44 34:=
  checked 279 63041641875765321 rfl (by decide) (by unfold Allows; decide)
private theorem case14_8_9:Covers case14_8 45 19 66 26:=
  checked 292 46045181259935195 rfl (by decide) (by unfold Allows; decide)
private theorem case14_8_10:Covers case14_8 45 27 66 34:=
  checked 298 84129353923719904 rfl (by decide) (by unfold Allows; decide)
private theorem case14_8_11:Covers case14_8 45 19 66 34:=
  byIndex 26 case14_8_9 case14_8_10
private theorem case14_8_12:Covers case14_8 67 19 88 26:=
  checked 296 59536287466246924 rfl (by decide) (by unfold Allows; decide)
private theorem case14_8_13:Covers case14_8 67 27 77 34:=
  checked 301 95870424802725496 rfl (by decide) (by unfold Allows; decide)
private theorem case14_8_14:Covers case14_8 78 27 88 30:=
  checked 302 87035468526265249 rfl (by decide) (by unfold Allows; decide)
private theorem case14_8_15:Covers case14_8 78 31 88 34:=
  checked 303 107751451394093021 rfl (by decide) (by unfold Allows; decide)
private theorem case14_8_16:Covers case14_8 78 27 88 34:=
  byIndex 30 case14_8_14 case14_8_15
private theorem case14_8_17:Covers case14_8 67 27 88 34:=
  byTotal 77 case14_8_13 case14_8_16
private theorem case14_8_18:Covers case14_8 67 19 88 34:=
  byIndex 26 case14_8_12 case14_8_17
private theorem case14_8_19:Covers case14_8 45 19 88 34:=
  byTotal 66 case14_8_11 case14_8_18
private theorem case14_8_20:Covers case14_8 1 19 88 34:=
  byTotal 44 case14_8_8 case14_8_19
private theorem case14_8_21:Covers case14_8 1 3 88 34:=
  byIndex 18 case14_8_7 case14_8_20
private theorem case14_8_22:LowCovers case14_8 1 2 88 18:=
  checkedLow 2685744511310925 rfl (by unfold Allows; decide)
private theorem case14_8_23:LowCovers case14_8 1 19 88 34:=
  checkedLow 9246831097264445 rfl (by unfold Allows; decide)
private theorem case14_8_24:LowCovers case14_8 1 2 88 34:=
  lowIndex 18 case14_8_22 case14_8_23
theorem prefix_14_8:Priced 14 8 135889313205974069:=by
  refine ⟨546,?_,by decide,case14_8_21,case14_8_24⟩
  exact projected_short 546 546 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case15_8:=pref 15 8 83 33 13 127528333107876037
private theorem case15_8_1:Covers case15_8 1 3 83 6:=
  checked 96 11442970474580128 rfl (by decide) (by unfold Allows; decide)
private theorem case15_8_2:Covers case15_8 1 7 83 10:=
  checked 221 10982143499193324 rfl (by decide) (by unfold Allows; decide)
private theorem case15_8_3:Covers case15_8 1 3 83 10:=
  byIndex 6 case15_8_1 case15_8_2
private theorem case15_8_4:Covers case15_8 1 11 83 18:=
  checked 256 35092799240574866 rfl (by decide) (by unfold Allows; decide)
private theorem case15_8_5:Covers case15_8 1 3 83 18:=
  byIndex 10 case15_8_3 case15_8_4
private theorem case15_8_6:Covers case15_8 1 19 42 33:=
  checked 283 57944833062496670 rfl (by decide) (by unfold Allows; decide)
private theorem case15_8_7:Covers case15_8 43 19 63 26:=
  checked 294 43583191151439682 rfl (by decide) (by unfold Allows; decide)
private theorem case15_8_8:Covers case15_8 43 27 63 33:=
  checked 300 78012140425965511 rfl (by decide) (by unfold Allows; decide)
private theorem case15_8_9:Covers case15_8 43 19 63 33:=
  byIndex 26 case15_8_7 case15_8_8
private theorem case15_8_10:Covers case15_8 64 19 83 26:=
  checked 297 55942878211545694 rfl (by decide) (by unfold Allows; decide)
private theorem case15_8_11:Covers case15_8 64 27 83 33:=
  checked 302 100009749079080057 rfl (by decide) (by unfold Allows; decide)
private theorem case15_8_12:Covers case15_8 64 19 83 33:=
  byIndex 26 case15_8_10 case15_8_11
private theorem case15_8_13:Covers case15_8 43 19 83 33:=
  byTotal 63 case15_8_9 case15_8_12
private theorem case15_8_14:Covers case15_8 1 19 83 33:=
  byTotal 42 case15_8_6 case15_8_13
private theorem case15_8_15:Covers case15_8 1 3 83 33:=
  byIndex 18 case15_8_5 case15_8_14
private theorem case15_8_16:LowCovers case15_8 1 2 83 17:=
  checkedLow 2239834304418610 rfl (by unfold Allows; decide)
private theorem case15_8_17:LowCovers case15_8 1 18 83 33:=
  checkedLow 8143861717238898 rfl (by unfold Allows; decide)
private theorem case15_8_18:LowCovers case15_8 1 2 83 33:=
  lowIndex 17 case15_8_16 case15_8_17
theorem prefix_15_8:Priced 15 8 127528333107876037:=by
  refine ⟨559,?_,by decide,case15_8_15,case15_8_18⟩
  exact projected_short 559 559 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case16_8:=pref 16 8 79 32 12 119167351957743608
private theorem case16_8_1:Covers case16_8 1 3 79 6:=
  checked 116 8858576670249442 rfl (by decide) (by unfold Allows; decide)
private theorem case16_8_2:Covers case16_8 1 7 79 10:=
  checked 229 10029203231252538 rfl (by decide) (by unfold Allows; decide)
private theorem case16_8_3:Covers case16_8 1 3 79 10:=
  byIndex 6 case16_8_1 case16_8_2
private theorem case16_8_4:Covers case16_8 1 11 79 17:=
  checked 262 24434000978998842 rfl (by decide) (by unfold Allows; decide)
private theorem case16_8_5:Covers case16_8 1 3 79 17:=
  byIndex 10 case16_8_3 case16_8_4
private theorem case16_8_6:Covers case16_8 1 18 40 32:=
  checked 284 46969375574318474 rfl (by decide) (by unfold Allows; decide)
private theorem case16_8_7:Covers case16_8 41 18 60 32:=
  checked 295 64977143761803158 rfl (by decide) (by unfold Allows; decide)
private theorem case16_8_8:Covers case16_8 61 18 79 25:=
  checked 298 51598866150372074 rfl (by decide) (by unfold Allows; decide)
private theorem case16_8_9:Covers case16_8 61 26 79 32:=
  checked 303 81389344937185151 rfl (by decide) (by unfold Allows; decide)
private theorem case16_8_10:Covers case16_8 61 18 79 32:=
  byIndex 25 case16_8_8 case16_8_9
private theorem case16_8_11:Covers case16_8 41 18 79 32:=
  byTotal 60 case16_8_7 case16_8_10
private theorem case16_8_12:Covers case16_8 1 18 79 32:=
  byTotal 40 case16_8_6 case16_8_11
private theorem case16_8_13:Covers case16_8 1 3 79 32:=
  byIndex 17 case16_8_5 case16_8_12
private theorem case16_8_14:LowCovers case16_8 1 2 79 32:=
  checkedLow 7239900495707579 rfl (by unfold Allows; decide)
theorem prefix_16_8:Priced 16 8 119167351957743608:=by
  refine ⟨572,?_,by decide,case16_8_13,case16_8_14⟩
  exact projected_short 572 572 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case17_8:=pref 17 8 74 30 12 110806369610629823
private theorem case17_8_1:Covers case17_8 1 3 74 6:=
  checked 135 7023074772872577 rfl (by decide) (by unfold Allows; decide)
private theorem case17_8_2:Covers case17_8 1 7 74 9:=
  checked 238 8363215148038573 rfl (by decide) (by unfold Allows; decide)
private theorem case17_8_3:Covers case17_8 1 3 74 9:=
  byIndex 6 case17_8_1 case17_8_2
private theorem case17_8_4:Covers case17_8 1 10 74 16:=
  checked 262 21950486094932657 rfl (by decide) (by unfold Allows; decide)
private theorem case17_8_5:Covers case17_8 1 3 74 16:=
  byIndex 9 case17_8_3 case17_8_4
private theorem case17_8_6:Covers case17_8 1 17 37 30:=
  checked 286 41275831738034907 rfl (by decide) (by unfold Allows; decide)
private theorem case17_8_7:Covers case17_8 38 17 56 30:=
  checked 296 57805810216343053 rfl (by decide) (by unfold Allows; decide)
private theorem case17_8_8:Covers case17_8 57 17 74 23:=
  checked 299 37912569815835065 rfl (by decide) (by unfold Allows; decide)
private theorem case17_8_9:Covers case17_8 57 24 74 30:=
  checked 303 72950698816768880 rfl (by decide) (by unfold Allows; decide)
private theorem case17_8_10:Covers case17_8 57 17 74 30:=
  byIndex 23 case17_8_8 case17_8_9
private theorem case17_8_11:Covers case17_8 38 17 74 30:=
  byTotal 56 case17_8_7 case17_8_10
private theorem case17_8_12:Covers case17_8 1 17 74 30:=
  byTotal 37 case17_8_6 case17_8_11
private theorem case17_8_13:Covers case17_8 1 3 74 30:=
  byIndex 16 case17_8_5 case17_8_12
private theorem case17_8_14:LowCovers case17_8 1 2 74 30:=
  checkedLow 5929891543193691 rfl (by unfold Allows; decide)
theorem prefix_17_8:Priced 17 8 110806369610629823:=by
  refine ⟨588,?_,by decide,case17_8_13,case17_8_14⟩
  exact projected_short 588 588 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case18_8:=pref 18 8 69 29 12 102445385912236303
private theorem case18_8_1:Covers case18_8 1 3 69 6:=
  checked 154 5658495866900195 rfl (by decide) (by unfold Allows; decide)
private theorem case18_8_2:Covers case18_8 1 7 69 9:=
  checked 246 7500896796465328 rfl (by decide) (by unfold Allows; decide)
private theorem case18_8_3:Covers case18_8 1 3 69 9:=
  byIndex 6 case18_8_1 case18_8_2
private theorem case18_8_4:Covers case18_8 1 10 69 16:=
  checked 268 19927357518562360 rfl (by decide) (by unfold Allows; decide)
private theorem case18_8_5:Covers case18_8 1 3 69 16:=
  byIndex 9 case18_8_3 case18_8_4
private theorem case18_8_6:Covers case18_8 1 17 35 29:=
  checked 289 32429584325681031 rfl (by decide) (by unfold Allows; decide)
private theorem case18_8_7:Covers case18_8 36 17 69 29:=
  checked 298 58702846222501113 rfl (by decide) (by unfold Allows; decide)
private theorem case18_8_8:Covers case18_8 1 17 69 29:=
  byTotal 35 case18_8_6 case18_8_7
private theorem case18_8_9:Covers case18_8 1 3 69 29:=
  byIndex 16 case18_8_5 case18_8_8
private theorem case18_8_10:LowCovers case18_8 1 2 69 29:=
  checkedLow 5106816438874368 rfl (by unfold Allows; decide)
theorem prefix_18_8:Priced 18 8 102445385912236303:=by
  refine ⟨605,?_,by decide,case18_8_9,case18_8_10⟩
  exact projected_short 605 605 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case19_8:=pref 19 8 64 28 11 94084400698913253
private theorem case19_8_1:Covers case19_8 1 3 64 6:=
  checked 174 4577159201547457 rfl (by decide) (by unfold Allows; decide)
private theorem case19_8_2:Covers case19_8 1 7 64 9:=
  checked 255 6667637197346695 rfl (by decide) (by unfold Allows; decide)
private theorem case19_8_3:Covers case19_8 1 3 64 9:=
  byIndex 6 case19_8_1 case19_8_2
private theorem case19_8_4:Covers case19_8 1 10 64 15:=
  checked 274 17232288160919613 rfl (by decide) (by unfold Allows; decide)
private theorem case19_8_5:Covers case19_8 1 3 64 15:=
  byIndex 9 case19_8_3 case19_8_4
private theorem case19_8_6:Covers case19_8 1 16 32 28:=
  checked 291 28761164558959288 rfl (by decide) (by unfold Allows; decide)
private theorem case19_8_7:Covers case19_8 33 16 64 28:=
  checked 299 52955049184822616 rfl (by decide) (by unfold Allows; decide)
private theorem case19_8_8:Covers case19_8 1 16 64 28:=
  byTotal 32 case19_8_6 case19_8_7
private theorem case19_8_9:Covers case19_8 1 3 64 28:=
  byIndex 15 case19_8_5 case19_8_8
private theorem case19_8_10:LowCovers case19_8 1 2 64 28:=
  checkedLow 4357239267788036 rfl (by unfold Allows; decide)
theorem prefix_19_8:Priced 19 8 94084400698913253:=by
  refine ⟨625,?_,by decide,case19_8_9,case19_8_10⟩
  exact projected_short 625 625 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case20_8:=pref 20 8 58 26 11 85723413797659462
private theorem case20_8_1:Covers case20_8 1 3 58 8:=
  checked 193 4495715294702533 rfl (by decide) (by unfold Allows; decide)
private theorem case20_8_2:Covers case20_8 1 9 58 14:=
  checked 276 10937898938174604 rfl (by decide) (by unfold Allows; decide)
private theorem case20_8_3:Covers case20_8 1 3 58 14:=
  byIndex 8 case20_8_1 case20_8_2
private theorem case20_8_4:Covers case20_8 1 15 58 26:=
  checked 293 39833469737429243 rfl (by decide) (by unfold Allows; decide)
private theorem case20_8_5:Covers case20_8 1 3 58 26:=
  byIndex 14 case20_8_3 case20_8_4
private theorem case20_8_6:LowCovers case20_8 1 2 58 26:=
  checkedLow 3360688655323331 rfl (by unfold Allows; decide)
theorem prefix_20_8:Priced 20 8 85723413797659462:=by
  refine ⟨649,?_,by decide,case20_8_5,case20_8_6⟩
  exact projected_short 649 649 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case21_8:=pref 21 8 52 24 10 77362425026122300
private theorem case21_8_1:Covers case21_8 1 3 52 8:=
  checked 212 3617980698229138 rfl (by decide) (by unfold Allows; decide)
private theorem case21_8_2:Covers case21_8 1 9 52 13:=
  checked 283 9040023779518504 rfl (by decide) (by unfold Allows; decide)
private theorem case21_8_3:Covers case21_8 1 3 52 13:=
  byIndex 8 case21_8_1 case21_8_2
private theorem case21_8_4:Covers case21_8 1 14 52 24:=
  checked 296 33434641748824275 rfl (by decide) (by unfold Allows; decide)
private theorem case21_8_5:Covers case21_8 1 3 52 24:=
  byIndex 13 case21_8_3 case21_8_4
private theorem case21_8_6:LowCovers case21_8 1 2 52 24:=
  checkedLow 2527429062623220 rfl (by unfold Allows; decide)
theorem prefix_21_8:Priced 21 8 77362425026122300:=by
  refine ⟨677,?_,by decide,case21_8_5,case21_8_6⟩
  exact projected_short 677 677 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case22_8:=pref 22 8 45 22 10 69001434192597722
private theorem case22_8_1:Covers case22_8 1 3 45 12:=
  checked 232 9396446359834841 rfl (by decide) (by unfold Allows; decide)
private theorem case22_8_2:Covers case22_8 1 13 45 22:=
  checked 299 22469410498160599 rfl (by decide) (by unfold Allows; decide)
private theorem case22_8_3:Covers case22_8 1 3 45 22:=
  byIndex 12 case22_8_1 case22_8_2
private theorem case22_8_4:LowCovers case22_8 1 2 45 22:=
  checkedLow 1791145272834676 rfl (by unfold Allows; decide)
theorem prefix_22_8:Priced 22 8 69001434192597722:=by
  refine ⟨713,?_,by decide,case22_8_3,case22_8_4⟩
  exact projected_short 713 713 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case23_8:=pref 23 8 37 20 9 60640441096030267
private theorem case23_8_1:Covers case23_8 1 3 37 11:=
  checked 251 4507140616313654 rfl (by decide) (by unfold Allows; decide)
private theorem case23_8_2:Covers case23_8 1 12 37 20:=
  checked 302 13892896909853881 rfl (by decide) (by unfold Allows; decide)
private theorem case23_8_3:Covers case23_8 1 3 37 20:=
  byIndex 11 case23_8_1 case23_8_2
private theorem case23_8_4:LowCovers case23_8 1 2 37 20:=
  checkedLow 1165934743183433 rfl (by unfold Allows; decide)
theorem prefix_23_8:Priced 23 8 60640441096030267:=by
  refine ⟨762,?_,by decide,case23_8_3,case23_8_4⟩
  exact projected_short 762 762 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case24_8:=pref 24 8 28 17 8 52279445526013055
private theorem case24_8_1:Covers case24_8 1 3 28 17:=
  checked 270 8454610076465810 rfl (by decide) (by unfold Allows; decide)
private theorem case24_8_2:LowCovers case24_8 1 2 28 17:=
  checkedLow 598458545738975 rfl (by unfold Allows; decide)
theorem prefix_24_8:Priced 24 8 52279445526013055:=by
  refine ⟨839,?_,by decide,case24_8_1,case24_8_2⟩
  exact projected_short 839 839 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case25_8:=pref 25 8 10 9 6 43918447262787789
private theorem case25_8_1:Covers case25_8 1 3 10 9:=
  checked 290 1036598611318423 rfl (by decide) (by unfold Allows; decide)
private theorem case25_8_2:LowCovers case25_8 1 2 10 9:=
  checkedLow 43610126076573 rfl (by unfold Allows; decide)
theorem prefix_25_8:Priced 25 8 43918447262787789:=by
  refine ⟨1068,?_,by decide,case25_8_1,case25_8_2⟩
  exact projected_short 1068 1068 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case3_9:=pref 3 9 122 37 11 246310687245406162
private theorem case3_9_1:Covers case3_9 1 3 31 5:=
  checked 11 14875475550678786 rfl (by decide) (by unfold Allows; decide)
private theorem case3_9_2:Covers case3_9 32 3 61 5:=
  checked 198 1065366049676198 rfl (by decide) (by unfold Allows; decide)
private theorem case3_9_3:Covers case3_9 1 3 61 5:=
  byTotal 31 case3_9_1 case3_9_2
private theorem case3_9_4:Covers case3_9 62 3 122 5:=
  checked 245 1658134742080599 rfl (by decide) (by unfold Allows; decide)
private theorem case3_9_5:Covers case3_9 1 3 122 5:=
  byTotal 61 case3_9_3 case3_9_4
private theorem case3_9_6:Covers case3_9 1 6 122 7:=
  checked 135 12698839380377906 rfl (by decide) (by unfold Allows; decide)
private theorem case3_9_7:Covers case3_9 1 3 122 7:=
  byIndex 5 case3_9_5 case3_9_6
private theorem case3_9_8:Covers case3_9 1 8 122 11:=
  checked 180 21488043949910356 rfl (by decide) (by unfold Allows; decide)
private theorem case3_9_9:Covers case3_9 1 3 122 11:=
  byIndex 7 case3_9_7 case3_9_8
private theorem case3_9_10:Covers case3_9 1 12 122 20:=
  checked 226 63143808579335175 rfl (by decide) (by unfold Allows; decide)
private theorem case3_9_11:Covers case3_9 1 3 122 20:=
  byIndex 11 case3_9_9 case3_9_10
private theorem case3_9_12:Covers case3_9 1 21 61 37:=
  checked 266 101817416970335964 rfl (by decide) (by unfold Allows; decide)
private theorem case3_9_13:Covers case3_9 62 21 92 37:=
  checked 286 134797111559161025 rfl (by decide) (by unfold Allows; decide)
private theorem case3_9_14:Covers case3_9 93 21 122 29:=
  checked 291 105098986880897105 rfl (by decide) (by unfold Allows; decide)
private theorem case3_9_15:Covers case3_9 93 30 122 37:=
  checked 296 167536942652752180 rfl (by decide) (by unfold Allows; decide)
private theorem case3_9_16:Covers case3_9 93 21 122 37:=
  byIndex 29 case3_9_14 case3_9_15
private theorem case3_9_17:Covers case3_9 62 21 122 37:=
  byTotal 92 case3_9_13 case3_9_16
private theorem case3_9_18:Covers case3_9 1 21 122 37:=
  byTotal 61 case3_9_12 case3_9_17
private theorem case3_9_19:Covers case3_9 1 3 122 37:=
  byIndex 20 case3_9_11 case3_9_18
private theorem case3_9_20:LowCovers case3_9 1 2 122 19:=
  checkedLow 4286842231679178 rfl (by unfold Allows; decide)
private theorem case3_9_21:LowCovers case3_9 1 20 122 37:=
  checkedLow 16025182450960893 rfl (by unfold Allows; decide)
private theorem case3_9_22:LowCovers case3_9 1 2 122 37:=
  lowIndex 19 case3_9_20 case3_9_21
theorem prefix_3_9:Priced 3 9 246310687245406162:=by
  refine ⟨493,?_,by decide,case3_9_19,case3_9_22⟩
  exact short_rect (by decide) (by intros; omega)

private def case4_9:=pref 4 9 118 37 15 221892792678506263
private theorem case4_9_1:Covers case4_9 1 3 30 5:=
  checked 11 14391255599071048 rfl (by decide) (by unfold Allows; decide)
private theorem case4_9_2:Covers case4_9 31 3 59 5:=
  checked 202 1021565012271726 rfl (by decide) (by unfold Allows; decide)
private theorem case4_9_3:Covers case4_9 1 3 59 5:=
  byTotal 30 case4_9_1 case4_9_2
private theorem case4_9_4:Covers case4_9 60 3 118 5:=
  checked 247 1612993957843307 rfl (by decide) (by unfold Allows; decide)
private theorem case4_9_5:Covers case4_9 1 3 118 5:=
  byTotal 59 case4_9_3 case4_9_4
private theorem case4_9_6:Covers case4_9 1 6 118 7:=
  checked 145 11388142713515752 rfl (by decide) (by unfold Allows; decide)
private theorem case4_9_7:Covers case4_9 1 3 118 7:=
  byIndex 5 case4_9_5 case4_9_6
private theorem case4_9_8:Covers case4_9 1 8 118 11:=
  checked 187 19962434006933936 rfl (by decide) (by unfold Allows; decide)
private theorem case4_9_9:Covers case4_9 1 3 118 11:=
  byIndex 7 case4_9_7 case4_9_8
private theorem case4_9_10:Covers case4_9 1 12 118 20:=
  checked 231 59597304451880280 rfl (by decide) (by unfold Allows; decide)
private theorem case4_9_11:Covers case4_9 1 3 118 20:=
  byIndex 11 case4_9_9 case4_9_10
private theorem case4_9_12:Covers case4_9 1 21 59 37:=
  checked 269 105642915311309997 rfl (by decide) (by unfold Allows; decide)
private theorem case4_9_13:Covers case4_9 60 21 89 29:=
  checked 287 79488472621433674 rfl (by decide) (by unfold Allows; decide)
private theorem case4_9_14:Covers case4_9 60 30 89 37:=
  checked 294 136884425724837267 rfl (by decide) (by unfold Allows; decide)
private theorem case4_9_15:Covers case4_9 60 21 89 37:=
  byIndex 29 case4_9_13 case4_9_14
private theorem case4_9_16:Covers case4_9 90 21 118 29:=
  checked 292 101292916132734634 rfl (by decide) (by unfold Allows; decide)
private theorem case4_9_17:Covers case4_9 90 30 118 37:=
  checked 297 174820662732687662 rfl (by decide) (by unfold Allows; decide)
private theorem case4_9_18:Covers case4_9 90 21 118 37:=
  byIndex 29 case4_9_16 case4_9_17
private theorem case4_9_19:Covers case4_9 60 21 118 37:=
  byTotal 89 case4_9_15 case4_9_18
private theorem case4_9_20:Covers case4_9 1 21 118 37:=
  byTotal 59 case4_9_12 case4_9_19
private theorem case4_9_21:Covers case4_9 1 3 118 37:=
  byIndex 20 case4_9_11 case4_9_20
private theorem case4_9_22:LowCovers case4_9 1 2 118 19:=
  checkedLow 4135165016646398 rfl (by unfold Allows; decide)
private theorem case4_9_23:LowCovers case4_9 1 20 118 37:=
  checkedLow 15409093333333145 rfl (by unfold Allows; decide)
private theorem case4_9_24:LowCovers case4_9 1 2 118 37:=
  lowIndex 19 case4_9_22 case4_9_23
theorem prefix_4_9:Priced 4 9 221892792678506263:=by
  refine ⟨500,?_,by decide,case4_9_21,case4_9_24⟩
  exact short_rect (by decide) (by intros; omega)

private def case5_9:=pref 5 9 114 36 14 197806953815579273
private theorem case5_9_1:Covers case5_9 1 3 29 5:=
  checked 11 13905851940021438 rfl (by decide) (by unfold Allows; decide)
private theorem case5_9_2:Covers case5_9 30 3 57 5:=
  checked 206 964397817640272 rfl (by decide) (by unfold Allows; decide)
private theorem case5_9_3:Covers case5_9 1 3 57 5:=
  byTotal 29 case5_9_1 case5_9_2
private theorem case5_9_4:Covers case5_9 58 3 114 5:=
  checked 250 1535627581842771 rfl (by decide) (by unfold Allows; decide)
private theorem case5_9_5:Covers case5_9 1 3 114 5:=
  byTotal 57 case5_9_3 case5_9_4
private theorem case5_9_6:Covers case5_9 1 6 114 7:=
  checked 155 10210748858333695 rfl (by decide) (by unfold Allows; decide)
private theorem case5_9_7:Covers case5_9 1 3 114 7:=
  byIndex 5 case5_9_5 case5_9_6
private theorem case5_9_8:Covers case5_9 1 8 114 11:=
  checked 195 18380427328030613 rfl (by decide) (by unfold Allows; decide)
private theorem case5_9_9:Covers case5_9 1 3 114 11:=
  byIndex 7 case5_9_7 case5_9_8
private theorem case5_9_10:Covers case5_9 1 12 114 19:=
  checked 236 54201300565711994 rfl (by decide) (by unfold Allows; decide)
private theorem case5_9_11:Covers case5_9 1 3 114 19:=
  byIndex 11 case5_9_9 case5_9_10
private theorem case5_9_12:Covers case5_9 1 20 57 36:=
  checked 269 100163350262665114 rfl (by decide) (by unfold Allows; decide)
private theorem case5_9_13:Covers case5_9 58 20 86 28:=
  checked 288 74651098080283474 rfl (by decide) (by unfold Allows; decide)
private theorem case5_9_14:Covers case5_9 58 29 86 36:=
  checked 295 129280384677073624 rfl (by decide) (by unfold Allows; decide)
private theorem case5_9_15:Covers case5_9 58 20 86 36:=
  byIndex 28 case5_9_13 case5_9_14
private theorem case5_9_16:Covers case5_9 87 20 114 28:=
  checked 293 95122732142565951 rfl (by decide) (by unfold Allows; decide)
private theorem case5_9_17:Covers case5_9 87 29 100 36:=
  checked 298 146418161507277857 rfl (by decide) (by unfold Allows; decide)
private theorem case5_9_18:Covers case5_9 101 29 114 32:=
  checked 299 117729330934511601 rfl (by decide) (by unfold Allows; decide)
private theorem case5_9_19:Covers case5_9 101 33 114 36:=
  checked 301 163122757344587531 rfl (by decide) (by unfold Allows; decide)
private theorem case5_9_20:Covers case5_9 101 29 114 36:=
  byIndex 32 case5_9_18 case5_9_19
private theorem case5_9_21:Covers case5_9 87 29 114 36:=
  byTotal 100 case5_9_17 case5_9_20
private theorem case5_9_22:Covers case5_9 87 20 114 36:=
  byIndex 28 case5_9_16 case5_9_21
private theorem case5_9_23:Covers case5_9 58 20 114 36:=
  byTotal 86 case5_9_15 case5_9_22
private theorem case5_9_24:Covers case5_9 1 20 114 36:=
  byTotal 57 case5_9_12 case5_9_23
private theorem case5_9_25:Covers case5_9 1 3 114 36:=
  byIndex 19 case5_9_11 case5_9_24
private theorem case5_9_26:LowCovers case5_9 1 2 114 19:=
  checkedLow 3983487801613618 rfl (by unfold Allows; decide)
private theorem case5_9_27:LowCovers case5_9 1 20 114 36:=
  checkedLow 14049372572197974 rfl (by unfold Allows; decide)
private theorem case5_9_28:LowCovers case5_9 1 2 114 36:=
  lowIndex 19 case5_9_26 case5_9_27
theorem prefix_5_9:Priced 5 9 197806953815579273:=by
  refine ⟨508,?_,by decide,case5_9_25,case5_9_28⟩
  exact short_rect (by decide) (by intros; omega)

private def case6_9:=pref 6 9 110 35 14 180212053254965768
private theorem case6_9_1:Covers case6_9 1 3 55 5:=
  checked 19 13204275525887687 rfl (by decide) (by unfold Allows; decide)
private theorem case6_9_2:Covers case6_9 56 3 110 5:=
  checked 252 1467319915511297 rfl (by decide) (by unfold Allows; decide)
private theorem case6_9_3:Covers case6_9 1 3 110 5:=
  byTotal 55 case6_9_1 case6_9_2
private theorem case6_9_4:Covers case6_9 1 6 110 7:=
  checked 165 9182993830352249 rfl (by decide) (by unfold Allows; decide)
private theorem case6_9_5:Covers case6_9 1 3 110 7:=
  byIndex 5 case6_9_3 case6_9_4
private theorem case6_9_6:Covers case6_9 1 8 110 11:=
  checked 202 17028516501077086 rfl (by decide) (by unfold Allows; decide)
private theorem case6_9_7:Covers case6_9 1 3 110 11:=
  byIndex 7 case6_9_5 case6_9_6
private theorem case6_9_8:Covers case6_9 1 12 110 19:=
  checked 241 51037010849867800 rfl (by decide) (by unfold Allows; decide)
private theorem case6_9_9:Covers case6_9 1 3 110 19:=
  byIndex 11 case6_9_7 case6_9_8
private theorem case6_9_10:Covers case6_9 1 20 55 35:=
  checked 272 82639108279641065 rfl (by decide) (by unfold Allows; decide)
private theorem case6_9_11:Covers case6_9 56 20 83 27:=
  checked 289 69980257009166587 rfl (by decide) (by unfold Allows; decide)
private theorem case6_9_12:Covers case6_9 56 28 83 35:=
  checked 295 108310968625995254 rfl (by decide) (by unfold Allows; decide)
private theorem case6_9_13:Covers case6_9 56 20 83 35:=
  byIndex 27 case6_9_11 case6_9_12
private theorem case6_9_14:Covers case6_9 84 20 110 27:=
  checked 294 89164937728188981 rfl (by decide) (by unfold Allows; decide)
private theorem case6_9_15:Covers case6_9 84 28 110 35:=
  checked 298 138503509009495159 rfl (by decide) (by unfold Allows; decide)
private theorem case6_9_16:Covers case6_9 84 20 110 35:=
  byIndex 27 case6_9_14 case6_9_15
private theorem case6_9_17:Covers case6_9 56 20 110 35:=
  byTotal 83 case6_9_13 case6_9_16
private theorem case6_9_18:Covers case6_9 1 20 110 35:=
  byTotal 55 case6_9_10 case6_9_17
private theorem case6_9_19:Covers case6_9 1 3 110 35:=
  byIndex 19 case6_9_9 case6_9_18
private theorem case6_9_20:LowCovers case6_9 1 2 110 18:=
  checkedLow 3428478682022007 rfl (by unfold Allows; decide)
private theorem case6_9_21:LowCovers case6_9 1 19 110 35:=
  checkedLow 12771596598150118 rfl (by unfold Allows; decide)
private theorem case6_9_22:LowCovers case6_9 1 2 110 35:=
  lowIndex 18 case6_9_20 case6_9_21
theorem prefix_6_9:Priced 6 9 180212053254965768:=by
  refine ⟨517,?_,by decide,case6_9_19,case6_9_22⟩
  exact short_rect (by decide) (by intros; omega)

private def case7_9:=pref 7 9 106 34 14 166602712597345305
private theorem case7_9_1:Covers case7_9 1 3 106 4:=
  checked 38 9878072061654364 rfl (by decide) (by unfold Allows; decide)
private theorem case7_9_2:Covers case7_9 1 5 106 6:=
  checked 147 9075924612587690 rfl (by decide) (by unfold Allows; decide)
private theorem case7_9_3:Covers case7_9 1 3 106 6:=
  byIndex 4 case7_9_1 case7_9_2
private theorem case7_9_4:Covers case7_9 1 7 106 10:=
  checked 195 15988533456074048 rfl (by decide) (by unfold Allows; decide)
private theorem case7_9_5:Covers case7_9 1 3 106 10:=
  byIndex 6 case7_9_3 case7_9_4
private theorem case7_9_6:Covers case7_9 1 11 106 18:=
  checked 239 47877560537064448 rfl (by decide) (by unfold Allows; decide)
private theorem case7_9_7:Covers case7_9 1 3 106 18:=
  byIndex 10 case7_9_5 case7_9_6
private theorem case7_9_8:Covers case7_9 1 19 53 34:=
  checked 273 77727522629917798 rfl (by decide) (by unfold Allows; decide)
private theorem case7_9_9:Covers case7_9 54 19 80 26:=
  checked 290 55604321442129914 rfl (by decide) (by unfold Allows; decide)
private theorem case7_9_10:Covers case7_9 54 27 80 34:=
  checked 296 101909247803274344 rfl (by decide) (by unfold Allows; decide)
private theorem case7_9_11:Covers case7_9 54 19 80 34:=
  byIndex 26 case7_9_9 case7_9_10
private theorem case7_9_12:Covers case7_9 81 19 106 26:=
  checked 294 71245829153685839 rfl (by decide) (by unfold Allows; decide)
private theorem case7_9_13:Covers case7_9 81 27 106 34:=
  checked 299 130300383419029604 rfl (by decide) (by unfold Allows; decide)
private theorem case7_9_14:Covers case7_9 81 19 106 34:=
  byIndex 26 case7_9_12 case7_9_13
private theorem case7_9_15:Covers case7_9 54 19 106 34:=
  byTotal 80 case7_9_11 case7_9_14
private theorem case7_9_16:Covers case7_9 1 19 106 34:=
  byTotal 53 case7_9_8 case7_9_15
private theorem case7_9_17:Covers case7_9 1 3 106 34:=
  byIndex 18 case7_9_7 case7_9_16
private theorem case7_9_18:LowCovers case7_9 1 2 106 18:=
  checkedLow 3293436105529083 rfl (by unfold Allows; decide)
private theorem case7_9_19:LowCovers case7_9 1 19 106 34:=
  checkedLow 11573232694386635 rfl (by unfold Allows; decide)
private theorem case7_9_20:LowCovers case7_9 1 2 106 34:=
  lowIndex 18 case7_9_18 case7_9_19
theorem prefix_7_9:Priced 7 9 166602712597345305:=by
  refine ⟨526,?_,by decide,case7_9_17,case7_9_20⟩
  exact short_rect (by decide) (by intros; omega)

private def case8_9:=pref 8 9 102 33 13 154607707440403392
private theorem case8_9_1:Covers case8_9 1 3 102 4:=
  checked 57 6091297306052169 rfl (by decide) (by unfold Allows; decide)
private theorem case8_9_2:Covers case8_9 1 5 102 6:=
  checked 158 8053624097486793 rfl (by decide) (by unfold Allows; decide)
private theorem case8_9_3:Covers case8_9 1 3 102 6:=
  byIndex 4 case8_9_1 case8_9_2
private theorem case8_9_4:Covers case8_9 1 7 102 10:=
  checked 203 14687503027638997 rfl (by decide) (by unfold Allows; decide)
private theorem case8_9_5:Covers case8_9 1 3 102 10:=
  byIndex 6 case8_9_3 case8_9_4
private theorem case8_9_6:Covers case8_9 1 11 102 18:=
  checked 245 44753248865116375 rfl (by decide) (by unfold Allows; decide)
private theorem case8_9_7:Covers case8_9 1 3 102 18:=
  byIndex 10 case8_9_5 case8_9_6
private theorem case8_9_8:Covers case8_9 1 19 51 33:=
  checked 276 72363135124903790 rfl (by decide) (by unfold Allows; decide)
private theorem case8_9_9:Covers case8_9 52 19 77 26:=
  checked 291 53310928345582420 rfl (by decide) (by unfold Allows; decide)
private theorem case8_9_10:Covers case8_9 52 27 77 33:=
  checked 298 95328826033046030 rfl (by decide) (by unfold Allows; decide)
private theorem case8_9_11:Covers case8_9 52 19 77 33:=
  byIndex 26 case8_9_9 case8_9_10
private theorem case8_9_12:Covers case8_9 78 19 102 26:=
  checked 296 68007796687511458 rfl (by decide) (by unfold Allows; decide)
private theorem case8_9_13:Covers case8_9 78 27 102 33:=
  checked 300 122359244975788108 rfl (by decide) (by unfold Allows; decide)
private theorem case8_9_14:Covers case8_9 78 19 102 33:=
  byIndex 26 case8_9_12 case8_9_13
private theorem case8_9_15:Covers case8_9 52 19 102 33:=
  byTotal 77 case8_9_11 case8_9_14
private theorem case8_9_16:Covers case8_9 1 19 102 33:=
  byTotal 51 case8_9_8 case8_9_15
private theorem case8_9_17:Covers case8_9 1 3 102 33:=
  byIndex 18 case8_9_7 case8_9_16
private theorem case8_9_18:LowCovers case8_9 1 2 102 17:=
  checkedLow 2806855021053393 rfl (by unfold Allows; decide)
private theorem case8_9_19:LowCovers case8_9 1 18 102 33:=
  checkedLow 10451748144104577 rfl (by unfold Allows; decide)
private theorem case8_9_20:LowCovers case8_9 1 2 102 33:=
  lowIndex 17 case8_9_18 case8_9_19
theorem prefix_8_9:Priced 8 9 154607707440403392:=by
  refine ⟨536,?_,by decide,case8_9_17,case8_9_20⟩
  exact short_rect (by decide) (by intros; omega)

private def case9_9:=pref 9 9 96 31 13 142884532253473100
private theorem case9_9_1:Covers case9_9 1 3 96 4:=
  checked 77 4132993027044815 rfl (by decide) (by unfold Allows; decide)
private theorem case9_9_2:Covers case9_9 1 5 96 6:=
  checked 170 6978603936966624 rfl (by decide) (by unfold Allows; decide)
private theorem case9_9_3:Covers case9_9 1 3 96 6:=
  byIndex 4 case9_9_1 case9_9_2
private theorem case9_9_4:Covers case9_9 1 7 96 10:=
  checked 212 13148018861790703 rfl (by decide) (by unfold Allows; decide)
private theorem case9_9_5:Covers case9_9 1 3 96 10:=
  byIndex 6 case9_9_3 case9_9_4
private theorem case9_9_6:Covers case9_9 1 11 96 17:=
  checked 251 30787665150387382 rfl (by decide) (by unfold Allows; decide)
private theorem case9_9_7:Covers case9_9 1 3 96 17:=
  byIndex 10 case9_9_5 case9_9_6
private theorem case9_9_8:Covers case9_9 1 18 48 31:=
  checked 277 56799558688141236 rfl (by decide) (by unfold Allows; decide)
private theorem case9_9_9:Covers case9_9 49 18 72 31:=
  checked 292 76713708997910255 rfl (by decide) (by unfold Allows; decide)
private theorem case9_9_10:Covers case9_9 73 18 96 24:=
  checked 296 60639093217547844 rfl (by decide) (by unfold Allows; decide)
private theorem case9_9_11:Covers case9_9 73 25 96 31:=
  checked 300 96809690959832505 rfl (by decide) (by unfold Allows; decide)
private theorem case9_9_12:Covers case9_9 73 18 96 31:=
  byIndex 24 case9_9_10 case9_9_11
private theorem case9_9_13:Covers case9_9 49 18 96 31:=
  byTotal 72 case9_9_9 case9_9_12
private theorem case9_9_14:Covers case9_9 1 18 96 31:=
  byTotal 48 case9_9_8 case9_9_13
private theorem case9_9_15:Covers case9_9 1 3 96 31:=
  byIndex 17 case9_9_7 case9_9_14
private theorem case9_9_16:LowCovers case9_9 1 2 96 31:=
  checkedLow 8642561610886528 rfl (by unfold Allows; decide)
theorem prefix_9_9:Priced 9 9 142884532253473100:=by
  refine ⟨557,?_,by decide,case9_9_15,case9_9_16⟩
  exact projected_short 557 557 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case10_9:=pref 10 9 91 30 12 131161584418404835
private theorem case10_9_1:Covers case10_9 1 3 91 6:=
  checked 96 12477555541189606 rfl (by decide) (by unfold Allows; decide)
private theorem case10_9_2:Covers case10_9 1 7 91 9:=
  checked 221 11055549752870910 rfl (by decide) (by unfold Allows; decide)
private theorem case10_9_3:Covers case10_9 1 3 91 9:=
  byIndex 6 case10_9_1 case10_9_2
private theorem case10_9_4:Covers case10_9 1 10 91 16:=
  checked 250 28127943337287940 rfl (by decide) (by unfold Allows; decide)
private theorem case10_9_5:Covers case10_9 1 3 91 16:=
  byIndex 9 case10_9_3 case10_9_4
private theorem case10_9_6:Covers case10_9 1 17 46 30:=
  checked 278 53007644591232096 rfl (by decide) (by unfold Allows; decide)
private theorem case10_9_7:Covers case10_9 47 17 69 30:=
  checked 293 71598840628714599 rfl (by decide) (by unfold Allows; decide)
private theorem case10_9_8:Covers case10_9 70 17 91 23:=
  checked 297 46346928843361172 rfl (by decide) (by unfold Allows; decide)
private theorem case10_9_9:Covers case10_9 70 24 91 30:=
  checked 301 89447827244421091 rfl (by decide) (by unfold Allows; decide)
private theorem case10_9_10:Covers case10_9 70 17 91 30:=
  byIndex 23 case10_9_8 case10_9_9
private theorem case10_9_11:Covers case10_9 47 17 91 30:=
  byTotal 69 case10_9_7 case10_9_10
private theorem case10_9_12:Covers case10_9 1 17 91 30:=
  byTotal 46 case10_9_6 case10_9_11
private theorem case10_9_13:Covers case10_9 1 3 91 30:=
  byIndex 16 case10_9_5 case10_9_12
private theorem case10_9_14:LowCovers case10_9 1 2 91 30:=
  checkedLow 7622827940050254 rfl (by unfold Allows; decide)
theorem prefix_10_9:Priced 10 9 131161584418404835:=by
  refine ⟨570,?_,by decide,case10_9_13,case10_9_14⟩
  exact projected_short 570 570 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case11_9:=pref 11 9 86 29 12 119438636115765727
private theorem case11_9_1:Covers case11_9 1 3 86 6:=
  checked 116 9579417224789578 rfl (by decide) (by unfold Allows; decide)
private theorem case11_9_2:Covers case11_9 1 7 86 9:=
  checked 229 10022205898943129 rfl (by decide) (by unfold Allows; decide)
private theorem case11_9_3:Covers case11_9 1 3 86 9:=
  byIndex 6 case11_9_1 case11_9_2
private theorem case11_9_4:Covers case11_9 1 10 86 16:=
  checked 256 25855497735316410 rfl (by decide) (by unfold Allows; decide)
private theorem case11_9_5:Covers case11_9 1 3 86 16:=
  byIndex 9 case11_9_3 case11_9_4
private theorem case11_9_6:Covers case11_9 1 17 43 29:=
  checked 282 41087956651769597 rfl (by decide) (by unfold Allows; decide)
private theorem case11_9_7:Covers case11_9 44 17 65 29:=
  checked 295 56501208082762622 rfl (by decide) (by unfold Allows; decide)
private theorem case11_9_8:Covers case11_9 66 17 86 23:=
  checked 298 43654813727597645 rfl (by decide) (by unfold Allows; decide)
private theorem case11_9_9:Covers case11_9 66 24 86 29:=
  checked 302 71188181129465874 rfl (by decide) (by unfold Allows; decide)
private theorem case11_9_10:Covers case11_9 66 17 86 29:=
  byIndex 23 case11_9_8 case11_9_9
private theorem case11_9_11:Covers case11_9 44 17 86 29:=
  byTotal 65 case11_9_7 case11_9_10
private theorem case11_9_12:Covers case11_9 1 17 86 29:=
  byTotal 43 case11_9_6 case11_9_11
private theorem case11_9_13:Covers case11_9 1 3 86 29:=
  byIndex 16 case11_9_5 case11_9_12
private theorem case11_9_14:LowCovers case11_9 1 2 86 29:=
  checkedLow 6683949141731713 rfl (by unfold Allows; decide)
theorem prefix_11_9:Priced 11 9 119438636115765727:=by
  refine ⟨584,?_,by decide,case11_9_13,case11_9_14⟩
  exact projected_short 584 584 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case12_9:=pref 12 9 82 27 12 107715687247365900
private theorem case12_9_1:Covers case12_9 1 3 82 6:=
  checked 135 7721213003675735 rfl (by decide) (by unfold Allows; decide)
private theorem case12_9_2:Covers case12_9 1 7 82 9:=
  checked 238 9130413143125120 rfl (by decide) (by unfold Allows; decide)
private theorem case12_9_3:Covers case12_9 1 3 82 9:=
  byIndex 6 case12_9_1 case12_9_2
private theorem case12_9_4:Covers case12_9 1 10 82 15:=
  checked 262 22952182602504385 rfl (by decide) (by unfold Allows; decide)
private theorem case12_9_5:Covers case12_9 1 3 82 15:=
  byIndex 9 case12_9_3 case12_9_4
private theorem case12_9_6:Covers case12_9 1 16 41 27:=
  checked 283 37121292981603292 rfl (by decide) (by unfold Allows; decide)
private theorem case12_9_7:Covers case12_9 42 16 62 27:=
  checked 296 51086130758289677 rfl (by decide) (by unfold Allows; decide)
private theorem case12_9_8:Covers case12_9 63 16 82 21:=
  checked 299 38940239513841234 rfl (by decide) (by unfold Allows; decide)
private theorem case12_9_9:Covers case12_9 63 22 82 27:=
  checked 303 64360059762421683 rfl (by decide) (by unfold Allows; decide)
private theorem case12_9_10:Covers case12_9 63 16 82 27:=
  byIndex 21 case12_9_8 case12_9_9
private theorem case12_9_11:Covers case12_9 42 16 82 27:=
  byTotal 62 case12_9_7 case12_9_10
private theorem case12_9_12:Covers case12_9 1 16 82 27:=
  byTotal 41 case12_9_6 case12_9_11
private theorem case12_9_13:Covers case12_9 1 3 82 27:=
  byIndex 15 case12_9_5 case12_9_12
private theorem case12_9_14:LowCovers case12_9 1 2 82 27:=
  checkedLow 5514963849777858 rfl (by unfold Allows; decide)
theorem prefix_12_9:Priced 12 9 107715687247365900:=by
  refine ⟨600,?_,by decide,case12_9_13,case12_9_14⟩
  exact projected_short 600 600 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case13_9:=pref 13 9 77 26 11 95992737705664060
private theorem case13_9_1:Covers case13_9 1 3 77 8:=
  checked 154 7631142134586048 rfl (by decide) (by unfold Allows; decide)
private theorem case13_9_2:Covers case13_9 1 9 77 14:=
  checked 262 15224258687169502 rfl (by decide) (by unfold Allows; decide)
private theorem case13_9_3:Covers case13_9 1 3 77 14:=
  byIndex 8 case13_9_1 case13_9_2
private theorem case13_9_4:Covers case13_9 1 15 77 26:=
  checked 285 54006453945949411 rfl (by decide) (by unfold Allows; decide)
private theorem case13_9_5:Covers case13_9 1 3 77 26:=
  byIndex 14 case13_9_3 case13_9_4
private theorem case13_9_6:LowCovers case13_9 1 2 77 26:=
  checkedLow 4762581476195128 rfl (by unfold Allows; decide)
theorem prefix_13_9:Priced 13 9 95992737705664060:=by
  refine ⟨617,?_,by decide,case13_9_5,case13_9_6⟩
  exact projected_short 617 617 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case14_9:=pref 14 9 72 25 11 84269787373767496
private theorem case14_9_1:Covers case14_9 1 3 72 8:=
  checked 174 6216971606973880 rfl (by decide) (by unfold Allows; decide)
private theorem case14_9_2:Covers case14_9 1 9 72 14:=
  checked 269 13795597264864349 rfl (by decide) (by unfold Allows; decide)
private theorem case14_9_3:Covers case14_9 1 3 72 14:=
  byIndex 8 case14_9_1 case14_9_2
private theorem case14_9_4:Covers case14_9 1 15 72 25:=
  checked 289 48379593360178675 rfl (by decide) (by unfold Allows; decide)
private theorem case14_9_5:Covers case14_9 1 3 72 25:=
  byIndex 14 case14_9_3 case14_9_4
private theorem case14_9_6:LowCovers case14_9 1 2 72 25:=
  checkedLow 4079475841173811 rfl (by unfold Allows; decide)
theorem prefix_14_9:Priced 14 9 84269787373767496:=by
  refine ⟨637,?_,by decide,case14_9_5,case14_9_6⟩
  exact projected_short 637 637 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case15_9:=pref 15 9 66 23 10 72546836125432081
private theorem case15_9_1:Covers case15_9 1 3 66 8:=
  checked 193 5059680775327866 rfl (by decide) (by unfold Allows; decide)
private theorem case15_9_2:Covers case15_9 1 9 66 13:=
  checked 276 11651323778208763 rfl (by decide) (by unfold Allows; decide)
private theorem case15_9_3:Covers case15_9 1 3 66 13:=
  byIndex 8 case15_9_1 case15_9_2
private theorem case15_9_4:Covers case15_9 1 14 66 23:=
  checked 291 34638929968175044 rfl (by decide) (by unfold Allows; decide)
private theorem case15_9_5:Covers case15_9 1 3 66 23:=
  byIndex 13 case15_9_3 case15_9_4
private theorem case15_9_6:LowCovers case15_9 1 2 66 23:=
  checkedLow 3135933600270366 rfl (by unfold Allows; decide)
theorem prefix_15_9:Priced 15 9 72546836125432081:=by
  refine ⟨661,?_,by decide,case15_9_5,case15_9_6⟩
  exact projected_short 661 661 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case16_9:=pref 16 9 60 22 10 60823883825062270
private theorem case16_9_1:Covers case16_9 1 3 60 7:=
  checked 212 3752884017068090 rfl (by decide) (by unfold Allows; decide)
private theorem case16_9_2:Covers case16_9 1 8 60 12:=
  checked 278 9953217829334126 rfl (by decide) (by unfold Allows; decide)
private theorem case16_9_3:Covers case16_9 1 3 60 12:=
  byIndex 7 case16_9_1 case16_9_2
private theorem case16_9_4:Covers case16_9 1 13 60 22:=
  checked 294 30222075228744469 rfl (by decide) (by unfold Allows; decide)
private theorem case16_9_5:Covers case16_9 1 3 60 22:=
  byIndex 12 case16_9_3 case16_9_4
private theorem case16_9_6:LowCovers case16_9 1 2 60 22:=
  checkedLow 2568783513949081 rfl (by unfold Allows; decide)
theorem prefix_16_9:Priced 16 9 60823883825062270:=by
  refine ⟨689,?_,by decide,case16_9_5,case16_9_6⟩
  exact projected_short 689 689 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case17_9:=pref 17 9 54 20 9 49100930327711101
private theorem case17_9_1:Covers case17_9 1 3 54 11:=
  checked 232 7127730724653671 rfl (by decide) (by unfold Allows; decide)
private theorem case17_9_2:Covers case17_9 1 12 54 20:=
  checked 297 20412340777101276 rfl (by decide) (by unfold Allows; decide)
private theorem case17_9_3:Covers case17_9 1 3 54 20:=
  byIndex 11 case17_9_1 case17_9_2
private theorem case17_9_4:LowCovers case17_9 1 2 54 20:=
  checkedLow 1885360709976666 rfl (by unfold Allows; decide)
theorem prefix_17_9:Priced 17 9 49100930327711101:=by
  refine ⟨724,?_,by decide,case17_9_3,case17_9_4⟩
  exact projected_short 724 724 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case18_9:=pref 18 9 46 17 9 37377975479080198
private theorem case18_9_1:Covers case18_9 1 3 46 10:=
  checked 251 5180027389634994 rfl (by decide) (by unfold Allows; decide)
private theorem case18_9_2:Covers case18_9 1 11 46 17:=
  checked 300 12013963690056249 rfl (by decide) (by unfold Allows; decide)
private theorem case18_9_3:Covers case18_9 1 3 46 17:=
  byIndex 10 case18_9_1 case18_9_2
private theorem case18_9_4:LowCovers case18_9 1 2 46 17:=
  checkedLow 1135636066761401 rfl (by unfold Allows; decide)
theorem prefix_18_9:Priced 18 9 37377975479080198:=by
  refine ⟨771,?_,by decide,case18_9_3,case18_9_4⟩
  exact projected_short 771 771 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case19_9:=pref 19 9 38 14 8 25655019115519765
private theorem case19_9_1:Covers case19_9 1 3 38 8:=
  checked 270 1956502772639518 rfl (by decide) (by unfold Allows; decide)
private theorem case19_9_2:Covers case19_9 1 9 38 14:=
  checked 303 6350696999794379 rfl (by decide) (by unfold Allows; decide)
private theorem case19_9_3:Covers case19_9 1 3 38 14:=
  byIndex 8 case19_9_1 case19_9_2
private theorem case19_9_4:LowCovers case19_9 1 2 38 14:=
  checkedLow 616562904190975 rfl (by unfold Allows; decide)
theorem prefix_19_9:Priced 19 9 25655019115519765:=by
  refine ⟨841,?_,by decide,case19_9_3,case19_9_4⟩
  exact projected_short 841 841 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case20_9:=pref 20 9 24 9 6 13932061064028591
private theorem case20_9_1:Covers case20_9 1 3 24 9:=
  checked 290 2134267133170211 rfl (by decide) (by unfold Allows; decide)
private theorem case20_9_2:LowCovers case20_9 1 2 24 9:=
  checkedLow 144231037973043 rfl (by unfold Allows; decide)
theorem prefix_20_9:Priced 20 9 13932061064028591:=by
  refine ⟨995,?_,by decide,case20_9_1,case20_9_2⟩
  exact projected_short 995 995 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case21_9:=pref 21 9 0 0 3 2209101142254046
private theorem case21_9_1:Covers case21_9 1 3 0 0:=
  by intro x y h₁ h₂ h₃ h₄; omega
private theorem case21_9_2:LowCovers case21_9 1 2 0 0:=
  by intro x y h₁ h₂ h₃ h₄; omega
theorem prefix_21_9:Priced 21 9 2209101142254046:=by
  refine ⟨1531,?_,by decide,case21_9_1,case21_9_2⟩
  exact projected_short 1520 1158 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case4_10:=pref 4 10 104 28 11 219237939904087958
private theorem case4_10_1:Covers case4_10 1 3 104 6:=
  checked 77 18051075685738510 rfl (by decide) (by unfold Allows; decide)
private theorem case4_10_2:Covers case4_10 1 7 104 9:=
  checked 212 13071988160018726 rfl (by decide) (by unfold Allows; decide)
private theorem case4_10_3:Covers case4_10 1 3 104 9:=
  byIndex 6 case4_10_1 case4_10_2
private theorem case4_10_4:Covers case4_10 1 10 104 15:=
  checked 244 31175511632059732 rfl (by decide) (by unfold Allows; decide)
private theorem case4_10_5:Covers case4_10 1 3 104 15:=
  byIndex 9 case4_10_3 case4_10_4
private theorem case4_10_6:Covers case4_10 1 16 104 28:=
  checked 272 93861747070527238 rfl (by decide) (by unfold Allows; decide)
private theorem case4_10_7:Covers case4_10 1 3 104 28:=
  byIndex 15 case4_10_5 case4_10_6
private theorem case4_10_8:LowCovers case4_10 1 2 104 28:=
  checkedLow 7805308910064876 rfl (by unfold Allows; decide)
theorem prefix_4_10:Priced 4 10 219237939904087958:=by
  refine ⟨565,?_,by decide,case4_10_7,case4_10_8⟩
  exact short_rect (by decide) (by intros; omega)

private def case5_10:=pref 5 10 100 27 12 184342180440445778
private theorem case5_10_1:Covers case5_10 1 3 100 6:=
  checked 96 13634155606572806 rfl (by decide) (by unfold Allows; decide)
private theorem case5_10_2:Covers case5_10 1 7 100 9:=
  checked 221 11968840556957395 rfl (by decide) (by unfold Allows; decide)
private theorem case5_10_3:Covers case5_10 1 3 100 9:=
  byIndex 6 case5_10_1 case5_10_2
private theorem case5_10_4:Covers case5_10 1 10 100 15:=
  checked 250 29122929458974163 rfl (by decide) (by unfold Allows; decide)
private theorem case5_10_5:Covers case5_10 1 3 100 15:=
  byIndex 9 case5_10_3 case5_10_4
private theorem case5_10_6:Covers case5_10 1 16 100 27:=
  checked 276 86534990195021936 rfl (by decide) (by unfold Allows; decide)
private theorem case5_10_7:Covers case5_10 1 3 100 27:=
  byIndex 15 case5_10_5 case5_10_6
private theorem case5_10_8:LowCovers case5_10 1 2 100 27:=
  checkedLow 6952663113270504 rfl (by unfold Allows; decide)
theorem prefix_5_10:Priced 5 10 184342180440445778:=by
  refine ⟨577,?_,by decide,case5_10_7,case5_10_8⟩
  exact short_rect (by decide) (by intros; omega)

private def case6_10:=pref 6 10 95 26 12 156077296199679306
private theorem case6_10_1:Covers case6_10 1 3 95 8:=
  checked 116 12812259471242862 rfl (by decide) (by unfold Allows; decide)
private theorem case6_10_2:Covers case6_10 1 9 95 14:=
  checked 249 19637878782883933 rfl (by decide) (by unfold Allows; decide)
private theorem case6_10_3:Covers case6_10 1 3 95 14:=
  byIndex 8 case6_10_1 case6_10_2
private theorem case6_10_4:Covers case6_10 1 15 95 26:=
  checked 277 67882528748529864 rfl (by decide) (by unfold Allows; decide)
private theorem case6_10_5:Covers case6_10 1 3 95 26:=
  byIndex 14 case6_10_3 case6_10_4
private theorem case6_10_6:LowCovers case6_10 1 2 95 26:=
  checkedLow 6090690464389462 rfl (by unfold Allows; decide)
theorem prefix_6_10:Priced 6 10 156077296199679306:=by
  refine ⟨591,?_,by decide,case6_10_5,case6_10_6⟩
  exact short_rect (by decide) (by intros; omega)

private def case7_10:=pref 7 10 90 25 12 134475016717450915
private theorem case7_10_1:Covers case7_10 1 3 90 8:=
  checked 135 10253257126919856 rfl (by decide) (by unfold Allows; decide)
private theorem case7_10_2:Covers case7_10 1 9 90 14:=
  checked 256 17999574598306204 rfl (by decide) (by unfold Allows; decide)
private theorem case7_10_3:Covers case7_10 1 3 90 14:=
  byIndex 8 case7_10_1 case7_10_2
private theorem case7_10_4:Covers case7_10 1 15 90 25:=
  checked 281 61579973512068996 rfl (by decide) (by unfold Allows; decide)
private theorem case7_10_5:Covers case7_10 1 3 90 25:=
  byIndex 14 case7_10_3 case7_10_4
private theorem case7_10_6:LowCovers case7_10 1 2 90 25:=
  checkedLow 5302336354303453 rfl (by unfold Allows; decide)
theorem prefix_7_10:Priced 7 10 134475016717450915:=by
  refine ⟨606,?_,by decide,case7_10_5,case7_10_6⟩
  exact short_rect (by decide) (by intros; omega)

private def case8_10:=pref 8 10 86 24 11 116858297077431357
private theorem case8_10_1:Covers case8_10 1 3 86 8:=
  checked 154 8446362558686519 rfl (by decide) (by unfold Allows; decide)
private theorem case8_10_2:Covers case8_10 1 9 86 13:=
  checked 262 15883009184232595 rfl (by decide) (by unfold Allows; decide)
private theorem case8_10_3:Covers case8_10 1 3 86 13:=
  byIndex 8 case8_10_1 case8_10_2
private theorem case8_10_4:Covers case8_10 1 14 86 24:=
  checked 283 56763024674141759 rfl (by decide) (by unfold Allows; decide)
private theorem case8_10_5:Covers case8_10 1 3 86 24:=
  byIndex 13 case8_10_3 case8_10_4
private theorem case8_10_6:LowCovers case8_10 1 2 86 24:=
  checkedLow 4646675201631630 rfl (by unfold Allows; decide)
theorem prefix_8_10:Priced 8 10 116858297077431357:=by
  refine ⟨623,?_,by decide,case8_10_5,case8_10_6⟩
  exact short_rect (by decide) (by intros; omega)

private def case9_10:=pref 9 10 80 22 11 100855912867954723
private theorem case9_10_1:Covers case9_10 1 3 80 7:=
  checked 174 6215676286748098 rfl (by decide) (by unfold Allows; decide)
private theorem case9_10_2:Covers case9_10 1 8 80 12:=
  checked 263 13940158269416828 rfl (by decide) (by unfold Allows; decide)
private theorem case9_10_3:Covers case9_10 1 3 80 12:=
  byIndex 7 case9_10_1 case9_10_2
private theorem case9_10_4:Covers case9_10 1 13 80 22:=
  checked 284 41275802918847751 rfl (by decide) (by unfold Allows; decide)
private theorem case9_10_5:Covers case9_10 1 3 80 22:=
  byIndex 12 case9_10_3 case9_10_4
private theorem case9_10_6:LowCovers case9_10 1 2 80 22:=
  checkedLow 3605634502101621 rfl (by unfold Allows; decide)
theorem prefix_9_10:Priced 9 10 100855912867954723:=by
  refine ⟨643,?_,by decide,case9_10_5,case9_10_6⟩
  exact short_rect (by decide) (by intros; omega)

private def case10_10:=pref 10 10 71 19 10 85125358549002666
private theorem case10_10_1:Covers case10_10 1 3 71 11:=
  checked 193 11475622329067909 rfl (by decide) (by unfold Allows; decide)
private theorem case10_10_2:Covers case10_10 1 12 71 19:=
  checked 287 26561352584667480 rfl (by decide) (by unfold Allows; decide)
private theorem case10_10_3:Covers case10_10 1 3 71 19:=
  byIndex 11 case10_10_1 case10_10_2
private theorem case10_10_4:LowCovers case10_10 1 2 71 19:=
  checkedLow 2352957740011233 rfl (by unfold Allows; decide)
theorem prefix_10_10:Priced 10 10 85125358549002666:=by
  refine ⟨700,?_,by decide,case10_10_3,case10_10_4⟩
  exact projected_short 700 700 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case11_10:=pref 11 10 64 17 9 69395031493074176
private theorem case11_10_1:Covers case11_10 1 3 64 10:=
  checked 212 8678263978740655 rfl (by decide) (by unfold Allows; decide)
private theorem case11_10_2:Covers case11_10 1 11 64 17:=
  checked 289 17187152574737939 rfl (by decide) (by unfold Allows; decide)
private theorem case11_10_3:Covers case11_10 1 3 64 17:=
  byIndex 10 case11_10_1 case11_10_2
private theorem case11_10_4:LowCovers case11_10 1 2 64 17:=
  checkedLow 1672813587783827 rfl (by unfold Allows; decide)
theorem prefix_11_10:Priced 11 10 69395031493074176:=by
  refine ⟨736,?_,by decide,case11_10_3,case11_10_4⟩
  exact projected_short 736 736 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case12_10:=pref 12 10 57 15 8 53664703871384967
private theorem case12_10_1:Covers case12_10 1 3 57 9:=
  checked 232 6474291634666495 rfl (by decide) (by unfold Allows; decide)
private theorem case12_10_2:Covers case12_10 1 10 57 15:=
  checked 292 13908603802187695 rfl (by decide) (by unfold Allows; decide)
private theorem case12_10_3:Covers case12_10 1 3 57 15:=
  byIndex 9 case12_10_1 case12_10_2
private theorem case12_10_4:LowCovers case12_10 1 2 57 15:=
  checkedLow 1137860691991911 rfl (by unfold Allows; decide)
theorem prefix_12_10:Priced 12 10 53664703871384967:=by
  refine ⟨785,?_,by decide,case12_10_3,case12_10_4⟩
  exact projected_short 785 785 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case13_10:=pref 13 10 48 12 7 37934375576393745
private theorem case13_10_1:Covers case13_10 1 3 48 12:=
  checked 251 8959428938031453 rfl (by decide) (by unfold Allows; decide)
private theorem case13_10_2:LowCovers case13_10 1 2 48 12:=
  checkedLow 590485381955412 rfl (by unfold Allows; decide)
theorem prefix_13_10:Priced 13 10 37934375576393745:=by
  refine ⟨862,?_,by decide,case13_10_1,case13_10_2⟩
  exact projected_short 862 862 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case14_10:=pref 14 10 30 5 5 22204046491207799
private theorem case14_10_1:Covers case14_10 1 3 30 5:=
  checked 270 358300644132225 rfl (by decide) (by unfold Allows; decide)
private theorem case14_10_2:LowCovers case14_10 1 2 30 5:=
  checkedLow 46299276144993 rfl (by unfold Allows; decide)
theorem prefix_14_10:Priced 14 10 22204046491207799:=by
  refine ⟨1086,?_,by decide,case14_10_1,case14_10_2⟩
  exact projected_short 1086 1069 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case15_10:=pref 15 10 16 0 4 6473716489583001
private theorem case15_10_1:Covers case15_10 1 3 16 0:=
  by intro x y h₁ h₂ h₃ h₄; omega
private theorem case15_10_2:LowCovers case15_10 1 2 16 0:=
  by intro x y h₁ h₂ h₃ h₄; omega
theorem prefix_15_10:Priced 15 10 6473716489583001:=by
  refine ⟨1391,?_,by decide,case15_10_1,case15_10_2⟩
  exact projected_short 1391 1069 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

private def case4_11:=pref 4 11 83 17 6 218437793001444143
private theorem case4_11_1:Covers case4_11 1 3 83 10:=
  checked 174 13963811993218850 rfl (by decide) (by unfold Allows; decide)
private theorem case4_11_2:Covers case4_11 1 11 83 17:=
  checked 278 22887007263311970 rfl (by decide) (by unfold Allows; decide)
private theorem case4_11_3:Covers case4_11 1 3 83 17:=
  byIndex 10 case4_11_1 case4_11_2
private theorem case4_11_4:LowCovers case4_11 1 2 83 17:=
  checkedLow 2239834304418610 rfl (by unfold Allows; decide)
theorem prefix_4_11:Priced 4 11 218437793001444143:=by
  refine ⟨696,?_,by decide,case4_11_3,case4_11_4⟩
  exact short_rect (by decide) (by intros; omega)

private def case5_11:=pref 5 11 77 16 9 174584424634090228
private theorem case5_11_1:Covers case5_11 1 3 77 16:=
  checked 193 31683422852231117 rfl (by decide) (by unfold Allows; decide)
private theorem case5_11_2:LowCovers case5_11 1 2 77 16:=
  checkedLow 1820028493613793 rfl (by unfold Allows; decide)
theorem prefix_5_11:Priced 5 11 174584424634090228:=by
  refine ⟨728,?_,by decide,case5_11_1,case5_11_2⟩
  exact short_rect (by decide) (by intros; omega)

private def case6_11:=pref 6 11 70 13 9 133120184419065927
private theorem case6_11_1:Covers case6_11 1 3 70 13:=
  checked 212 16547658489070027 rfl (by decide) (by unfold Allows; decide)
private theorem case6_11_2:LowCovers case6_11 1 2 70 13:=
  checkedLow 1062442107896225 rfl (by unfold Allows; decide)
theorem prefix_6_11:Priced 6 11 133120184419065927:=by
  refine ⟨770,?_,by decide,case6_11_1,case6_11_2⟩
  exact short_rect (by decide) (by intros; omega)

private def case7_11:=pref 7 11 62 11 8 100168310959747933
private theorem case7_11_1:Covers case7_11 1 3 62 11:=
  checked 232 7976184840302538 rfl (by decide) (by unfold Allows; decide)
private theorem case7_11_2:LowCovers case7_11 1 2 62 11:=
  checkedLow 650734690883686 rfl (by unfold Allows; decide)
theorem prefix_7_11:Priced 7 11 100168310959747933:=by
  refine ⟨831,?_,by decide,case7_11_1,case7_11_2⟩
  exact short_rect (by decide) (by intros; omega)

private def case8_11:=pref 8 11 50 6 6 73879042198183811
private theorem case8_11_1:Covers case8_11 1 3 50 6:=
  checked 251 2239923015981277 rfl (by decide) (by unfold Allows; decide)
private theorem case8_11_2:LowCovers case8_11 1 2 50 6:=
  checkedLow 127100690737467 rfl (by unfold Allows; decide)
theorem prefix_8_11:Priced 8 11 73879042198183811:=by
  refine ⟨959,?_,by decide,case8_11_1,case8_11_2⟩
  exact short_rect (by decide) (by intros; omega)

end
end Koala6979.Proof08
