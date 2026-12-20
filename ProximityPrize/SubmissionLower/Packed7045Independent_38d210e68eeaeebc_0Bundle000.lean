import ProximityPrize.SubmissionLower.Regular7045Bundle000
import ProximityPrize.SubmissionLower.AnchorCover7024

section BundlePiece0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.Upper2901DirectQuotes7045

private def d9r2h1Book : Nat → BankSpec
  | 0 => ⟨259, 101, 48, 2350000, 2360⟩
  | 1 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨259, 101, 48, 2350000, 2360⟩
private def d9r2h1Rows : List AQInterval := [
  ⟨0, 271, 12, 1182737, 1680674, 5166562335, 2166217056, 0⟩,
  ⟨1, 127, 1, 1680675, 6950000, 104295036624, 104380930908, 0⟩]
private theorem d9r2h1OK : Rated.checkProfileCanon 2 d9r2h1Book 2901 3100 6950000
    (466,148,74,2350000) 9 2 1 d9r2h1Rows = true := by decide +kernel
theorem d9r2h1Quote {m : ℕ} (hl : 2901 ≤ m) (hh : m ≤ 3100) :
    Quote true m 9 2 1 (466,148,74,2350000) :=
  quote_book (count := 2) (book := d9r2h1Book) (by decide +kernel) hl hh (by decide) d9r2h1OK

private def d10r2h1Book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 2306⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨223, 83, 38, 2350000, 2306⟩
private def d10r2h1Rows : List AQInterval := [
  ⟨0, 229, 9, 1313808, 1980107, 4438217671, 3106014662, 0⟩,
  ⟨1, 197, 1, 1980108, 6950000, 401831445853, 401902463787, 0⟩]
private theorem d10r2h1OK : Rated.checkProfileCanon 2 d10r2h1Book 2901 3100 6950000
    (466,148,74,2350000) 10 2 1 d10r2h1Rows = true := by decide +kernel
theorem d10r2h1Quote {m : ℕ} (hl : 2901 ≤ m) (hh : m ≤ 3100) :
    Quote true m 10 2 1 (466,148,74,2350000) :=
  quote_book (count := 2) (book := d10r2h1Book) (by decide +kernel) hl hh (by decide) d10r2h1OK

private def d11r2h1Book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 2262⟩
private def d11r2h1Rows : List AQInterval := [
  ⟨0, 196, 7, 1444879, 2319877, 0, 0, 0⟩,
  ⟨0, 153, 2, 2319878, 6950000, 0, 0, 0⟩]
private theorem d11r2h1OK : Rated.checkProfileCanon 1 d11r2h1Book 2901 3100 6950000
    (466,148,74,2350000) 11 2 1 d11r2h1Rows = true := by decide +kernel
theorem d11r2h1Quote {m : ℕ} (hl : 2901 ≤ m) (hh : m ≤ 3100) :
    Quote true m 11 2 1 (466,148,74,2350000) :=
  quote_book (count := 1) (book := d11r2h1Book) (by decide +kernel) hl hh (by decide) d11r2h1OK

theorem quote {m d : ℕ} (hl : 2901 ≤ m) (hh : m ≤ 3100)
    (dl : 9 ≤ d) (dh : d ≤ 11) : Quote true m d 2 1 (466,148,74,2350000) := by
  interval_cases d
  · exact d9r2h1Quote hl hh
  · exact d10r2h1Quote hl hh
  · exact d11r2h1Quote hl hh

#print axioms quote

end Koala7000.Anchor25QCert.Upper2901DirectQuotes7045

end BundlePiece0

section BundlePiece1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.Upper2901RankFour7045

private def d11r4h1Book : Nat → BankSpec
  | 0 => ⟨466, 144, 72, 2350000, 1710⟩
  | 1 => ⟨191, 66, 30, 2350000, 2044⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨466, 144, 72, 2350000, 1710⟩
private def d11r4h1Rows : List AQInterval := [
  ⟨0, 442, 12, 1438677, 1801566, 0, 0, 0⟩,
  ⟨1, 176, 4, 1801567, 3330092, 14001438546, 13578268883, 0⟩,
  ⟨2, 269, 3, 3330093, 6950000, 0, 0, 0⟩]
private theorem d11r4h1OK : Rated.checkProfileCanon 3 d11r4h1Book 2901 3100 6950000
    (466,148,74,2350000) 11 4 1 d11r4h1Rows = true := by decide +kernel
theorem d11r4h1Quote {m : ℕ} (hl : 2901 ≤ m) (hh : m ≤ 3100) :
    Quote true m 11 4 1 (466,148,74,2350000) :=
  quote_book (count := 3) (book := d11r4h1Book) (by decide +kernel) hl hh (by decide) d11r4h1OK

private def d12r4h1Book : Nat → BankSpec
  | 0 => ⟨461, 148, 72, 2350000, 1829⟩
  | 1 => ⟨191, 66, 30, 2350000, 1217⟩
  | 2 => ⟨191, 66, 30, 2350000, 1366⟩
  | 3 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨461, 148, 72, 2350000, 1829⟩
private def d12r4h1Rows : List AQInterval := [
  ⟨0, 442, 12, 1569748, 1864030, 24135687747, 11332857159, 0⟩,
  ⟨1, 176, 4, 1864031, 2596504, 20510334577, 20181395802, 0⟩,
  ⟨2, 192, 4, 2596505, 3328977, 0, 0, 0⟩,
  ⟨3, 271, 3, 3328978, 6950000, 0, 0, 0⟩]
private theorem d12r4h1OK : Rated.checkProfileCanon 4 d12r4h1Book 2901 3100 6950000
    (466,148,74,2350000) 12 4 1 d12r4h1Rows = true := by decide +kernel
theorem d12r4h1Quote {m : ℕ} (hl : 2901 ≤ m) (hh : m ≤ 3100) :
    Quote true m 12 4 1 (466,148,74,2350000) :=
  quote_book (count := 4) (book := d12r4h1Book) (by decide +kernel) hl hh (by decide) d12r4h1OK

private def d10r4h2Book : Nat → BankSpec
  | 0 => ⟨456, 142, 67, 2350000, 1629⟩
  | 1 => ⟨191, 60, 27, 2350000, 1184⟩
  | 2 => ⟨191, 60, 27, 2350000, 1343⟩
  | 3 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨456, 142, 67, 2350000, 1629⟩
private def d10r4h2Rows : List AQInterval := [
  ⟨0, 423, 12, 1307606, 1632235, 91506826991, 80507692453, 0⟩,
  ⟨1, 171, 4, 1632236, 2351221, 12318305882, 12103468958, 0⟩,
  ⟨2, 187, 4, 2351222, 3070207, 0, 0, 0⟩,
  ⟨3, 268, 3, 3070208, 6950000, 0, 0, 0⟩]
private theorem d10r4h2OK : Rated.checkProfileCanon 4 d10r4h2Book 2901 3100 6950000
    (466,148,74,2350000) 10 4 2 d10r4h2Rows = true := by decide +kernel
theorem d10r4h2Quote {m : ℕ} (hl : 2901 ≤ m) (hh : m ≤ 3100) :
    Quote true m 10 4 2 (466,148,74,2350000) :=
  quote_book (count := 4) (book := d10r4h2Book) (by decide +kernel) hl hh (by decide) d10r4h2OK

private def d11r4h2Book : Nat → BankSpec
  | 0 => ⟨466, 144, 72, 2350000, 1710⟩
  | 1 => ⟨191, 66, 30, 2350000, 1196⟩
  | 2 => ⟨191, 66, 30, 2350000, 1392⟩
  | 3 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨466, 144, 72, 2350000, 1710⟩
private def d11r4h2Rows : List AQInterval := [
  ⟨0, 442, 12, 1438677, 1801566, 0, 0, 0⟩,
  ⟨1, 175, 4, 1801567, 2571952, 13942089098, 13660991428, 0⟩,
  ⟨2, 192, 4, 2571953, 3342338, 0, 0, 0⟩,
  ⟨3, 269, 3, 3342339, 6950000, 0, 0, 0⟩]
private theorem d11r4h2OK : Rated.checkProfileCanon 4 d11r4h2Book 2901 3100 6950000
    (466,148,74,2350000) 11 4 2 d11r4h2Rows = true := by decide +kernel
theorem d11r4h2Quote {m : ℕ} (hl : 2901 ≤ m) (hh : m ≤ 3100) :
    Quote true m 11 4 2 (466,148,74,2350000) :=
  quote_book (count := 4) (book := d11r4h2Book) (by decide +kernel) hl hh (by decide) d11r4h2OK

private def d12r4h2Book : Nat → BankSpec
  | 0 => ⟨466, 148, 74, 2350000, 1776⟩
  | 1 => ⟨191, 66, 30, 2350000, 1226⟩
  | 2 => ⟨191, 66, 30, 2350000, 1400⟩
  | 3 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨466, 148, 74, 2350000, 1776⟩
private def d12r4h2Rows : List AQInterval := [
  ⟨0, 446, 12, 1569748, 1855812, 12753697700, 0, 0⟩,
  ⟨1, 176, 4, 1855813, 2587736, 15046584577, 14815861663, 0⟩,
  ⟨2, 192, 4, 2587737, 3319660, 0, 0, 0⟩,
  ⟨3, 271, 3, 3319661, 6950000, 0, 0, 0⟩]
private theorem d12r4h2OK : Rated.checkProfileCanon 4 d12r4h2Book 2901 3100 6950000
    (466,148,74,2350000) 12 4 2 d12r4h2Rows = true := by decide +kernel
theorem d12r4h2Quote {m : ℕ} (hl : 2901 ≤ m) (hh : m ≤ 3100) :
    Quote true m 12 4 2 (466,148,74,2350000) :=
  quote_book (count := 4) (book := d12r4h2Book) (by decide +kernel) hl hh (by decide) d12r4h2OK

theorem quote {m d h : ℕ} (hl : 2901 ≤ m) (hh : m ≤ 3100)
    (shape : (h = 1 ∧ 11 ≤ d ∧ d ≤ 12) ∨ (h = 2 ∧ 10 ≤ d ∧ d ≤ 12)) :
    Quote true m d 4 h (466,148,74,2350000) := by
  rcases shape with ⟨rfl, dl, dh⟩ | ⟨rfl, dl, dh⟩
  · interval_cases d
    · exact d11r4h1Quote hl hh
    · exact d12r4h1Quote hl hh
  · interval_cases d
    · exact d10r4h2Quote hl hh
    · exact d11r4h2Quote hl hh
    · exact d12r4h2Quote hl hh

#print axioms quote

end Koala7000.Anchor25QCert.Upper2901RankFour7045

end BundlePiece1

section BundlePiece2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.Upper3101DirectQuotes7045

private def d9r2h1Book : Nat → BankSpec
  | 0 => ⟨259, 101, 48, 2350000, 2360⟩
  | 1 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨259, 101, 48, 2350000, 2360⟩
private def d9r2h1Rows : List AQInterval := [
  ⟨0, 271, 12, 1182837, 1680674, 5166562335, 2166217056, 0⟩,
  ⟨1, 127, 1, 1680675, 6950000, 104295036624, 104380930908, 0⟩]
private theorem d9r2h1OK : Rated.checkProfileCanon 2 d9r2h1Book 3101 3200 6950000
    (466,148,74,2350000) 9 2 1 d9r2h1Rows = true := by decide +kernel
theorem d9r2h1Quote {m : ℕ} (hl : 3101 ≤ m) (hh : m ≤ 3200) :
    Quote true m 9 2 1 (466,148,74,2350000) :=
  quote_book (count := 2) (book := d9r2h1Book) (by decide +kernel) hl hh (by decide) d9r2h1OK

private def d10r2h1Book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 2306⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨223, 83, 38, 2350000, 2306⟩
private def d10r2h1Rows : List AQInterval := [
  ⟨0, 229, 9, 1313908, 1980107, 4438217671, 3106014662, 0⟩,
  ⟨1, 197, 1, 1980108, 6950000, 401831445853, 401902463787, 0⟩]
private theorem d10r2h1OK : Rated.checkProfileCanon 2 d10r2h1Book 3101 3200 6950000
    (466,148,74,2350000) 10 2 1 d10r2h1Rows = true := by decide +kernel
theorem d10r2h1Quote {m : ℕ} (hl : 3101 ≤ m) (hh : m ≤ 3200) :
    Quote true m 10 2 1 (466,148,74,2350000) :=
  quote_book (count := 2) (book := d10r2h1Book) (by decide +kernel) hl hh (by decide) d10r2h1OK

private def d11r2h1Book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 2262⟩
private def d11r2h1Rows : List AQInterval := [
  ⟨0, 196, 7, 1444979, 2319877, 0, 0, 0⟩,
  ⟨0, 153, 2, 2319878, 6950000, 0, 0, 0⟩]
private theorem d11r2h1OK : Rated.checkProfileCanon 1 d11r2h1Book 3101 3200 6950000
    (466,148,74,2350000) 11 2 1 d11r2h1Rows = true := by decide +kernel
theorem d11r2h1Quote {m : ℕ} (hl : 3101 ≤ m) (hh : m ≤ 3200) :
    Quote true m 11 2 1 (466,148,74,2350000) :=
  quote_book (count := 1) (book := d11r2h1Book) (by decide +kernel) hl hh (by decide) d11r2h1OK

theorem quote {m d : ℕ} (hl : 3101 ≤ m) (hh : m ≤ 3200)
    (dl : 9 ≤ d) (dh : d ≤ 11) : Quote true m d 2 1 (466,148,74,2350000) := by
  interval_cases d
  · exact d9r2h1Quote hl hh
  · exact d10r2h1Quote hl hh
  · exact d11r2h1Quote hl hh

#print axioms quote

end Koala7000.Anchor25QCert.Upper3101DirectQuotes7045

end BundlePiece2

section BundlePiece3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.Upper3101RankFour7045

private def d10r4h2Book : Nat → BankSpec
  | 0 => ⟨466, 136, 68, 2350000, 1703⟩
  | 1 => ⟨191, 60, 27, 2350000, 1120⟩
  | 2 => ⟨191, 60, 27, 2350000, 1269⟩
  | 3 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨466, 136, 68, 2350000, 1703⟩
private def d10r4h2Rows : List AQInterval := [
  ⟨0, 429, 12, 1307506, 1632235, 27820239663, 17151730460, 0⟩,
  ⟨1, 171, 4, 1632236, 2351221, 12318305882, 12123018842, 0⟩,
  ⟨2, 187, 4, 2351222, 3070207, 0, 0, 0⟩,
  ⟨3, 268, 3, 3070208, 6950000, 0, 0, 0⟩]
private theorem d10r4h2OK : Rated.checkProfileCanon 4 d10r4h2Book 3101 3200 6950000
    (466,148,74,2350000) 10 4 2 d10r4h2Rows = true := by decide +kernel
theorem d10r4h2Quote {m : ℕ} (hl : 3101 ≤ m) (hh : m ≤ 3200) :
    Quote true m 10 4 2 (466,148,74,2350000) :=
  quote_book (count := 4) (book := d10r4h2Book) (by decide +kernel) hl hh (by decide) d10r4h2OK


end Koala7000.Anchor25QCert.Upper3101RankFour7045

end BundlePiece3

section BundlePiece4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.Upper3201DirectQuotes7045

private def d9r2h1Book : Nat → BankSpec
  | 0 => ⟨259, 101, 48, 2350000, 1128⟩
  | 1 => ⟨259, 101, 48, 2350000, 1189⟩
  | 2 => ⟨191, 71, 32, 2350000, 1036⟩
  | 3 => ⟨191, 71, 32, 2350000, 1223⟩
  | 4 => ⟨191, 71, 32, 2350000, 1355⟩
  | 5 => ⟨191, 71, 32, 2350000, 1564⟩
  | _ => ⟨259, 101, 48, 2350000, 1128⟩
private def d9r2h1Rows : List AQInterval := [
  ⟨0, 269, 12, 1183076, 1431875, 940251097, 0, 0⟩,
  ⟨1, 273, 11, 1431876, 1680674, 334335187, 0, 0⟩,
  ⟨2, 137, 1, 1680675, 2339340, 205798777939, 205696266424, 0⟩,
  ⟨3, 141, 1, 2339341, 2998006, 0, 0, 0⟩,
  ⟨4, 146, 1, 2998007, 4315337, 0, 0, 0⟩,
  ⟨5, 157, 1, 4315338, 6950000, 0, 0, 0⟩]
private theorem d9r2h1OK : Rated.checkProfileCanon 6 d9r2h1Book 3201 3439 6950000
    (466,148,74,2350000) 9 2 1 d9r2h1Rows = true := by decide +kernel
theorem d9r2h1Quote {m : ℕ} (hl : 3201 ≤ m) (hh : m ≤ 3439) :
    Quote true m 9 2 1 (466,148,74,2350000) :=
  quote_book (count := 6) (book := d9r2h1Book) (by decide +kernel) hl hh (by decide) d9r2h1OK

private def d10r2h1Book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 1217⟩
  | 1 => ⟨223, 83, 38, 2350000, 1360⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨223, 83, 38, 2350000, 1217⟩
private def d10r2h1Rows : List AQInterval := [
  ⟨0, 225, 9, 1314147, 1647127, 0, 0, 0⟩,
  ⟨1, 241, 9, 1647128, 1980107, 0, 0, 0⟩,
  ⟨2, 197, 1, 1980108, 6950000, 401831445853, 401902463787, 0⟩]
private theorem d10r2h1OK : Rated.checkProfileCanon 3 d10r2h1Book 3201 3439 6950000
    (466,148,74,2350000) 10 2 1 d10r2h1Rows = true := by decide +kernel
theorem d10r2h1Quote {m : ℕ} (hl : 3201 ≤ m) (hh : m ≤ 3439) :
    Quote true m 10 2 1 (466,148,74,2350000) :=
  quote_book (count := 3) (book := d10r2h1Book) (by decide +kernel) hl hh (by decide) d10r2h1OK

private def d11r2h1Book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 2262⟩
private def d11r2h1Rows : List AQInterval := [
  ⟨0, 196, 7, 1445218, 2319877, 0, 0, 0⟩,
  ⟨0, 153, 2, 2319878, 6950000, 0, 0, 0⟩]
private theorem d11r2h1OK : Rated.checkProfileCanon 1 d11r2h1Book 3201 3439 6950000
    (466,148,74,2350000) 11 2 1 d11r2h1Rows = true := by decide +kernel
theorem d11r2h1Quote {m : ℕ} (hl : 3201 ≤ m) (hh : m ≤ 3439) :
    Quote true m 11 2 1 (466,148,74,2350000) :=
  quote_book (count := 1) (book := d11r2h1Book) (by decide +kernel) hl hh (by decide) d11r2h1OK

private def d1r2h1Book : Nat → BankSpec
  | 0 => ⟨377, 92, 44, 2350000, 1927⟩
  | 1 => ⟨191, 55, 25, 2350000, 2246⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨377, 92, 44, 2350000, 1927⟩
private def d1r2h1Rows : List AQInterval := [
  ⟨0, 295, 22, 134508, 369019, 51278258531, 43392083458, 0⟩,
  ⟨1, 146, 8, 369020, 1014187, 0, 0, 1⟩,
  ⟨2, 240, 3, 1014188, 6950000, 0, 0, 0⟩]
private theorem d1r2h1OK : Rated.checkProfileCanon 3 d1r2h1Book 3201 3439 6950000
    (466,148,74,2350000) 1 2 1 d1r2h1Rows = true := by decide +kernel
theorem d1r2h1Quote {m : ℕ} (hl : 3201 ≤ m) (hh : m ≤ 3439) :
    Quote true m 1 2 1 (466,148,74,2350000) :=
  quote_book (count := 3) (book := d1r2h1Book) (by decide +kernel) hl hh (by decide) d1r2h1OK

theorem quote {m d : ℕ} (hl : 3201 ≤ m) (hh : m ≤ 3439)
    (dl : 9 ≤ d) (dh : d ≤ 11) : Quote true m d 2 1 (466,148,74,2350000) := by
  interval_cases d
  · exact d9r2h1Quote hl hh
  · exact d10r2h1Quote hl hh
  · exact d11r2h1Quote hl hh

#print axioms quote

end Koala7000.Anchor25QCert.Upper3201DirectQuotes7045

end BundlePiece4

section BundlePiece5

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.W14LateQuotes7045

private def d10r3Book : Nat → BankSpec
  | 0 => ⟨360, 118, 57, 2350000, 3407⟩
  | 1 => ⟨336, 122, 55, 2350000, 3724⟩
  | 2 => ⟨275, 118, 57, 2350000, 3196⟩
  | 3 => ⟨275, 118, 57, 2350000, 2052⟩
  | 4 => ⟨275, 118, 57, 2350000, 3195⟩
  | 5 => ⟨191, 71, 32, 2350000, 10604⟩
  | _ => ⟨360, 118, 57, 2350000, 3407⟩
private def d10r3Rows : List AQInterval := [
  ⟨0, 356, 12, 1310707, 1428774, 12953487808, 2765532486, 0⟩,
  ⟨1, 334, 11, 1428775, 1523663, 0, 0, 0⟩,
  ⟨2, 280, 9, 1523664, 1675194, 54956155342, 52185477161, 0⟩,
  ⟨3, 292, 9, 1675195, 1913510, 0, 0, 0⟩,
  ⟨4, 280, 7, 1913511, 2259618, 95126996948, 92368882907, 0⟩,
  ⟨5, 149, 1, 2259619, 6000000, 139363226753, 139326560243, 0⟩]
private theorem d10r3Check : Rated.checkProfileCanon 6 d10r3Book 151 2340 6000000
    (383,122,58,2350000) 10 3 1 d10r3Rows = true := by decide +kernel
private theorem d10r3Quote {m : ℕ} (hl : 2031 ≤ m) (hh : m ≤ 2340) :
    Quote false m 10 3 1 (383,122,58,2350000) :=
  quote_book (count := 6) (book := d10r3Book) (by decide +kernel) (by omega) (by omega) (by decide) d10r3Check

private def d11r3Book : Nat → BankSpec
  | 0 => ⟨336, 122, 55, 2350000, 3755⟩
  | 1 => ⟨275, 118, 57, 2350000, 3196⟩
  | 2 => ⟨191, 71, 32, 2350000, 9495⟩
  | _ => ⟨336, 122, 55, 2350000, 3755⟩
private def d11r3Rows : List AQInterval := [
  ⟨0, 338, 11, 1441778, 1586319, 7770363213, 2690916129, 0⟩,
  ⟨1, 285, 9, 1586320, 1761595, 51352206814, 49750619471, 0⟩,
  ⟨1, 284, 8, 1761596, 2033363, 16109421725, 13400522471, 0⟩,
  ⟨1, 286, 7, 2033364, 2420465, 50529539047, 47036239774, 0⟩,
  ⟨2, 151, 1, 2420466, 6000000, 131758767478, 131692816408, 0⟩]
private theorem d11r3Check : Rated.checkProfileCanon 3 d11r3Book 151 2340 6000000
    (383,122,58,2350000) 11 3 1 d11r3Rows = true := by decide +kernel
private theorem d11r3Quote {m : ℕ} (hl : 2031 ≤ m) (hh : m ≤ 2340) :
    Quote false m 11 3 1 (383,122,58,2350000) :=
  quote_book (count := 3) (book := d11r3Book) (by decide +kernel) (by omega) (by omega) (by decide) d11r3Check

private def d9r2Book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 3506⟩
  | 1 => ⟨223, 83, 38, 2350000, 2509⟩
  | 2 => ⟨191, 71, 32, 2350000, 3452⟩
  | 3 => ⟨223, 83, 38, 2350000, 3504⟩
  | 4 => ⟨191, 71, 32, 2350000, 3458⟩
  | 5 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨223, 83, 38, 2350000, 3506⟩
private def d9r2Rows : List AQInterval := [
  ⟨0, 231, 10, 1182237, 1273273, 6627058969, 5103049243, 0⟩,
  ⟨1, 228, 9, 1273274, 1379590, 6067827384, 4912636035, 0⟩,
  ⟨2, 194, 7, 1379591, 1525879, 22951385835, 21873223794, 0⟩,
  ⟨3, 234, 8, 1525880, 1722990, 36626607790, 35393752365, 0⟩,
  ⟨4, 199, 6, 1722991, 2006556, 699303644, 128363154, 0⟩,
  ⟨5, 223, 2, 2006557, 6000000, 0, 0, 0⟩]
private theorem d9r2Check : Rated.checkProfileCanon 6 d9r2Book 151 2600 6000000
    (383,122,58,2350000) 9 2 1 d9r2Rows = true := by decide +kernel
private theorem d9r2Quote {m : ℕ} (hl : 2031 ≤ m) (hh : m ≤ 2340) :
    Quote false m 9 2 1 (383,122,58,2350000) :=
  quote_book (count := 6) (book := d9r2Book) (by decide +kernel) (by omega) (by omega) (by decide) d9r2Check

private def d10r2Book : Nat → BankSpec
  | 0 => ⟨275, 118, 57, 2350000, 1993⟩
  | 1 => ⟨191, 71, 32, 2350000, 3460⟩
  | 2 => ⟨191, 71, 32, 2350000, 3458⟩
  | 3 => ⟨191, 71, 32, 2350000, 5600⟩
  | 4 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨275, 118, 57, 2350000, 1993⟩
private def d10r2Rows : List AQInterval := [
  ⟨0, 294, 12, 1313308, 1374510, 5294480928, 1165307215, 0⟩,
  ⟨1, 194, 7, 1374511, 1506721, 29604992129, 28960122374, 0⟩,
  ⟨2, 201, 7, 1506722, 1705502, 10623226789, 9951631645, 0⟩,
  ⟨1, 198, 6, 1705503, 1970203, 1165576214, 605785156, 0⟩,
  ⟨3, 172, 3, 1970204, 2535971, 122017072599, 121724056028, 0⟩,
  ⟨4, 173, 2, 2535972, 6000000, 0, 0, 0⟩]
private theorem d10r2Check : Rated.checkProfileCanon 5 d10r2Book 151 2600 6000000
    (383,122,58,2350000) 10 2 1 d10r2Rows = true := by decide +kernel
private theorem d10r2Quote {m : ℕ} (hl : 2031 ≤ m) (hh : m ≤ 2340) :
    Quote false m 10 2 1 (383,122,58,2350000) :=
  quote_book (count := 5) (book := d10r2Book) (by decide +kernel) (by omega) (by omega) (by decide) d10r2Check

private def d11r2Book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 3457⟩
  | 1 => ⟨191, 71, 32, 2350000, 3460⟩
  | 2 => ⟨191, 71, 32, 2350000, 3458⟩
  | 3 => ⟨191, 71, 32, 2350000, 3397⟩
  | 4 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 3457⟩
private def d11r2Rows : List AQInterval := [
  ⟨0, 198, 7, 1444379, 1631194, 3293041337, 2623043302, 0⟩,
  ⟨1, 195, 6, 1631195, 1850475, 19818722850, 19248160782, 0⟩,
  ⟨2, 205, 6, 1850476, 2143579, 11893241671, 11313934013, 0⟩,
  ⟨3, 177, 3, 2143580, 2829037, 118622552123, 118319691284, 0⟩,
  ⟨4, 175, 2, 2829038, 6000000, 0, 0, 0⟩]
private theorem d11r2Check : Rated.checkProfileCanon 5 d11r2Book 151 2600 6000000
    (383,122,58,2350000) 11 2 1 d11r2Rows = true := by decide +kernel
private theorem d11r2Quote {m : ℕ} (hl : 2031 ≤ m) (hh : m ≤ 2340) :
    Quote false m 11 2 1 (383,122,58,2350000) :=
  quote_book (count := 5) (book := d11r2Book) (by decide +kernel) (by omega) (by omega) (by decide) d11r2Check

theorem quote {m d r : ℕ} (hl : 2031 ≤ m) (hh : m ≤ 2340)
    (shape : r = 2 ∧ 9 ≤ d ∧ d ≤ 11 ∨ r = 3 ∧ 10 ≤ d ∧ d ≤ 11) :
    Quote false m d r 1 (383,122,58,2350000) := by
  rcases shape with ⟨rfl, dl, dh⟩ | ⟨rfl, dl, dh⟩
  · interval_cases d
    · exact d9r2Quote hl hh
    · exact d10r2Quote hl hh
    · exact d11r2Quote hl hh
  · interval_cases d
    · exact d10r3Quote hl hh
    · exact d11r3Quote hl hh

#print axioms quote
end Koala7000.Anchor25QCert.W14LateQuotes7045

end BundlePiece5

section BundlePiece6

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.W15LateQuotes7045

private def d9r2Book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 3506⟩
  | 1 => ⟨223, 83, 38, 2350000, 2509⟩
  | 2 => ⟨191, 71, 32, 2350000, 3452⟩
  | 3 => ⟨223, 83, 38, 2350000, 3504⟩
  | 4 => ⟨191, 71, 32, 2350000, 3458⟩
  | 5 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨223, 83, 38, 2350000, 3506⟩
private def d9r2Rows : List AQInterval := [
  ⟨0, 231, 10, 1182237, 1273273, 6627058969, 5103049243, 0⟩,
  ⟨1, 228, 9, 1273274, 1379590, 6067827384, 4912636035, 0⟩,
  ⟨2, 194, 7, 1379591, 1525879, 22951385835, 21873223794, 0⟩,
  ⟨3, 234, 8, 1525880, 1722990, 36626607790, 35393752365, 0⟩,
  ⟨4, 199, 6, 1722991, 2006556, 699303644, 128363154, 0⟩,
  ⟨5, 223, 2, 2006557, 6000000, 0, 0, 0⟩]
private theorem d9r2Check : Rated.checkProfileCanon 6 d9r2Book 151 2600 6000000
    (383,122,58,2350000) 9 2 1 d9r2Rows = true := by decide +kernel
private theorem d9r2Quote {m : ℕ} (hl : 2341 ≤ m) (hh : m ≤ 2600) :
    Quote false m 9 2 1 (383,122,58,2350000) :=
  quote_book (count := 6) (book := d9r2Book) (by decide +kernel) (by omega) hh (by decide) d9r2Check

private def d10r2Book : Nat → BankSpec
  | 0 => ⟨275, 118, 57, 2350000, 1993⟩
  | 1 => ⟨191, 71, 32, 2350000, 3460⟩
  | 2 => ⟨191, 71, 32, 2350000, 3458⟩
  | 3 => ⟨191, 71, 32, 2350000, 5600⟩
  | 4 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨275, 118, 57, 2350000, 1993⟩
private def d10r2Rows : List AQInterval := [
  ⟨0, 294, 12, 1313308, 1374510, 5294480928, 1165307215, 0⟩,
  ⟨1, 194, 7, 1374511, 1506721, 29604992129, 28960122374, 0⟩,
  ⟨2, 201, 7, 1506722, 1705502, 10623226789, 9951631645, 0⟩,
  ⟨1, 198, 6, 1705503, 1970203, 1165576214, 605785156, 0⟩,
  ⟨3, 172, 3, 1970204, 2535971, 122017072599, 121724056028, 0⟩,
  ⟨4, 173, 2, 2535972, 6000000, 0, 0, 0⟩]
private theorem d10r2Check : Rated.checkProfileCanon 5 d10r2Book 151 2600 6000000
    (383,122,58,2350000) 10 2 1 d10r2Rows = true := by decide +kernel
private theorem d10r2Quote {m : ℕ} (hl : 2341 ≤ m) (hh : m ≤ 2600) :
    Quote false m 10 2 1 (383,122,58,2350000) :=
  quote_book (count := 5) (book := d10r2Book) (by decide +kernel) (by omega) hh (by decide) d10r2Check

private def d11r2Book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 3457⟩
  | 1 => ⟨191, 71, 32, 2350000, 3460⟩
  | 2 => ⟨191, 71, 32, 2350000, 3458⟩
  | 3 => ⟨191, 71, 32, 2350000, 3397⟩
  | 4 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 3457⟩
private def d11r2Rows : List AQInterval := [
  ⟨0, 198, 7, 1444379, 1631194, 3293041337, 2623043302, 0⟩,
  ⟨1, 195, 6, 1631195, 1850475, 19818722850, 19248160782, 0⟩,
  ⟨2, 205, 6, 1850476, 2143579, 11893241671, 11313934013, 0⟩,
  ⟨3, 177, 3, 2143580, 2829037, 118622552123, 118319691284, 0⟩,
  ⟨4, 175, 2, 2829038, 6000000, 0, 0, 0⟩]
private theorem d11r2Check : Rated.checkProfileCanon 5 d11r2Book 151 2600 6000000
    (383,122,58,2350000) 11 2 1 d11r2Rows = true := by decide +kernel
private theorem d11r2Quote {m : ℕ} (hl : 2341 ≤ m) (hh : m ≤ 2600) :
    Quote false m 11 2 1 (383,122,58,2350000) :=
  quote_book (count := 5) (book := d11r2Book) (by decide +kernel) (by omega) hh (by decide) d11r2Check

theorem quote {m d : ℕ} (hl : 2341 ≤ m) (hh : m ≤ 2600)
    (dl : 9 ≤ d) (dh : d ≤ 11) : Quote false m d 2 1 (383,122,58,2350000) := by
  interval_cases d
  · exact d9r2Quote hl hh
  · exact d10r2Quote hl hh
  · exact d11r2Quote hl hh

#print axioms quote
end Koala7000.Anchor25QCert.W15LateQuotes7045

end BundlePiece6

section BundlePiece7

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.W16Rated7045.D10R2H1

/-- Retargeted from `Route7044ATblock3429R2.lean` at peer commit
`b03e4cb23c8c1ba196a55da1c6f40aabc1a64d2c`. -/
private def book : Nat → BankSpec
  | 0 => ⟨223,83,38,2350000,2306⟩
  | 1 => ⟨284,88,43,2350000,1572⟩
  | _ => ⟨223,83,38,2350000,2306⟩

private def bonds : List AQInterval := [
  ⟨0,229,9,1313458,1980107,4438217671,3106014662,0⟩,
  ⟨1,197,1,1980108,6950000,401831445853,401902463787,0⟩]

private theorem checked : Rated.checkProfileCanon 2 book 2601 2750 6950000
    (466,148,74,2350000) 10 2 1 bonds = true := by decide +kernel

private theorem valid : ∀ i : Fin 2, (book i).D ≤ (book i).A := by decide +kernel

theorem quote {m : ℕ} (hl : 2601 ≤ m) (hh : m ≤ 2750) :
    Quote true m 10 2 1 (466,148,74,2350000) :=
  quote_book valid hl hh (by decide) checked

end Koala7000.Anchor25QCert.W16Rated7045.D10R2H1

end BundlePiece7

section BundlePiece8

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.W16Rated7045.D10R3H1

/-- Retargeted from `Route7044ATblock2750R3.lean` at peer commit
`b03e4cb23c8c1ba196a55da1c6f40aabc1a64d2c`. -/
private def book : Nat → BankSpec
  | 0 => ⟨451,148,74,2350000,1839⟩
  | 1 => ⟨191,71,32,2350000,2332⟩
  | 2 => ⟨284,88,43,2350000,1572⟩
  | _ => ⟨451,148,74,2350000,1839⟩

private def bonds : List AQInterval := [
  ⟨0,444,15,1310707,1616550,33764682448,17673420509,0⟩,
  ⟨1,164,4,1616551,2999299,56907855899,56438416501,0⟩,
  ⟨2,261,3,2999300,6950000,0,0,0⟩]

private theorem checked : Rated.checkProfileCanon 3 book 2601 2750 6950000
    (466,148,74,2350000) 10 3 1 bonds = true := by decide +kernel

private theorem valid : ∀ i : Fin 3, (book i).D ≤ (book i).A := by decide +kernel

theorem quote {m : ℕ} (hl : 2601 ≤ m) (hh : m ≤ 2750) :
    Quote true m 10 3 1 (466,148,74,2350000) :=
  quote_book valid hl hh (by decide) checked

end Koala7000.Anchor25QCert.W16Rated7045.D10R3H1

end BundlePiece8

section BundlePiece9

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.W16Rated7045.D10R4H2

/-- Retargeted from `Route7044ATblock3200R4.lean` at peer commit
`b03e4cb23c8c1ba196a55da1c6f40aabc1a64d2c`. -/
private def book : Nat → BankSpec
  | 0 => ⟨456,142,67,2350000,1698⟩
  | 1 => ⟨191,60,27,2350000,2251⟩
  | 2 => ⟨284,88,43,2350000,1572⟩
  | _ => ⟨456,142,67,2350000,1698⟩

private def bonds : List AQInterval := [
  ⟨0,424,12,1307956,1632235,94189313301,82071660565,0⟩,
  ⟨1,172,4,1632236,3070207,9905119618,9613549834,0⟩,
  ⟨2,268,3,3070208,6950000,0,0,0⟩]

private theorem checked : Rated.checkProfileCanon 3 book 2601 2750 6950000
    (466,148,74,2350000) 10 4 2 bonds = true := by decide +kernel

private theorem valid : ∀ i : Fin 3, (book i).D ≤ (book i).A := by decide +kernel

theorem quote {m : ℕ} (hl : 2601 ≤ m) (hh : m ≤ 2750) :
    Quote true m 10 4 2 (466,148,74,2350000) :=
  quote_book valid hl hh (by decide) checked

end Koala7000.Anchor25QCert.W16Rated7045.D10R4H2

end BundlePiece9

section BundlePiece10

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.W16Rated7045.D11R2H1

/-- Retargeted from `Route7044ATblock3429R2.lean` at peer commit
`b03e4cb23c8c1ba196a55da1c6f40aabc1a64d2c`. -/
private def book : Nat → BankSpec
  | 0 => ⟨191,71,32,2350000,2262⟩
  | _ => ⟨191,71,32,2350000,2262⟩

private def bonds : List AQInterval := [
  ⟨0,196,7,1444529,2319877,0,0,0⟩,
  ⟨0,153,2,2319878,6950000,0,0,0⟩]

private theorem checked : Rated.checkProfileCanon 1 book 2601 2750 6950000
    (466,148,74,2350000) 11 2 1 bonds = true := by decide +kernel

private theorem valid : ∀ i : Fin 1, (book i).D ≤ (book i).A := by decide +kernel

theorem quote {m : ℕ} (hl : 2601 ≤ m) (hh : m ≤ 2750) :
    Quote true m 11 2 1 (466,148,74,2350000) :=
  quote_book valid hl hh (by decide) checked

end Koala7000.Anchor25QCert.W16Rated7045.D11R2H1

end BundlePiece10

section BundlePiece11

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.W16Rated7045.D11R3H1

/-- Retargeted from `Route7044ATblock2750R3.lean` at peer commit
`b03e4cb23c8c1ba196a55da1c6f40aabc1a64d2c`. -/
private def book : Nat → BankSpec
  | 0 => ⟨446,148,73,2350000,1598⟩
  | 1 => ⟨191,71,32,2350000,3611⟩
  | 2 => ⟨284,88,43,2350000,1572⟩
  | _ => ⟨446,148,73,2350000,1598⟩

private def bonds : List AQInterval := [
  ⟨0,440,14,1441778,1713463,650275150,0,0⟩,
  ⟨1,168,5,1713464,3134532,0,0,0⟩,
  ⟨2,263,3,3134533,6950000,0,0,0⟩]

private theorem checked : Rated.checkProfileCanon 3 book 2601 2750 6950000
    (466,148,74,2350000) 11 3 1 bonds = true := by decide +kernel

private theorem valid : ∀ i : Fin 3, (book i).D ≤ (book i).A := by decide +kernel

theorem quote {m : ℕ} (hl : 2601 ≤ m) (hh : m ≤ 2750) :
    Quote true m 11 3 1 (466,148,74,2350000) :=
  quote_book valid hl hh (by decide) checked

end Koala7000.Anchor25QCert.W16Rated7045.D11R3H1

end BundlePiece11

section BundlePiece12

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.W16Rated7045.D11R4H1

/-- Retargeted from `Route7044ATblock3200R4.lean` at peer commit
`b03e4cb23c8c1ba196a55da1c6f40aabc1a64d2c`. -/
private def book : Nat → BankSpec
  | 0 => ⟨466,144,72,2350000,1710⟩
  | 1 => ⟨191,66,30,2350000,2257⟩
  | 2 => ⟨284,88,43,2350000,1572⟩
  | _ => ⟨466,144,72,2350000,1710⟩

private def bonds : List AQInterval := [
  ⟨0,442,12,1439027,1801566,0,0,0⟩,
  ⟨1,176,4,1801567,3330092,14001438546,13578268883,0⟩,
  ⟨2,269,3,3330093,6950000,0,0,0⟩]

private theorem checked : Rated.checkProfileCanon 3 book 2601 2750 6950000
    (466,148,74,2350000) 11 4 1 bonds = true := by decide +kernel

private theorem valid : ∀ i : Fin 3, (book i).D ≤ (book i).A := by decide +kernel

theorem quote {m : ℕ} (hl : 2601 ≤ m) (hh : m ≤ 2750) :
    Quote true m 11 4 1 (466,148,74,2350000) :=
  quote_book valid hl hh (by decide) checked

end Koala7000.Anchor25QCert.W16Rated7045.D11R4H1

end BundlePiece12

section BundlePiece13

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.W16Rated7045.D11R4H2

/-- Retargeted from `Route7044ATblock3200R4.lean` at peer commit
`b03e4cb23c8c1ba196a55da1c6f40aabc1a64d2c`. -/
private def book : Nat → BankSpec
  | 0 => ⟨466,144,72,2350000,1710⟩
  | 1 => ⟨191,66,30,2350000,2257⟩
  | 2 => ⟨284,88,43,2350000,1572⟩
  | _ => ⟨466,144,72,2350000,1710⟩

private def bonds : List AQInterval := [
  ⟨0,442,12,1439027,1801566,0,0,0⟩,
  ⟨1,177,4,1801567,3342338,10649375978,10327865276,0⟩,
  ⟨2,269,3,3342339,6950000,0,0,0⟩]

private theorem checked : Rated.checkProfileCanon 3 book 2601 2750 6950000
    (466,148,74,2350000) 11 4 2 bonds = true := by decide +kernel

private theorem valid : ∀ i : Fin 3, (book i).D ≤ (book i).A := by decide +kernel

theorem quote {m : ℕ} (hl : 2601 ≤ m) (hh : m ≤ 2750) :
    Quote true m 11 4 2 (466,148,74,2350000) :=
  quote_book valid hl hh (by decide) checked

end Koala7000.Anchor25QCert.W16Rated7045.D11R4H2

end BundlePiece13

section BundlePiece14

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.W16Rated7045.D12R4H1

/-- Retargeted from `Route7044ATblock3200R4.lean` at peer commit
`b03e4cb23c8c1ba196a55da1c6f40aabc1a64d2c`. -/
private def book : Nat → BankSpec
  | 0 => ⟨461,148,72,2350000,1709⟩
  | 1 => ⟨191,66,30,2350000,2257⟩
  | 2 => ⟨284,88,43,2350000,1572⟩
  | _ => ⟨461,148,72,2350000,1709⟩

private def bonds : List AQInterval := [
  ⟨0,446,12,1570098,1864030,24080139498,9474638262,0⟩,
  ⟨1,176,4,1864031,3328977,4644953236,4185971185,0⟩,
  ⟨2,271,3,3328978,6950000,0,0,0⟩]

private theorem checked : Rated.checkProfileCanon 3 book 2601 2750 6950000
    (466,148,74,2350000) 12 4 1 bonds = true := by decide +kernel

private theorem valid : ∀ i : Fin 3, (book i).D ≤ (book i).A := by decide +kernel

theorem quote {m : ℕ} (hl : 2601 ≤ m) (hh : m ≤ 2750) :
    Quote true m 12 4 1 (466,148,74,2350000) :=
  quote_book valid hl hh (by decide) checked

end Koala7000.Anchor25QCert.W16Rated7045.D12R4H1

end BundlePiece14

section BundlePiece15

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.W16Rated7045.D12R4H2

/-- Retargeted from `Route7044ATblock3200R4.lean` at peer commit
`b03e4cb23c8c1ba196a55da1c6f40aabc1a64d2c`. -/
private def book : Nat → BankSpec
  | 0 => ⟨466,148,74,2350000,1714⟩
  | 1 => ⟨191,66,30,2350000,2257⟩
  | 2 => ⟨284,88,43,2350000,1572⟩
  | _ => ⟨466,148,74,2350000,1714⟩

private def bonds : List AQInterval := [
  ⟨0,449,12,1570098,1855812,9635514273,0,0⟩,
  ⟨1,177,4,1855813,3319660,4881305258,4578917196,0⟩,
  ⟨2,271,3,3319661,6950000,0,0,0⟩]

private theorem checked : Rated.checkProfileCanon 3 book 2601 2750 6950000
    (466,148,74,2350000) 12 4 2 bonds = true := by decide +kernel

private theorem valid : ∀ i : Fin 3, (book i).D ≤ (book i).A := by decide +kernel

theorem quote {m : ℕ} (hl : 2601 ≤ m) (hh : m ≤ 2750) :
    Quote true m 12 4 2 (466,148,74,2350000) :=
  quote_book valid hl hh (by decide) checked

end Koala7000.Anchor25QCert.W16Rated7045.D12R4H2

end BundlePiece15

section BundlePiece16

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.W16Rated7045.D1R2H1

/-- Retargeted from `Route7044ATblock3429R2.lean` at peer commit
`b03e4cb23c8c1ba196a55da1c6f40aabc1a64d2c`. -/
private def book : Nat → BankSpec
  | 0 => ⟨377,92,44,2350000,2069⟩
  | 1 => ⟨191,55,25,2350000,2246⟩
  | 2 => ⟨284,88,43,2350000,1572⟩
  | _ => ⟨377,92,44,2350000,2069⟩

private def bonds : List AQInterval := [
  ⟨0,298,22,133819,369019,50144304155,42973710349,0⟩,
  ⟨1,146,8,369020,1014187,0,0,1⟩,
  ⟨2,240,3,1014188,6950000,0,0,0⟩]

private theorem checked : Rated.checkProfileCanon 3 book 2601 2750 6950000
    (466,148,74,2350000) 1 2 1 bonds = true := by decide +kernel

private theorem valid : ∀ i : Fin 3, (book i).D ≤ (book i).A := by decide +kernel

theorem quote {m : ℕ} (hl : 2601 ≤ m) (hh : m ≤ 2750) :
    Quote true m 1 2 1 (466,148,74,2350000) :=
  quote_book valid hl hh (by decide) checked

end Koala7000.Anchor25QCert.W16Rated7045.D1R2H1

end BundlePiece16

section BundlePiece17

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.W16Rated7045.D9R2H1

/-- Retargeted from `Route7044ATblock3429R2.lean` at peer commit
`b03e4cb23c8c1ba196a55da1c6f40aabc1a64d2c`. -/
private def book : Nat → BankSpec
  | 0 => ⟨259,101,48,2350000,2360⟩
  | 1 => ⟨191,71,32,2350000,2262⟩
  | _ => ⟨259,101,48,2350000,2360⟩

private def bonds : List AQInterval := [
  ⟨0,271,12,1182387,1680674,5166562335,2166217056,0⟩,
  ⟨1,127,1,1680675,6950000,104295036624,104380930908,0⟩]

private theorem checked : Rated.checkProfileCanon 2 book 2601 2750 6950000
    (466,148,74,2350000) 9 2 1 bonds = true := by decide +kernel

private theorem valid : ∀ i : Fin 2, (book i).D ≤ (book i).A := by decide +kernel

theorem quote {m : ℕ} (hl : 2601 ≤ m) (hh : m ≤ 2750) :
    Quote true m 9 2 1 (466,148,74,2350000) :=
  quote_book valid hl hh (by decide) checked

end Koala7000.Anchor25QCert.W16Rated7045.D9R2H1

end BundlePiece17

section BundlePiece18

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.W17Rated7045

private def d11r4h1Book : Nat → BankSpec
  | 0 => ⟨466, 144, 72, 2350000, 1710⟩
  | 1 => ⟨191, 66, 30, 2350000, 2257⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨466, 144, 72, 2350000, 1710⟩
private def d11r4h1Rows : List AQInterval := [
  ⟨0, 442, 12, 1438877, 1801566, 0, 0, 0⟩,
  ⟨1, 176, 4, 1801567, 3330092, 14001438546, 13578268883, 0⟩,
  ⟨2, 269, 3, 3330093, 6950000, 0, 0, 0⟩]
private theorem d11r4h1OK : Rated.checkProfileCanon 3 d11r4h1Book 2601 2900 6950000
    (466,148,74,2350000) 11 4 1 d11r4h1Rows = true := by decide +kernel
private theorem d11r4h1Quote {m : ℕ} (hl : 2601 ≤ m) (hh : m ≤ 2900) :
    Quote true m 11 4 1 (466,148,74,2350000) :=
  quote_book (count := 3) (book := d11r4h1Book) (by decide +kernel) hl hh (by decide) d11r4h1OK

private def d12r4h1Book : Nat → BankSpec
  | 0 => ⟨461, 148, 72, 2350000, 1709⟩
  | 1 => ⟨191, 66, 30, 2350000, 2257⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨461, 148, 72, 2350000, 1709⟩
private def d12r4h1Rows : List AQInterval := [
  ⟨0, 446, 12, 1569948, 1864030, 24080139498, 9474638262, 0⟩,
  ⟨1, 176, 4, 1864031, 3328977, 4644953236, 4185971185, 0⟩,
  ⟨2, 271, 3, 3328978, 6950000, 0, 0, 0⟩]
private theorem d12r4h1OK : Rated.checkProfileCanon 3 d12r4h1Book 2601 2900 6950000
    (466,148,74,2350000) 12 4 1 d12r4h1Rows = true := by decide +kernel
private theorem d12r4h1Quote {m : ℕ} (hl : 2601 ≤ m) (hh : m ≤ 2900) :
    Quote true m 12 4 1 (466,148,74,2350000) :=
  quote_book (count := 3) (book := d12r4h1Book) (by decide +kernel) hl hh (by decide) d12r4h1OK

private def d10r4h2Book : Nat → BankSpec
  | 0 => ⟨456, 142, 67, 2350000, 1698⟩
  | 1 => ⟨191, 60, 27, 2350000, 2251⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨456, 142, 67, 2350000, 1698⟩
private def d10r4h2Rows : List AQInterval := [
  ⟨0, 424, 12, 1307806, 1632235, 94189313301, 82071660565, 0⟩,
  ⟨1, 172, 4, 1632236, 3070207, 9905119618, 9613549834, 0⟩,
  ⟨2, 268, 3, 3070208, 6950000, 0, 0, 0⟩]
private theorem d10r4h2OK : Rated.checkProfileCanon 3 d10r4h2Book 2601 2900 6950000
    (466,148,74,2350000) 10 4 2 d10r4h2Rows = true := by decide +kernel
private theorem d10r4h2Quote {m : ℕ} (hl : 2601 ≤ m) (hh : m ≤ 2900) :
    Quote true m 10 4 2 (466,148,74,2350000) :=
  quote_book (count := 3) (book := d10r4h2Book) (by decide +kernel) hl hh (by decide) d10r4h2OK

private def d11r4h2Book : Nat → BankSpec
  | 0 => ⟨466, 144, 72, 2350000, 1710⟩
  | 1 => ⟨191, 66, 30, 2350000, 2257⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨466, 144, 72, 2350000, 1710⟩
private def d11r4h2Rows : List AQInterval := [
  ⟨0, 442, 12, 1438877, 1801566, 0, 0, 0⟩,
  ⟨1, 177, 4, 1801567, 3342338, 10649375978, 10327865276, 0⟩,
  ⟨2, 269, 3, 3342339, 6950000, 0, 0, 0⟩]
private theorem d11r4h2OK : Rated.checkProfileCanon 3 d11r4h2Book 2601 2900 6950000
    (466,148,74,2350000) 11 4 2 d11r4h2Rows = true := by decide +kernel
private theorem d11r4h2Quote {m : ℕ} (hl : 2601 ≤ m) (hh : m ≤ 2900) :
    Quote true m 11 4 2 (466,148,74,2350000) :=
  quote_book (count := 3) (book := d11r4h2Book) (by decide +kernel) hl hh (by decide) d11r4h2OK

private def d12r4h2Book : Nat → BankSpec
  | 0 => ⟨466, 148, 74, 2350000, 1714⟩
  | 1 => ⟨191, 66, 30, 2350000, 2257⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨466, 148, 74, 2350000, 1714⟩
private def d12r4h2Rows : List AQInterval := [
  ⟨0, 449, 12, 1569948, 1855812, 9635514273, 0, 0⟩,
  ⟨1, 177, 4, 1855813, 3319660, 4881305258, 4578917196, 0⟩,
  ⟨2, 271, 3, 3319661, 6950000, 0, 0, 0⟩]
private theorem d12r4h2OK : Rated.checkProfileCanon 3 d12r4h2Book 2601 2900 6950000
    (466,148,74,2350000) 12 4 2 d12r4h2Rows = true := by decide +kernel
private theorem d12r4h2Quote {m : ℕ} (hl : 2601 ≤ m) (hh : m ≤ 2900) :
    Quote true m 12 4 2 (466,148,74,2350000) :=
  quote_book (count := 3) (book := d12r4h2Book) (by decide +kernel) hl hh (by decide) d12r4h2OK

private def d1r2h1Book : Nat → BankSpec
  | 0 => ⟨377, 92, 44, 2350000, 2069⟩
  | 1 => ⟨191, 55, 25, 2350000, 2246⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨377, 92, 44, 2350000, 2069⟩
private def d1r2h1Rows : List AQInterval := [
  ⟨0, 298, 22, 133969, 369019, 50144304155, 42973710349, 0⟩,
  ⟨1, 146, 8, 369020, 1014187, 0, 0, 1⟩,
  ⟨2, 240, 3, 1014188, 6950000, 0, 0, 0⟩]
private theorem d1r2h1OK : Rated.checkProfileCanon 3 d1r2h1Book 2601 2900 6950000
    (466,148,74,2350000) 1 2 1 d1r2h1Rows = true := by decide +kernel
private theorem d1r2h1Quote {m : ℕ} (hl : 2601 ≤ m) (hh : m ≤ 2900) :
    Quote true m 1 2 1 (466,148,74,2350000) :=
  quote_book (count := 3) (book := d1r2h1Book) (by decide +kernel) hl hh (by decide) d1r2h1OK

private def d9r2h1Book : Nat → BankSpec
  | 0 => ⟨259, 101, 48, 2350000, 2360⟩
  | 1 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨259, 101, 48, 2350000, 2360⟩
private def d9r2h1Rows : List AQInterval := [
  ⟨0, 271, 12, 1182537, 1680674, 5166562335, 2166217056, 0⟩,
  ⟨1, 127, 1, 1680675, 6950000, 104295036624, 104380930908, 0⟩]
private theorem d9r2h1OK : Rated.checkProfileCanon 2 d9r2h1Book 2601 2900 6950000
    (466,148,74,2350000) 9 2 1 d9r2h1Rows = true := by decide +kernel
private theorem d9r2h1Quote {m : ℕ} (hl : 2601 ≤ m) (hh : m ≤ 2900) :
    Quote true m 9 2 1 (466,148,74,2350000) :=
  quote_book (count := 2) (book := d9r2h1Book) (by decide +kernel) hl hh (by decide) d9r2h1OK

private def d10r2h1Book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 2306⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨223, 83, 38, 2350000, 2306⟩
private def d10r2h1Rows : List AQInterval := [
  ⟨0, 229, 9, 1313608, 1980107, 4438217671, 3106014662, 0⟩,
  ⟨1, 197, 1, 1980108, 6950000, 401831445853, 401902463787, 0⟩]
private theorem d10r2h1OK : Rated.checkProfileCanon 2 d10r2h1Book 2601 2900 6950000
    (466,148,74,2350000) 10 2 1 d10r2h1Rows = true := by decide +kernel
private theorem d10r2h1Quote {m : ℕ} (hl : 2601 ≤ m) (hh : m ≤ 2900) :
    Quote true m 10 2 1 (466,148,74,2350000) :=
  quote_book (count := 2) (book := d10r2h1Book) (by decide +kernel) hl hh (by decide) d10r2h1OK

private def d11r2h1Book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 2262⟩
private def d11r2h1Rows : List AQInterval := [
  ⟨0, 196, 7, 1444679, 2319877, 0, 0, 0⟩,
  ⟨0, 153, 2, 2319878, 6950000, 0, 0, 0⟩]
private theorem d11r2h1OK : Rated.checkProfileCanon 1 d11r2h1Book 2601 2900 6950000
    (466,148,74,2350000) 11 2 1 d11r2h1Rows = true := by decide +kernel
private theorem d11r2h1Quote {m : ℕ} (hl : 2601 ≤ m) (hh : m ≤ 2900) :
    Quote true m 11 2 1 (466,148,74,2350000) :=
  quote_book (count := 1) (book := d11r2h1Book) (by decide +kernel) hl hh (by decide) d11r2h1OK

theorem exceptional {m d : ℕ} (hl : 2601 ≤ m) (hh : m ≤ 2900)
    (shape : d = 1 ∨ 9 ≤ d ∧ d ≤ 11) : Quote true m d 2 1 (466,148,74,2350000) := by
  rcases shape with rfl | ⟨dl, dh⟩
  · exact d1r2h1Quote hl hh
  · interval_cases d
    · exact d9r2h1Quote hl hh
    · exact d10r2h1Quote hl hh
    · exact d11r2h1Quote hl hh

theorem extra {m d r h : ℕ} (hl : 2601 ≤ m) (hh : m ≤ 2900)
    (shape : r = 4 ∧ ((h = 1 ∧ 11 ≤ d ∧ d ≤ 12) ∨ (h = 2 ∧ 10 ≤ d ∧ d ≤ 12))) :
    Quote true m d r h (466,148,74,2350000) := by
  rcases shape with ⟨rfl, ⟨rfl, dl, dh⟩ | ⟨rfl, dl, dh⟩⟩
  · interval_cases d
    · exact d11r4h1Quote hl hh
    · exact d12r4h1Quote hl hh
  · interval_cases d
    · exact d10r4h2Quote hl hh
    · exact d11r4h2Quote hl hh
    · exact d12r4h2Quote hl hh

#print axioms exceptional
#print axioms extra
end Koala7000.Anchor25QCert.W17Rated7045

end BundlePiece18

section BundlePiece19

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.W22ScopedRankFour7045.D10H2

/-- Retargets `Anchor25QCertH4u2.lean` at the public b03e4cb23c8c1ba196a55da1c6f40aabc1a64d2c pin. -/
private def book : Nat → BankSpec
  | 0 => ⟨490,148,72,2350000,1588⟩
  | 1 => ⟨490,148,72,2350000,1355⟩
  | 2 => ⟨191,60,27,2350000,1226⟩
  | 3 => ⟨191,60,27,2350000,982⟩
  | 4 => ⟨284,88,43,2350000,1572⟩
  | _ => ⟨490,148,72,2350000,1588⟩

private def bonds : List AQInterval := [
  ⟨0,452,13,1307357,1560295,12725868863,0,0⟩,
  ⟨1,461,12,1560296,1813324,134976497079,121970737552,0⟩,
  ⟨2,177,4,1813325,2752266,4260148294,4062827503,0⟩,
  ⟨3,180,3,2752267,3691207,0,0,0⟩,
  ⟨4,268,3,3691208,6950000,0,0,0⟩]

private theorem check : Rated.checkProfileCanon 5 book 3281 3349 6950000
    (505,162,78,2350000) 10 4 2 bonds = true := by decide +kernel

private theorem valid : ∀ i : Fin 5, (book i).D ≤ (book i).A := by decide +kernel

theorem quote {m : ℕ} (hl : 3281 ≤ m) (hh : m ≤ 3349) :
    Quote true m 10 4 2 (505,162,78,2350000) :=
  quote_book valid hl hh (by decide) check

#print axioms quote

end Koala7000.Anchor25QCert.W22ScopedRankFour7045.D10H2

end BundlePiece19

section BundlePiece20

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.W22ScopedRankFour7045.D11H1

/-- Retargets `Route7044ATblock3200R4.lean` at the public b03e4cb23c8c1ba196a55da1c6f40aabc1a64d2c pin. -/
private def book : Nat → BankSpec
  | 0 => ⟨505,156,78,2350000,661⟩
  | 1 => ⟨505,156,78,2350000,1718⟩
  | 2 => ⟨191,66,30,2350000,1432⟩
  | 3 => ⟨191,66,30,2350000,2257⟩
  | 4 => ⟨284,88,43,2350000,1572⟩
  | _ => ⟨505,156,78,2350000,661⟩

private def bonds : List AQInterval := [
  ⟨0,476,13,1438428,1451791,0,0,3⟩,
  ⟨1,476,13,1451792,1801566,1205688415,0,0⟩,
  ⟨2,176,4,1801567,2953089,20623134577,20391251266,0⟩,
  ⟨3,176,4,2953090,3330092,14001438546,13578268883,0⟩,
  ⟨4,269,3,3330093,6950000,0,0,0⟩]

private theorem check : Rated.checkProfileCanon 5 book 3281 3349 6950000
    (505,162,78,2350000) 11 4 1 bonds = true := by decide +kernel

private theorem valid : ∀ i : Fin 5, (book i).D ≤ (book i).A := by decide +kernel

theorem quote {m : ℕ} (hl : 3281 ≤ m) (hh : m ≤ 3349) :
    Quote true m 11 4 1 (505,162,78,2350000) :=
  quote_book valid hl hh (by decide) check

#print axioms quote

end Koala7000.Anchor25QCert.W22ScopedRankFour7045.D11H1

end BundlePiece20

section BundlePiece21

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.W22ScopedRankFour7045.D11H2

/-- Retargets `Route7044ATblock3200R4.lean` at the public b03e4cb23c8c1ba196a55da1c6f40aabc1a64d2c pin. -/
private def book : Nat → BankSpec
  | 0 => ⟨505,156,77,2350000,661⟩
  | 1 => ⟨505,156,77,2350000,1721⟩
  | 2 => ⟨191,66,30,2350000,1463⟩
  | 3 => ⟨191,66,30,2350000,2257⟩
  | 4 => ⟨284,88,43,2350000,1572⟩
  | _ => ⟨505,156,77,2350000,661⟩

private def bonds : List AQInterval := [
  ⟨0,476,13,1438428,1451803,0,0,3⟩,
  ⟨1,476,13,1451804,1801566,742742159,0,0⟩,
  ⟨2,176,4,1801567,2965366,15159384577,14871900612,0⟩,
  ⟨3,177,4,2965367,3342338,10649375978,10327865276,0⟩,
  ⟨4,269,3,3342339,6950000,0,0,0⟩]

private theorem check : Rated.checkProfileCanon 5 book 3281 3349 6950000
    (505,162,78,2350000) 11 4 2 bonds = true := by decide +kernel

private theorem valid : ∀ i : Fin 5, (book i).D ≤ (book i).A := by decide +kernel

theorem quote {m : ℕ} (hl : 3281 ≤ m) (hh : m ≤ 3349) :
    Quote true m 11 4 2 (505,162,78,2350000) :=
  quote_book valid hl hh (by decide) check

#print axioms quote

end Koala7000.Anchor25QCert.W22ScopedRankFour7045.D11H2

end BundlePiece21

section BundlePiece22

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.W22ScopedRankFour7045.D12H1

/-- Retargets `Route7044ATblock3200R4.lean` at the public b03e4cb23c8c1ba196a55da1c6f40aabc1a64d2c pin. -/
private def book : Nat → BankSpec
  | 0 => ⟨517,166,81,3200000,683⟩
  | 1 => ⟨518,166,80,3200000,834⟩
  | 2 => ⟨505,160,78,2350000,1665⟩
  | 3 => ⟨191,66,30,2350000,2257⟩
  | 4 => ⟨284,88,43,2350000,1572⟩
  | _ => ⟨517,166,81,3200000,683⟩

private def bonds : List AQInterval := [
  ⟨0,494,13,1569499,1626307,392644612195,373083744756,0⟩,
  ⟨1,492,13,1626308,1655728,3724203973,0,0⟩,
  ⟨2,484,13,1655729,1864030,0,0,0⟩,
  ⟨3,176,4,1864031,3328977,20510334577,20278474738,0⟩,
  ⟨4,271,3,3328978,6950000,0,0,0⟩]

private theorem check : Rated.checkProfileCanon 5 book 3281 3349 6950000
    (518,166,81,3200000) 12 4 1 bonds = true := by decide +kernel

private theorem valid : ∀ i : Fin 5, (book i).D ≤ (book i).A := by decide +kernel

theorem quote {m : ℕ} (hl : 3281 ≤ m) (hh : m ≤ 3349) :
    Quote true m 12 4 1 (518,166,81,3200000) :=
  quote_book valid hl hh (by decide) check

#print axioms quote

end Koala7000.Anchor25QCert.W22ScopedRankFour7045.D12H1

end BundlePiece22

section BundlePiece23

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.W22ScopedRankFour7045.D12H2

/-- Retargets `Route7044ATblock3200R4.lean` at the public b03e4cb23c8c1ba196a55da1c6f40aabc1a64d2c pin. -/
private def book : Nat → BankSpec
  | 0 => ⟨517,166,76,3200000,683⟩
  | 1 => ⟨518,166,81,3200000,781⟩
  | 2 => ⟨505,160,78,2350000,1124⟩
  | 3 => ⟨517,166,77,3200000,1411⟩
  | 4 => ⟨505,160,78,2350000,1706⟩
  | 5 => ⟨191,66,30,2350000,2257⟩
  | 6 => ⟨284,88,43,2350000,1572⟩
  | _ => ⟨517,166,76,3200000,683⟩

private def bonds : List AQInterval := [
  ⟨0,495,13,1569499,1639486,291412313861,271991354296,0⟩,
  ⟨1,494,13,1639487,1669970,0,0,0⟩,
  ⟨2,471,12,1669971,1714617,134889317125,124184968249,0⟩,
  ⟨3,478,12,1714618,1783989,350350688789,338702365022,0⟩,
  ⟨4,484,13,1783990,1855812,0,0,0⟩,
  ⟨5,177,4,1855813,3319660,16238030070,16004855310,0⟩,
  ⟨6,271,3,3319661,6950000,0,0,0⟩]

private theorem check : Rated.checkProfileCanon 7 book 3281 3349 6950000
    (518,166,81,3200000) 12 4 2 bonds = true := by decide +kernel

private theorem valid : ∀ i : Fin 7, (book i).D ≤ (book i).A := by decide +kernel

theorem quote {m : ℕ} (hl : 3281 ≤ m) (hh : m ≤ 3349) :
    Quote true m 12 4 2 (518,166,81,3200000) :=
  quote_book valid hl hh (by decide) check

#print axioms quote

end Koala7000.Anchor25QCert.W22ScopedRankFour7045.D12H2

end BundlePiece23
