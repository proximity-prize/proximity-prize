import ProximityPrize.Benchmark.TargetLower

/- Bounded jet interpolation. These are row calculations, using the
   Aster71.Contact ramp costs from AsterPack00971, 02171 and 03071. -/
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 22000
namespace Jets7101
def limit (b c s e : ℕ) :=
  min (min (min (3*s) (2*s+e)) (min (s+b+c) (s+b+e)))
    (min ((6*s+3*b)/4) ((4*s+2*b+e)/3))
def loop (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => loop f n + f n
def rows (w l : ℕ) (g : ℕ → ℕ → ℕ → ℕ) :=
  loop (fun d => if d ≤ l then
    loop (fun c => loop (fun b => g b c d) (w-3*d-2*c+1)) ((w-3*d)/2+1) else 0)
    (w/3+1)
def ramp (m s n : ℕ) :=
  let j := min n (m/s+1)
  (2*j*m-j*(j-1)*s)/2
def rowCharge (m n e u : ℕ) :=
  let l := min n (min e (u/3)+1)
  let h := min n (max l ((u-e)/2+1))
  ramp m 4 l + ramp (m-e-3*l) 3 (h-l) + ramp (m-u-h) 1 (n-h)
def rowFee (a w l m b c d : ℕ) :=
  rowCharge m (a+1-(b+c+d)) (l-d) (limit b c (w-(b+2*c+3*d)) (l-d))

def rowCols (a d n b c r : ℕ) :=
  ramp (n-(b+c+r)*d) d (a+1-(b+c+r))
theorem loop_congr (f g : ℕ → ℕ) {n : ℕ} (h : ∀ i < n, f i = g i) : loop f n = loop g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [loop,loop,ih (fun i hi => h i (by omega)),h n (by omega)]

namespace Degree131951
def atRow (g : ℕ → ℕ → ℕ → ℕ) (d : ℕ) :=
  if d ≤ 21 then
    loop (fun c => loop (fun b => g b c d) (76-3*d-2*c+1)) ((76-3*d)/2+1) else 0
def cols := rowCols 182 131951 (136*178460)
def fees := rowFee 182 76 21 136
def stored : List (ℕ × ℕ) := [
  (2177047672410,7341774),
  (2024281756121,6944211),
  (1876920122268,6553657),
  (1733621076460,6164089),
  (1595913169719,5781336),
  (1462439673664,5399466),
  (1334753145975,5024813),
  (1211481692330,4651518),
  (1094202009018,4286438),
  (981526903825,3923769),
  (875057343600,3570909),
  (773390706286,3222091),
  (678152361243,2885272),
  (587924124620,2554704),
  (504355900239,2238921),
  (426013810504,1932176),
  (354572425650,1643598),
  (288582042385,1367423),
  (229742029308,1113394),
  (176586725480,875719),
  (130840429815,664780),
  (91021391776,474740),
  (0,0),
  (0,0),
  (0,0),
  (0,0)]
def L (i : ℕ) := (stored[i]?.getD (0,0)).1
def R (i : ℕ) := (stored[i]?.getD (0,0)).2
theorem row0 : atRow cols 0 = 2177047672410 ∧ atRow fees 0 = 7341774 := by decide +kernel
theorem row1 : atRow cols 1 = 2024281756121 ∧ atRow fees 1 = 6944211 := by decide +kernel
theorem row2 : atRow cols 2 = 1876920122268 ∧ atRow fees 2 = 6553657 := by decide +kernel
theorem row3 : atRow cols 3 = 1733621076460 ∧ atRow fees 3 = 6164089 := by decide +kernel
theorem row4 : atRow cols 4 = 1595913169719 ∧ atRow fees 4 = 5781336 := by decide +kernel
theorem row5 : atRow cols 5 = 1462439673664 ∧ atRow fees 5 = 5399466 := by decide +kernel
theorem row6 : atRow cols 6 = 1334753145975 ∧ atRow fees 6 = 5024813 := by decide +kernel
theorem row7 : atRow cols 7 = 1211481692330 ∧ atRow fees 7 = 4651518 := by decide +kernel
theorem row8 : atRow cols 8 = 1094202009018 ∧ atRow fees 8 = 4286438 := by decide +kernel
theorem row9 : atRow cols 9 = 981526903825 ∧ atRow fees 9 = 3923769 := by decide +kernel
theorem row10 : atRow cols 10 = 875057343600 ∧ atRow fees 10 = 3570909 := by decide +kernel
theorem row11 : atRow cols 11 = 773390706286 ∧ atRow fees 11 = 3222091 := by decide +kernel
theorem row12 : atRow cols 12 = 678152361243 ∧ atRow fees 12 = 2885272 := by decide +kernel
theorem row13 : atRow cols 13 = 587924124620 ∧ atRow fees 13 = 2554704 := by decide +kernel
theorem row14 : atRow cols 14 = 504355900239 ∧ atRow fees 14 = 2238921 := by decide +kernel
theorem row15 : atRow cols 15 = 426013810504 ∧ atRow fees 15 = 1932176 := by decide +kernel
theorem row16 : atRow cols 16 = 354572425650 ∧ atRow fees 16 = 1643598 := by decide +kernel
theorem row17 : atRow cols 17 = 288582042385 ∧ atRow fees 17 = 1367423 := by decide +kernel
theorem row18 : atRow cols 18 = 229742029308 ∧ atRow fees 18 = 1113394 := by decide +kernel
theorem row19 : atRow cols 19 = 176586725480 ∧ atRow fees 19 = 875719 := by decide +kernel
theorem row20 : atRow cols 20 = 130840429815 ∧ atRow fees 20 = 664780 := by decide +kernel
theorem row21 : atRow cols 21 = 91021391776 ∧ atRow fees 21 = 474740 := by decide +kernel
theorem row22 : atRow cols 22 = 0 ∧ atRow fees 22 = 0 := by decide +kernel
theorem row23 : atRow cols 23 = 0 ∧ atRow fees 23 = 0 := by decide +kernel
theorem row24 : atRow cols 24 = 0 ∧ atRow fees 24 = 0 := by decide +kernel
theorem row25 : atRow cols 25 = 0 ∧ atRow fees 25 = 0 := by decide +kernel
theorem eq (i : ℕ) (hi : i < 26) : atRow cols i = L i ∧ atRow fees i = R i := by
  interval_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
theorem surplus :
    rows 76 21 (rowCols 182 131951 (136*178460)) =
      262144 * rows 76 21 (rowFee 182 76 21 136) + 28905784 := by
  change loop (atRow cols) 26 = 262144 * loop (atRow fees) 26 + 28905784
  rw [loop_congr _ L (fun i hi => (eq i hi).1), loop_congr _ R (fun i hi => (eq i hi).2)]
  decide +kernel
end Degree131951

namespace Degree132011
def atRow (g : ℕ → ℕ → ℕ → ℕ) (d : ℕ) :=
  if d ≤ 23 then
    loop (fun c => loop (fun b => g b c d) (83-3*d-2*c+1)) ((83-3*d)/2+1) else 0
def cols := rowCols 194 132011 (145*178460)
def fees := rowFee 194 83 23 145
def stored : List (ℕ × ℕ) := [
  (2900230629205,9758331),
  (2714401969895,9277960),
  (2532988088540,8799281),
  (2357681379711,8328461),
  (2186963340396,7858696),
  (2022551449800,7396655),
  (1862910965014,6935610),
  (1709784581888,6482750),
  (1561621185605,6031405),
  (1420188820671,5589302),
  (1283919868350,5149811),
  (1154607853815,4721215),
  (1030668522400,4296906),
  (913921011956,3885741),
  (802764299876,3481116),
  (699043268700,3092480),
  (601139995869,2713215),
  (510925240623,2353380),
  (426764048440,2006325),
  (350553187271,1682737),
  (280640538620,1375917),
  (218949011160,1097205),
  (163809190410,839842),
  (117170257776,615840),
  (0,0),
  (0,0),
  (0,0),
  (0,0)]
def L (i : ℕ) := (stored[i]?.getD (0,0)).1
def R (i : ℕ) := (stored[i]?.getD (0,0)).2
theorem row0 : atRow cols 0 = 2900230629205 ∧ atRow fees 0 = 9758331 := by decide +kernel
theorem row1 : atRow cols 1 = 2714401969895 ∧ atRow fees 1 = 9277960 := by decide +kernel
theorem row2 : atRow cols 2 = 2532988088540 ∧ atRow fees 2 = 8799281 := by decide +kernel
theorem row3 : atRow cols 3 = 2357681379711 ∧ atRow fees 3 = 8328461 := by decide +kernel
theorem row4 : atRow cols 4 = 2186963340396 ∧ atRow fees 4 = 7858696 := by decide +kernel
theorem row5 : atRow cols 5 = 2022551449800 ∧ atRow fees 5 = 7396655 := by decide +kernel
theorem row6 : atRow cols 6 = 1862910965014 ∧ atRow fees 6 = 6935610 := by decide +kernel
theorem row7 : atRow cols 7 = 1709784581888 ∧ atRow fees 7 = 6482750 := by decide +kernel
theorem row8 : atRow cols 8 = 1561621185605 ∧ atRow fees 8 = 6031405 := by decide +kernel
theorem row9 : atRow cols 9 = 1420188820671 ∧ atRow fees 9 = 5589302 := by decide +kernel
theorem row10 : atRow cols 10 = 1283919868350 ∧ atRow fees 10 = 5149811 := by decide +kernel
theorem row11 : atRow cols 11 = 1154607853815 ∧ atRow fees 11 = 4721215 := by decide +kernel
theorem row12 : atRow cols 12 = 1030668522400 ∧ atRow fees 12 = 4296906 := by decide +kernel
theorem row13 : atRow cols 13 = 913921011956 ∧ atRow fees 13 = 3885741 := by decide +kernel
theorem row14 : atRow cols 14 = 802764299876 ∧ atRow fees 14 = 3481116 := by decide +kernel
theorem row15 : atRow cols 15 = 699043268700 ∧ atRow fees 15 = 3092480 := by decide +kernel
theorem row16 : atRow cols 16 = 601139995869 ∧ atRow fees 16 = 2713215 := by decide +kernel
theorem row17 : atRow cols 17 = 510925240623 ∧ atRow fees 17 = 2353380 := by decide +kernel
theorem row18 : atRow cols 18 = 426764048440 ∧ atRow fees 18 = 2006325 := by decide +kernel
theorem row19 : atRow cols 19 = 350553187271 ∧ atRow fees 19 = 1682737 := by decide +kernel
theorem row20 : atRow cols 20 = 280640538620 ∧ atRow fees 20 = 1375917 := by decide +kernel
theorem row21 : atRow cols 21 = 218949011160 ∧ atRow fees 21 = 1097205 := by decide +kernel
theorem row22 : atRow cols 22 = 163809190410 ∧ atRow fees 22 = 839842 := by decide +kernel
theorem row23 : atRow cols 23 = 117170257776 ∧ atRow fees 23 = 615840 := by decide +kernel
theorem row24 : atRow cols 24 = 0 ∧ atRow fees 24 = 0 := by decide +kernel
theorem row25 : atRow cols 25 = 0 ∧ atRow fees 25 = 0 := by decide +kernel
theorem row26 : atRow cols 26 = 0 ∧ atRow fees 26 = 0 := by decide +kernel
theorem row27 : atRow cols 27 = 0 ∧ atRow fees 27 = 0 := by decide +kernel
theorem eq (i : ℕ) (hi : i < 28) : atRow cols i = L i ∧ atRow fees i = R i := by
  interval_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
theorem surplus :
    rows 83 23 (rowCols 194 132011 (145*178460)) =
      262144 * rows 83 23 (rowFee 194 83 23 145) + 28377927 := by
  change loop (atRow cols) 28 = 262144 * loop (atRow fees) 28 + 28377927
  rw [loop_congr _ L (fun i hi => (eq i hi).1), loop_congr _ R (fun i hi => (eq i hi).2)]
  decide +kernel
end Degree132011
end Jets7101
