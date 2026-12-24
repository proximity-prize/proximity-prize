import ProximityPrize.SubmissionLower.Deep7101

/- Secondary support for cuts. -/
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxHeartbeats 99000000
set_option maxRecDepth 75000
set_option Elab.async false
noncomputable section
namespace Koala73.Pivot7101.Tail.Tuned
open Finset Geometry Slices.Orbit Slices ProximityPrize.Benchmark Koala73.Protocol Filtration
open scoped Classical
def sizeRow (i : ℕ) := fastCard U 3 i 3300 * (1018649680-131072*i)
theorem sizeAt510 : sumNat sizeRow 510 = 2753082282589599744 := by decide +kernel
theorem sizeAt1020 : sumNat sizeRow 1020 = 41365729473228663888 :=
  combine sizeRow 510 510 1020 2753082282589599744 38612647190639064144 41365729473228663888 rfl sizeAt510 (by decide +kernel) rfl
theorem sizeAt1530 : sumNat sizeRow 1530 = 191412890761366536608 :=
  combine sizeRow 1020 510 1530 41365729473228663888 150047161288137872720 191412890761366536608 rfl sizeAt1020 (by decide +kernel) rfl
theorem sizeAt2040 : sumNat sizeRow 2040 = 471675064290532112288 :=
  combine sizeRow 1530 510 2040 191412890761366536608 280262173529165575680 471675064290532112288 rfl sizeAt1530 (by decide +kernel) rfl
theorem sizeAt2550 : sumNat sizeRow 2550 = 804803892541327693600 :=
  combine sizeRow 2040 510 2550 471675064290532112288 333128828250795581312 804803892541327693600 rfl sizeAt2040 (by decide +kernel) rfl
theorem sizeAt3060 : sumNat sizeRow 3060 = 1132932939159391012512 :=
  combine sizeRow 2550 510 3060 804803892541327693600 328129046618063318912 1132932939159391012512 rfl sizeAt2550 (by decide +kernel) rfl
theorem sizeAt3570 : sumNat sizeRow 3570 = 1431262996701517221920 :=
  combine sizeRow 3060 510 3570 1132932939159391012512 298330057542126209408 1431262996701517221920 rfl sizeAt3060 (by decide +kernel) rfl
theorem sizeAt4080 : sumNat sizeRow 4080 = 1695496175990041362080 :=
  combine sizeRow 3570 510 4080 1431262996701517221920 264233179288524140160 1695496175990041362080 rfl sizeAt3570 (by decide +kernel) rfl
theorem sizeAt4590 : sumNat sizeRow 4590 = 1925588801448152395040 :=
  combine sizeRow 4080 510 4590 1695496175990041362080 230092625458111032960 1925588801448152395040 rfl sizeAt4080 (by decide +kernel) rfl
theorem sizeAt5100 : sumNat sizeRow 5100 = 2121540873075850320800 :=
  combine sizeRow 4590 510 5100 1925588801448152395040 195952071627697925760 2121540873075850320800 rfl sizeAt4590 (by decide +kernel) rfl
theorem sizeAt5610 : sumNat sizeRow 5610 = 2283352390873135139360 :=
  combine sizeRow 5100 510 5610 2121540873075850320800 161811517797284818560 2283352390873135139360 rfl sizeAt5100 (by decide +kernel) rfl
theorem sizeAt6120 : sumNat sizeRow 6120 = 2411023354840006850720 :=
  combine sizeRow 5610 510 6120 2283352390873135139360 127670963966871711360 2411023354840006850720 rfl sizeAt5610 (by decide +kernel) rfl
theorem sizeAt6630 : sumNat sizeRow 6630 = 2504553764976465454880 :=
  combine sizeRow 6120 510 6630 2411023354840006850720 93530410136458604160 2504553764976465454880 rfl sizeAt6120 (by decide +kernel) rfl
theorem sizeAt7140 : sumNat sizeRow 7140 = 2563943621282510951840 :=
  combine sizeRow 6630 510 7140 2504553764976465454880 59389856306045496960 2563943621282510951840 rfl sizeAt6630 (by decide +kernel) rfl
theorem sizeAt7650 : sumNat sizeRow 7650 = 2589192923758143341600 :=
  combine sizeRow 7140 510 7650 2563943621282510951840 25249302475632389760 2589192923758143341600 rfl sizeAt7140 (by decide +kernel) rfl
theorem size : srcCost 3 3300 7649 1018649680 131072 = 2589192923758143341600 := by
  rw [← fastSource_eq valid (by decide)]
  unfold fastSource
  exact sizeAt7650
def netRow (i : ℕ) := Fee.levels 3300 i * Fee.payout 5708 i
theorem netAt200 : sumNat netRow 200 = 1076934218339529 := by decide +kernel
theorem netAt400 : sumNat netRow 400 = 2041063794691812 :=
  combine netRow 200 200 400 1076934218339529 964129576352283 2041063794691812 rfl netAt200 (by decide +kernel) rfl
theorem netAt600 : sumNat netRow 600 = 2891428190594125 :=
  combine netRow 400 200 600 2041063794691812 850364395902313 2891428190594125 rfl netAt400 (by decide +kernel) rfl
theorem netAt800 : sumNat netRow 800 = 3633432319480485 :=
  combine netRow 600 200 800 2891428190594125 742004128886360 3633432319480485 rfl netAt600 (by decide +kernel) rfl
theorem netAt1000 : sumNat netRow 1000 = 4273040557967272 :=
  combine netRow 800 200 1000 3633432319480485 639608238486787 4273040557967272 rfl netAt800 (by decide +kernel) rfl
theorem netAt1200 : sumNat netRow 1200 = 4816705851857334 :=
  combine netRow 1000 200 1200 4273040557967272 543665293890062 4816705851857334 rfl netAt1000 (by decide +kernel) rfl
theorem netAt1400 : sumNat netRow 1400 = 5271304788757522 :=
  combine netRow 1200 200 1400 4816705851857334 454598936900188 5271304788757522 rfl netAt1200 (by decide +kernel) rfl
theorem netAt1600 : sumNat netRow 1600 = 5644054017342732 :=
  combine netRow 1400 200 1600 5271304788757522 372749228585210 5644054017342732 rfl netAt1400 (by decide +kernel) rfl
theorem netAt1800 : sumNat netRow 1800 = 5942438736054046 :=
  combine netRow 1600 200 1800 5644054017342732 298384718711314 5942438736054046 rfl netAt1600 (by decide +kernel) rfl
theorem netAt2000 : sumNat netRow 2000 = 6174143871502159 :=
  combine netRow 1800 200 2000 5942438736054046 231705135448113 6174143871502159 rfl netAt1800 (by decide +kernel) rfl
theorem netAt2200 : sumNat netRow 2200 = 6346974632818192 :=
  combine netRow 2000 200 2200 6174143871502159 172830761316033 6346974632818192 rfl netAt2000 (by decide +kernel) rfl
theorem netAt2400 : sumNat netRow 2400 = 6468784421848455 :=
  combine netRow 2200 200 2400 6346974632818192 121809789030263 6468784421848455 rfl netAt2200 (by decide +kernel) rfl
theorem netAt2600 : sumNat netRow 2600 = 6547420217766273 :=
  combine netRow 2400 200 2600 6468784421848455 78635795917818 6547420217766273 rfl netAt2400 (by decide +kernel) rfl
theorem netAt2800 : sumNat netRow 2800 = 6591298630161056 :=
  combine netRow 2600 200 2800 6547420217766273 43878412394783 6591298630161056 rfl netAt2600 (by decide +kernel) rfl
theorem netAt3000 : sumNat netRow 3000 = 6610364509361626 :=
  combine netRow 2800 200 3000 6591298630161056 19065879200570 6610364509361626 rfl netAt2800 (by decide +kernel) rfl
theorem netAt3200 : sumNat netRow 3200 = 6615179151813323 :=
  combine netRow 3000 200 3200 6610364509361626 4814642451697 6615179151813323 rfl netAt3000 (by decide +kernel) rfl
theorem netAt3301 : sumNat netRow 3301 = 6615361861845660 :=
  combine netRow 3200 101 3301 6615179151813323 182710032337 6615361861845660 rfl netAt3200 (by decide +kernel) rfl
def omitRow (i : ℕ) := Tail.f (1358-4*i)
theorem omitAt200 : sumNat omitRow 200 = 4823737215920 := by decide +kernel
theorem omitAt400 : sumNat omitRow 400 = 4882133181464 :=
  combine omitRow 200 200 400 4823737215920 58395965544 4882133181464 rfl omitAt200 (by decide +kernel) rfl
theorem omitAt600 : sumNat omitRow 600 = 4882133181464 :=
  combine omitRow 400 200 600 4882133181464 0 4882133181464 rfl omitAt400 (by decide +kernel) rfl
theorem omitAt800 : sumNat omitRow 800 = 4882133181464 :=
  combine omitRow 600 200 800 4882133181464 0 4882133181464 rfl omitAt600 (by decide +kernel) rfl
theorem omitAt1000 : sumNat omitRow 1000 = 4882133181464 :=
  combine omitRow 800 200 1000 4882133181464 0 4882133181464 rfl omitAt800 (by decide +kernel) rfl
theorem omitAt1200 : sumNat omitRow 1200 = 4882133181464 :=
  combine omitRow 1000 200 1200 4882133181464 0 4882133181464 rfl omitAt1000 (by decide +kernel) rfl
theorem omitAt1358 : sumNat omitRow 1358 = 4882133181464 :=
  combine omitRow 1200 158 1358 4882133181464 0 4882133181464 rfl omitAt1200 (by decide +kernel) rfl

theorem full : Pivot7101.bill 3300 5708 = 9701412026650476 := by
  have ht := Fee.total 3300 5708 (by decide)
  have he : Fee.levels 3300 0 = 1001429276 := by decide +kernel
  have hn : ∑ i ∈ range 3301, Fee.levels 3300 i * Fee.payout 5708 i = 6615361861845660 := by
    rw [← sumNat_eq]
    exact netAt3301
  rw [show 3300+1 = (3301 : ℕ) by decide, hn, he] at ht
  exact (show ∀ x : ℕ, x + 6615361861845660 = 16316773888496136 → x = 9701412026650476 by intros; omega) _ ht
theorem loss : (Tail.shape 1358).card = 4882133181464 := by
  simp only [Tail.shape,card_sigma,four_cost]
  rw [← sumNat_eq]
  exact omitAt1358
theorem site_cost : (low 3300 5708 7649).card ≤ 9696529893469012 := by
  have h := bound (W:=3300) (m:=5708) (B:=7649) (n:=1358) (by decide) (by decide) (by decide)
  rw [full,loss] at h
  exact (show ∀ x : ℕ, x + 4882133181464 ≤ 9701412026650476 → x ≤ 9696529893469012 by intros; omega) _ h
attribute [local irreducible] srcCost low
end Koala73.Pivot7101.Tail.Tuned
end
