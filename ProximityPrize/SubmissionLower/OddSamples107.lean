import ProximityPrize.SubmissionLower.OddTools107
import ProximityPrize.SubmissionLower.WideRows
import ProximityPrize.SubmissionLower.FrontJetMid
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.MvPolynomial.PDeriv
import ProximityPrize.SubmissionLower.HarvestFive18
import ProximityPrize.SubmissionLower.HaltTwelveCore
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
section
namespace Aster71.Odd.CardStamp19
-- The supported payment is a maximum of increasing functions in m.
-- The required payment is constant above ten.
def lineStep (m : ℕ) (p : ℕ × ℕ) : ℕ :=
 if p.1 = 0 then m-3-p.2 else min m p.1-p.2
def lineSteps (m : ℕ) (v : ℕ) : List (ℕ × ℕ) → ℕ
 | [] => v
 | p::ps => lineSteps m (max v (lineStep m p)) ps
private theorem lineStep_mono {m n : ℕ} (h : m ≤ n) (p : ℕ × ℕ) :
 lineStep m p ≤ lineStep n p := by
 unfold lineStep
 split <;> omega
private theorem lineSteps_mono {m n : ℕ} (h : m ≤ n) (ps : List (ℕ × ℕ))
 {x y : ℕ} (hxy : x ≤ y) : lineSteps m x ps ≤ lineSteps n y ps := by
 induction ps generalizing x y with
 | nil => exact hxy
 | cons p ps ih => exact ih (max_le_max hxy (lineStep_mono h p))
theorem paySteps (m d j : ℕ) (p : ℕ × ℕ) (ps : List (ℕ × ℕ))
 (ok : ∀ x : Fin 11, (if d=3 then Aster71.Odd.due3 x.val j else Aster71.Odd.due4 x.val j)
    ≤ lineSteps x.val (lineStep x.val p) ps) :
 (if d=3 then Aster71.Odd.due3 m j else Aster71.Odd.due4 m j) ≤ lineSteps m (lineStep m p) ps := by
 have h := (ok ⟨min m 10,Nat.lt_succ_of_le (min_le_right _ _)⟩).trans
   (lineSteps_mono (min_le_left m 10) ps (lineStep_mono (min_le_left m 10) p))
 simpa only [Aster71.Odd.due3,Aster71.Odd.due4,min_assoc,min_self,
  show 10-min m 10=10-m by clear * -; omega] using h

end Aster71.Odd.CardStamp19
section
section SlopeRows
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel
namespace LineEight
variable (α β : k)
local notation "T" => tube α β
local notation "z" => lineX α
theorem na94 (F : Form k) : pd 1 (pd 0 F) = pd 0 (pd 1 F) := pderiv_comm _ _ _
theorem na95 (F : Form k) : pd 2 (pd 0 F) = pd 0 (pd 2 F) := pderiv_comm _ _ _
theorem na96 (F : Form k) : pd 2 (pd 1 F) = pd 1 (pd 2 F) := pderiv_comm _ _ _
theorem na97 (F : Form k) : pd 3 (pd 0 F) = pd 0 (pd 3 F) := pderiv_comm _ _ _
theorem na98 (F : Form k) : pd 3 (pd 1 F) = pd 1 (pd 3 F) := pderiv_comm _ _ _
theorem na99 (F : Form k) : pd 3 (pd 2 F) = pd 2 (pd 3 F) := pderiv_comm _ _ _
private theorem die1111111 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 hi)))))) (by decide))
private theorem die111112 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 2 hi))))) (by decide))
private theorem die11122 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 2 (index_lo 2 hi)))) (by decide))
private theorem die1222 (hi : Raw.index H≤6) : (pd 1 (pd 2 (pd 2 (pd 2 H))))=0 :=
  gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) (by decide))
private theorem die2222 (hi : Raw.index H≤6) : (pd 2 (pd 2 (pd 2 (pd 2 H))))=0 :=
  gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) (by decide))
private theorem die11113 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 3 hi)))) (by decide))
private theorem die1123 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 2 (pd 3 H))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 2 (index_lo 3 hi))) (by decide))
theorem na93 (hi : Raw.index H≤6) : (pd 2 (pd 2 (pd 3 H)))=0 :=
  gone (lt_of_le_of_lt (index_lo 2 (index_lo 3 hi)) (by decide))
theorem lineEight_maxPower {rowX rowY : Form k} {a b : ℕ} (h : rowX^a ∣ rowY) (h' : rowX^b ∣ rowY) :
    rowX^(max a b) ∣ rowY := by
  rcases le_total a b with h₀|h₀
  · rwa [max_eq_right h₀]
  rwa [max_eq_left h₀]

theorem nu7P (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 1-0) ∣ T (pd 1 (pd 2 (pd 3 H))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 1 0 12 ⟨0,1,1,1⟩
  [6292513] (by decide+kernel)

theorem nu7W (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 3-1) ∣ T (pd 1 (pd 2 (pd 3 H))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 3 1 24 ⟨0,1,1,1⟩
  [4195392,10552353] (by decide+kernel)

theorem nu79 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 5-2) ∣ T (pd 1 (pd 2 (pd 3 H))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 5 2 24 ⟨0,1,1,1⟩
  [8397825,4196384,10617889] (by decide+kernel)

theorem nu7N (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-3) ∣ T (pd 1 (pd 2 (pd 3 H))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 3 12 ⟨0,1,1,1⟩
  [6307841,6365248,4203552,4269057,6359072,4333601,4326464,6489121] (by decide+kernel)

theorem nu7Q (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 2-1) ∣ T (pd 0 (pd 1 (pd 2 (pd 3 H)))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 2 1 24 ⟨1,1,1,1⟩
  [6292514] (by decide+kernel)

theorem nu70 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 4-2) ∣ T (pd 0 (pd 1 (pd 2 (pd 3 H)))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 4 2 288 ⟨1,1,1,1⟩
  [4194432,50333698,18940001,50332737,102827042] (by decide+kernel)

theorem nu8m (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 6-3) ∣ T (pd 0 (pd 1 (pd 2 (pd 3 H)))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 6 3 72 ⟨1,1,1,1⟩
  [6357120,8389728,8519777,12584993,27329601] (by decide+kernel)

theorem nu7J (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-4) ∣ T (pd 0 (pd 1 (pd 2 (pd 3 H)))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 4 144 ⟨1,1,1,1⟩
  [18877441,18882656,14811264,27265088,50405441,50398304,16973921,52438049,100730913,102892609] (by decide+kernel)

theorem nu7T (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 3-2) ∣ T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 3 2 144 ⟨2,1,1,1⟩
  [4260868,18875427] (by decide+kernel)

theorem nu76 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 5-3) ∣ T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 5 3 144 ⟨2,1,1,1⟩
  [4194433,33562659,16779267,4326404,18940002,8519747,25166914,52495395] (by decide+kernel)

theorem nu7X (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 4-3) ∣ T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 4 3 240 ⟨3,1,1,1⟩
  [8455173,4325413,23069732] (by decide+kernel)

theorem nu8j (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 6-4) ∣ T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 6 4 480 ⟨3,1,1,1⟩
  [18948101,41945092,83894308,20971650,25297925,10682405,86048867,63045700,169935908,83887171] (by decide+kernel)

theorem nu73 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 5-4) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 5 4 360 ⟨4,1,1,1⟩
  [23076870,12649478,8519718,27264037] (by decide+kernel)

theorem nu8g (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 6-5) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 6 5 504 ⟨5,1,1,1⟩
  [27271175,16843783,12714023,31458342] (by decide+kernel)

theorem ncp7 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) (j : ℕ) (hj : j≤10) :
    z^(Aster71.Odd.due3 m j) ∣ T (iter 0 j (pd 1 (pd 2 (pd 3 H)))) := by
  unfold Aster71.Odd.due3
  interval_cases j
  · have hv := (lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (nu7N α β hi ht h) (nu79 α β hi ht h)) (nu7W α β hi ht h)) (nu7P α β hi ht h))
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 3 0 (10,3) [(5,2),(3,1),(1,0)] (by decide +kernel))).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (nu7J α β hi ht h) (nu8m α β hi ht h)) (nu70 α β hi ht h)) (nu7Q α β hi ht h))
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 3 1 (10,4) [(6,3),(4,2),(2,1)] (by decide +kernel))).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (LowRows.nc9L α β hi ht h) (ncg2 α β hi ht h)) (nu76 α β hi ht h)) (nu7T α β hi ht h))
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 3 2 (10,5) [(7,4),(5,3),(3,2)] (by decide +kernel))).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (ncf0 α β hi ht h) (nbI7 α β hi ht h)) (nu8j α β hi ht h)) (nu7X α β hi ht h))
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 3 3 (10,6) [(8,5),(6,4),(4,3)] (by decide +kernel))).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (nbJ8 α β hi ht h) (ncf8 α β hi ht h)) (nu73 α β hi ht h))
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 3 4 (9,6) [(7,5),(5,4)] (by decide +kernel))).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (nce6 α β hi ht h) (nbI4 α β hi ht h)) (nu8g α β hi ht h))
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 3 5 (10,7) [(8,6),(6,5)] (by decide +kernel))).trans hv
  · have hv := (lineEight_maxPower (nbJ4 α β hi ht h) (ncf4 α β hi ht h))
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 3 6 (9,7) [(7,6)] (by decide +kernel))).trans hv
  · have hv := (lineEight_maxPower (nce2 α β hi ht h) (nbI0 α β hi ht h))
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 3 7 (10,8) [(8,7)] (by decide +kernel))).trans hv
  · have hv := (nbJ0 α β hi ht h)
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 3 8 (9,8) [] (by decide +kernel))).trans hv
  · have hv := (ncd8 α β hi ht h)
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 3 9 (10,9) [] (by decide +kernel))).trans hv
  · rw [show max (min m 10-3-10) ((min m 10+1-10)/2) = 0 by clear * -; omega,pow_zero]
    exact one_dvd _

theorem nd57 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 1-0) ∣ T (pd 2 (pd 2 (pd 2 H))) :=
 sixEarned α β hi h [] True.intro 1 0 8 ⟨0,0,3,0⟩
  [6291552] (by decide+kernel)

theorem nd6a (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 3-1) ∣ T (pd 2 (pd 2 (pd 2 H))) :=
 sixEarned α β hi h [] True.intro 3 1 8 ⟨0,0,3,0⟩
  [6357088] (by decide+kernel)

theorem nd6f (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 5-2) ∣ T (pd 2 (pd 2 (pd 2 H))) :=
 sixEarned α β hi h [] True.intro 5 2 8 ⟨0,0,3,0⟩
  [12591168,6422624] (by decide+kernel)

theorem nu7O (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-3) ∣ T (pd 2 (pd 2 (pd 2 H))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 3 8 ⟨0,0,3,0⟩
  [4197376,14747680,6488160,12715072] (by decide+kernel)

theorem nd58 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 2-1) ∣ T (pd 0 (pd 2 (pd 2 (pd 2 H)))) :=
 sixEarned α β hi h [] True.intro 2 1 8 ⟨1,0,3,0⟩
  [6291553] (by decide+kernel)

theorem nd6c (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 4-2) ∣ T (pd 0 (pd 2 (pd 2 (pd 2 H)))) :=
 sixEarned α β hi h [] True.intro 4 2 32 ⟨1,0,3,0⟩
  [6291584] (by decide+kernel)

theorem nd6i (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 6-3) ∣ T (pd 0 (pd 2 (pd 2 (pd 2 H)))) :=
 sixEarned α β hi h [] True.intro 6 3 8 ⟨1,0,3,0⟩
  [12591169,6422625] (by decide+kernel)

theorem nu7K (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-4) ∣ T (pd 0 (pd 2 (pd 2 (pd 2 H)))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 4 8 ⟨1,0,3,0⟩
  [4197377,6488161,14747681,12715073] (by decide+kernel)

theorem nd59 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 3-2) ∣ T (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) :=
 sixEarned α β hi h [] True.intro 3 2 8 ⟨2,0,3,0⟩
  [6291554,4259907] (by decide+kernel)

theorem nd6e (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 5-3) ∣ T (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) :=
 sixEarned α β hi h [] True.intro 5 3 16 ⟨2,0,3,0⟩
  [6291585,16785443,8454242,10616899] (by decide+kernel)

theorem nd6b (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 4-3) ∣ T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) :=
 sixEarned α β hi h [] True.intro 4 3 80 ⟨3,0,3,0⟩
  [27394085,44040291,62980164] (by decide+kernel)

theorem nd6h (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 6-4) ∣ T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) :=
 sixEarned α β hi h [] True.intro 6 4 160 ⟨3,0,3,0⟩
  [52502533,125837348,65011842,50528293,167837795,190971972] (by decide+kernel)

theorem nd6d (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 5-4) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) :=
 sixEarned α β hi h [] True.intro 5 4 40 ⟨4,0,3,0⟩
  [20979718,23199782,23068772,37814341] (by decide+kernel)

theorem nd6g (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 6-5) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) :=
 sixEarned α β hi h [] True.intro 6 5 56 ⟨5,0,3,0⟩
  [29368327,39976999,31457381,58785862] (by decide+kernel)

theorem nbL9 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h : z^m ∣ T H) (j : ℕ) (hj : j≤10) :
    z^(Aster71.Odd.due3 m j) ∣ T (iter 0 j (pd 2 (pd 2 (pd 2 H)))) := by
  unfold Aster71.Odd.due3
  interval_cases j
  · have hv := (lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (nu7O α β hi ht h) (nd6f α β hi h)) (nd6a α β hi h)) (nd57 α β hi h))
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 3 0 (10,3) [(5,2),(3,1),(1,0)] (by decide +kernel))).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (nu7K α β hi ht h) (nd6i α β hi h)) (nd6c α β hi h)) (nd58 α β hi h))
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 3 1 (10,4) [(6,3),(4,2),(2,1)] (by decide +kernel))).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (LowRows.nc9M α β hi ht h) (ncg3 α β hi ht h)) (nd6e α β hi h)) (nd59 α β hi h))
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 3 2 (10,5) [(7,4),(5,3),(3,2)] (by decide +kernel))).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (ncf1 α β hi ht h) (force8_000222 α β hi ht h)) (nd6h α β hi h)) (nd6b α β hi h))
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 3 3 (10,6) [(8,5),(6,4),(4,3)] (by decide +kernel))).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (nbJ9 α β hi ht h) (ncf9 α β hi ht h)) (nd6d α β hi h))
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 3 4 (9,6) [(7,5),(5,4)] (by decide +kernel))).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (nce7 α β hi ht h) (force8_00000222 α β hi ht h)) (nd6g α β hi h))
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 3 5 (10,7) [(8,6),(6,5)] (by decide +kernel))).trans hv
  · have hv := (lineEight_maxPower (nbJ5 α β hi ht h) (ncf5 α β hi ht h))
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 3 6 (9,7) [(7,6)] (by decide +kernel))).trans hv
  · have hv := (lineEight_maxPower (nce3 α β hi ht h) (nbI1 α β hi ht h))
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 3 7 (10,8) [(8,7)] (by decide +kernel))).trans hv
  · have hv := (nbJ1 α β hi ht h)
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 3 8 (9,8) [] (by decide +kernel))).trans hv
  · have hv := (ncd9 α β hi ht h)
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 3 9 (10,9) [] (by decide +kernel))).trans hv
  · rw [show max (min m 10-3-10) ((min m 10+1-10)/2) = 0 by omega,pow_zero]
    exact one_dvd _

theorem nu7R (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 2-1) ∣ T (pd 1 (pd 1 (pd 1 (pd 3 H)))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 2 1 6 ⟨0,3,0,1⟩
  [4260867] (by decide+kernel)

theorem nu71 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 4-2) ∣ T (pd 1 (pd 1 (pd 1 (pd 3 H)))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 4 2 12 ⟨0,3,0,1⟩
  [14682114,8520707] (by decide+kernel)

theorem nu8n (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 6-3) ∣ T (pd 1 (pd 1 (pd 1 (pd 3 H)))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 6 3 12 ⟨0,3,0,1⟩
  [4259968,27272194,10486880,12584993,8586243] (by decide+kernel)

theorem nu7L (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-4) ∣ T (pd 1 (pd 1 (pd 1 (pd 3 H)))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 10 4 24 ⟨0,3,0,1⟩
  [50348034,18877441,33562720,12714112,19079171,25167936,52503554,52502593,69272672,16973921,50399265,17040387] (by decide+kernel)

theorem nu7U (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 3-2) ∣ T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 3 2 24 ⟨1,3,0,1⟩
  [4260868] (by decide+kernel)

theorem nu77 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 5-3) ∣ T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 5 3 12 ⟨1,3,0,1⟩
  [6293507,4326404] (by decide+kernel)

theorem nu7Y (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 4-3) ∣ T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 4 3 60 ⟨2,3,0,1⟩
  [4260869] (by decide+kernel)

theorem nu8k (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 6-4) ∣ T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 6 4 120 ⟨2,3,0,1⟩
  [27336709,23070724,25297925] (by decide+kernel)

theorem nu74 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 5-4) ∣ T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 5 4 120 ⟨3,3,0,1⟩
  [6299654,4260870] (by decide+kernel)

theorem nu7F (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 10 6 840 ⟨3,3,0,1⟩
  [471998470,4521991,354427909,90177698,616630277,1585520677,587400198,734068867,149159974,882909252,1470234724,881000517,442501156,2644640805,589300835,2642478148] (by decide+kernel)

theorem nu8h (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 6-5) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 6 5 210 ⟨4,3,0,1⟩
  [6299655,4260871] (by decide+kernel)

theorem ncp5 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) (j : ℕ) (hj : j≤7) :
    z^(Aster71.Odd.due4 m j) ∣ T (iter 0 j (pd 1 (pd 1 (pd 1 (pd 3 H))))) := by
  unfold Aster71.Odd.due4
  interval_cases j
  · have hv := (lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (nu7L α β hi ht h222 h123 h) (nu8n α β hi ht h222 h123 h)) (nu71 α β hi ht h222 h123 h)) (nu7R α β hi ht h222 h123 h))
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 4 0 (10,4) [(6,3),(4,2),(2,1)] (by decide +kernel))).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (LowRows.nc9N α β hi ht h) (ncg4 α β hi ht h)) (nu77 α β hi ht h222 h123 h)) (nu7U α β hi ht h222 h123 h))
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 4 1 (10,5) [(7,4),(5,3),(3,2)] (by decide +kernel))).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (ncf2 α β hi ht h) (nbI8 α β hi ht h)) (nu8k α β hi ht h222 h123 h)) (nu7Y α β hi ht h222 h123 h))
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 4 2 (10,6) [(8,5),(6,4),(4,3)] (by decide +kernel))).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (nu7F α β hi ht h222 h123 h) (ncg0 α β hi ht h)) (nu74 α β hi ht h222 h123 h))
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 4 3 (10,6) [(7,5),(5,4)] (by decide +kernel))).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (nce8 α β hi ht h) (nbI5 α β hi ht h)) (nu8h α β hi ht h222 h123 h))
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 4 4 (10,7) [(8,6),(6,5)] (by decide +kernel))).trans hv
  · have hv := (lineEight_maxPower (nbJ6 α β hi ht h) (ncf6 α β hi ht h))
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 4 5 (9,7) [(7,6)] (by decide +kernel))).trans hv
  · have hv := (lineEight_maxPower (nce4 α β hi ht h) (nbI2 α β hi ht h))
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 4 6 (10,8) [(8,7)] (by decide +kernel))).trans hv
  · have hv := (nbJ2 α β hi ht h)
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 4 7 (9,8) [] (by decide +kernel))).trans hv

theorem nu7S (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 2-1) ∣ T (pd 1 (pd 1 (pd 2 (pd 2 H)))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 2 1 4 ⟨0,2,2,0⟩
  [4259906] (by decide+kernel)

theorem nu72 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 4-2) ∣ T (pd 1 (pd 1 (pd 2 (pd 2 H)))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 4 2 12 ⟨0,2,2,0⟩
  [10551393,12714050] (by decide+kernel)

theorem nu8o (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 6-3) ∣ T (pd 1 (pd 1 (pd 2 (pd 2 H)))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 6 3 24 ⟨0,2,2,0⟩
  [4259968,52437057,52502562,25362498] (by decide+kernel)

theorem nu7M (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-4) ∣ T (pd 1 (pd 1 (pd 2 (pd 2 H)))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 10 4 24 ⟨0,2,2,0⟩
  [25182210,35654657,16785504,37879936,50333760,102827104,52568098,19071073,50399265,25428034] (by decide+kernel)

theorem nu7V (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 3-2) ∣ T (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 3 2 12 ⟨1,2,2,0⟩
  [4194402] (by decide+kernel)

theorem nu78 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 5-3) ∣ T (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 5 3 12 ⟨1,2,2,0⟩
  [6291585,4259938] (by decide+kernel)

theorem nu7Z (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 4-3) ∣ T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 4 3 36 ⟨2,2,2,0⟩
  [4194403] (by decide+kernel)

theorem nu8l (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 6-4) ∣ T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 6 4 360 ⟨2,2,2,0⟩
  [27336709,127934500,65011842,25362469,83951715] (by decide+kernel)

theorem nu75 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 5-4) ∣ T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 5 4 360 ⟨3,2,2,0⟩
  [4202502,6422566,20971620] (by decide+kernel)

theorem nu7G (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 10 6 840 ⟨3,2,2,0⟩
  [90316806,10813447,706749445,88080546,1233192965,1057038373,295764099,147062822,442507332,149028964,882903076,1763836965,1761674308] (by decide+kernel)

theorem nu8i (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 6-5) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 6 5 840 ⟨4,2,2,0⟩
  [12591111,14811175,29360229] (by decide+kernel)

theorem ncp6 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) (j : ℕ) (hj : j≤7) :
    z^(Aster71.Odd.due4 m j) ∣ T (iter 0 j (pd 1 (pd 1 (pd 2 (pd 2 H))))) := by
  unfold Aster71.Odd.due4
  interval_cases j
  · have hv := (lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (nu7M α β hi ht h222 h123 h) (nu8o α β hi ht h222 h123 h)) (nu72 α β hi ht h222 h123 h)) (nu7S α β hi ht h222 h123 h))
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 4 0 (10,4) [(6,3),(4,2),(2,1)] (by decide +kernel))).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (LowRows.nc9O α β hi ht h) (ncg5 α β hi ht h)) (nu78 α β hi ht h222 h123 h)) (nu7V α β hi ht h222 h123 h))
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 4 1 (10,5) [(7,4),(5,3),(3,2)] (by decide +kernel))).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (ncf3 α β hi ht h) (nbI9 α β hi ht h)) (nu8l α β hi ht h222 h123 h)) (nu7Z α β hi ht h222 h123 h))
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 4 2 (10,6) [(8,5),(6,4),(4,3)] (by decide +kernel))).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (nu7G α β hi ht h222 h123 h) (ncg1 α β hi ht h)) (nu75 α β hi ht h222 h123 h))
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 4 3 (10,6) [(7,5),(5,4)] (by decide +kernel))).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (nce9 α β hi ht h) (nbI6 α β hi ht h)) (nu8i α β hi ht h222 h123 h))
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 4 4 (10,7) [(8,6),(6,5)] (by decide +kernel))).trans hv
  · have hv := (lineEight_maxPower (nbJ7 α β hi ht h) (ncf7 α β hi ht h))
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 4 5 (9,7) [(7,6)] (by decide +kernel))).trans hv
  · have hv := (lineEight_maxPower (nce5 α β hi ht h) (nbI3 α β hi ht h))
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 4 6 (10,8) [(8,7)] (by decide +kernel))).trans hv
  · have hv := (nbJ3 α β hi ht h)
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 4 7 (9,8) [] (by decide +kernel))).trans hv

theorem nu7H (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0) (h1113 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0) (h1122 : (pd 1 (pd 1 (pd 2 (pd 2 H))))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩,⟨0,3,0,1⟩,⟨0,2,2,0⟩] ⟨ht,h222,h123,h1113,h1122,True.intro⟩ 10 6 20 ⟨2,4,1,0⟩
  [21110790,33563653,4194466,18941957,102834213,23330854,62922820,65142884,84082757] (by decide+kernel)

theorem nu7D (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0) (h1113 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0) (h1122 : (pd 1 (pd 1 (pd 2 (pd 2 H))))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩,⟨0,3,0,1⟩,⟨0,2,2,0⟩] ⟨ht,h222,h123,h1113,h1122,True.intro⟩ 10 7 2520 ⟨4,4,1,0⟩
  [1134632968,230948873,603981831,3171025928,1509957671,3399680040,1585447045,9512812615,7753236582,8457880615,4227859526] (by decide+kernel)

theorem nu7B (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0) (h1113 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0) (h1122 : (pd 1 (pd 1 (pd 2 (pd 2 H))))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩,⟨0,3,0,1⟩,⟨0,2,2,0⟩] ⟨ht,h222,h123,h1113,h1122,True.intro⟩ 10 8 1848 ⟨6,4,1,0⟩
  [46145546,67305483,325189674,369164361,140509288] (by decide+kernel)

theorem nu7I (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0) (h1113 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0) (h1122 : (pd 1 (pd 1 (pd 2 (pd 2 H))))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩,⟨0,3,0,1⟩,⟨0,2,2,0⟩] ⟨ht,h222,h123,h1113,h1122,True.intro⟩ 10 6 14 ⟨1,6,0,0⟩
  [90316806,42270727,354427909,90177698,176228357,704716837,293666947,149159974,442507332,149028964] (by decide+kernel)

theorem nu7E (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0) (h1113 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0) (h1122 : (pd 1 (pd 1 (pd 2 (pd 2 H))))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩,⟨0,3,0,1⟩,⟨0,2,2,0⟩] ⟨ht,h222,h123,h1113,h1122,True.intro⟩ 10 7 56 ⟨3,6,0,0⟩
  [226566152,21233673,102762503,530711560,304095271,251854888,178258053,1059192903,939589734,1409352743,706741318] (by decide+kernel)

theorem nu7C (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0) (h1113 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0) (h1122 : (pd 1 (pd 1 (pd 2 (pd 2 H))))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩,⟨0,3,0,1⟩,⟨0,2,2,0⟩] ⟨ht,h222,h123,h1113,h1122,True.intro⟩ 10 8 462 ⟨5,6,0,0⟩
  [48242698,25362443] (by decide+kernel)

end LineEight
end Triple
end Aster71.Contact
end
end SlopeRows
end
end
section
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel
namespace LineEight

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}
theorem cut_affine (hu : ord x=6) (hm : ∀ y∈H.support, ord y=6 → y.degree≤x.degree+1)
    (hi : Raw.index H=6) : topSlope (cut x H)≤1 := by
  apply Finset.sup_le
  intro y hy
  unfold cut at hy
  have h := step_mem 3 _ (step_mem 2 _ (step_mem 1 _ (step_mem 0 _ hy)))
  rw [show y + Finsupp.single 0 (x 0) + Finsupp.single 1 (x 1) + Finsupp.single 2 (x 2)
      + Finsupp.single 3 (x 3) = y+x by ext i;fin_cases i <;> simp] at h
  have hl : ord (y+x) ≤ 6 := (Finset.le_sup (f:=ord) h).trans hi.le
  have he : ord (y+x)=6 := by
    rw [ord_eq] at hu hl ⊢
    simp only [Finsupp.add_apply] at hl ⊢
    clear * - hu hl; omega
  have hd := hm _ h he
  rw [ord_eq] at he hu
  simp only [Finsupp.add_apply] at he
  rw [map_add Finsupp.degree,deg_eq] at hd
  rw [slope_eq,deg_eq]
  clear * - hu he hd; omega

theorem even10 (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1)
    (x : Shape) (hx : ord x=6) (h₃ : x 3≤1) (hn : x.degree≤12) (he : x.degree%2=0) (i : ι) :
    lineX (pin i)^(min (μ i) 10-(10-(14-x.degree)/2)) ∣ tube (pin i) (msg i) (cut x H) := by
  have hz := two_zero ht
  have hh := (hp i).divides
  rw [ord_eq] at hx
  rw [deg_eq] at hn he ⊢
  unfold cut
  have cases := Aster71.CardCases19.pick6 (x 1) (x 2) (x 3) hx h₃
  rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · rw [a,b,c] at hn he ⊢
    have hv : x 0≤9 := by clear * - hn he; omega
    interval_cases x 0
    · omega
    · exact nc7L _ _ hu.le hz hh
    · omega
    · exact ncf1 _ _ hu.le hz hh
    · omega
    · exact nce7 _ _ hu.le hz hh
    · omega
    · exact nce3 _ _ hu.le hz hh
    · omega
    · exact ncd9 _ _ hu.le hz hh
  · rw [a,b,c] at hn he ⊢
    have hv : x 0≤9 := by omega
    interval_cases x 0
    · omega
    · exact nc7K _ _ hu.le hz hh
    · omega
    · exact ncf0 _ _ hu.le hz hh
    · omega
    · exact nce6 _ _ hu.le hz hh
    · omega
    · exact nce2 _ _ hu.le hz hh
    · omega
    · exact ncd8 _ _ hu.le hz hh
  · rw [a,b,c] at hn he ⊢
    have hv : x 0≤8 := by omega
    interval_cases x 0
    · exact nc7O _ _ hu.le hz hh
    · omega
    · exact ncf3 _ _ hu.le hz hh
    · omega
    · exact nce9 _ _ hu.le hz hh
    · omega
    · exact nce5 _ _ hu.le hz hh
    · omega
    · exact nce1 _ _ hu.le hz hh
  · rw [a,b,c] at hn he ⊢
    have hv : x 0≤8 := by omega
    interval_cases x 0
    · exact nc7N _ _ hu.le hz hh
    · omega
    · exact ncf2 _ _ hu.le hz hh
    · omega
    · exact nce8 _ _ hu.le hz hh
    · omega
    · exact nce4 _ _ hu.le hz hh
    · omega
    · exact nce0 _ _ hu.le hz hh
  · rw [a,b,c] at hn he ⊢
    have hv : x 0≤7 := by omega
    interval_cases x 0
    · omega
    · exact nc7J _ _ hu.le hz hh
    · omega
    · exact nc7H _ _ hu.le hz hh
    · omega
    · exact nc7F _ _ hu.le hz hh
    · omega
    · exact nc7D _ _ hu.le hz hh
  · rw [a,b,c] at hn he ⊢
    have hv : x 0≤6 := by omega
    interval_cases x 0
    · exact nc7M _ _ hu.le hz hh
    · omega
    · exact nc7I _ _ hu.le hz hh
    · omega
    · exact nc7G _ _ hu.le hz hh
    · omega
    · exact nc7E _ _ hu.le hz hh

theorem low10 (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1)
    (x : Shape) (hx : ord x=6) (h₃ : x 3≤1) (hn : x.degree≤5) (he : x.degree%2=1) (i : ι) :
    lineX (pin i)^(min (μ i) 10-(10-(15-x.degree)/2)) ∣ tube (pin i) (msg i) (cut x H) := by
  have hz := two_zero ht
  have hh := (hp i).divides
  rw [ord_eq] at hx
  rw [deg_eq] at hn he ⊢
  unfold cut
  have cases :
    (x 0=0 ∧ x 1=0 ∧ x 2=3 ∧ x 3=0) ∨
    (x 0=0 ∧ x 1=1 ∧ x 2=1 ∧ x 3=1) ∨
    (x 0=0 ∧ x 1=4 ∧ x 2=1 ∧ x 3=0) ∨
    (x 0=1 ∧ x 1=2 ∧ x 2=2 ∧ x 3=0) ∨
    (x 0=2 ∧ x 1=0 ∧ x 2=3 ∧ x 3=0) ∨
    (x 0=1 ∧ x 1=3 ∧ x 2=0 ∧ x 3=1) ∨
    (x 0=2 ∧ x 1=1 ∧ x 2=1 ∧ x 3=1) := by
    have hx₂ : x 2 ≤ 3 := by clear * - hx h₃ hn he; omega
    interval_cases x 3 <;> interval_cases x 2 <;> simp <;> omega
  rcases cases with ⟨a,b,c,e⟩|⟨a,b,c,e⟩|⟨a,b,c,e⟩|⟨a,b,c,e⟩|⟨a,b,c,e⟩|⟨a,b,c,e⟩|⟨a,b,c,e⟩
  · rw [a,b,c,e]
    exact LowRows.no2B _ _ hu.le hz hh
  · rw [a,b,c,e]
    exact LowRows.no2A _ _ hu.le hz hh
  · rw [a,b,c,e]
    exact LowRows.no2z _ _ hu.le hz hh
  · rw [a,b,c,e]
    exact LowRows.nc9O _ _ hu.le hz hh
  · rw [a,b,c,e]
    exact LowRows.nc9M _ _ hu.le hz hh
  · rw [a,b,c,e]
    exact LowRows.nc9N _ _ hu.le hz hh
  · rw [a,b,c,e]
    exact LowRows.nc9L _ _ hu.le hz hh

theorem smallOdd (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hd : 131071≤d)
    (v : Shape) (hq : ord v=6) (hv : v∈H.support) (hl : v.degree≤5) (hpv : v.degree%2=1)
    (hmax : ∀ y∈H.support, ord y=6 → y.degree≤v.degree) :
    1756682 ≤ (∑ i,(10-μ i)) + altitude d H := by
  have hn := cut_ne hv (by omega)
  have hcost := cut_cost hn d
  have hs := cut_flat hq hmax hu
  have hh := Nat.mul_le_mul_left v.degree hd
  have ht' : v 3≤1 := by
    rw [←Clipped.tag_eq]
    exact (Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
  obtain ⟨y,hy⟩ := support_nonempty.mpr hn
  let R := (15-v.degree)/2
  let val := fun i => min (μ i) 10-(10-R)
  have hr := roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _ =>
    line_coeff.mp (to_flat_dvd hs (low10 hp hu ht v hq ht' hl hpv i)) y)
  have hv : R*262144 ≤ (∑ i,(10-μ i)) + ∑ i,val i := by
    have he : R*262144 = ∑ _i : ι,R := by simp [hc,Nat.mul_comm]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold val R;clear * - hl hpv; omega)
  have he := Raw.ceiling d _ y hy
  unfold R at hv
  interval_cases v.degree <;> omega

end LineEight
end Triple
end Aster71.Contact
end

noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Aster71.Contact.Triple

local notation "pd" => MvPolynomial.pderiv

open Bevel
variable {F G : Form k}

open Contact.Triple.LineEight

theorem affineCost {x : Shape} (hn : cut x H≠0) (hs : topSlope (cut x H)≤1) :
    QBase H (cut x H) x.degree := by
  obtain ⟨hi,hb⟩ := linear_shape hs
  refine ⟨full_box.mpr ⟨hb.trans (by decide),hi⟩,?_⟩
  intro P d hp _
  exact (Nat.add_le_add_right (read_degree hp _) _).trans (cut_cost hn d)

theorem beyond {α β : k} (hs : topSlope F≤1)
    (hx : lineX α^m ∣ tube α β F) (j : ℕ) :
    lineX α^(m-1) ∣ tube α β (iter 0 j F) := by
  obtain ⟨hr,hb⟩ := linear_shape hs
  by_cases hj : j≤1
  · exact (pow_dvd_pow _ (Nat.sub_le_sub_left hj m)).trans (flat_jet_iter hr hx j)
  have hn : iter 0 j F = 0 := by
    by_contra hh
    obtain ⟨x,hx⟩ := support_nonempty.mpr hh
    have hd := (le_totalDegree (step_mem 0 j hx)).trans hb
    change (x + Finsupp.single (0:Fin 4) j).degree ≤ 1 at hd
    rw [map_add Finsupp.degree] at hd
    simp only [Finsupp.degree_single] at hd
    omega
  rw [hn,map_zero]
  exact dvd_zero _

theorem Trace.oddTen (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤13)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (ho : summit H%2=1) :
    1756682 ≤ (∑ i,(10-μ i)) + altitude (131071+D.natDegree) H + 6*(923-D.natDegree) := by
  have hn : H ≠ 0 := by intro hz;rw [hz] at hu; simp [Raw.index,weightedTotalDegree] at hu
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y => ord y)
  have hs : (H.support.filter fun x => ord x=6).Nonempty :=
    ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image _ (fun x => x.degree) hs
  obtain ⟨hv,hq⟩ := mem_filter.mp hv
  have hs₁ : summit H=v.degree :=
    le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x : Shape => x.degree) (mem_filter.mpr ⟨hv,hq⟩))
  rw [hs₁] at ho

  have hm (y : Shape) (hy : y∈H.support) (he : ord y=6) : y.degree ≤ v.degree :=
    hmax y (mem_filter.mpr ⟨hy,he⟩)
  by_cases hsmall : v.degree≤5
  · exact (smallOdd (grid_inj ρ) IRSProfile.card_index hp hu ht (Nat.le_add_right ..)
      v hq hv hsmall ho hm).trans (Nat.le_add_right ..)
  have hd : v.degree≤13 := (le_totalDegree hv).trans hb
  have hn := cut_ne hv (by clear * - ho hsmall hd; omega)
  have h₃ : v 3≤1 := by
    rw [←Clipped.tag_eq]
    exact (Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
  have h₀ : 0<v 0 := by
    rw [deg_eq] at ho hsmall
    rw [ord_eq] at hq
    clear * - ho hq hsmall h₃; omega
  let x := v-Finsupp.single (0:Fin 4) 1
  have hx : x 0+1=v 0 ∧ x 1=v 1 ∧ x 2=v 2 ∧ x 3=v 3 := by
    simp [x,Finsupp.single_apply];omega
  have hd' : x.degree+1=v.degree := by rw [deg_eq,deg_eq];clear * - hx; omega
  have hi : ord x=6 := by rw [ord_eq] at hq ⊢;clear * - hq hx; omega
  have hdiff : pd 0 (cut x H)=cut v H := by
    unfold cut
    rw [←iter_more,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]
  have hn' : cut x H≠0 := fun hz => hn (by rw [←hdiff,hz,map_zero])
  have hs := cut_affine hi (fun y hy he => (hm y hy he).trans hd'.ge) hu
  have drop := even10 hp hu ht x hi (by omega) (by omega) (by clear * - ho hd'; omega)
  have short := τ.short
  have pos := τ.positive
  have hr := τ.collectWide g hh hu (affineCost hn' hs) hn' 10 (10-(14-x.degree)/2) 1
    (by clear * - ho hsmall hd hd'; omega) drop (fun i j _ => beyond hs (drop i) j)
  have lo : 6≤x.degree := by clear * - ho hsmall hd hd'; omega
  have up : x.degree≤12 := by clear * - ho hsmall hd hd'; omega
  interval_cases x.degree <;> omega
end Aster71.Swell
end
end
section
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {H : Form k}
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable [CharP k 2130706433]
open Aster71.Bevel
namespace LineEight

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}

/-- A derivative at maximal weight with a positive zeroth coordinate has no
support when all top terms of that degree omit the zeroth coordinate. -/
theorem pure_vanish {a b c d n : ℕ} (hu : Raw.index H=6)
    (hm : ∀ y∈H.support, ord y=6 → n≤y.degree → y 0=0)
    (h0 : 0<a) (hw : b+2*c+3*d=6) (hd : n≤a+b+c+d) :
    iter 0 a (iter 1 b (iter 2 c (iter 3 d H)))=0 := by
  by_contra hn
  obtain ⟨y,hy⟩ := support_nonempty.mpr hn
  let v : Shape := y + Finsupp.single 0 a + Finsupp.single 1 b +
    Finsupp.single 2 c + Finsupp.single 3 d
  have hx : v∈H.support := step_mem 3 _ (step_mem 2 _ (step_mem 1 _ (step_mem 0 _ hy)))
  have hl : ord v ≤ 6 := (Finset.le_sup (f:=ord) hx).trans hu.le
  have he : ord v=6 := by
    rw [ord_eq] at hl ⊢
    simp [v,Finsupp.single_apply] at hl ⊢
    clear * - hw hl; omega
  have hd' : n≤v.degree := by
    rw [deg_eq]
    simp [v,Finsupp.single_apply]
    clear * - hw hd; omega
  have hv := hm v hx he hd'
  simp [v,Finsupp.single_apply] at hv
  omega

theorem pure_drop (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1)
    (x : Shape) (hx : ord x=6) (h₃ : x 3≤1) (hs : x.degree≤6)
    (he : x.degree%2=0) (h0 : x 0=0)
    (hm : ∀ y∈H.support, ord y=6 → x.degree≤y.degree → y 0=0) (i : ι) :
    lineX (pin i)^(min (μ i) 10-(10-(16-x.degree)/2)) ∣ tube (pin i) (msg i) (cut x H) := by
  have hz := two_zero ht
  have hd := deg_eq x
  rw [ord_eq] at hx
  have cases : (x 1=2 ∧ x 2=2 ∧ x 3=0) ∨ (x 1=3 ∧ x 2=0 ∧ x 3=1) ∨
      (x 1=6 ∧ x 2=0 ∧ x 3=0) := by
    have hx₂ : x 2 ≤ 3 := by clear * - hx h₃ he h0 hd; omega
    interval_cases x 3 <;> interval_cases x 2 <;> simp <;> omega
  rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · have h0222 := pure_vanish (a:=1) (b:=0) (c:=3) (d:=0) hu hm (by decide) (by decide) (by clear * - hx h₃ he h0 hd a; omega)
    have h0123 := pure_vanish (a:=1) (b:=1) (c:=1) (d:=1) hu hm (by decide) (by decide) (by clear * - hx h₃ he h0 hd a; omega)
    rw [deg_eq,cut,h0,a,b,c]
    simp only [iter_more, iter_zero] at h0222 h0123 ⊢
    exact nv9J _ _ hu.le hz h0222 h0123 (hp i).divides
  · have h0123 := pure_vanish (a:=1) (b:=1) (c:=1) (d:=1) hu hm (by decide) (by decide) (by clear * - hx h₃ he h0 hd a; omega)
    rw [deg_eq,cut,h0,a,b,c]
    simp only [iter_more, iter_zero] at h0123 ⊢
    exact nv9I _ _ hu.le hz h0123 (hp i).divides
  · have h000222 := pure_vanish (a:=3) (b:=0) (c:=3) (d:=0) hu hm (by decide) (by decide) (by omega)
    have h000123 := pure_vanish (a:=3) (b:=1) (c:=1) (d:=1) hu hm (by decide) (by decide) (by omega)
    have h011112 := pure_vanish (a:=1) (b:=4) (c:=1) (d:=0) hu hm (by decide) (by decide) (by omega)
    rw [deg_eq,cut,h0,a,b,c]
    simp only [iter_more, iter_zero] at h000222 h000123 h011112 ⊢
    exact nv9H _ _ hu.le hz h000222 h000123 h011112 (hp i).divides

/- At positive height each even summit has degree at least four.
Keeping the measured cost of these four derivatives strengthens the bound. -/
theorem plusBudget8' {h : ℕ} (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤16)
    (hpv : summit H%2=0) (hd : 0<h)
    (drop : ∀ (x : Shape), ord x=6 → x 3 ≤ 1 → x.degree≤10 →
      ∀ i, lineX (pin i)^(min (μ i) 8-(8-(12-x.degree)/2)) ∣ tube (pin i) (msg i) (cut x H)) :
    1572860+4*h ≤ (∑ i,(8-μ i)) + altitude (131071+h) H := by
  have hn : H ≠ 0 := by intro hz;rw [hz] at hu; simp [Raw.index,weightedTotalDegree] at hu
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y => ord y)
  have hs : (H.support.filter fun x => ord x=6).Nonempty :=
    ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image _ (fun x => x.degree) hs
  obtain ⟨hv,hq⟩ := mem_filter.mp hv
  have hs₁ : summit H=v.degree :=
    le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x : Shape => x.degree) (mem_filter.mpr ⟨hv,hq⟩))
  rw [hs₁] at hpv
  have hn := cut_ne hv ((le_totalDegree hv).trans hb)
  have hcost := cut_cost hn (131071+h)
  have hs := cut_flat hq (fun y hy hy' => hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
  by_cases hl : 11≤v.degree
  · have hbase := Nat.mul_le_mul_right (131071+h) (show 12≤v.degree by clear * - hpv hl; omega)
    clear * - hd hcost hbase; omega
  have ht' : v 3≤1 := by
    rw [←Clipped.tag_eq]
    exact (Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
  obtain ⟨y,hy⟩ := support_nonempty.mpr hn
  let R := (12-v.degree)/2
  let val := fun i => min (μ i) 8-(8-R)
  have hr := roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _ =>
    line_coeff.mp (to_flat_dvd hs (drop v hq ht' (by omega) i)) y)
  have hv : R*262144 ≤ (∑ i,(8-μ i)) + ∑ i,val i := by
    have he : R*262144 = ∑ _i : ι,R := by simp [hc,Nat.mul_comm]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold val R;clear * - hpv hl he; omega)
  have he := Raw.ceiling (131071+h) _ y hy
  unfold R at hv
  have hlow : 4≤v.degree := by
    have hdeg := deg_eq v
    rw [ord_eq] at hq
    clear * - hpv hq hl ht' hdeg; omega
  have hup : v.degree≤10 := by clear * - hpv hl hlow; omega
  interval_cases v.degree <;> omega

set_option maxHeartbeats 8000000 in
theorem plusReserve8' {h : ℕ} (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤16)
    (hpv : summit H%2=0) (hd : 0<h) :
    1572860+4*h ≤ (∑ i,(8-μ i)) + altitude (131071+h) H := by
  apply plusBudget8' hi hc hp hu ht hb hpv hd
  intro x hx h₃ hn i
  have hz := two_zero ht
  have hh := (hp i).divides
  rw [ord_eq] at hx
  rw [deg_eq] at hn ⊢
  unfold cut
  have cases := Aster71.CardCases19.pick6 (x 1) (x 2) (x 3) hx h₃
  rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤7 := by omega
    interval_cases x 0
    · exact force8_222 _ _ hu.le hz hh
    · exact nci8 _ _ hu.le hz hh
    · exact nci2 _ _ hu.le hz hh
    · exact force8_000222 _ _ hu.le hz hh
    · exact nch4 _ _ hu.le hz hh
    · exact force8_00000222 _ _ hu.le hz hh
    · exact ncg7 _ _ hu.le hz hh
    · exact nbI1 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤7 := by omega
    interval_cases x 0
    · exact ncj3 _ _ hu.le hz hh
    · exact nci7 _ _ hu.le hz hh
    · exact nci1 _ _ hu.le hz hh
    · exact nbI7 _ _ hu.le hz hh
    · exact nch3 _ _ hu.le hz hh
    · exact nbI4 _ _ hu.le hz hh
    · exact ncg6 _ _ hu.le hz hh
    · exact nbI0 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤6 := by omega
    interval_cases x 0
    · exact ncj2 _ _ hu.le hz hh
    · exact nci6 _ _ hu.le hz hh
    · exact nbI9 _ _ hu.le hz hh
    · exact nch8 _ _ hu.le hz hh
    · exact nbI6 _ _ hu.le hz hh
    · exact nch0 _ _ hu.le hz hh
    · exact nbI3 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤6 := by omega
    interval_cases x 0
    · exact ncj1 _ _ hu.le hz hh
    · exact nci5 _ _ hu.le hz hh
    · exact nbI8 _ _ hu.le hz hh
    · exact nch7 _ _ hu.le hz hh
    · exact nbI5 _ _ hu.le hz hh
    · exact ncg9 _ _ hu.le hz hh
    · exact nbI2 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤5 := by omega
    interval_cases x 0
    · exact ncj0 _ _ hu.le hz hh
    · exact nci4 _ _ hu.le hz hh
    · exact nci0 _ _ hu.le hz hh
    · exact nch6 _ _ hu.le hz hh
    · exact nch2 _ _ hu.le hz hh
    · exact ncg8 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤4 := by omega
    interval_cases x 0
    · exact nci9 _ _ hu.le hz hh
    · exact nci3 _ _ hu.le hz hh
    · exact nch9 _ _ hu.le hz hh
    · exact nch5 _ _ hu.le hz hh
    · exact nch1 _ _ hu.le hz hh

/- An odd summit of weight six has degree at least three.
The actual height contributes once for each derivative. -/
theorem plusBudget9' {h : ℕ} (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤16)
    (hpv : summit H%2=1) (hd : 0<h)
    (drop : ∀ (x : Shape), ord x=6 → x 3 ≤ 1 → x.degree≤11 →
      ∀ i, lineX (pin i)^(min (μ i) 9-(9-(13-x.degree)/2)) ∣ tube (pin i) (msg i) (cut x H)) :
    1703933+3*h ≤ (∑ i,(9-μ i)) + altitude (131071+h) H := by
  have hn : H ≠ 0 := by intro hz;rw [hz] at hu; simp [Raw.index,weightedTotalDegree] at hu
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y => ord y)
  have hs : (H.support.filter fun x => ord x=6).Nonempty :=
    ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image _ (fun x => x.degree) hs
  obtain ⟨hv,hq⟩ := mem_filter.mp hv
  have hs₁ : summit H=v.degree :=
    le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x : Shape => x.degree) (mem_filter.mpr ⟨hv,hq⟩))
  rw [hs₁] at hpv
  have hn := cut_ne hv ((le_totalDegree hv).trans hb)
  have hcost := cut_cost hn (131071+h)
  have hs := cut_flat hq (fun y hy hy' => hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
  by_cases hl : 12≤v.degree
  · have hbase := Nat.mul_le_mul_right (131071+h) (show 13≤v.degree by omega)
    clear * - hd hcost hbase; omega
  have ht' : v 3≤1 := by
    rw [←Clipped.tag_eq]
    exact (Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
  obtain ⟨y,hy⟩ := support_nonempty.mpr hn
  let R := (13-v.degree)/2
  let val := fun i => min (μ i) 9-(9-R)
  have hr := roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _ =>
    line_coeff.mp (to_flat_dvd hs (drop v hq ht' (by omega) i)) y)
  have hv : R*262144 ≤ (∑ i,(9-μ i)) + ∑ i,val i := by
    have he : R*262144 = ∑ _i : ι,R := by simp [hc,Nat.mul_comm]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold val R;clear * - hpv hl he; omega)
  have he := Raw.ceiling (131071+h) _ y hy
  unfold R at hv
  have hlow : 3≤v.degree := by
    have hdeg := deg_eq v
    rw [ord_eq] at hq
    clear * - hpv hq hl hdeg; omega
  have hup : v.degree≤11 := by clear * - hpv hl hlow; omega
  interval_cases v.degree <;> omega

set_option maxHeartbeats 8000000 in
theorem plusReserve9' {h : ℕ} (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤16)
    (hpv : summit H%2=1) (hd : 0<h) :
    1703933+3*h ≤ (∑ i,(9-μ i)) + altitude (131071+h) H := by
  apply plusBudget9' hi hc hp hu ht hb hpv hd
  intro x hx h₃ hn i
  have hz := two_zero ht
  have hh := (hp i).divides
  rw [ord_eq] at hx
  rw [deg_eq] at hn ⊢
  unfold cut
  have cases := Aster71.CardCases19.pick6 (x 1) (x 2) (x 3) hx h₃
  rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤8 := by omega
    interval_cases x 0
    · exact ncn0 _ _ hu.le hz hh
    · exact ncm4 _ _ hu.le hz hh
    · exact ncl8 _ _ hu.le hz hh
    · exact ncl2 _ _ hu.le hz hh
    · exact nbJ9 _ _ hu.le hz hh
    · exact nck2 _ _ hu.le hz hh
    · exact nbJ5 _ _ hu.le hz hh
    · exact ncj5 _ _ hu.le hz hh
    · exact nbJ1 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤8 := by omega
    interval_cases x 0
    · exact ncm9 _ _ hu.le hz hh
    · exact ncm3 _ _ hu.le hz hh
    · exact ncl7 _ _ hu.le hz hh
    · exact ncl1 _ _ hu.le hz hh
    · exact nbJ8 _ _ hu.le hz hh
    · exact nck1 _ _ hu.le hz hh
    · exact nbJ4 _ _ hu.le hz hh
    · exact ncj4 _ _ hu.le hz hh
    · exact nbJ0 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤7 := by omega
    interval_cases x 0
    · exact ncm8 _ _ hu.le hz hh
    · exact ncm2 _ _ hu.le hz hh
    · exact ncl6 _ _ hu.le hz hh
    · exact ncl0 _ _ hu.le hz hh
    · exact nck6 _ _ hu.le hz hh
    · exact nbJ7 _ _ hu.le hz hh
    · exact ncj8 _ _ hu.le hz hh
    · exact nbJ3 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤7 := by omega
    interval_cases x 0
    · exact ncm7 _ _ hu.le hz hh
    · exact ncm1 _ _ hu.le hz hh
    · exact ncl5 _ _ hu.le hz hh
    · exact nck9 _ _ hu.le hz hh
    · exact nck5 _ _ hu.le hz hh
    · exact nbJ6 _ _ hu.le hz hh
    · exact ncj7 _ _ hu.le hz hh
    · exact nbJ2 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤6 := by omega
    interval_cases x 0
    · exact ncm6 _ _ hu.le hz hh
    · exact ncm0 _ _ hu.le hz hh
    · exact ncl4 _ _ hu.le hz hh
    · exact nck8 _ _ hu.le hz hh
    · exact nck4 _ _ hu.le hz hh
    · exact nck0 _ _ hu.le hz hh
    · exact ncj6 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤5 := by omega
    interval_cases x 0
    · exact ncm5 _ _ hu.le hz hh
    · exact ncl9 _ _ hu.le hz hh
    · exact ncl3 _ _ hu.le hz hh
    · exact nck7 _ _ hu.le hz hh
    · exact nck3 _ _ hu.le hz hh
    · exact ncj9 _ _ hu.le hz hh

theorem even_cost (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hu : Raw.index H=6) (v : Shape) (hq : ord v=6) (hv : v∈H.support)
    (hl : v.degree≤12) (hmax : ∀ y∈H.support, ord y=6 → y.degree≤v.degree)
    (d R : ℕ) (hr : R≤10)
    (drop : ∀ i, lineX (pin i)^(min (μ i) 10-(10-R)) ∣ tube (pin i) (msg i) (cut v H)) :
    R*262144+v.degree*d ≤ (∑ i,(10-μ i)) + altitude d H := by
  have hn := cut_ne hv (by omega)
  have hcost := cut_cost hn d
  have hs := cut_flat hq hmax hu
  obtain ⟨y,hy⟩ := support_nonempty.mpr hn
  let val := fun i => min (μ i) 10-(10-R)
  have hroots := roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _ =>
    line_coeff.mp (to_flat_dvd hs (drop i)) y)
  have hv : R*262144 ≤ (∑ i,(10-μ i)) + ∑ i,val i := by
    have he : R*262144 = ∑ _i : ι,R := by simp [hc,Nat.mul_comm]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold val;clear * - hr he; omega)
  have he := Raw.ceiling d _ y hy
  have haux := hroots.trans ((Nat.le_add_right _ _).trans he)
  apply (Nat.add_le_add_right hv _).trans
  rw [Nat.add_assoc]
  exact add_le_add le_rfl ((Nat.add_le_add_right haux _).trans hcost)

end LineEight
end Triple
end Aster71.Contact
end

noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Aster71.Contact.Triple

local notation "pd" => MvPolynomial.pderiv

open Bevel
variable {F G : Form k}

open Contact.Triple.LineEight

theorem Trace.evenTen (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤13)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (ho : summit H%2=0) :
    1842384 ≤ (∑ i,(10-μ i)) + altitude (131071+D.natDegree) H + 8*(923-D.natDegree) := by
  have hn : H ≠ 0 := by intro hz;rw [hz] at hu; simp [Raw.index,weightedTotalDegree] at hu
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y => ord y)
  have hs : (H.support.filter fun x => ord x=6).Nonempty :=
    ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image _ (fun x => x.degree) hs
  obtain ⟨hv,hq⟩ := mem_filter.mp hv
  have hs₁ : summit H=v.degree :=
    le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x : Shape => x.degree) (mem_filter.mpr ⟨hv,hq⟩))
  rw [hs₁] at ho

  have hm (y : Shape) (hy : y∈H.support) (he : ord y=6) : y.degree ≤ v.degree :=
    hmax y (mem_filter.mpr ⟨hy,he⟩)
  have short := τ.short
  have pos := τ.positive
  have hd : v.degree≤13 := (le_totalDegree hv).trans hb
  have hl : v.degree≤12 := by clear * - ho hd; omega
  have h₃ : v 3≤1 := by
    rw [←Clipped.tag_eq]
    exact (Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
  by_cases hlarge : 8≤v.degree
  · have hr := even_cost (μ:=μ) (msg:=word ρ fam) (grid_inj ρ) IRSProfile.card_index hu v hq hv hl hm
      (131071+D.natDegree) ((14-v.degree)/2) (by clear * - ho hd hlarge; omega) (even10 hp hu ht v hq h₃ hl ho)
    interval_cases v.degree <;> omega
  by_cases hex : ∃ w∈H.support, ord w=6 ∧ w.degree=v.degree ∧ 0<w 0
  · obtain ⟨w,hw,hwq,hwdeg,hw₀⟩ := hex
    have hn := cut_ne hw (by clear * - ho hd hlarge hwdeg; omega)
    have hw₃ : w 3≤1 := by
      rw [←Clipped.tag_eq]
      exact (Finset.le_sup (f:=Finsupp.weight Clipped.tag) hw).trans ht
    let x := w-Finsupp.single (0:Fin 4) 1
    have hx : x 0+1=w 0 ∧ x 1=w 1 ∧ x 2=w 2 ∧ x 3=w 3 := by
      simp [x,Finsupp.single_apply];clear * - hw₀; omega
    have hd' : x.degree+1=w.degree := by rw [deg_eq,deg_eq];clear * - hx; omega
    have hi : ord x=6 := by rw [ord_eq] at hwq ⊢;clear * - hwq hx; omega
    have hdiff : pd 0 (cut x H)=cut w H := by
      unfold cut
      rw [←iter_more,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]
    have hn' : cut x H≠0 := fun hz => hn (by rw [←hdiff,hz,map_zero])
    have hs := cut_affine hi (fun y hy he => (hm y hy he).trans (by clear * - ho hwdeg hd'; omega)) hu
    have drop := low10 hp hu ht x hi (by omega) (by omega) (by clear * - ho hwdeg hd'; omega)
    have hr := τ.collectWide g hh hu (affineCost hn' hs) hn' 10 (10-(15-x.degree)/2) 1
      (by clear * - ho hd hlarge hwdeg hd'; omega) drop (fun i j _ => beyond hs (drop i) j)
    have up : x.degree≤5 := by clear * - ho hd hlarge hwdeg hd'; omega
    interval_cases x.degree <;> omega
  have hpure : ∀ y∈H.support, ord y=6 → v.degree≤y.degree → y 0=0 := by
    intro y hy he hy'
    by_contra hne
    exact hex ⟨y,hy,he,le_antisymm (hm y hy he) hy',Nat.pos_of_ne_zero hne⟩
  have hv0 := hpure v hv hq le_rfl
  have hr := even_cost (μ:=μ) (msg:=word ρ fam) (grid_inj ρ) IRSProfile.card_index hu v hq hv hl hm
    (131071+D.natDegree) ((16-v.degree)/2) (by clear * - ho hd hlarge; omega) (pure_drop hp hu ht v hq h₃ (by omega) ho hv0 hpure)
  interval_cases v.degree <;> omega
end Aster71.Swell
end
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel
namespace LineEight
variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}

theorem singleOfCut (hi : Raw.index H = 6) (hu : ord x=6)
    (hm : ∀ y∈H.support, ord y=6 → y.degree≤r+x.degree)
    (hn : cut x H ≠ 0) (d : ℕ) :
    ∃ P : Polynomial (Polynomial k), Odd.lift P = cut x H ∧ P ≠ 0 ∧ P.natDegree≤r ∧
      Odd.height d P + d*x.degree ≤ altitude d H := by
  have hs (y : Shape) (hy : y∈(cut x H).support) : y=Finsupp.single 0 (y 0) ∧ y.degree≤r := by
    unfold cut at hy
    have hv := step_mem 3 _ (step_mem 2 _ (step_mem 1 _ (step_mem 0 _ hy)))
    rw [show y + Finsupp.single 0 (x 0) + Finsupp.single 1 (x 1) + Finsupp.single 2 (x 2)
        + Finsupp.single 3 (x 3) = y+x by ext i;fin_cases i <;> simp] at hv
    have hl : ord (y+x) ≤ 6 := (Finset.le_sup (f:=ord) hv).trans hi.le
    have he : ord (y+x)=6 ∧ y 1=0 ∧ y 2=0 ∧ y 3=0 := by
      rw [ord_eq] at hu hl ⊢
      simp only [Finsupp.add_apply] at hl ⊢
      clear * - hu hl; omega
    have hd := hm _ hv he.1
    rw [map_add Finsupp.degree] at hd
    refine ⟨?_,by omega⟩
    ext i
    fin_cases i <;> simp [he.2.1,he.2.2.1,he.2.2.2]
  obtain ⟨P,hp⟩ := Odd.from_single (G:=cut x H) (fun y hy => (hs y hy).1)
  have hp' : P≠0 := by intro he;exact hn (hp.symm.trans (by simp [he,Odd.lift]))
  have hy (i : ℕ) (hc : P.coeff i ≠ 0) : Finsupp.single 0 i ∈ (cut x H).support := by
    rwa [MvPolynomial.mem_support_iff,←hp,Odd.lift_coeff]
  refine ⟨P,hp,hp',?_,?_⟩
  · simpa using (hs _ (hy _ (Polynomial.leadingCoeff_ne_zero.mpr hp'))).2
  have hv : Odd.height d P ≤ altitude d (cut x H) := by
    refine Odd.height_upper hp' fun i hc => ?_
    have hx := Raw.ceiling d _ _ (hy i hc)
    rwa [←hp,Odd.lift_coeff,Finsupp.degree_single,hp] at hx
  rw [Nat.mul_comm d]
  exact (Nat.add_le_add_right hv _).trans (cut_cost hn d)

theorem atTube (α β : k) :
    eval (0:Fin 4 → Polynomial k) (tube α β (xx 0)) = Polynomial.C β := by
  simp [tube_X,lead]

theorem mapCut {P : Polynomial (Polynomial k)} (hp : Odd.lift P=F) (hj : j≤10)
    (h : lineX α^m ∣ tube α β (iter 0 j F)) :
    (Polynomial.X-Polynomial.C α)^m ∣ (Polynomial.taylor (Polynomial.C β) P).coeff j := by
  rw [←hp] at h
  exact Odd.lift_divides (atTube α β) hj h

def axis22 (a b c : ℕ) : Shape := Finsupp.equivFunOnFinite.symm ![0,a,b,c]

theorem axisOrd (a b c : ℕ) : ord (axis22 a b c) = a+2*b+3*c := by
  rw [ord_eq] <;> rfl

theorem axisDegree (a b c : ℕ) : (axis22 a b c).degree = a+b+c := by
  rw [deg_eq]
  change 0+a+b+c = a+b+c
  rw [Nat.zero_add]

theorem axisCut (a b c : ℕ) (H : Form k) :
    cut (axis22 a b c) H = iter 1 a (iter 2 b (iter 3 c H)) := by
  have h0 : axis22 a b c 0 = 0 := rfl
  have h1 : axis22 a b c 1 = a := rfl
  have h2 : axis22 a b c 2 = b := rfl
  have h3 : axis22 a b c 3 = c := rfl
  rw [cut,h0,iter_zero,h1,h2,h3]

theorem axisNil (n : ℕ) : iter 0 n (0 : Form k) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter_more,ih,map_zero]

theorem nez0 (hi : Raw.index H=6) (ht : Clipped.endWeight H≤1)
    (hs : topSlope H≤16 ∨ H.totalDegree≤12) (hb : H.totalDegree≤13)
    (h222 : pd 2 (pd 2 (pd 2 H))=0) (h123 : pd 1 (pd 2 (pd 3 H))=0)
    (ho : summit H%2=1) : summit H≤11 := by
  have h₁ : summit H ≤ 12 := by
    apply Finset.sup_le
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    have h₃ : x 3≤1 := by
      rw [←Clipped.tag_eq]
      exact (Finset.le_sup (f:=Finsupp.weight Clipped.tag) hx).trans ht
    have hd : x.degree≤13 := (le_totalDegree hx).trans hb
    have hn := cut_ne hx (by omega)
    rcases hs with hs|hs
    swap
    · exact (le_totalDegree hx).trans hs
    have hl := (Finset.le_sup (f:=Finsupp.weight slope) hx).trans hs
    rw [slope_eq] at hl
    by_contra! hu
    rw [ord_eq] at he
    rw [deg_eq] at hu hl
    have hs : (x 1=0 ∧ x 2=3 ∧ x 3=0) ∨ (x 1=1 ∧ x 2=1 ∧ x 3=1) := by clear * - he h₃ hl hu; omega
    apply hn
    unfold cut
    rcases hs with ⟨a,b,c⟩|⟨a,b,c⟩
    · rw [a,b,c]
      change iter 0 _ (pd 2 (pd 2 (pd 2 H))) = 0
      rw [h222]
      exact axisNil _
    rw [a,b,c]
    change iter 0 _ (pd 1 (pd 2 (pd 3 H))) = 0
    rw [h123]
    exact axisNil _
  clear * - ho h₁; omega

section EvenSummit
variable (α β : k)
local notation "T" => tube α β
local notation "z" => lineX α
theorem nl1I (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h222 : pd 2 (pd 2 (pd 2 H))=0) (h123 : pd 1 (pd 2 (pd 3 H))=0)
    (h : z^m ∣ T H) (j : ℕ) (hj : j≤8) :
    z^(Aster71.Odd.due4 m j) ∣ T (iter 0 j (pd 1 (pd 1 (pd 1 (pd 3 H))))) := by
  by_cases he : j≤7
  · exact ncp5 α β hi ht h222 h123 h j he
  rw [show j=8 by omega, show Aster71.Odd.due4 m 8=min m 10-9 by unfold Aster71.Odd.due4;clear * -; omega]
  exact nce0 α β hi ht h

theorem nl1J (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0)
    (h222 : pd 2 (pd 2 (pd 2 H))=0) (h123 : pd 1 (pd 2 (pd 3 H))=0)
    (h : z^m ∣ T H) (j : ℕ) (hj : j≤8) :
    z^(Aster71.Odd.due4 m j) ∣ T (iter 0 j (pd 1 (pd 1 (pd 2 (pd 2 H))))) := by
  by_cases he : j≤7
  · exact ncp6 α β hi ht h222 h123 h j he
  rw [show j=8 by omega, show Aster71.Odd.due4 m 8=min m 10-9 by unfold Aster71.Odd.due4;clear * -; omega]
  exact nce1 α β hi ht h

end EvenSummit

section QuadContact
theorem ney9 (hu : Raw.index H=6) (hpair : Bevel.topPair H=3)
    (hb : H.totalDegree≤13) : pd 2 (pd 2 (pd 2 H))≠0 := by
  have hn : H ≠ 0 := by intro hz;rw [hz] at hu; simp [Raw.index,weightedTotalDegree] at hu
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (Finsupp.weight DoubleCut.tag)
  have hp : Finsupp.weight DoubleCut.tag x=3 := he.symm.trans hpair
  rw [DoubleCut.tag_eq] at hp
  have hq : ord x≤6 := (Finset.le_sup (f:=ord) hx).trans hu.le
  have hv := cut_ne hx ((le_totalDegree hx).trans (show H.totalDegree≤16 by omega))
  rw [ord_eq] at hq
  unfold cut at hv
  rw [show x 3=0 by omega,show x 2=3 by omega,show x 1=0 by clear * - hp hq; omega] at hv
  intro hz
  apply hv
  change iter 0 _ (pd 2 (pd 2 (pd 2 H))) = 0
  rw [hz]
  exact axisNil _

variable (α β : k)
local notation "T" => tube α β
local notation "z" => lineX α
theorem quadBase (hi : Raw.index H≤6) (h : z^m ∣ T H) :
    z^(m-3) ∣ T (pd 2 (pd 2 (pd 2 H))) := by
  apply cancel_line (m:=m) (w:=3)
  apply strip_unit (small_unit (n:=8) (by decide) (by decide))
  have eq : (8:Form k)*(z^3*T (pd 2 (pd 2 (pd 2 H)))) =
      pd 2 (pd 2 (pd 2 (T H))) - 3*z*pd 1 (pd 2 (pd 2 (T H))) +
      3*z^2*pd 1 (pd 1 (pd 2 (T H))) - z^3*pd 1 (pd 1 (pd 1 (T H))) := by
    simp only [jet1,jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,na94,na95,na96,na97,na98,na99,na93 hi,gone (i:=2) (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) (by decide)),gone (i:=3) (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) (by decide))]
    ring1
  rw [Nat.cast_ofNat,eq]
  exact dvd_sub (dvd_add (dvd_sub (partial_local 2 (partial_local 2 (partial_local 2 h))) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 2 (partial_local 2 h))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 2 h))) _)) (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 h))) _)

theorem nv9U (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 7-4) ∣ T (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) :=
 sixEarned α β hi h [] True.intro 7 4 80 ⟨2,0,3,0⟩
  [6291616,21037185,86056995,125837378,86114402,42139715] (by decide+kernel)

theorem nv9R (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) :=
 sixEarned α β hi h [] True.intro 10 6 160 ⟨3,0,3,0⟩
  [6291648,65028100,52633605,50397345,251666530,377626660,316801154,505487427,50659365,503513187,316932164] (by decide+kernel)

theorem nv9X (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) :=
 sixEarned α β hi h [] True.intro 8 5 80 ⟨3,0,3,0⟩
  [25305093,14680225,128000036,62980226,125837379,27525157,170000483,126025796] (by decide+kernel)

theorem nv90 (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) :=
 sixEarned α β hi h [] True.intro 9 6 280 ⟨4,0,3,0⟩
  [146939910,17104903,90177698,530653221,440467587,266600486,440410180,1029832804,881000517] (by decide+kernel)

theorem nv9T (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 7-5) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) :=
 sixEarned α β hi h [] True.intro 7 5 280 ⟨4,0,3,0⟩
  [90251270,19136519,176168997,148897923,205717542,440467556,530710597] (by decide+kernel)

theorem nv9Q (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) :=
 sixEarned α β hi h [] True.intro 10 7 112 ⟨5,0,3,0⟩
  [75636743,21299208,60817571,237051942,212074535,176169029,293666948,648151141,587399238] (by decide+kernel)

theorem nv9W (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) :=
 sixEarned α β hi h [] True.intro 8 6 224 ⟨5,0,3,0⟩
  [69279751,35913736,117448742,268632103,148897924,469827685,589430854] (by decide+kernel)

theorem nv9Z (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) :=
 sixEarned α β hi h [] True.intro 9 7 672 ⟨6,0,3,0⟩
  [190914568,174325769,301998119,1132658728,530579589,2267152455,1761673318] (by decide+kernel)

theorem nv9S (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 7-6) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) :=
 sixEarned α β hi h [] True.intro 7 6 112 ⟨6,0,3,0⟩
  [58728456,90308648,125894727,60817510] (by decide+kernel)

theorem nv9P (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) :=
 sixEarned α β hi h [] True.intro 10 8 192 ⟨7,0,3,0⟩
  [52502537,73662474,75505704,419627049,794951752,178258054,604045415] (by decide+kernel)

theorem nv9V (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))) :=
 sixEarned α β hi h [] True.intro 8 7 96 ⟨7,0,3,0⟩
  [50339849,86114345,113311816,52428903] (by decide+kernel)

theorem nv9Y (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))))) :=
 sixEarned α β hi h [] True.intro 9 8 120 ⟨8,0,3,0⟩
  [62922762,115474474,146866249,65011816] (by decide+kernel)

theorem nv9O (hi : Raw.index H≤6)
    (h : z^m ∣ T H) : z^(min m 10-9) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) :=
 sixEarned α β hi h [] True.intro 10 9 440 ⟨9,0,3,0⟩
  [230694923,442630187,553713738,232783977] (by decide+kernel)

theorem quadGuard (hi : Raw.index H≤6)
    (h : z^m ∣ T H) (j : ℕ) (hj : j≤10) :
    z^(Aster71.Odd.due3 m j) ∣ T (iter 0 j (pd 2 (pd 2 (pd 2 H)))) := by
  have hbase := quadBase α β hi h
  have hidx : Raw.index (pd 2 (pd 2 (pd 2 H)))≤0 :=
    index_lo 2 (index_lo 2 (index_lo 2 hi))
  unfold Aster71.Odd.due3
  interval_cases j
  · have hv := (lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (Aster71.Swell.flat_jet_iter hidx hbase 0) (nd6f α β hi h)) (nd6a α β hi h)) (nd57 α β hi h))
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 3 0 (0,0) [(5,2),(3,1),(1,0)] (by decide +kernel))).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (Aster71.Swell.flat_jet_iter hidx hbase 1) (nd6i α β hi h)) (nd6c α β hi h)) (nd58 α β hi h))
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 3 1 (0,1) [(6,3),(4,2),(2,1)] (by decide +kernel))).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (Aster71.Swell.flat_jet_iter hidx hbase 2) (nv9U α β hi h)) (nd6e α β hi h)) (nd59 α β hi h))
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 3 2 (0,2) [(7,4),(5,3),(3,2)] (by decide +kernel))).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (lineEight_maxPower (nv9R α β hi h) (nv9X α β hi h)) (nd6h α β hi h)) (nd6b α β hi h))
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 3 3 (10,6) [(8,5),(6,4),(4,3)] (by decide +kernel))).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (nv90 α β hi h) (nv9T α β hi h)) (nd6d α β hi h))
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 3 4 (9,6) [(7,5),(5,4)] (by decide +kernel))).trans hv
  · have hv := (lineEight_maxPower (lineEight_maxPower (nv9Q α β hi h) (nv9W α β hi h)) (nd6g α β hi h))
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 3 5 (10,7) [(8,6),(6,5)] (by decide +kernel))).trans hv
  · have hv := (lineEight_maxPower (nv9Z α β hi h) (nv9S α β hi h))
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 3 6 (9,7) [(7,6)] (by decide +kernel))).trans hv
  · have hv := (lineEight_maxPower (nv9P α β hi h) (nv9V α β hi h))
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 3 7 (10,8) [(8,7)] (by decide +kernel))).trans hv
  · have hv := (nv9Y α β hi h)
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 3 8 (9,8) [] (by decide +kernel))).trans hv
  · have hv := (nv9O α β hi h)
    exact (pow_dvd_pow _ (Aster71.Odd.CardStamp19.paySteps m 3 9 (10,9) [] (by decide +kernel))).trans hv
  · rw [show max (min m 10-3-10) ((min m 10+1-10)/2) = 0 by omega,pow_zero]
    exact one_dvd _

end QuadContact

theorem drop22 (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1)
    (h222 : pd 2 (pd 2 (pd 2 H))=0) (h123 : pd 1 (pd 2 (pd 3 H))=0)
    (h1113 : pd 1 (pd 1 (pd 1 (pd 3 H)))=0) (h1122 : pd 1 (pd 1 (pd 2 (pd 2 H)))=0)
    (x : Shape) (hx : ord x=6) (h₃ : x 3≤1) (hn : x.degree≤11) (he : x.degree%2=1)
    (hne : cut x H ≠ 0) (i : ι) :
    lineX (pin i)^(min (μ i) 10-(10-(15-x.degree)/2)) ∣ tube (pin i) (msg i) (cut x H) := by
  by_cases hs : x.degree≤5
  · exact low10 hp hu ht x hx h₃ hs he i
  have hz := two_zero ht
  have hh := (hp i).divides
  rw [ord_eq] at hx
  rw [deg_eq] at hn he hs ⊢
  unfold cut at hne ⊢
  have cases := Aster71.CardCases19.pick6 (x 1) (x 2) (x 3) hx h₃
  rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · rw [a,b,c] at hne
    exact False.elim (hne (by change iter 0 _ (pd 2 (pd 2 (pd 2 H))) = 0; rw [h222]; exact axisNil _))
  · rw [a,b,c] at hne
    exact False.elim (hne (by change iter 0 _ (pd 1 (pd 2 (pd 3 H))) = 0; rw [h123]; exact axisNil _))
  · rw [a,b,c] at hne
    exact False.elim (hne (by change iter 0 _ (pd 1 (pd 1 (pd 2 (pd 2 H)))) = 0; rw [h1122]; exact axisNil _))
  · rw [a,b,c] at hne
    exact False.elim (hne (by change iter 0 _ (pd 1 (pd 1 (pd 1 (pd 3 H)))) = 0; rw [h1113]; exact axisNil _))
  · rw [a,b,c] at hn he hs ⊢
    have hv : x 0=2 ∨ x 0=4 ∨ x 0=6 := by clear * - hn he hs; omega
    rcases hv with hv|hv|hv <;> rw [hv]
    · exact nu7H _ _ hu.le hz h222 h123 h1113 h1122 hh
    · exact nu7D _ _ hu.le hz h222 h123 h1113 h1122 hh
    · exact nu7B _ _ hu.le hz h222 h123 h1113 h1122 hh
  · rw [a,b,c] at hn he hs ⊢
    have hv : x 0=1 ∨ x 0=3 ∨ x 0=5 := by clear * - hn he; omega
    rcases hv with hv|hv|hv <;> rw [hv]
    · exact nu7I _ _ hu.le hz h222 h123 h1113 h1122 hh
    · exact nu7E _ _ hu.le hz h222 h123 h1113 h1122 hh
    · exact nu7C _ _ hu.le hz h222 h123 h1113 h1122 hh

theorem nep3 (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hd : 131071≤d)
    (h222 : pd 2 (pd 2 (pd 2 H))=0) (h123 : pd 1 (pd 2 (pd 3 H))=0)
    (h1113 : pd 1 (pd 1 (pd 1 (pd 3 H)))=0) (h1122 : pd 1 (pd 1 (pd 2 (pd 2 H)))=0)
    (v : Shape) (hq : ord v=6) (hv : v∈H.support) (hl : v.degree≤11) (hpv : v.degree%2=1)
    (hmax : ∀ y∈H.support, ord y=6 → y.degree≤v.degree) :
    1830779 ≤ (∑ i,(10-μ i)) + altitude d H := by
  have hn := cut_ne hv (by omega)
  have hcost := cut_cost hn d
  have hs := cut_flat hq hmax hu
  have hh := Nat.mul_le_mul_left v.degree hd
  have ht' : v 3≤1 := by
    rw [←Clipped.tag_eq]
    exact (Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
  obtain ⟨y,hy⟩ := support_nonempty.mpr hn
  let R := (15-v.degree)/2
  let val := fun i => min (μ i) 10-(10-R)
  have hr := roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _ =>
    line_coeff.mp (to_flat_dvd hs (drop22 hp hu ht h222 h123 h1113 h1122 v hq ht' hl hpv hn i)) y)
  have hv : R*262144 ≤ (∑ i,(10-μ i)) + ∑ i,val i := by
    have he : R*262144 = ∑ _i : ι,R := by simp [hc,Nat.mul_comm]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold val R;clear * - hl hpv; omega)
  have he := Raw.ceiling d _ y hy
  unfold R at hv
  interval_cases v.degree <;> omega

end LineEight
end Triple
end Aster71.Contact
end

noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Aster71.Contact.Triple

local notation "pd" => MvPolynomial.pderiv

open Bevel
variable {F G : Form k}

open Contact.Triple.LineEight

theorem Trace.oddSamples (τ : Trace ρ fam D S) :
    Odd.Samples (grid ρ) (word ρ fam) (131071+D.natDegree) 178286 := by
  refine ⟨IRSProfile.card_index,?_,?_⟩
  · intro U V hv
    obtain ⟨z,hz,y,hy,hzy⟩ := fam.pair
    have hex : ∃ a∈fam.labels, U+V*((fam.g a).map ρ) ≠ 0 := by
      by_contra! he
      have hp := add_left_cancel ((he z hz).trans (he y hy).symm)
      exact fam.distinct hz hy hzy (Polynomial.map_injective ρ ρ.injective (mul_left_cancel₀ hv hp))
    obtain ⟨a,ha,hne⟩ := hex
    obtain ⟨J,hJ,hits⟩ := chosen ρ fam ha
    exact ⟨_,J,(Polynomial.natDegree_map_le ..).trans (τ.fits _ ha),hJ,hits,hne⟩
  intro P m hn hd
  exact roots_bound (J:=univ) (μ:=m) (grid_inj ρ) hn (fun i _ => hd i)

private theorem widen3 {n l p q a b : ℕ}
    (h : 1830779 ≤ n+(l+p)+22*((131071+b)-(131071+a))) :
    1830779 ≤ n+(l+max p (13081+q))+22*(b-a) := by
  rw [Nat.add_sub_add_left] at h
  clear * - h; omega

private theorem widen4 {n l p q a b : ℕ}
    (h : 1817698 ≤ n+(l+q)+22*((131071+b)-(131071+a))) :
    1830779 ≤ n+(l+max p (13081+q))+22*(b-a) := by
  rw [Nat.add_sub_add_left] at h
  omega

private theorem widenSmall {n l p q a b : ℕ}
    (h : 1830779 ≤ n+l) :
    1830779 ≤ n+(l+max p (13081+q))+22*(b-a) := by clear * - h; omega

theorem Trace.quadNineteen (τ : Trace ρ fam D S) (hu : Raw.index H=6)
    (hpair : Bevel.topPair H=3) (hb : H.totalDegree≤13)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hD : D.natDegree≤923) :
    let level22 : ℕ := altitude (131071+D.natDegree) H
    2915242 ≤ (∑ i,(10-μ i)) + (level22+(632*level22+999)/1000) + 22*(923-D.natDegree) := by
  intro level22
  have hx : ord (axis22 0 3 0)=6 := by rw [axisOrd] <;> decide
  have hl : (axis22 0 3 0).degree=3 := by rw [axisDegree] <;> decide
  have hn : cut (axis22 0 3 0) H ≠ 0 := by
    rw [axisCut]
    exact ney9 hu hpair hb
  have hmax (y : Shape) (hy : y∈H.support) (_ : ord y=6) :
      y.degree≤10+(axis22 0 3 0).degree := by
    rw [hl]
    exact (le_totalDegree hy).trans hb
  obtain ⟨P,hp',hn',hr,hm⟩ := singleOfCut hu hx hmax hn (131071+D.natDegree)
  rw [hl] at hm
  have hv (i : I) (j : ℕ) (hj : j≤10) :
      lineX (grid ρ i)^(Odd.due3 (μ i) j) ∣
        tube (grid ρ i) (word ρ fam i) (iter 0 j (cut (axis22 0 3 0) H)) := by
    rw [axisCut]
    exact quadGuard _ _ hu.le (hp i).divides j hj
  have hh := Odd.barrier τ.oddSamples (by omega) Odd.rate3Paid hn' hr Odd.cover3
    (μ:=μ) (fun i j hj => mapCut hp' (by omega) (hv i j hj)) hm
  change 233203302400 + 163200*((131071+D.natDegree)*(10+3)) ≤ 221716508800 +
    163200*(altitude (131071+D.natDegree) H) + 100000*∑ i,(10-μ i) at hh
  dsimp [level22]
  clear * - hD hh; omega

private theorem evenAffine {p n h t : ℕ} (hl : 5≤t) (hu : t≤11) (ho : t%2=1)
    (hr : (10-(10-(15-t)/2))*178286+(10-(10-(15-t)/2)-1)*83858+
      t*(131071+h) ≤ p+n) :
    1885800 ≤ p+(n+(632*(n-1558000)+999)/1000)+22*(923-h) := by
  have hf : 1885800 ≤ p+n+22*(923-h) := by interval_cases t <;> omega
  exact hf.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_add_right ..) _) _)

private theorem evenFlat {p n h t : ℕ} (hu : t≤6) (ho : t%2=0)
    (hr : (16-t)/2*262144+t*(131071+h) ≤ p+n) :
    1885800 ≤ p+(n+(632*(n-1558000)+999)/1000)+22*(923-h) := by
  have hf : 1885800 ≤ p+n+22*(923-h) := by interval_cases t <;> omega
  exact hf.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_add_right ..) _) _)

theorem Trace.evenBoost (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤13)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (ho : summit H%2=0) (hD : D.natDegree≤923) :
    let level17 : ℕ := altitude (131071+D.natDegree) H
    1885800 ≤ (∑ i,(10-μ i)) + (level17+(632*(level17-1558000)+999)/1000) +
      22*(923-D.natDegree) := by
  intro level17
  have hz := two_zero ht
  have via3 (x : Shape) (hx : ord x=6) (hl : x.degree=3) (hn : cut x H ≠ 0)
      (hmax : ∀ y∈H.support, ord y=6 → y.degree≤10+x.degree)
      (hv : ∀ i j, j≤10 → lineX (grid ρ i)^(Odd.due3 (μ i) j) ∣
        tube (grid ρ i) (word ρ fam i) (iter 0 j (cut x H))) :
      1885800 ≤ (∑ i,(10-μ i)) + (level17+(632*(level17-1558000)+999)/1000) +
        22*(923-D.natDegree) := by
    obtain ⟨P,hp',hn',hr,hm⟩ := singleOfCut hu hx hmax hn (131071+D.natDegree)
    rw [hl] at hm
    have hc := Odd.evenCollect3 τ.oddSamples (by omega) hn' hr
      (μ:=μ) (fun i j hj => mapCut hp' (by omega) (hv i j hj)) hm
    rw [show 22*(131994-(131071+D.natDegree))=22*(923-D.natDegree) by clear * - hD; omega] at hc
    exact hc
  have via4 (x : Shape) (hx : ord x=6) (hl : x.degree=4) (hn : cut x H ≠ 0)
      (hmax : ∀ y∈H.support, ord y=6 → y.degree≤8+x.degree)
      (hv : ∀ i j, j≤8 → lineX (grid ρ i)^(Odd.due4 (μ i) j) ∣
        tube (grid ρ i) (word ρ fam i) (iter 0 j (cut x H))) :
      1885800 ≤ (∑ i,(10-μ i)) + (level17+(632*(level17-1558000)+999)/1000) +
        22*(923-D.natDegree) := by
    obtain ⟨P,hp',hn',hr,hm⟩ := singleOfCut hu hx hmax hn (131071+D.natDegree)
    rw [hl] at hm
    have hc := Odd.evenCollect4 τ.oddSamples (by omega) hn' hr
      (μ:=μ) (fun i j hj => mapCut hp' (by omega) (hv i j hj)) hm
    rw [show 22*(131994-(131071+D.natDegree))=22*(923-D.natDegree) by omega] at hc
    exact hc
  by_cases h222 : (pd 2 (pd 2 (pd 2 H)))=0
  swap
  · refine via3 (axis22 0 3 0) (by rw [axisOrd] <;> decide) (by rw [axisDegree] <;> decide) ?_ ?_ ?_
    · rw [axisCut]
      exact h222
    · intro y hy he
      rw [axisDegree]
      exact (le_totalDegree hy).trans hb
    intro i j hj
    rw [axisCut]
    exact nbL9 _ _ hu.le hz (hp i).divides j hj
  by_cases h123 : (pd 1 (pd 2 (pd 3 H)))=0
  swap
  · refine via3 (axis22 1 1 1) (by rw [axisOrd] <;> decide) (by rw [axisDegree] <;> decide) ?_ ?_ ?_
    · rw [axisCut]
      exact h123
    · intro y hy he
      rw [axisDegree]
      exact (le_totalDegree hy).trans hb
    intro i j hj
    rw [axisCut]
    exact ncp7 _ _ hu.le hz (hp i).divides j hj
  have hn : H ≠ 0 := by intro hz;rw [hz] at hu; simp [Raw.index,weightedTotalDegree] at hu
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y => ord y)
  have hs : (H.support.filter fun x => ord x=6).Nonempty :=
    ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image _ (fun x => x.degree) hs
  obtain ⟨hv,hq⟩ := mem_filter.mp hv
  have hs₁ : summit H=v.degree :=
    le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x : Shape => x.degree) (mem_filter.mpr ⟨hv,hq⟩))
  rw [hs₁] at ho

  have hm (y : Shape) (hy : y∈H.support) (he : ord y=6) : y.degree ≤ v.degree :=
    hmax y (mem_filter.mpr ⟨hy,he⟩)
  have hd : v.degree≤13 := (le_totalDegree hv).trans hb
  have hl : v.degree≤12 := by omega
  have hh₀ : summit H≤12 := by rw [hs₁];exact hl
  by_cases h1113 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0
  swap
  · refine via4 (axis22 3 0 1) (by rw [axisOrd] <;> decide) (by rw [axisDegree] <;> decide) ?_ ?_ ?_
    · rw [axisCut]
      exact h1113
    · intro y hy he
      rw [axisDegree]
      exact (Finset.le_sup (f:=fun y : Shape => y.degree) (mem_filter.mpr ⟨hy,he⟩)).trans hh₀
    intro i j hj
    rw [axisCut]
    exact nl1I _ _ hu.le hz h222 h123 (hp i).divides j hj
  by_cases h1122 : (pd 1 (pd 1 (pd 2 (pd 2 H))))=0
  swap
  · refine via4 (axis22 2 2 0) (by rw [axisOrd] <;> decide) (by rw [axisDegree] <;> decide) ?_ ?_ ?_
    · rw [axisCut]
      exact h1122
    · intro y hy he
      rw [axisDegree]
      exact (Finset.le_sup (f:=fun y : Shape => y.degree) (mem_filter.mpr ⟨hy,he⟩)).trans hh₀
    intro i j hj
    rw [axisCut]
    exact nl1J _ _ hu.le hz h222 h123 (hp i).divides j hj
  have h₃ : v 3≤1 := by
    rw [←Clipped.tag_eq]
    exact (Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
  by_cases hex : ∃ w∈H.support, ord w=6 ∧ w.degree=v.degree ∧ 0<w 0
  · obtain ⟨w,hw,hwq,hwdeg,hw₀⟩ := hex
    have hn := cut_ne hw (by clear * - ho hs₁ hh₀ hwdeg; omega)
    have hw₃ : w 3≤1 := by
      rw [←Clipped.tag_eq]
      exact (Finset.le_sup (f:=Finsupp.weight Clipped.tag) hw).trans ht
    let x := w-Finsupp.single (0:Fin 4) 1
    have hx : x 0+1=w 0 ∧ x 1=w 1 ∧ x 2=w 2 ∧ x 3=w 3 := by
      simp [x,Finsupp.single_apply];omega
    have hd' : x.degree+1=w.degree := by rw [deg_eq,deg_eq];omega
    have hi : ord x=6 := by rw [ord_eq] at hwq ⊢;clear * - hwq hx; omega
    have hdiff : pd 0 (cut x H)=cut w H := by
      unfold cut
      rw [←iter_more,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]
    have hn' : cut x H≠0 := fun hz => hn (by rw [←hdiff,hz,map_zero])
    have hs := cut_affine hi (fun y hy he => (hm y hy he).trans (by omega)) hu
    have hlo : 5≤x.degree := by
      by_contra! hhx
      have hodd : x.degree%2=1 := by clear * - ho hwdeg hd'; omega
      rw [deg_eq] at hhx hodd
      rw [ord_eq] at hi
      have hvx : (x 1=0 ∧ x 2=3 ∧ x 3=0) ∨ (x 1=1 ∧ x 2=1 ∧ x 3=1) := by clear * - hw₀ hw₃ hx hi hhx hodd; omega
      apply hn'
      unfold cut
      rcases hvx with ⟨a,b,c⟩|⟨a,b,c⟩
      · rw [a,b,c]
        change iter 0 _ (pd 2 (pd 2 (pd 2 H))) = 0
        rw [h222]
        exact axisNil _
      rw [a,b,c]
      change iter 0 _ (pd 1 (pd 2 (pd 3 H))) = 0
      rw [h123]
      exact axisNil _
    have drop := drop22 hp hu ht h222 h123 h1113 h1122 x hi (by omega) (by clear * - ho hs₁ hh₀ hwdeg hd'; omega) (by omega) hn'
    have hr := τ.collectWide g hh hu (affineCost hn' hs) hn' 10 (10-(15-x.degree)/2) 1
      (by clear * - ho hs₁ hd hh₀ hwdeg hd'; omega) drop (fun i j _ => beyond hs (drop i) j)
    exact evenAffine (t:=x.degree) hlo (by omega) (by clear * - ho hwdeg hd'; omega) hr
  have hpure : ∀ y∈H.support, ord y=6 → v.degree≤y.degree → y 0=0 := by
    intro y hy he hy'
    by_contra hne
    exact hex ⟨y,hy,he,le_antisymm (hm y hy he) hy',Nat.pos_of_ne_zero hne⟩
  have hv0 := hpure v hv hq le_rfl
  have hsmall : v.degree≤6 := by rw [deg_eq];rw [ord_eq] at hq;clear * - hq h₃ hv0; omega
  have hr := even_cost (μ:=μ) (msg:=word ρ fam) (grid_inj ρ) IRSProfile.card_index hu v hq hv hl hm
    (131071+D.natDegree) ((16-v.degree)/2) (by clear * - ho hd hsmall; omega) (pure_drop hp hu ht v hq h₃ hsmall ho hv0 hpure)
  exact evenFlat hsmall ho hr

theorem Trace.oddSixteen (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (ht : Clipped.endWeight H≤1) (hpair : Bevel.topPair H=3) (hb : H.totalDegree≤13)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (ho : summit H%2=1) (hD : D.natDegree≤923) :
    let naj0 : ℕ := altitude (131071+D.natDegree) H
    1804536 ≤ (∑ i,(10-μ i)) + (naj0+(naj0-1787000+1)/2) +
      22*(923-D.natDegree) := by
  intro naj0
  have hz := two_zero ht
  have via3 (x : Shape) (hx : ord x=6) (hl : x.degree=3) (hn : cut x H ≠ 0)
      (hmax : ∀ y∈H.support, ord y=6 → y.degree≤10+x.degree)
      (hv : ∀ i j, j≤10 → lineX (grid ρ i)^(Odd.due3 (μ i) j) ∣
        tube (grid ρ i) (word ρ fam i) (iter 0 j (cut x H))) :
      1804536 ≤ (∑ i,(10-μ i)) + (naj0+(naj0-1787000+1)/2) +
        22*(923-D.natDegree) := by
    obtain ⟨P,hp',hn',hr,hm⟩ := singleOfCut hu hx hmax hn (131071+D.natDegree)
    rw [hl] at hm
    have hc := Odd.viaOdd3 (H:=923) (h:=D.natDegree) τ.oddSamples (by decide) hD
      hn' hr (μ:=μ)
      (fun i j hj => mapCut hp' (by omega) (hv i j hj)) hm
    exact hc
  have h222 := ney9 hu hpair hb
  refine via3 (axis22 0 3 0) (by rw [axisOrd] <;> decide) (by rw [axisDegree] <;> decide) ?_ ?_ ?_
  · rw [axisCut]
    exact h222
  · intro y hy he
    rw [axisDegree]
    exact (le_totalDegree hy).trans hb
  intro i j hj
  rw [axisCut]
  exact nbL9 _ _ hu.le hz (hp i).divides j hj

theorem Trace.oddFifteen (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤13)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (ho : summit H%2=1) (hs : topSlope H≤16 ∨ H.totalDegree≤12) (hD : D.natDegree≤923) :
    let level15 : ℕ := altitude (131071+D.natDegree) H
    1803641 ≤ (∑ i,(10-μ i)) + (level15+(level15-1782000+2)/3) +
      22*(923-D.natDegree) := by
  intro level15
  have hz := two_zero ht
  have via3 (x : Shape) (hx : ord x=6) (hl : x.degree=3) (hn : cut x H ≠ 0)
      (hmax : ∀ y∈H.support, ord y=6 → y.degree≤10+x.degree)
      (hv : ∀ i j, j≤10 → lineX (grid ρ i)^(Odd.due3 (μ i) j) ∣
        tube (grid ρ i) (word ρ fam i) (iter 0 j (cut x H))) :
      1803641 ≤ (∑ i,(10-μ i)) + (level15+(level15-1782000+2)/3) +
        22*(923-D.natDegree) := by
    obtain ⟨P,hp',hn',hr,hm⟩ := singleOfCut hu hx hmax hn (131071+D.natDegree)
    rw [hl] at hm
    have hc := Odd.viaOdd3 (H:=923) (h:=D.natDegree) τ.oddSamples (by decide) hD
      hn' hr (μ:=μ)
      (fun i j hj => mapCut hp' (by omega) (hv i j hj)) hm
    exact Odd.no4r (n:=level15) (w:=923-D.natDegree) hc
  have via4 (x : Shape) (hx : ord x=6) (hl : x.degree=4) (hn : cut x H ≠ 0)
      (hmax : ∀ y∈H.support, ord y=6 → y.degree≤7+x.degree)
      (hv : ∀ i j, j≤7 → lineX (grid ρ i)^(Odd.due4 (μ i) j) ∣
        tube (grid ρ i) (word ρ fam i) (iter 0 j (cut x H))) :
      1803641 ≤ (∑ i,(10-μ i)) + (level15+(level15-1782000+2)/3) +
        22*(923-D.natDegree) := by
    obtain ⟨P,hp',hn',hr,hm⟩ := singleOfCut hu hx hmax hn (131071+D.natDegree)
    rw [hl] at hm
    have hc := Odd.viaOdd4 (H:=923) (h:=D.natDegree) τ.oddSamples (by decide) hD
      hn' hr (μ:=μ)
      (fun i j hj => mapCut hp' (by omega) (hv i j hj)) hm
    exact hc
  by_cases h222 : (pd 2 (pd 2 (pd 2 H)))=0
  swap
  · refine via3 (axis22 0 3 0) (by rw [axisOrd] <;> decide) (by rw [axisDegree] <;> decide) ?_ ?_ ?_
    · rw [axisCut]
      exact h222
    · intro y hy he
      rw [axisDegree]
      exact (le_totalDegree hy).trans hb
    intro i j hj
    rw [axisCut]
    exact nbL9 _ _ hu.le hz (hp i).divides j hj
  by_cases h123 : (pd 1 (pd 2 (pd 3 H)))=0
  swap
  · refine via3 (axis22 1 1 1) (by rw [axisOrd] <;> decide) (by rw [axisDegree] <;> decide) ?_ ?_ ?_
    · rw [axisCut]
      exact h123
    · intro y hy he
      rw [axisDegree]
      exact (le_totalDegree hy).trans hb
    intro i j hj
    rw [axisCut]
    exact ncp7 _ _ hu.le hz (hp i).divides j hj
  have hh₀ := nez0 hu ht hs hb h222 h123 ho
  by_cases h1113 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0
  swap
  · refine via4 (axis22 3 0 1) (by rw [axisOrd] <;> decide) (by rw [axisDegree] <;> decide) ?_ ?_ ?_
    · rw [axisCut]
      exact h1113
    · intro y hy he
      rw [axisDegree]
      exact (Finset.le_sup (f:=fun y : Shape => y.degree) (mem_filter.mpr ⟨hy,he⟩)).trans hh₀
    intro i j hj
    rw [axisCut]
    exact ncp5 _ _ hu.le hz h222 h123 (hp i).divides j hj
  by_cases h1122 : (pd 1 (pd 1 (pd 2 (pd 2 H))))=0
  swap
  · refine via4 (axis22 2 2 0) (by rw [axisOrd] <;> decide) (by rw [axisDegree] <;> decide) ?_ ?_ ?_
    · rw [axisCut]
      exact h1122
    · intro y hy he
      rw [axisDegree]
      exact (Finset.le_sup (f:=fun y : Shape => y.degree) (mem_filter.mpr ⟨hy,he⟩)).trans hh₀
    intro i j hj
    rw [axisCut]
    exact ncp6 _ _ hu.le hz h222 h123 (hp i).divides j hj
  have hn : H ≠ 0 := by intro hz;rw [hz] at hu; simp [Raw.index,weightedTotalDegree] at hu
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y => ord y)
  have hs : (H.support.filter fun x => ord x=6).Nonempty :=
    ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image _ (fun x => x.degree) hs
  obtain ⟨hv,hq⟩ := mem_filter.mp hv
  have hs₁ : summit H=v.degree :=
    le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x : Shape => x.degree) (mem_filter.mpr ⟨hv,hq⟩))
  rw [hs₁] at ho

  have hm (y : Shape) (hy : y∈H.support) (he : ord y=6) : y.degree ≤ v.degree :=
    hmax y (mem_filter.mpr ⟨hy,he⟩)
  have hc := nep3 (d:=131071+D.natDegree) (grid_inj ρ) IRSProfile.card_index hp hu ht (Nat.le_add_right ..)
    h222 h123 h1113 h1122 v hq hv (by clear * - hh₀ ho hs₁; omega) ho hm
  change 1830779 ≤ (∑ i,(10-μ i)) + level15 at hc
  clear * - hc; omega

theorem Trace.oddTwentyTwo (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤13)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (ho : summit H%2=1) (hs : topSlope H≤16 ∨ H.totalDegree≤12) (hD : D.natDegree≤923) :
    let level22 : ℕ := altitude (131071+D.natDegree) H
    let delta22 : ℕ := level22-13*(131071+923)
    1830779 ≤ (∑ i,(10-μ i)) + (level22 + max ((632*delta22+999)/1000) (13081+(400*delta22+999)/1000)) +
      22*(923-D.natDegree) := by
  intro level22 delta22
  have hz := two_zero ht
  have via3 (x : Shape) (hx : ord x=6) (hl : x.degree=3) (hn : cut x H ≠ 0)
      (hmax : ∀ y∈H.support, ord y=6 → y.degree≤10+x.degree)
      (hv : ∀ i j, j≤10 → lineX (grid ρ i)^(Odd.due3 (μ i) j) ∣
        tube (grid ρ i) (word ρ fam i) (iter 0 j (cut x H))) :
      1830779 ≤ (∑ i,(10-μ i)) + (level22 + max ((632*delta22+999)/1000) (13081+(400*delta22+999)/1000)) +
        22*(923-D.natDegree) := by
    obtain ⟨P,hp',hn',hr,hm⟩ := singleOfCut hu hx hmax hn (131071+D.natDegree)
    rw [hl] at hm
    have hc := Odd.collect3 τ.oddSamples (by omega) hn' hr
      (μ:=μ) (fun i j hj => mapCut hp' (by omega) (hv i j hj)) hm
    exact widen3 (b:=923) (a:=D.natDegree) (p:=(632*delta22+999)/1000) (q:=(400*delta22+999)/1000) hc
  have via4 (x : Shape) (hx : ord x=6) (hl : x.degree=4) (hn : cut x H ≠ 0)
      (hmax : ∀ y∈H.support, ord y=6 → y.degree≤7+x.degree)
      (hv : ∀ i j, j≤7 → lineX (grid ρ i)^(Odd.due4 (μ i) j) ∣
        tube (grid ρ i) (word ρ fam i) (iter 0 j (cut x H))) :
      1830779 ≤ (∑ i,(10-μ i)) + (level22 + max ((632*delta22+999)/1000) (13081+(400*delta22+999)/1000)) +
        22*(923-D.natDegree) := by
    obtain ⟨P,hp',hn',hr,hm⟩ := singleOfCut hu hx hmax hn (131071+D.natDegree)
    rw [hl] at hm
    have hc := Odd.collect4 τ.oddSamples (by omega) hn' hr
      (μ:=μ) (fun i j hj => mapCut hp' (by omega) (hv i j hj)) hm
    exact widen4 (b:=923) (a:=D.natDegree) (p:=(632*delta22+999)/1000) (q:=(400*delta22+999)/1000) hc
  by_cases h222 : (pd 2 (pd 2 (pd 2 H)))=0
  swap
  · refine via3 (axis22 0 3 0) (by rw [axisOrd] <;> decide) (by rw [axisDegree] <;> decide) ?_ ?_ ?_
    · rw [axisCut]
      exact h222
    · intro y hy he
      rw [axisDegree]
      exact (le_totalDegree hy).trans hb
    intro i j hj
    rw [axisCut]
    exact nbL9 _ _ hu.le hz (hp i).divides j hj
  by_cases h123 : (pd 1 (pd 2 (pd 3 H)))=0
  swap
  · refine via3 (axis22 1 1 1) (by rw [axisOrd] <;> decide) (by rw [axisDegree] <;> decide) ?_ ?_ ?_
    · rw [axisCut]
      exact h123
    · intro y hy he
      rw [axisDegree]
      exact (le_totalDegree hy).trans hb
    intro i j hj
    rw [axisCut]
    exact ncp7 _ _ hu.le hz (hp i).divides j hj
  have hh₀ := nez0 hu ht hs hb h222 h123 ho
  by_cases h1113 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0
  swap
  · refine via4 (axis22 3 0 1) (by rw [axisOrd] <;> decide) (by rw [axisDegree] <;> decide) ?_ ?_ ?_
    · rw [axisCut]
      exact h1113
    · intro y hy he
      rw [axisDegree]
      exact (Finset.le_sup (f:=fun y : Shape => y.degree) (mem_filter.mpr ⟨hy,he⟩)).trans hh₀
    intro i j hj
    rw [axisCut]
    exact ncp5 _ _ hu.le hz h222 h123 (hp i).divides j hj
  by_cases h1122 : (pd 1 (pd 1 (pd 2 (pd 2 H))))=0
  swap
  · refine via4 (axis22 2 2 0) (by rw [axisOrd] <;> decide) (by rw [axisDegree] <;> decide) ?_ ?_ ?_
    · rw [axisCut]
      exact h1122
    · intro y hy he
      rw [axisDegree]
      exact (Finset.le_sup (f:=fun y : Shape => y.degree) (mem_filter.mpr ⟨hy,he⟩)).trans hh₀
    intro i j hj
    rw [axisCut]
    exact ncp6 _ _ hu.le hz h222 h123 (hp i).divides j hj
  have hn : H ≠ 0 := by intro hz;rw [hz] at hu; simp [Raw.index,weightedTotalDegree] at hu
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y => ord y)
  have hs : (H.support.filter fun x => ord x=6).Nonempty :=
    ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image _ (fun x => x.degree) hs
  obtain ⟨hv,hq⟩ := mem_filter.mp hv
  have hs₁ : summit H=v.degree :=
    le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x : Shape => x.degree) (mem_filter.mpr ⟨hv,hq⟩))
  rw [hs₁] at ho

  have hm (y : Shape) (hy : y∈H.support) (he : ord y=6) : y.degree ≤ v.degree :=
    hmax y (mem_filter.mpr ⟨hy,he⟩)
  have hc := nep3 (d:=131071+D.natDegree) (grid_inj ρ) IRSProfile.card_index hp hu ht (Nat.le_add_right ..)
    h222 h123 h1113 h1122 v hq hv (by omega) ho hm
  exact widenSmall (p:=(632*delta22+999)/1000) (q:=(400*delta22+999)/1000) hc
end Aster71.Swell
end

noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel
namespace LineEight

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}
theorem short_crest (hu : Raw.index H ≤ 6) (hd : H.totalDegree ≤ 7) :
    (crest H).totalDegree ≤ 4 ∧ Raw.index (crest H) ≤ 0 := by
  have hd' (i j q : Coord) : (pd i (pd j (pd q H))).totalDegree ≤ 4 :=
    degree_step i (degree_step j (degree_step q hd))
  have hb (i j q : Coord) (hv : i.val+j.val+q.val=6) :
      pd i (pd j (pd q H)) ∈ box k 4 0 0 := by
    have ht := index_lo i (index_lo j (index_lo q hu))
    exact full_box.mpr ⟨hd' _ _ _,by omega⟩
  apply full_box.mp
  unfold crest
  have step (i j q : Coord) (hv : i.val+j.val+q.val=6) (t : ℕ) :
      (t:Form k)* pd i (pd j (pd q H)) ∈ box k 4 0 0 := by
    induction t with
    | zero => rw [Nat.cast_zero,zero_mul];exact Submodule.zero_mem _
    | succ t ih => rw [Nat.cast_succ,add_mul,one_mul];exact Submodule.add_mem _ ih (hb i j q hv)
  exact Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (by simpa only [Nat.cast_ofNat] using step 2 2 2 (by decide) 8)
    (by simpa only [Nat.cast_ofNat] using step 1 2 3 (by decide) 72))
    (by simpa only [Nat.cast_ofNat] using step 0 3 3 (by decide) 108))

end LineEight
end Triple
end Aster71.Contact
end

noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Aster71.Contact.Triple

local notation "pd" => MvPolynomial.pderiv

open Bevel
variable {F G : Form k}

open Contact.Triple.LineEight

theorem beyondFour {α β : k} (hr : Raw.index F≤0) (hb : F.totalDegree≤4)
    (hx : lineX α^m ∣ tube α β F) (j : ℕ) :
    lineX α^(m-4) ∣ tube α β (iter 0 j F) := by
  by_cases hj : j≤4
  · exact (pow_dvd_pow _ (Nat.sub_le_sub_left hj m)).trans (flat_jet_iter hr hx j)
  have hn : iter 0 j F = 0 := by
    by_contra hh
    obtain ⟨x,hx⟩ := support_nonempty.mpr hh
    have hd := (le_totalDegree (step_mem 0 j hx)).trans hb
    change (x + Finsupp.single (0:Fin 4) j).degree ≤ 4 at hd
    rw [map_add Finsupp.degree] at hd
    simp only [Finsupp.degree_single] at hd
    omega
  rw [hn,map_zero]
  exact dvd_zero _

theorem Trace.quadSevenReserve (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (ht : Clipped.endWeight H=2)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (M : ℕ) (hm : 7≤M) (hu' : M≤8) (hb : H.totalDegree ≤ 7) (hd₀ : 590 < D.natDegree) :
    (if M=7 then 1322470 else 1500756) ≤
      (∑ i,(M-μ i)) + altitude (131071+D.natDegree) H := by

  by_cases hz : crest H = 0
  case neg =>
    obtain ⟨hd,hw⟩ := short_crest hu.le hb
    have qb : QBase H (crest H) 3 :=
      ⟨full_box.mpr ⟨hd.trans (by decide),hw⟩,fun _ _ hP hn => crest_height hP hn⟩
    have drop (i : I) : lineX (grid ρ i)^(min (μ i) M-2) ∣
        tube (grid ρ i) (word ρ fam i) (crest H) :=
      (pow_dvd_pow _ (show min (μ i) M-2 ≤ min (μ i) 8-2 by clear * - hm hu'; omega)).trans
        (crest_drop hu.le (hp i).divides)
    have hr := τ.collectWide (μ:=μ) g hh hu qb hz M 2 4 (by omega) drop
      (fun i j _ => beyondFour hw hd (drop i) j)
    split <;> omega
  let F := pd 3 (pd 3 H)
  have hl : F.totalDegree ≤ M-2 := (degree_step 3 (degree_step 3 hb)).trans (by omega)
  have hn : F ≠ 0 := twice_ne ht
  have hw : Raw.index F ≤ 0 := index_lo 3 (index_lo 3 hu.le)
  have hd : ¬ H ∣ F := by
    intro h
    have := Raw.index_factor hn h
    omega
  obtain ⟨table⟩ := g.table
  have hex : ∃ z∈fam.labels, eval (state ((fam.g z).map ρ)) F ≠ 0 := by
    by_contra! he
    exact hh.high.not_ge (regular_section hh.toRich table.toSetup
      (full_box.mpr ⟨hl.trans (by omega : M-2≤251),hw.trans (by decide : 0≤109)⟩)
      hd (fun z hz _ _ => he z hz)).le
  obtain ⟨z,hz',hne⟩ := hex
  obtain ⟨J,hc,hs⟩ := chosen ρ fam hz'
  have hdeg := read_degree (P:=(fam.g z).map ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz')) F
  let v := fun i => if i ∈ J then μ i-2 else min (μ i-(M-2)) 2
  have hroot (i : I) : localX (grid ρ i)^v i ∣ eval (state ((fam.g z).map ρ)) F := by
    unfold v
    split
    next hi =>
      apply read_order (hs i hi)
      simpa only [Nat.sub_sub] using partial_drop (partial_drop (hp i).divides)
    have hdiv : lineX (grid ρ i)^min (μ i-(M-2)) 2 ∣ F := by
      by_cases h9 : M ≤ μ i
      · rw [min_eq_right (by clear * - hm hu' h9; omega : 2≤μ i-(M-2))]
        interval_cases M
        · exact crest_twice7 (hp i).divides h9 hu.le hz hl
        exact crest_twice8 (hp i).divides h9 hu.le hz hl
      by_cases h8 : M-1 ≤ μ i
      · rw [show min (μ i-(M-2)) 2 = 1 by clear * - hm hu' h9 h8; omega,pow_one]
        exact crest_flat (hp i).divides (by omega : M-2≤μ i) (by omega) (by clear * - hm hu'; omega) hu.le hz hl
      rw [show min (μ i-(M-2)) 2 = 0 by clear * - hm hu' h8; omega,pow_zero]
      exact one_dvd _
    obtain ⟨G,hG⟩ := hdiv
    rw [hG,map_mul,map_pow,lineX,eval_C]
    exact dvd_mul_right _ _
  have hr := (roots_bound (J:=univ) (μ:=v) (grid_inj ρ) hne (fun i _ => hroot i)).trans hdeg
  have hsum : 2*262144+(M-4)*178286 ≤ (∑ i,(M-μ i)) + ∑ i,v i := by
    have hu' : (∑ _ : I,(2:ℕ)) = 2*262144 := by simp [IRSProfile.card_index]
    have hj : (∑ i : I, if i∈J then M-4 else (0:ℕ)) = (M-4)*178286 := by
      rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc,smul_eq_mul,mul_comm]
    rw [←hu',←hj,←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by unfold v;split <;> omega)
  have he : altitude (131071+D.natDegree) F + 2*(131071+D.natDegree) ≤
      altitude (131071+D.natDegree) H := twice_height hn _
  split <;> omega

end Aster71.Swell
end
end
