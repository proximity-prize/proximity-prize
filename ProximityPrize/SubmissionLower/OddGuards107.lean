import ProximityPrize.SubmissionLower.OddTools107
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.MvPolynomial.PDeriv
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option linter.all false
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option linter.all false
namespace aaa.Odd.CardStamp19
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
 (ok : ∀ x : Fin 11, (if d=3 then aaa.Odd.nBd x.val j else aaa.Odd.nBe x.val j)
    ≤ lineSteps x.val (lineStep x.val p) ps) :
 (if d=3 then aaa.Odd.nBd m j else aaa.Odd.nBe m j) ≤ lineSteps m (lineStep m p) ps := by
 have h := (ok ⟨min m 10,Nat.lt_succ_of_le (min_le_right _ _)⟩).trans
   (lineSteps_mono (min_le_left m 10) ps (lineStep_mono (min_le_left m 10) p))
 simpa only [aaa.Odd.nBd,aaa.Odd.nBe,min_assoc,min_self,
  show 10-min m 10=10-m by omega] using h

end aaa.Odd.CardStamp19
section
set_option linter.all false
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : ahI k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open aaa.adH
namespace fZ2
set_option Elab.async false
variable (α β : k)
local notation "T" => aHn α β
local notation "z" => aGg α
theorem nBk (F : ahI k) : pd 1 (pd 0 F) = pd 0 (pd 1 F) := pderiv_comm _ _ _
theorem nBl (F : ahI k) : pd 2 (pd 0 F) = pd 0 (pd 2 F) := pderiv_comm _ _ _
theorem nBm (F : ahI k) : pd 2 (pd 1 F) = pd 1 (pd 2 F) := pderiv_comm _ _ _
theorem nBn (F : ahI k) : pd 3 (pd 0 F) = pd 0 (pd 3 F) := pderiv_comm _ _ _
theorem nBo (F : ahI k) : pd 3 (pd 1 F) = pd 1 (pd 3 F) := pderiv_comm _ _ _
theorem nBp (F : ahI k) : pd 3 (pd 2 F) = pd 2 (pd 3 F) := pderiv_comm _ _ _
private theorem f3K (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))=0 :=
  gone (lt_of_le_of_lt (f4Z 1 (f4Z 1 (f4Z 1 (f4Z 1 (f4Z 1 (f4Z 1 hi)))))) (by decide))
private theorem f3L (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))=0 :=
  gone (lt_of_le_of_lt (f4Z 1 (f4Z 1 (f4Z 1 (f4Z 1 (f4Z 2 hi))))) (by decide))
private theorem f3M (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0 :=
  gone (lt_of_le_of_lt (f4Z 1 (f4Z 1 (f4Z 2 (f4Z 2 hi)))) (by decide))
private theorem f3N (hi : Raw.index H≤6) : (pd 1 (pd 2 (pd 2 (pd 2 H))))=0 :=
  gone (lt_of_le_of_lt (f4Z 2 (f4Z 2 (f4Z 2 hi))) (by decide))
private theorem f3P (hi : Raw.index H≤6) : (pd 2 (pd 2 (pd 2 (pd 2 H))))=0 :=
  gone (lt_of_le_of_lt (f4Z 2 (f4Z 2 (f4Z 2 hi))) (by decide))
private theorem j61 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0 :=
  gone (lt_of_le_of_lt (f4Z 1 (f4Z 1 (f4Z 1 (f4Z 3 hi)))) (by decide))
private theorem j62 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 2 (pd 3 H))))=0 :=
  gone (lt_of_le_of_lt (f4Z 1 (f4Z 2 (f4Z 3 hi))) (by decide))
theorem nBj (hi : Raw.index H≤6) : (pd 2 (pd 2 (pd 3 H)))=0 :=
  gone (lt_of_le_of_lt (f4Z 2 (f4Z 3 hi)) (by decide))
theorem nBq {rowX rowY : ahI k} {a b : ℕ} (h : rowX^a ∣ rowY) (h' : rowX^b ∣ rowY) :
    rowX^(max a b) ∣ rowY := by
  rcases le_total a b with h₀|h₀
  · rwa [max_eq_right h₀]
  rwa [max_eq_left h₀]

theorem nBF (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) 
    (h : z^m ∣ T H) : z^(min m 1-0) ∣ T (pd 1 (pd 2 (pd 3 H))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 1 0 12 ⟨0,1,1,1⟩
  [6292513] (by decide+kernel)

theorem nBP (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) 
    (h : z^m ∣ T H) : z^(min m 3-1) ∣ T (pd 1 (pd 2 (pd 3 H))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 3 1 24 ⟨0,1,1,1⟩
  [4195392,10552353] (by decide+kernel)

theorem nB7 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) 
    (h : z^m ∣ T H) : z^(min m 5-2) ∣ T (pd 1 (pd 2 (pd 3 H))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 5 2 24 ⟨0,1,1,1⟩
  [8397825,4196384,10617889] (by decide+kernel)

theorem nBD (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) 
    (h : z^m ∣ T H) : z^(min m 10-3) ∣ T (pd 1 (pd 2 (pd 3 H))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 3 12 ⟨0,1,1,1⟩
  [6307841,6365248,4203552,4269057,6359072,4333601,4326464,6489121] (by decide+kernel)

theorem nBH (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) 
    (h : z^m ∣ T H) : z^(min m 2-1) ∣ T (pd 0 (pd 1 (pd 2 (pd 3 H)))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 2 1 24 ⟨1,1,1,1⟩
  [6292514] (by decide+kernel)

theorem nBV (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) 
    (h : z^m ∣ T H) : z^(min m 4-2) ∣ T (pd 0 (pd 1 (pd 2 (pd 3 H)))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 4 2 288 ⟨1,1,1,1⟩
  [4194432,50333698,18940001,50332737,102827042] (by decide+kernel)

theorem nCh (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) 
    (h : z^m ∣ T H) : z^(min m 6-3) ∣ T (pd 0 (pd 1 (pd 2 (pd 3 H)))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 6 3 72 ⟨1,1,1,1⟩
  [6357120,8389728,8519777,12584993,27329601] (by decide+kernel)

theorem nBz (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) 
    (h : z^m ∣ T H) : z^(min m 10-4) ∣ T (pd 0 (pd 1 (pd 2 (pd 3 H)))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 4 144 ⟨1,1,1,1⟩
  [18877441,18882656,14811264,27265088,50405441,50398304,16973921,52438049,100730913,102892609] (by decide+kernel)

theorem nBL (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) 
    (h : z^m ∣ T H) : z^(min m 3-2) ∣ T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 3 2 144 ⟨2,1,1,1⟩
  [4260868,18875427] (by decide+kernel)

theorem nB3 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) 
    (h : z^m ∣ T H) : z^(min m 5-3) ∣ T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 5 3 144 ⟨2,1,1,1⟩
  [4194433,33562659,16779267,4326404,18940002,8519747,25166914,52495395] (by decide+kernel)

theorem nBR (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) 
    (h : z^m ∣ T H) : z^(min m 4-3) ∣ T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 4 3 240 ⟨3,1,1,1⟩
  [8455173,4325413,23069732] (by decide+kernel)

theorem nCd (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) 
    (h : z^m ∣ T H) : z^(min m 6-4) ∣ T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 6 4 480 ⟨3,1,1,1⟩
  [18948101,41945092,83894308,20971650,25297925,10682405,86048867,63045700,169935908,83887171] (by decide+kernel)

theorem nBZ (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) 
    (h : z^m ∣ T H) : z^(min m 5-4) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 5 4 360 ⟨4,1,1,1⟩
  [23076870,12649478,8519718,27264037] (by decide+kernel)

theorem nB9 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) 
    (h : z^m ∣ T H) : z^(min m 6-5) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 6 5 504 ⟨5,1,1,1⟩
  [27271175,16843783,12714023,31458342] (by decide+kernel)

theorem nBh (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) 
    (h : z^m ∣ T H) (j : ℕ) (hj : j≤10) :
    z^(aaa.Odd.nBd m j) ∣ T (iter 0 j (pd 1 (pd 2 (pd 3 H)))) := by
  unfold aaa.Odd.nBd
  interval_cases j
  · have hv := (nBq (nBq (nBq (nBD α β hi ht h) (nB7 α β hi ht h)) (nBP α β hi ht h)) (nBF α β hi ht h))
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 3 0 (10,3) [(5,2),(3,1),(1,0)] (by decide +kernel))).trans hv
  · have hv := (nBq (nBq (nBq (nBz α β hi ht h) (nCh α β hi ht h)) (nBV α β hi ht h)) (nBH α β hi ht h))
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 3 1 (10,4) [(6,3),(4,2),(2,1)] (by decide +kernel))).trans hv
  · have hv := (nBq (nBq (nBq (m9e.m9f α β hi ht h) (kSO α β hi ht h)) (nB3 α β hi ht h)) (nBL α β hi ht h))
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 3 2 (10,5) [(7,4),(5,3),(3,2)] (by decide +kernel))).trans hv
  · have hv := (nBq (nBq (nBq (j7w α β hi ht h) (kTm α β hi ht h)) (nCd α β hi ht h)) (nBR α β hi ht h))
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 3 3 (10,6) [(8,5),(6,4),(4,3)] (by decide +kernel))).trans hv
  · have hv := (nBq (nBq (kTZ α β hi ht h) (kSC α β hi ht h)) (nBZ α β hi ht h))
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 3 4 (9,6) [(7,5),(5,4)] (by decide +kernel))).trans hv
  · have hv := (nBq (nBq (j7q α β hi ht h) (kTb α β hi ht h)) (nB9 α β hi ht h))
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 3 5 (10,7) [(8,6),(6,5)] (by decide +kernel))).trans hv
  · have hv := (nBq (kTN α β hi ht h) (kSt α β hi ht h))
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 3 6 (9,7) [(7,6)] (by decide +kernel))).trans hv
  · have hv := (nBq (j7k α β hi ht h) (kS2 α β hi ht h))
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 3 7 (10,8) [(8,7)] (by decide +kernel))).trans hv
  · have hv := (kTE α β hi ht h)
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 3 8 (9,8) [] (by decide +kernel))).trans hv
  · have hv := (j7f α β hi ht h)
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 3 9 (10,9) [] (by decide +kernel))).trans hv
  · rw [show max (min m 10-3-10) ((min m 10+1-10)/2) = 0 by omega,pow_zero]
    exact one_dvd _

theorem nBG (hi : Raw.index H≤6) 
    (h : z^m ∣ T H) : z^(min m 1-0) ∣ T (pd 2 (pd 2 (pd 2 H))) :=
 sixEarned α β hi h [] True.intro 1 0 8 ⟨0,0,3,0⟩
  [6291552] (by decide+kernel)

theorem nBQ (hi : Raw.index H≤6) 
    (h : z^m ∣ T H) : z^(min m 3-1) ∣ T (pd 2 (pd 2 (pd 2 H))) :=
 sixEarned α β hi h [] True.intro 3 1 8 ⟨0,0,3,0⟩
  [6357088] (by decide+kernel)

theorem nB8 (hi : Raw.index H≤6) 
    (h : z^m ∣ T H) : z^(min m 5-2) ∣ T (pd 2 (pd 2 (pd 2 H))) :=
 sixEarned α β hi h [] True.intro 5 2 8 ⟨0,0,3,0⟩
  [12591168,6422624] (by decide+kernel)

theorem nBE (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) 
    (h : z^m ∣ T H) : z^(min m 10-3) ∣ T (pd 2 (pd 2 (pd 2 H))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 3 8 ⟨0,0,3,0⟩
  [4197376,14747680,6488160,12715072] (by decide+kernel)

theorem nBI (hi : Raw.index H≤6) 
    (h : z^m ∣ T H) : z^(min m 2-1) ∣ T (pd 0 (pd 2 (pd 2 (pd 2 H)))) :=
 sixEarned α β hi h [] True.intro 2 1 8 ⟨1,0,3,0⟩
  [6291553] (by decide+kernel)

theorem nBW (hi : Raw.index H≤6) 
    (h : z^m ∣ T H) : z^(min m 4-2) ∣ T (pd 0 (pd 2 (pd 2 (pd 2 H)))) :=
 sixEarned α β hi h [] True.intro 4 2 32 ⟨1,0,3,0⟩
  [6291584] (by decide+kernel)

theorem nCi (hi : Raw.index H≤6) 
    (h : z^m ∣ T H) : z^(min m 6-3) ∣ T (pd 0 (pd 2 (pd 2 (pd 2 H)))) :=
 sixEarned α β hi h [] True.intro 6 3 8 ⟨1,0,3,0⟩
  [12591169,6422625] (by decide+kernel)

theorem nBA (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) 
    (h : z^m ∣ T H) : z^(min m 10-4) ∣ T (pd 0 (pd 2 (pd 2 (pd 2 H)))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 4 8 ⟨1,0,3,0⟩
  [4197377,6488161,14747681,12715073] (by decide+kernel)

theorem nBM (hi : Raw.index H≤6) 
    (h : z^m ∣ T H) : z^(min m 3-2) ∣ T (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) :=
 sixEarned α β hi h [] True.intro 3 2 8 ⟨2,0,3,0⟩
  [6291554,4259907] (by decide+kernel)

theorem nB4 (hi : Raw.index H≤6) 
    (h : z^m ∣ T H) : z^(min m 5-3) ∣ T (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) :=
 sixEarned α β hi h [] True.intro 5 3 16 ⟨2,0,3,0⟩
  [6291585,16785443,8454242,10616899] (by decide+kernel)

theorem nBS (hi : Raw.index H≤6) 
    (h : z^m ∣ T H) : z^(min m 4-3) ∣ T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) :=
 sixEarned α β hi h [] True.intro 4 3 80 ⟨3,0,3,0⟩
  [27394085,44040291,62980164] (by decide+kernel)

theorem nCe (hi : Raw.index H≤6) 
    (h : z^m ∣ T H) : z^(min m 6-4) ∣ T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) :=
 sixEarned α β hi h [] True.intro 6 4 160 ⟨3,0,3,0⟩
  [52502533,125837348,65011842,50528293,167837795,190971972] (by decide+kernel)

theorem nB0 (hi : Raw.index H≤6) 
    (h : z^m ∣ T H) : z^(min m 5-4) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) :=
 sixEarned α β hi h [] True.intro 5 4 40 ⟨4,0,3,0⟩
  [20979718,23199782,23068772,37814341] (by decide+kernel)

theorem nCa (hi : Raw.index H≤6) 
    (h : z^m ∣ T H) : z^(min m 6-5) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) :=
 sixEarned α β hi h [] True.intro 6 5 56 ⟨5,0,3,0⟩
  [29368327,39976999,31457381,58785862] (by decide+kernel)

theorem nBi (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) 
    (h : z^m ∣ T H) (j : ℕ) (hj : j≤10) :
    z^(aaa.Odd.nBd m j) ∣ T (iter 0 j (pd 2 (pd 2 (pd 2 H)))) := by
  unfold aaa.Odd.nBd
  interval_cases j
  · have hv := (nBq (nBq (nBq (nBE α β hi ht h) (nB8 α β hi h)) (nBQ α β hi h)) (nBG α β hi h))
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 3 0 (10,3) [(5,2),(3,1),(1,0)] (by decide +kernel))).trans hv
  · have hv := (nBq (nBq (nBq (nBA α β hi ht h) (nCi α β hi h)) (nBW α β hi h)) (nBI α β hi h))
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 3 1 (10,4) [(6,3),(4,2),(2,1)] (by decide +kernel))).trans hv
  · have hv := (nBq (nBq (nBq (m9e.m9g α β hi ht h) (kSP α β hi ht h)) (nB4 α β hi h)) (nBM α β hi h))
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 3 2 (10,5) [(7,4),(5,3),(3,2)] (by decide +kernel))).trans hv
  · have hv := (nBq (nBq (nBq (j7x α β hi ht h) (f4X α β hi ht h)) (nCe α β hi h)) (nBS α β hi h))
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 3 3 (10,6) [(8,5),(6,4),(4,3)] (by decide +kernel))).trans hv
  · have hv := (nBq (nBq (kT0 α β hi ht h) (kSD α β hi ht h)) (nB0 α β hi h))
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 3 4 (9,6) [(7,5),(5,4)] (by decide +kernel))).trans hv
  · have hv := (nBq (nBq (j7r α β hi ht h) (f4W α β hi ht h)) (nCa α β hi h))
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 3 5 (10,7) [(8,6),(6,5)] (by decide +kernel))).trans hv
  · have hv := (nBq (kTO α β hi ht h) (kSu α β hi ht h))
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 3 6 (9,7) [(7,6)] (by decide +kernel))).trans hv
  · have hv := (nBq (j7l α β hi ht h) (kS3 α β hi ht h))
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 3 7 (10,8) [(8,7)] (by decide +kernel))).trans hv
  · have hv := (kTF α β hi ht h)
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 3 8 (9,8) [] (by decide +kernel))).trans hv
  · have hv := (j7g α β hi ht h)
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 3 9 (10,9) [] (by decide +kernel))).trans hv
  · rw [show max (min m 10-3-10) ((min m 10+1-10)/2) = 0 by omega,pow_zero]
    exact one_dvd _

theorem nBJ (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 2-1) ∣ T (pd 1 (pd 1 (pd 1 (pd 3 H)))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 2 1 6 ⟨0,3,0,1⟩
  [4260867] (by decide+kernel)

theorem nBX (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 4-2) ∣ T (pd 1 (pd 1 (pd 1 (pd 3 H)))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 4 2 12 ⟨0,3,0,1⟩
  [14682114,8520707] (by decide+kernel)

theorem nCj (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 6-3) ∣ T (pd 1 (pd 1 (pd 1 (pd 3 H)))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 6 3 12 ⟨0,3,0,1⟩
  [4259968,27272194,10486880,12584993,8586243] (by decide+kernel)

theorem nBB (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-4) ∣ T (pd 1 (pd 1 (pd 1 (pd 3 H)))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 10 4 24 ⟨0,3,0,1⟩
  [50348034,18877441,33562720,12714112,19079171,25167936,52503554,52502593,69272672,16973921,50399265,17040387] (by decide+kernel)

theorem nBN (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 3-2) ∣ T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 3 2 24 ⟨1,3,0,1⟩
  [4260868] (by decide+kernel)

theorem nB5 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 5-3) ∣ T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 5 3 12 ⟨1,3,0,1⟩
  [6293507,4326404] (by decide+kernel)

theorem nBT (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 4-3) ∣ T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 4 3 60 ⟨2,3,0,1⟩
  [4260869] (by decide+kernel)

theorem nCf (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 6-4) ∣ T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 6 4 120 ⟨2,3,0,1⟩
  [27336709,23070724,25297925] (by decide+kernel)

theorem nB1 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 5-4) ∣ T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 5 4 120 ⟨3,3,0,1⟩
  [6299654,4260870] (by decide+kernel)

theorem nBv (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 10 6 840 ⟨3,3,0,1⟩
  [471998470,4521991,354427909,90177698,616630277,1585520677,587400198,734068867,149159974,882909252,1470234724,881000517,442501156,2644640805,589300835,2642478148] (by decide+kernel)

theorem nCb (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 6-5) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 6 5 210 ⟨4,3,0,1⟩
  [6299655,4260871] (by decide+kernel)

theorem nBf (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) (j : ℕ) (hj : j≤7) :
    z^(aaa.Odd.nBe m j) ∣ T (iter 0 j (pd 1 (pd 1 (pd 1 (pd 3 H))))) := by
  unfold aaa.Odd.nBe
  interval_cases j
  · have hv := (nBq (nBq (nBq (nBB α β hi ht h222 h123 h) (nCj α β hi ht h222 h123 h)) (nBX α β hi ht h222 h123 h)) (nBJ α β hi ht h222 h123 h))
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 4 0 (10,4) [(6,3),(4,2),(2,1)] (by decide +kernel))).trans hv
  · have hv := (nBq (nBq (nBq (m9e.m9h α β hi ht h) (kSS α β hi ht h)) (nB5 α β hi ht h222 h123 h)) (nBN α β hi ht h222 h123 h))
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 4 1 (10,5) [(7,4),(5,3),(3,2)] (by decide +kernel))).trans hv
  · have hv := (nBq (nBq (nBq (j7z α β hi ht h) (kTp α β hi ht h)) (nCf α β hi ht h222 h123 h)) (nBT α β hi ht h222 h123 h))
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 4 2 (10,6) [(8,5),(6,4),(4,3)] (by decide +kernel))).trans hv
  · have hv := (nBq (nBq (nBv α β hi ht h222 h123 h) (kSG α β hi ht h)) (nB1 α β hi ht h222 h123 h))
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 4 3 (10,6) [(7,5),(5,4)] (by decide +kernel))).trans hv
  · have hv := (nBq (nBq (j7t α β hi ht h) (kTe α β hi ht h)) (nCb α β hi ht h222 h123 h))
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 4 4 (10,7) [(8,6),(6,5)] (by decide +kernel))).trans hv
  · have hv := (nBq (kTR α β hi ht h) (kSv α β hi ht h))
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 4 5 (9,7) [(7,6)] (by decide +kernel))).trans hv
  · have hv := (nBq (j7n α β hi ht h) (kS4 α β hi ht h))
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 4 6 (10,8) [(8,7)] (by decide +kernel))).trans hv
  · have hv := (kTG α β hi ht h)
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 4 7 (9,8) [] (by decide +kernel))).trans hv

theorem nBK (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 2-1) ∣ T (pd 1 (pd 1 (pd 2 (pd 2 H)))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 2 1 4 ⟨0,2,2,0⟩
  [4259906] (by decide+kernel)

theorem nBY (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 4-2) ∣ T (pd 1 (pd 1 (pd 2 (pd 2 H)))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 4 2 12 ⟨0,2,2,0⟩
  [10551393,12714050] (by decide+kernel)

theorem nCk (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 6-3) ∣ T (pd 1 (pd 1 (pd 2 (pd 2 H)))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 6 3 24 ⟨0,2,2,0⟩
  [4259968,52437057,52502562,25362498] (by decide+kernel)

theorem nBC (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-4) ∣ T (pd 1 (pd 1 (pd 2 (pd 2 H)))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 10 4 24 ⟨0,2,2,0⟩
  [25182210,35654657,16785504,37879936,50333760,102827104,52568098,19071073,50399265,25428034] (by decide+kernel)

theorem nBO (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 3-2) ∣ T (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 3 2 12 ⟨1,2,2,0⟩
  [4194402] (by decide+kernel)

theorem nB6 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 5-3) ∣ T (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 5 3 12 ⟨1,2,2,0⟩
  [6291585,4259938] (by decide+kernel)

theorem nBU (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 4-3) ∣ T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 4 3 36 ⟨2,2,2,0⟩
  [4194403] (by decide+kernel)

theorem nCg (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 6-4) ∣ T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 6 4 360 ⟨2,2,2,0⟩
  [27336709,127934500,65011842,25362469,83951715] (by decide+kernel)

theorem nB2 (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 5-4) ∣ T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 5 4 360 ⟨3,2,2,0⟩
  [4202502,6422566,20971620] (by decide+kernel)

theorem nBw (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 10 6 840 ⟨3,2,2,0⟩
  [90316806,10813447,706749445,88080546,1233192965,1057038373,295764099,147062822,442507332,149028964,882903076,1763836965,1761674308] (by decide+kernel)

theorem nCc (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) : z^(min m 6-5) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩] ⟨ht,h222,h123,True.intro⟩ 6 5 840 ⟨4,2,2,0⟩
  [12591111,14811175,29360229] (by decide+kernel)

theorem nBg (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0)
    (h : z^m ∣ T H) (j : ℕ) (hj : j≤7) :
    z^(aaa.Odd.nBe m j) ∣ T (iter 0 j (pd 1 (pd 1 (pd 2 (pd 2 H))))) := by
  unfold aaa.Odd.nBe
  interval_cases j
  · have hv := (nBq (nBq (nBq (nBC α β hi ht h222 h123 h) (nCk α β hi ht h222 h123 h)) (nBY α β hi ht h222 h123 h)) (nBK α β hi ht h222 h123 h))
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 4 0 (10,4) [(6,3),(4,2),(2,1)] (by decide +kernel))).trans hv
  · have hv := (nBq (nBq (nBq (m9e.m9i α β hi ht h) (kST α β hi ht h)) (nB6 α β hi ht h222 h123 h)) (nBO α β hi ht h222 h123 h))
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 4 1 (10,5) [(7,4),(5,3),(3,2)] (by decide +kernel))).trans hv
  · have hv := (nBq (nBq (nBq (j7A α β hi ht h) (kTq α β hi ht h)) (nCg α β hi ht h222 h123 h)) (nBU α β hi ht h222 h123 h))
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 4 2 (10,6) [(8,5),(6,4),(4,3)] (by decide +kernel))).trans hv
  · have hv := (nBq (nBq (nBw α β hi ht h222 h123 h) (kSH α β hi ht h)) (nB2 α β hi ht h222 h123 h))
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 4 3 (10,6) [(7,5),(5,4)] (by decide +kernel))).trans hv
  · have hv := (nBq (nBq (j7u α β hi ht h) (kTf α β hi ht h)) (nCc α β hi ht h222 h123 h))
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 4 4 (10,7) [(8,6),(6,5)] (by decide +kernel))).trans hv
  · have hv := (nBq (kTS α β hi ht h) (kSw α β hi ht h))
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 4 5 (9,7) [(7,6)] (by decide +kernel))).trans hv
  · have hv := (nBq (j7o α β hi ht h) (kS5 α β hi ht h))
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 4 6 (10,8) [(8,7)] (by decide +kernel))).trans hv
  · have hv := (kTH α β hi ht h)
    exact (pow_dvd_pow _ (aaa.Odd.CardStamp19.paySteps m 4 7 (9,8) [] (by decide +kernel))).trans hv

theorem nBx (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0) (h1113 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0) (h1122 : (pd 1 (pd 1 (pd 2 (pd 2 H))))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩,⟨0,3,0,1⟩,⟨0,2,2,0⟩] ⟨ht,h222,h123,h1113,h1122,True.intro⟩ 10 6 20 ⟨2,4,1,0⟩
  [21110790,33563653,4194466,18941957,102834213,23330854,62922820,65142884,84082757] (by decide+kernel)

theorem nBt (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0) (h1113 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0) (h1122 : (pd 1 (pd 1 (pd 2 (pd 2 H))))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩,⟨0,3,0,1⟩,⟨0,2,2,0⟩] ⟨ht,h222,h123,h1113,h1122,True.intro⟩ 10 7 2520 ⟨4,4,1,0⟩
  [1134632968,230948873,603981831,3171025928,1509957671,3399680040,1585447045,9512812615,7753236582,8457880615,4227859526] (by decide+kernel)

theorem nBr (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0) (h1113 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0) (h1122 : (pd 1 (pd 1 (pd 2 (pd 2 H))))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩,⟨0,3,0,1⟩,⟨0,2,2,0⟩] ⟨ht,h222,h123,h1113,h1122,True.intro⟩ 10 8 1848 ⟨6,4,1,0⟩
  [46145546,67305483,325189674,369164361,140509288] (by decide+kernel)

theorem nBy (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0) (h1113 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0) (h1122 : (pd 1 (pd 1 (pd 2 (pd 2 H))))=0)
    (h : z^m ∣ T H) : z^(min m 10-6) ∣ T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩,⟨0,3,0,1⟩,⟨0,2,2,0⟩] ⟨ht,h222,h123,h1113,h1122,True.intro⟩ 10 6 14 ⟨1,6,0,0⟩
  [90316806,42270727,354427909,90177698,176228357,704716837,293666947,149159974,442507332,149028964] (by decide+kernel)

theorem nBu (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0) (h1113 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0) (h1122 : (pd 1 (pd 1 (pd 2 (pd 2 H))))=0)
    (h : z^m ∣ T H) : z^(min m 10-7) ∣ T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩,⟨0,3,0,1⟩,⟨0,2,2,0⟩] ⟨ht,h222,h123,h1113,h1122,True.intro⟩ 10 7 56 ⟨3,6,0,0⟩
  [226566152,21233673,102762503,530711560,304095271,251854888,178258053,1059192903,939589734,1409352743,706741318] (by decide+kernel)

theorem nBs (hi : Raw.index H≤6) (ht : pd 3 (pd 3 H)=0) (h222 : (pd 2 (pd 2 (pd 2 H)))=0) (h123 : (pd 1 (pd 2 (pd 3 H)))=0) (h1113 : (pd 1 (pd 1 (pd 1 (pd 3 H))))=0) (h1122 : (pd 1 (pd 1 (pd 2 (pd 2 H))))=0)
    (h : z^m ∣ T H) : z^(min m 10-8) ∣ T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))))) :=
 sixEarned α β hi h [⟨0,0,0,2⟩,⟨0,0,3,0⟩,⟨0,1,1,1⟩,⟨0,3,0,1⟩,⟨0,2,2,0⟩] ⟨ht,h222,h123,h1113,h1122,True.intro⟩ 10 8 462 ⟨5,6,0,0⟩
  [48242698,25362443] (by decide+kernel)


end fZ2
end Triple
end aaa.adI
end
end SlopeRows
end
end
