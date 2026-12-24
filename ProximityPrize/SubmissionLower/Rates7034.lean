import ProximityPrize.SubmissionLower.Corners7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

namespace Koala7034

noncomputable section
open Finset
open Koala7000.TriNodeRank (triLayerIndex triLayerRank triLayerCount triCount triDegreeSum triIndexSum triRank)
open K1 (I)
open scoped BigOperators


structure Band where
  d : ℕ
  r : ℕ
  b0 : ℕ
  b1 : ℕ
  y : Box
  s : ℕ
  c : ℕ
  g : ℕ
  lo : ℕ
  hi : ℕ
  bonus : Bool

def Band.atBox (B : Band) (a b : ℕ) : Box := ⟨B.d,B.r,a,b⟩
def Band.sCap (B : Band) := max (B.d + B.y.d - 2) (max 1 (B.r + B.y.r - 1))
def Band.jCap (B : Band) := B.r + B.y.r - 1

def pD (B : Band) : ℤ := 10*(zht B.y+B.y.r) + 89*zht B.y*B.jCap - 22000000000000000
def pR (B : Band) : ℤ :=
  10*((B.y.d : ℤ)-B.y.r)+89*zht B.y*((B.sCap : ℤ)-B.jCap) - 81000000000000000
def pA (B : Band) : ℤ := 10*(B.y.d+1 : ℤ) + 89*mix B.y B.sCap B.jCap
def pB (B : Band) : ℤ := 2130706433*pA B - 2700000000000000

lemma fee_drop (B : Band) (z : Box) :
    fee z B.y B.sCap B.jCap - baseBill z =
      pD B * z.d + pR B * z.r + pA B * z.a + pB B * z.b := by
  simp only [pB,pA,pR,pD,baseBill,tariff,fee,zht,mix]
  ring

def maxPrice (B : Band) : ℤ :=
  pA B*10000 + (if B.r = 1 then pD B*B.d + pR B + max (pB B*B.b0) (pB B*B.b1)
    else max 0 (pD B)*((B.d : ℤ)-B.r) + max (pD B+pR B) ((pD B+pR B)*B.r) +
      max 0 (pB B*B.b1))

lemma end_max {A x y z : ℤ} (hl : x ≤ z) (hh : z ≤ y) : A*z ≤ max (A*x) (A*y) := by
  rcases le_total 0 A with h|h
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_left hh h)
  exact le_max_of_le_left (mul_le_mul_of_nonpos_left hl h)

lemma rates_of {B : Band} {a b : ℕ} (ha : a ≤ 10000) (hb0 : B.b0 ≤ b) (hb1 : b ≤ B.b1)
    (hd : B.r ≤ B.d) (hA : B.d * B.y.a ≤ 2100000000) (hD : B.d + B.y.d ≤ 279)
    (hR : B.r+B.y.r ≤ 65) (hj : B.y.r ≤ B.y.d) (hpp : maxPrice B ≤ extra B.r) :
    Rates (B.atBox a b) B.y := by
  refine ⟨hA,hD,hR,hj,?_⟩
  intro z hz hzr hr hrest he
  change fee z B.y B.sCap B.jCap ≤ baseBill z + extra B.r
  rw [add_comm (baseBill z),←sub_le_iff_le_add,fee_drop]
  apply le_trans _ hpp
  have hnn : 0 ≤ pA B := by
    unfold pA mix
    have hc : (B.jCap : ℤ) ≤ B.sCap := by unfold Band.jCap Band.sCap;omega
    have := sub_nonneg.mpr hc
    positivity
  simp only [Band.atBox,Box.le_iff] at hz hrest he
  have haa := mul_le_mul_of_nonneg_left (show (z.a : ℤ) ≤ 10000 by omega) hnn
  rw [maxPrice]
  split
  · next h =>
      specialize he h
      subst z
      dsimp only at *
      rw [h, Nat.cast_one,mul_one]
      have hm := end_max (A := pB B) (show (B.b0 : ℤ) ≤ b by omega) (show (b : ℤ) ≤ B.b1 by omega)
      linarith only [haa,hm]
  · have he1 : (z.d : ℤ)-z.r ≤ (B.d : ℤ)-B.r := by omega
    have h1 := mul_le_mul (le_max_right 0 (pD B)) he1
      (by omega) (le_max_left 0 (pD B))
    have h2 := end_max (A := pD B+pR B) (show (1 : ℤ) ≤ z.r by omega) (show (z.r : ℤ) ≤ B.r by omega)
    have h3 := end_max (A := pB B) (show (0 : ℤ) ≤ z.b by omega) (show (z.b : ℤ) ≤ B.b1 by omega)
    rw [mul_one] at h2
    rw [mul_zero] at h3
    linarith only [haa,h1,h2,h3]


end
end Koala7034
