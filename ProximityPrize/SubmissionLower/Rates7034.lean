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
def Band.sCap (B : Band) := B.d + B.y.d + 1
def Band.jCap (B : Band) := B.r + B.y.r + 1

def pD (B : Band) : ℤ := 10*(zht B.y+B.y.r) + 89*zht B.y*B.jCap - 23500000000000000
def pR (B : Band) : ℤ :=
  10*((B.y.d : ℤ)-B.y.r)+89*zht B.y*((B.sCap : ℤ)-B.jCap) - 85000000000000000
def pA (B : Band) : ℤ := 10*(B.y.d+1 : ℤ) + 89*mix B.y B.sCap B.jCap
def pB (B : Band) : ℤ := 2130706433*pA B - 3100000000000000

lemma fee_drop (B : Band) (z : Box) :
    fee z B.y B.sCap B.jCap - baseBill z =
      pD B * z.d + pR B * z.r + pA B * z.a + pB B * z.b := by
  simp only [pB,pA,pR,pD,baseBill,tariff,fee,zht,mix]
  ring

def maxPrice (B : Band) : ℤ :=
  pA B*10000 + (if B.r = 1 then pD B*B.d + pR B + max (pB B*B.b0) (pB B*B.b1)
    else if B.r = 2 ∧ 4 ≤ B.d then
      let pd := max 0 (pD B)
      let r1 := pD B + pR B
      max (max (pd*((B.d : ℤ)-2) + r1*2 - 250000000000000000)
               (pd*((B.d : ℤ)-2) + r1 - 70000000000000000))
          (max (pd*((B.d : ℤ)-3) + r1 - 40000000000000000)
               (pd*((B.d : ℤ)-4) + r1)) + max 0 (pB B*B.b1)
    else max 0 (pD B)*((B.d : ℤ)-B.r) + max (pD B+pR B) ((pD B+pR B)*B.r) +
      max 0 (pB B*B.b1))

lemma end_max {A x y z : ℤ} (hl : x ≤ z) (hh : z ≤ y) : A*z ≤ max (A*x) (A*y) := by
  rcases le_total 0 A with h|h
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_left hh h)
  exact le_max_of_le_left (mul_le_mul_of_nonpos_left hl h)

lemma rates_of {B : Band} {a b : ℕ} (ha : a ≤ 10000) (hb0 : B.b0 ≤ b) (hb1 : b ≤ B.b1)
    (hd : B.r ≤ B.d) (hA : B.y.a ≤ 46000000) (hD : B.d + B.y.d ≤ 299)
    (hR : B.r+B.y.r ≤ 65) (hj : B.y.r ≤ B.y.d) (hpp : maxPrice B ≤ extra B.d B.r) :
    Rates (B.atBox a b) B.y := by
  refine ⟨hA,hD,hR,hj,?_⟩
  intro z hz hzr hr hrest he
  change fee z B.y B.sCap B.jCap ≤ baseBill z + (premium B.d B.r - premium (B.d - z.d) (B.r - z.r))
  rw [add_comm (baseBill z),←sub_le_iff_le_add,fee_drop]
  have hnn : 0 ≤ pA B := by
    unfold pA mix
    have hc : (B.jCap : ℤ) ≤ B.sCap := by unfold Band.jCap Band.sCap;omega
    have := sub_nonneg.mpr hc
    positivity
  simp only [Band.atBox,Box.le_iff] at hz hrest he
  have haa := mul_le_mul_of_nonneg_left (show (z.a : ℤ) ≤ 10000 by omega) hnn
  by_cases h1r : B.r = 1
  · specialize he h1r
    subst z
    dsimp only at *
    have hpr : extra B.d B.r = premium B.d B.r - premium (B.d - B.d) (B.r - B.r) := by
      rw [Nat.sub_self, Nat.sub_self, h1r]; unfold premium extra; simp
    rw [← hpr]
    apply le_trans _ hpp
    rw [maxPrice, ite_eq_left h1r, h1r, Nat.cast_one, mul_one]
    have hm := end_max (A := pB B) (show (B.b0 : ℤ) ≤ b by omega) (show (b : ℤ) ≤ B.b1 by omega)
    linarith only [haa, hm]
  · by_cases h2r : B.r = 2 ∧ 4 ≤ B.d
    · rcases h2r with ⟨hr2, hd4⟩
      have h3 := end_max (A := pB B) (show (0 : ℤ) ≤ z.b by omega) (show (z.b : ℤ) ≤ B.b1 by omega)
      rw [mul_zero] at h3
      let c1 : ℤ := max 0 (pD B)*((B.d : ℤ)-2) + (pD B+pR B)*2 - 250000000000000000
      let c2 : ℤ := max 0 (pD B)*((B.d : ℤ)-2) + (pD B+pR B) - 70000000000000000
      let c3 : ℤ := max 0 (pD B)*((B.d : ℤ)-3) + (pD B+pR B) - 40000000000000000
      let c4 : ℤ := max 0 (pD B)*((B.d : ℤ)-4) + (pD B+pR B)
      have hm_eq : maxPrice B = pA B*10000 + (max (max c1 c2) (max c3 c4) + max 0 (pB B*B.b1)) := by
        rw [maxPrice, ite_eq_right h1r, ite_eq_left ⟨hr2, hd4⟩]
      have hex2 : extra B.d B.r = 135000000000000000 := by unfold extra; simp [hr2]
      have hpr2 : premium B.d B.r = 385000000000000000 := by unfold premium; simp [hr2]
      rw [hm_eq, hex2] at hpp
      have hzr12 : z.r = 2 ∨ (z.r = 1 ∧ z.d = B.d - 1) ∨ (z.r = 1 ∧ z.d = B.d - 2) ∨ (z.r = 1 ∧ z.d ≤ B.d - 3) := by omega
      rcases hzr12 with hzr2 | ⟨hzr1, hzd1⟩ | ⟨hzr1, hzd2⟩ | ⟨hzr1, hzd3⟩
      · have hrem : premium (B.d - z.d) (B.r - z.r) = 0 := by rw [hr2, hzr2]; unfold premium; simp
        have hpd := mul_le_mul (le_max_right 0 (pD B)) (show (z.d : ℤ) - 2 ≤ (B.d : ℤ) - 2 by omega)
          (by omega) (le_max_left 0 (pD B))
        have hmax : c1 ≤ max (max c1 c2) (max c3 c4) := le_trans (le_max_left c1 c2) (le_max_left _ _)
        rw [hpr2, hrem, hzr2, Nat.cast_ofNat]
        linarith only [haa, h3, hpd, hmax, hpp]
      · have hrem : premium (B.d - z.d) (B.r - z.r) = 180000000000000000 := by
          have hsub1 : B.d - z.d = 1 := by omega
          have hsub2 : B.r - z.r = 1 := by omega
          rw [hsub1, hsub2]; unfold premium; simp
        have hpd := mul_le_mul (le_max_right 0 (pD B)) (show (z.d : ℤ) - 1 ≤ (B.d : ℤ) - 2 by omega)
          (by omega) (le_max_left 0 (pD B))
        have hmax : c2 ≤ max (max c1 c2) (max c3 c4) := le_trans (le_max_right c1 c2) (le_max_left _ _)
        rw [hpr2, hrem, hzr1, Nat.cast_one]
        linarith only [haa, h3, hpd, hmax, hpp]
      · have hrem : premium (B.d - z.d) (B.r - z.r) = 210000000000000000 := by
          have hsub1 : B.d - z.d = 2 := by omega
          have hsub2 : B.r - z.r = 1 := by omega
          rw [hsub1, hsub2]; unfold premium; simp
        have hpd := mul_le_mul (le_max_right 0 (pD B)) (show (z.d : ℤ) - 1 ≤ (B.d : ℤ) - 3 by omega)
          (by omega) (le_max_left 0 (pD B))
        have hmax : c3 ≤ max (max c1 c2) (max c3 c4) := le_trans (le_max_left c3 c4) (le_max_right _ _)
        rw [hpr2, hrem, hzr1, Nat.cast_one]
        linarith only [haa, h3, hpd, hmax, hpp]
      · have hrem : premium (B.d - z.d) (B.r - z.r) ≤ 250000000000000000 := by
          have hsub2 : B.r - z.r = 1 := by omega
          rw [hsub2]; unfold premium; split_ifs <;> omega
        have hpd := mul_le_mul (le_max_right 0 (pD B)) (show (z.d : ℤ) - 1 ≤ (B.d : ℤ) - 4 by omega)
          (by omega) (le_max_left 0 (pD B))
        have hmax : c4 ≤ max (max c1 c2) (max c3 c4) := le_trans (le_max_right c3 c4) (le_max_right _ _)
        rw [hpr2, hzr1, Nat.cast_one]
        rw [hzr1] at hrem
        linarith only [haa, h3, hpd, hmax, hpp, hrem]
    · have hgap : extra B.d B.r ≤ premium B.d B.r - premium (B.d - z.d) (B.r - z.r) := by
        unfold premium extra; split_ifs <;> omega
      apply le_trans _ (le_trans hpp hgap)
      rw [maxPrice, ite_eq_right h1r, ite_eq_right h2r]
      have he1 : (z.d : ℤ)-z.r ≤ (B.d : ℤ)-B.r := by omega
      have h1 := mul_le_mul (le_max_right 0 (pD B)) he1
        (by omega) (le_max_left 0 (pD B))
      have h2 := end_max (A := pD B+pR B) (show (1 : ℤ) ≤ z.r by omega) (show (z.r : ℤ) ≤ B.r by omega)
      have h3 := end_max (A := pB B) (show (0 : ℤ) ≤ z.b by omega) (show (z.b : ℤ) ≤ B.b1 by omega)
      rw [mul_one] at h2
      rw [mul_zero] at h3
      linarith only [haa,h1,h2,h3]


end
end Koala7034
