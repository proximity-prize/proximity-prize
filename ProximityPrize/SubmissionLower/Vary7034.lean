import ProximityPrize.SubmissionLower.Rates7034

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


def Band.remainder (B : Band) := B.y - B.atBox 0 0

def space (x : Box) (k W : ℤ) : ℤ := W*R x - k*Dsum x + Jsum x
def scoreVec (x : Box) (s c : ℕ) (v : I → ℕ) :=
  ∑ j, (triRank (s-c*v j) x.d x.r x.r 0 : ℤ)

def biMargin (a0 b0 g₀ g₁ g₂ a b : ℤ) : ℤ :=
  g₀ - (a0+1-a)*(b0+1-b)*g₁ + (a0+b0+2-a-b)*g₂

lemma biMargin_sep (a0 b0 g₀ g₁ g₂ : ℤ) : Separated (biMargin a0 b0 g₀ g₁ g₂) := by
  unfold Separated LinearInt biMargin
  constructor <;> intros <;> ring

def margin (B : Band) (h l : ℤ) (v : I → ℕ) :=
  let W := plain B.s B.c l
  let z := B.remainder
  let y := B.y
  biMargin y.a y.b
    (mass y (131071-h) W - h*edge y*per y B.g - area y*scoreVec y B.s B.c v)
    (space z (131071-h) (W-l+2*h) - scoreVec z B.s (B.c+1) v)
    (h*dep z*per z ((B.g : ℤ)-(B.d+B.r : ℕ)))

lemma sum_taxO (x y : Box) (s c : ℕ) (v : I → ℕ) :
    (∑ j, taxO x y s c (v j)) =
      (area y : ℤ)*scoreVec y s c v - area (y-x)*scoreVec (y-x) s (c+1) v := by
  simp only [taxO,ov,scoreVec,sum_sub_distrib,mul_sum]

lemma margin_eq {B : Band} {a b : ℕ} (ha : a ≤ B.y.a) (hb : b ≤ B.y.b)
    (h l : ℤ) (v : I → ℕ) :
    margin B h l v a b =
      gain (B.atBox a b) B.y B.s B.c B.g h l - (∑ j, taxO (B.atBox a b) B.y B.s B.c (v j)) := by
  rw [sum_taxO]
  simp only [margin,Band.remainder,Band.atBox,biMargin,space,scoreVec,gain,mass,
    area,dep,edge,per,Dsum,R,Jsum,Box.sub_eq,Nat.cast_add,Nat.cast_one,Nat.cast_mul,
    Nat.cast_sub ha,Nat.cast_sub hb]
  ring

def Profits (B : Band) (h l : ℤ) (v : I → ℕ) (a b : ℕ) : Prop :=
  (∑ j, taxO (B.atBox a b) B.y B.s B.c (v j)) < gain (B.atBox a b) B.y B.s B.c B.g h l

lemma profits_interior {B : Band} {a b : ℕ} {v : I → ℕ} {h l : ℤ}
    (ha : a ≤ 10000) (hb : B.b0 ≤ b) (hb' : b ≤ B.b1)
    (hA : 10000 ≤ B.y.a) (hB : B.b1 ≤ B.y.b)
    (h0 : Profits B h l v 0 B.b0) (h1 : Profits B h l v 10000 B.b0)
    (h2 : Profits B h l v 0 B.b1) (h3 : Profits B h l v 10000 B.b1) : Profits B h l v a b := by
  have iff₀ (a b : ℕ) (u : a ≤ B.y.a) (w : b ≤ B.y.b) :
      Profits B h l v a b ↔ 1 ≤ margin B h l v a b := by
    rw [Profits,margin_eq u w];omega
  rw [iff₀ a b (by omega) (by omega)]
  have ht : Separated (margin B h l v) := biMargin_sep _ _ _ _ _
  refine ht.bound (a := ↑(0 : ℕ)) (b := ↑(10000 : ℕ)) (c := ↑B.b0) (d := ↑B.b1)
    (by omega) (by omega) (by omega) (by omega) ?_
  exact ⟨(iff₀ _ _ (by omega) (by omega)).mp h0,(iff₀ _ _ (by omega) (by omega)).mp h2,
      (iff₀ _ _ hA (by omega)).mp h1,(iff₀ _ _ hA (by omega)).mp h3⟩


end
end Koala7034
