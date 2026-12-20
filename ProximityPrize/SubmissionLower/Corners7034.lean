import ProximityPrize.SubmissionLower.Slope7034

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


def LinearInt (f : ℤ → ℤ) : Prop :=
  ∀ a b x, (b-a)*f x = (b-x)*f a + (x-a)*f b

def Separated (f : ℤ → ℤ → ℤ) : Prop :=
  (∀ y, LinearInt (fun x => f x y)) ∧ (∀ x, LinearInt (f x))

def Corners (P : ℤ → ℤ → Prop) (a b c d : ℤ) : Prop :=
  P a c ∧ P a d ∧ P b c ∧ P b d

lemma LinearInt.bound {f : ℤ → ℤ} (hf : LinearInt f) {a x b t : ℤ} (hl : a ≤ x) (hh : x ≤ b)
    (ha : t ≤ f a) (hb : t ≤ f b) : t ≤ f x := by
  by_cases h : a = b
  · rw [show x = a by omega];exact ha
  have hu := add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hh))
    (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hl))
  apply le_of_mul_le_mul_left _ (show 0 < b-a by omega)
  rw [hf]
  linarith only [hu]

lemma Separated.bound {f : ℤ → ℤ → ℤ} (hf : Separated f) {a b c d x y t : ℤ}
    (hx : a ≤ x) (hx' : x ≤ b) (hy : c ≤ y) (hy' : y ≤ d)
    (h : Corners (fun x y => t ≤ f x y) a b c d) : t ≤ f x y :=
  (hf.1 y).bound hx hx' ((hf.2 a).bound hy hy' h.1 h.2.1) ((hf.2 b).bound hy hy' h.2.2.1 h.2.2.2)

lemma Separated.above {f g : ℤ → ℤ → ℤ} (hf : Separated f) (hg : Separated g)
    {a b c d x y : ℤ} (hx : a ≤ x) (hx' : x ≤ b) (hy : c ≤ y) (hy' : y ≤ d)
    (h : Corners (fun x y => g x y < f x y) a b c d) : g x y < f x y := by
  have hh : Separated (fun x y => f x y - g x y) := by
    constructor
    · intro y a b z
      linarith only [hf.1 y a b z,hg.1 y a b z]
    intro x a b z
    linarith only [hf.2 x a b z,hg.2 x a b z]
  have h' : Corners (fun x y => 1 ≤ f x y - g x y) a b c d := by
    rcases h with ⟨h1,h2,h3,h4⟩
    exact ⟨by omega,by omega,by omega,by omega⟩
  have := hh.bound hx hx' hy hy' h'
  omega

lemma gain_sep (x y : Box) (s c g : ℕ) : Separated (gain x y s c g) := by
  unfold Separated LinearInt gain mass plain
  constructor <;> intros <;> ring

lemma normal_sep (w : SupportLine) : Separated (fun _ => plainCost w) := by
  unfold Separated LinearInt plainCost
  constructor <;> intros <;> ring

lemma high_sep (w : SupportLine) : Separated (richCost w) := by
  unfold Separated LinearInt richCost
  constructor <;> intros <;> ring

lemma low_sep (w : SupportLine) : Separated (fun _ => poorCost w) := by
  unfold Separated LinearInt poorCost
  constructor <;> intros <;> ring

lemma width_from (x y : Box) (s c g : ℕ) {h l hi : ℕ}
    (hh : 3323 ≤ h) (hl : l ≤ hi) (hxy : x ≤ y) (hg : dep y ≤ g)
    (hw : fitsWidth x y s c g 3323 hi) : fitsWidth x y s c g h l := by
  have h0 := dep_sub hxy
  have h1 : ((y-x).d : ℤ) + dep x ≤ (g : ℤ) := by unfold dep at *;omega
  have h2 : ((y-x).d : ℤ) ≤ 2*((g : ℤ)-dep x) := by omega
  unfold fitsWidth plain at hw ⊢
  have h3 : (3323 : ℤ) ≤ h := by omega
  have h4 : (l : ℤ) ≤ hi := by omega
  linarith only [hw,h4,mul_le_mul_of_nonneg_left h4 (Int.natCast_nonneg c),
    mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr h3)]


end
end Koala7034
