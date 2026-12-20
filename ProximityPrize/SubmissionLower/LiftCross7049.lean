import ProximityPrize.SubmissionLower.LiftFee7049

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Koala7049.Lift

open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open Koala7000.Bezout3Cap (DimLE4 pointKer4)
open Koala7014.Bezout4Cap
open Koala7044.Five
open Koala7044.Seed
open scoped Classical BigOperators ENat

noncomputable section

local instance ringLiftCross7049 : CommRing Poly5 := inferInstance

open K1 (K)
open Koala7014.CascadePair (mixedDeg4_surf_indep sum_surfs_mixedDeg4_le_I4 minimalPrime_pair_dim2
  minimalPrime_surfCut_dim1)
open Koala7014.CascadePair.Surface (md md_add md_scale md_mono md_strip swap nn)
open Koala7000.StaticDiff (vertical_prime_count one_le_mixedDeg4_J0J0_of_vertical_surf
  algY_equation one_le_curveDeg4_J0_of_vertical one_le_curveDeg4_U_of_domZ)
variable {S : Ideal Poly4} {A B C : Class4} {D : ℕ}

variable {p q : Poly4} {x y : Class4} {T R : Finset (Ideal Poly4)}

def plain (x : Class4) := x.1.1 - x.1.2.2.1
def vertical (x : Class4) := x.1.2.2.1

def cross (x y : Class4) :=
  plain x * vertical y + vertical x * plain y

def axes (x : Class4) := addClass4
  (addClass4 (scaleClass4 (plain x) Y0Class4) (scaleClass4 (vertical x) J0Class4))
  (scaleClass4 x.2 UClass4)

lemma axes_ch (x : Class4) : Chamber4 (axes x).1 :=
  chamber4_add (chamber4_add (chamber4_scale chamber4_Y0 _) (chamber4_scale chamber4_J0 _))
    (chamber4_scale chamber4_U _)

lemma axes_le (hx : Chamber4 x.1) : leClass4 (axes x) x := by
  simp only [axes,vertical,plain,addClass4,addCap4,scaleClass4,scaleCap4,leClass4,leCap4,
    Y0Class4,J0Class4,UClass4,zeroCap4,Chamber4] at hx ⊢
  omega

lemma md_lower (hd : DimLE4 S 2) (hx : Chamber4 x.1) (hy : Chamber4 y.1) :
    plain y * md S x Y0Class4 + vertical y * md S x J0Class4 + y.2 * md S x UClass4 ≤
      md S x y := by
  refine le_trans ?_ (md_mono hd hx (axes_ch y) hy (axes_le hy))
  rw [axes,md_add hd hx (chamber4_add (chamber4_scale chamber4_Y0 _) (chamber4_scale chamber4_J0 _))
      (chamber4_scale chamber4_U _),
    md_add hd hx (chamber4_scale chamber4_Y0 _) (chamber4_scale chamber4_J0 _),
    md_scale hd hx chamber4_Y0,md_scale hd hx chamber4_J0,md_scale hd hx chamber4_U]

lemma cross_lower (hd : DimLE4 S 2) (hx : Chamber4 x.1) (hy : Chamber4 y.1) :
    (vertical x : ℚ) * vertical y * md S J0Class4 J0Class4 +
      cross x y * md S J0Class4 Y0Class4 + vertical x * (y.2 : ℚ) * md S J0Class4 UClass4 ≤
      md S x y := by
  have h1 := md_lower (x:=y) (y:=x) hd hy hx
  rw [swap S y x,swap S y Y0Class4,swap S y J0Class4] at h1
  have h2 := md_lower (x:=Y0Class4) hd chamber4_Y0 hy
  rw [swap S Y0Class4 J0Class4] at h2
  have h3 := md_lower (x:=J0Class4) hd chamber4_J0 hy
  have h2' : (vertical y : ℚ) * md S J0Class4 Y0Class4 ≤ md S Y0Class4 y := by
    apply le_trans _ h2
    have h00 := nn hd Y0Class4 Y0Class4
    have h0U := nn hd Y0Class4 UClass4
    exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have h0 := nn hd y UClass4
  unfold cross
  push_cast
  linarith only [h1,mul_le_mul_of_nonneg_left h2' (Nat.cast_nonneg (α:=ℚ) (plain x)),
    mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α:=ℚ) (vertical x)),
    mul_nonneg (Nat.cast_nonneg (α:=ℚ) x.2) h0]

def Carries (x y : Class4) (d : ℕ) : Prop :=
  10 ≤ vertical x * vertical y ∧ 198*d ≤ cross x y ∧ 10 ≤ vertical x * y.2

lemma Carries.covers (hd : DimLE4 S 2) (hx : Chamber4 x.1) (hy : Chamber4 y.1)
    (hc : Carries x y D) :
    10 * md S J0Class4 J0Class4 + 198 * D * md S J0Class4 Y0Class4 +
      10 * md S J0Class4 UClass4 ≤ md S x y := by
  refine le_trans ?_ (cross_lower hd hx hy)
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc.1) (nn hd _ _))
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc.2.1) (nn hd _ _)))
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc.2.2) (nn hd _ _))


end
end Koala7049.Lift
