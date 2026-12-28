-- Pure-Nat kernel evaluators over iwantaname21's 71.12 submission be9d010b
-- (commit 31573dfd5); all mathematical definitions and exported theorems preserved.
import ProximityPrize.SubmissionLower.BevelMoment
import ProximityPrize.SubmissionLower.BevelPile
import ProximityPrize.SubmissionLower.BevelLoose
import ProximityPrize.SubmissionLower.DoubleMomentCount
import ProximityPrize.SubmissionLower.DoubleMomentDegree
import ProximityPrize.SubmissionLower.DoubleMomentDepth
import ProximityPrize.SubmissionLower.DoubleMomentPoles
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section BevelLedger
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


open Biv Banner
variable {Y₀ : ℕ}

theorem edge_area (hp : w≤2*p+1) (hz : w≤z) (a : ℕ) :
    Hinge.pool a w z p = Contact.entries a w w := by
  rw [wide_pool hp,wide_entries hz]

theorem poles_full (ha : w≤a) (hp : w≤2*p+1) (hz : w≤z) :
    DoubleCut.poles a w z p = poleBox a w := by
  let D₀ := (Polynomial.X : Polynomial ℚ)
  have hd : D₀.natDegree=1 := Polynomial.natDegree_X
  have hd' : 0<D₀.natDegree := hd.symm ▸ Nat.zero_lt_one
  have h₀ := DoubleCut.exact_rank hd' (show a≤a from le_rfl) le_rfl w z p
  have h₁ := Banner.full_rank hd' ha (show a≤a from le_rfl) le_rfl
  have he : DoubleCut.cell ℚ a w z p=box ℚ a w w := by
    rw [DoubleCut.cell,edge_area hp hz];rfl
  have hr : DoubleCut.poleImg D₀ a a w z p a=Banner.poleImage D₀ a a w a := by
    rw [DoubleCut.poleImg,DoubleCut.shelf,he];rfl
  rw [hr,DoubleCut.degree,DoubleCut.depth,DoubleCut.count,edge_area hp hz,hd] at h₀
  rw [degBox,derBox,sizeBox,hd] at h₁
  omega

inductive Model (a w z p : ℕ) : Prop
  | plain (ha : w≤a) (hp : w≤2*p+1) (hz : w≤z)
  | cropped (hp : w≤2*p+1) (hf : Clipped.Fits a w z)
  | both (hp : 2*p≤w) (hk : (3*z≤w ∧ z+2≤p ∧ 2*w≤5*p+4)) (hw : w≤2*p+z) (hf : Clipped.Fits a w z)

private theorem cond_ble_eq {α : Type} (x y : ℕ) (t f : α) :
    cond (Nat.ble x y) t f = if x ≤ y then t else f := by
  by_cases h : x ≤ y
  · rw [if_pos h, Nat.ble_eq.mpr h, cond_true]
  · rw [if_neg h]
    have hf : Nat.ble x y = false := by
      cases hb : Nat.ble x y
      · rfl
      · exact absurd (Nat.ble_eq.mp hb) h
    rw [hf, cond_false]

def baseCount (a w z p : ℕ) :=
  cond (Nat.ble w (2*p+1))
    (cond (Nat.ble w z) (massFast a w) (Clipped.massC a w z))
    (DoubleCut.fastCountNat a w z p)

theorem baseCount_eq (h : Model a w z p) : baseCount a w z p = DoubleCut.count a w z p := by
  unfold baseCount
  rw [cond_ble_eq, cond_ble_eq]
  cases h with
  | plain ha hp hz =>
    rw [if_pos hp,if_pos hz]
    rw [DoubleCut.count,edge_area hp hz,←mass_fast ha];rfl
  | cropped hp hf =>
    have := hf.deep
    rw [if_pos hp,if_neg (by omega : ¬w≤z),←hf.massC,←DoubleCut.core_count,
      DoubleCut.count,DoubleCut.count,Hinge.pool_full,wide_pool hp]
  | both hp hk hw hf =>
    by_cases he : w≤2*p+1
    · have : p=w/2 := by omega
      subst p
      have := hf.deep
      rw [if_pos he,if_neg (by omega : ¬w≤z),DoubleCut.core_count,hf.massC]
    rw [if_neg he,DoubleCut.fastCountNat_eq (by omega) hk hw hf]

def baseDegree (a w z p : ℕ) :=
  cond (Nat.ble w (2*p+1))
    (cond (Nat.ble w z) (degFast a w) (Clipped.fullC a w z))
    (DoubleCut.fastDegreeNat a w z p)

theorem baseDegree_eq (h : Model a w z p) : baseDegree a w z p = DoubleCut.degree a w z p := by
  unfold baseDegree
  rw [cond_ble_eq, cond_ble_eq]
  cases h with
  | plain ha hp hz =>
    rw [if_pos hp,if_pos hz]
    rw [DoubleCut.degree,edge_area hp hz,←deg_fast ha];rfl
  | cropped hp hf =>
    have := hf.deep
    rw [if_pos hp,if_neg (by omega : ¬w≤z),←hf.fullC,←DoubleCut.core_degree,
      DoubleCut.degree,DoubleCut.degree,Hinge.pool_full,wide_pool hp]
  | both hp hk hw hf =>
    by_cases he : w≤2*p+1
    · have : p=w/2 := by omega
      subst p
      have := hf.deep
      rw [if_pos he,if_neg (by omega : ¬w≤z),DoubleCut.core_degree,hf.fullC]
    rw [if_neg he,DoubleCut.fastDegreeNat_eq (by omega) hk hw hf]

def baseDepth (a w z p : ℕ) :=
  cond (Nat.ble w (2*p+1))
    (cond (Nat.ble w z) (derFast a w) (Clipped.partC a w z))
    (DoubleCut.fastDepthNat a w z p)

theorem baseDepth_eq (h : Model a w z p) : baseDepth a w z p = DoubleCut.depth a w z p := by
  unfold baseDepth
  rw [cond_ble_eq, cond_ble_eq]
  cases h with
  | plain ha hp hz =>
    rw [if_pos hp,if_pos hz]
    rw [DoubleCut.depth,edge_area hp hz,←der_fast ha];rfl
  | cropped hp hf =>
    have := hf.deep
    rw [if_pos hp,if_neg (by omega : ¬w≤z),←hf.partC,←DoubleCut.core_depth,
      DoubleCut.depth,DoubleCut.depth,Hinge.pool_full,wide_pool hp]
  | both hp hk hw hf =>
    by_cases he : w≤2*p+1
    · have : p=w/2 := by omega
      subst p
      have := hf.deep
      rw [if_pos he,if_neg (by omega : ¬w≤z),DoubleCut.core_depth,hf.partC]
    rw [if_neg he,DoubleCut.fastDepthNat_eq (by omega) hk hw hf]

def basePoles (a w z p : ℕ) :=
  cond (Nat.ble w (2*p+1))
    (cond (Nat.ble w z) (poleFast a w) (Clipped.extraC a w z))
    (DoubleCut.fastPolesNat a w z p)

theorem basePoles_eq (h : Model a w z p) : basePoles a w z p = DoubleCut.poles a w z p := by
  unfold basePoles
  rw [cond_ble_eq, cond_ble_eq]
  cases h with
  | plain ha hp hz =>
    rw [if_pos hp,if_pos hz]
    rw [poles_full ha hp hz,pole_fast ha]
  | cropped hp hf =>
    have := hf.deep
    rw [if_pos hp,if_neg (by omega : ¬w≤z),←hf.extraC,←DoubleCut.core_poles hf,
      DoubleCut.poles,DoubleCut.poles,Hinge.pool_full,wide_pool hp]
  | both hp hk hw hf =>
    by_cases he : w≤2*p+1
    · have : p=w/2 := by omega
      subst p
      have := hf.deep
      rw [if_pos he,if_neg (by omega : ¬w≤z),DoubleCut.core_poles hf,hf.extraC]
    rw [if_neg he,DoubleCut.fastPolesNat_eq (by omega) hk hw hf]


end Aster71.Bevel
end
end
end BevelLedger

section BevelActual
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


variable {Y₀ : ℕ}

theorem tiles_eq (a w z p L : ℕ) :
    tiles a w z p L = tiles a w z p (a+w-(a+w-L)) := by
  ext x
  rw [tile,tile,ord_eq]
  omega

theorem first_eq (x : Shape) : x.degree-(x 1+x 2+x 3) = x 0 := by
  rw [deg_eq]
  omega

def valueCount (a w z p L : ℕ) :=
  baseCount a w z p - fastRowsC (a+w-L)

theorem valueCount_eq (hf : Fit a w z p (a+w-L)) (hm : Model a w z p) :
    valueCount a w z p L = count a w z p L := by
  have he := loss_eq hf (item 1 0 0 0)
  simp only [item,zero_mul,zero_add,one_mul,add_zero,first_eq,sum_const,smul_eq_mul,mul_one] at he
  rw [valueCount,fastRowsC_eq a w,baseCount_eq hm,fastRows_eq hf.tall hf.narrow,DoubleCut.count,count,tiles_eq a w z p L]
  conv at he =>
    rhs
    arg 2
    change sumRows a w (a+w-L) (item 1 0 0 0)
  omega

def valueDegree (a w z p L : ℕ) :=
  baseDegree a w z p - fastRowsDeg a (a+w-L)

theorem valueDegree_eq (hf : Fit a w z p (a+w-L)) (hm : Model a w z p) :
    valueDegree a w z p L = degree a w z p L := by
  have he := loss_eq hf (item 0 1 0 0)
  simp only [item,zero_mul,zero_add,one_mul,add_zero,first_eq,sum_const,smul_eq_mul,mul_one] at he
  rw [valueDegree,fastRowsDeg_eq a w,baseDegree_eq hm,fastRows_eq hf.tall hf.narrow,DoubleCut.degree,degree,tiles_eq a w z p L]
  conv at he =>
    rhs
    arg 2
    change sumRows a w (a+w-L) (item 0 1 0 0)
  omega

def valueDepth (a w z p L : ℕ) :=
  baseDepth a w z p - fastRowsDep w (a+w-L)

theorem valueDepth_eq (hf : Fit a w z p (a+w-L)) (hm : Model a w z p) :
    valueDepth a w z p L = depth a w z p L := by
  have he := loss_eq hf (item 0 0 1 0)
  simp only [item,zero_mul,zero_add,one_mul,add_zero,first_eq,sum_const,smul_eq_mul,mul_one] at he
  rw [valueDepth,fastRowsDep_eq a w,baseDepth_eq hm,fastRows_eq hf.tall hf.narrow,DoubleCut.depth,depth,tiles_eq a w z p L]
  conv at he =>
    rhs
    arg 2
    change sumRows a w (a+w-L) (item 0 0 1 0)
  omega

def valuePoles (a w z p L : ℕ) :=
  basePoles a w z p - fastRowsPol a w (a+w-L)

theorem valuePoles_eq (hf : Fit a w z p (a+w-L)) (hm : Model a w z p) :
    valuePoles a w z p L = poles a w z p L := by
  have he := loss_eq hf (item 0 0 0 1)
  simp only [item,zero_mul,zero_add,one_mul,add_zero,first_eq,sum_const,smul_eq_mul,mul_one] at he
  rw [valuePoles,fastRowsPol_eq a w,basePoles_eq hm,fastRows_eq hf.tall hf.narrow,DoubleCut.poles,poles,tiles_eq a w z p L]
  conv at he =>
    rhs
    arg 2
    change sumRows a w (a+w-L) (item 0 0 0 1)
  omega


end Aster71.Bevel
end
end
end BevelActual
