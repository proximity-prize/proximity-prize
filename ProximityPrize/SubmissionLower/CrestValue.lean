import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import ProximityPrize.SubmissionLower.LensJets

set_option linter.all false
set_option Elab.async false

section UnitCrestValue
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 19000
noncomputable section
namespace Aster71.Swell.Lens
open Finset Polynomial
open scoped Classical
variable {k : Type} [Field k] {a b d e f h i j l m n p q r s t u v w z : ℕ}
  {F G : Polynomial (Polynomial k)} {α β : k}
namespace Crest

local notation "RR" => Polynomial k
local notation "YY" => Polynomial (Polynomial k)

theorem swap_coeff (F : YY) (i j : ℕ) :
    ((Bivariate.swap F).coeff i).coeff j = (F.coeff j).coeff i := by
  induction F using Polynomial.induction_on' with
  | add G H hg hh => simp only [map_add,coeff_add,hg,hh]
  | monomial n c =>
    induction c using Polynomial.induction_on' with
    | add f g hf hg => simp only [map_add,coeff_add,hf,hg]
    | monomial m x =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases h : i=m <;> by_cases he : j=n <;> simp [coeff_monomial,h,he,eq_comm]

def weigh (n : ℕ) (F : YY) := F.comp (Polynomial.X * Polynomial.C (Polynomial.X^n))

theorem weigh_coeff (n : ℕ) (F : YY) (i : ℕ) :
    (weigh n F).coeff i = F.coeff i * Polynomial.X^(n*i) := by
  induction F using Polynomial.induction_on' with
  | add f g hf hg => simp only [weigh, add_comp, coeff_add, add_mul] at *;rw [hf,hg]
  | monomial j c =>
    rw [weigh, ← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,mul_pow,← C_pow,
      mul_comm (Polynomial.X^j),← mul_assoc,← map_mul,C_mul_X_pow_eq_monomial,C_mul_X_pow_eq_monomial,
      coeff_monomial,coeff_monomial,← pow_mul]
    by_cases h : j=i <;> simp [h,Finsupp.single_apply]

theorem weigh_mul (n : ℕ) (F G : YY) : weigh n (F*G) = weigh n F * weigh n G :=
  by rw [weigh, weigh, weigh, mul_comp]

theorem weigh_ne (hf : F ≠ 0) (n : ℕ) : Bivariate.swap (weigh n F) ≠ 0 := by
  rw [ne_eq, map_eq_zero_iff _ (Bivariate.swap : YY ≃ₐ[k] YY).injective]
  intro hz
  apply hf
  apply Polynomial.ext
  intro i
  have he := weigh_coeff n F i
  rw [hz,coeff_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_right (pow_ne_zero _ X_ne_zero)

def height (d : ℕ) (F : YY) := (Bivariate.swap (weigh d F)).natDegree

theorem height_mul (hf : F ≠ 0) (hg : G ≠ 0) (d : ℕ) :
    height d (F*G) = height d F + height d G := by
  rw [height,weigh_mul,map_mul,natDegree_mul (weigh_ne hf _) (weigh_ne hg _)]
  rfl

theorem height_iff : height d F ≤ h ↔
    ∀ i, F.coeff i ≠ 0 → (F.coeff i).natDegree + d*i ≤ h := by
  rw [height,natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro hn i hi
    have hu := mul_ne_zero hi (pow_ne_zero (d*i) X_ne_zero)
    rw [← weigh_coeff] at hu
    have h₀ := leadingCoeff_ne_zero.mpr hu
    rw [← coeff_natDegree,← swap_coeff] at h₀
    have hm : ((weigh d F).coeff i).natDegree ≤ h := le_of_not_gt fun he =>
      h₀ (by rw [hn _ he,coeff_zero])
    rwa [weigh_coeff,natDegree_mul hi (pow_ne_zero _ X_ne_zero),natDegree_X_pow] at hm
  intro hn j hj
  apply Polynomial.ext
  intro i
  rw [swap_coeff,weigh_coeff,coeff_zero]
  by_cases hv : F.coeff i = 0
  · rw [hv,zero_mul,coeff_zero]
  apply coeff_eq_zero_of_natDegree_lt
  rw [natDegree_mul hv (pow_ne_zero _ X_ne_zero),natDegree_X_pow]
  exact (hn i hv).trans_lt hj

def rescaleAt (α : k) : RR →+* RR :=
  (Polynomial.expand k 4).toRingHom.comp (taylorAlgHom α).toRingHom

theorem resc_inj (α : k) : Function.Injective (rescaleAt α) :=
  (expand_injective (by decide : 0 < 4)).comp (taylor_injective α)

theorem resc_order {P : RR} (hp : P ≠ 0) :
    (rescaleAt α P).natTrailingDegree = 4 * rootMultiplicity α P := by
  rw [rootMultiplicity_eq_natTrailingDegree,← taylor_apply]
  have h : taylor α P ≠ 0 := mt (taylor_eq_zero _ _).mp hp
  change (Polynomial.expand k 4 (taylor α P)).natTrailingDegree = _
  apply le_antisymm
  · apply natTrailingDegree_le_of_ne_zero
    rw [coeff_expand_mul' (by decide : 0 < 4)]
    exact coeff_natTrailingDegree_ne_zero.mpr h
  apply le_natTrailingDegree ((expand_ne_zero (by decide : 0 < 4)).mpr h)
  intro j hj
  rw [coeff_expand (by decide : 0 < 4)]
  split
  · apply coeff_eq_zero_of_lt_natTrailingDegree
    omega
  rfl

def mark (α : k) (F : YY) :=
  Bivariate.swap (weigh 3 (F.map (rescaleAt α)))

theorem mark_ne (hf : F ≠ 0) : mark α F ≠ 0 :=
  weigh_ne ((Polynomial.map_ne_zero_iff (resc_inj α)).mpr hf) 3

def weightAt (α : k) (F : YY) := (mark α F).natTrailingDegree
def order (α β : k) (F : YY) := weightAt α (taylor (Polynomial.C β) F)

theorem order_mul (hf : F ≠ 0) (hg : G ≠ 0) :
    order α β (F*G) = order α β F + order α β G := by
  unfold order weightAt
  rw [taylor_mul, show ∀ A B : YY, mark α (A*B) = mark α A * mark α B from
    fun A B => by simp only [mark,Polynomial.map_mul,weigh_mul,map_mul]]
  exact natTrailingDegree_mul (mark_ne (mt (taylor_eq_zero _ _).mp hf))
    (mark_ne (mt (taylor_eq_zero _ _).mp hg))

theorem mark_coeff (α : k) (F : YY) (i j : ℕ) :
    ((mark α F).coeff i).coeff j =
      (rescaleAt α (F.coeff j) * Polynomial.X^(3*j)).coeff i := by
  rw [mark, swap_coeff, weigh_coeff,coeff_map]

theorem weightAt_iff (hf : F ≠ 0) : v ≤ weightAt α F ↔
    ∀ j, F.coeff j ≠ 0 → v ≤ 4 * rootMultiplicity α (F.coeff j) + 3*j := by
  have hh (j : ℕ) (hj : F.coeff j ≠ 0) := (map_ne_zero_iff _ (resc_inj α)).mpr hj
  have q (j : ℕ) (hj : F.coeff j ≠ 0) :
      (rescaleAt α (F.coeff j) * Polynomial.X^(3*j)).natTrailingDegree =
        4 * rootMultiplicity α (F.coeff j) + 3*j := by
    rw [natTrailingDegree_mul (hh j hj) (pow_ne_zero _ X_ne_zero),resc_order hj,
      natTrailingDegree_X_pow]
  constructor
  · intro hm j hj
    rw [← q j hj]
    apply hm.trans
    have hu := coeff_natTrailingDegree_ne_zero.mpr
      (mul_ne_zero (hh j hj) (pow_ne_zero (3*j) Polynomial.X_ne_zero))
    rw [← mark_coeff] at hu
    exact natTrailingDegree_le_of_ne_zero fun ht => hu (by rw [ht,coeff_zero])
  intro hm
  apply le_natTrailingDegree (mark_ne hf)
  intro i hi
  apply Polynomial.ext
  intro j
  rw [mark_coeff,coeff_zero]
  by_cases hj : F.coeff j = 0
  · rw [hj,map_zero,zero_mul,coeff_zero]
  apply coeff_eq_zero_of_lt_natTrailingDegree
  rw [q j hj]
  exact hi.trans_le (hm j hj)

def polar (r : ℕ) (F : YY) : YY :=
  ((r+1 : ℕ) : YY) * F - derivative F * Polynomial.X

theorem polar_coeff (r : ℕ) (F : YY) (i : ℕ) :
    (polar r F).coeff i = ((↑(r+1 : ℕ) : RR) - i) * F.coeff i := by
  rw [polar, coeff_sub,coeff_natCast_mul]
  cases i with
  | zero => simp
  | succ i =>
    rw [coeff_mul_X,coeff_derivative]
    push_cast
    ring

theorem deg_polar (hn : F.natDegree = r+1) : (polar r F).natDegree ≤ r := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [polar_coeff]
  by_cases h : i=r+1
  · rw [h,sub_self,zero_mul]
  rw [coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < i), mul_zero]

theorem deg_der (hn : F.natDegree = r+1) : (derivative F).natDegree ≤ r := by
  have hh := natDegree_derivative_lt (by omega : F.natDegree ≠ 0)
  omega

theorem polar_free {P Q : YY} (hf : Irreducible F) (hn : F.natDegree = r+1)
    (hc : ((r+1 : ℕ) : RR) ≠ 0) (hp : P.natDegree < r) (hq : Q.natDegree < r)
    (h : P * derivative F + Q * polar r F = 0) : P = 0 ∧ Q = 0 := by
  have hd : derivative F ≠ 0 := by
    intro hz
    have hi := congrArg (fun G : YY => G.coeff r) hz
    rw [coeff_derivative,coeff_zero, ← Nat.cast_succ,← hn,coeff_natDegree] at hi
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hf.ne_zero) hc hi
  have hx : F ∣ (P - Q * Polynomial.X) * derivative F := by
    use -Q * ((r+1 : ℕ) : YY)
    rw [polar] at h
    linear_combination h
  have hx' : F ∣ P - Q * Polynomial.X := (hf.prime.dvd_or_dvd hx).resolve_right (fun hs =>
    (not_lt.mpr (natDegree_le_of_dvd hs hd)) (natDegree_derivative_lt (by omega)))
  have he : P - Q * Polynomial.X = 0 := by
    by_contra ht
    have hj := (natDegree_le_of_dvd hx' ht).trans (natDegree_sub_le _ _)
    have hl := natDegree_mul_le (p := Q) (q := Polynomial.X)
    rw [natDegree_X] at hl
    omega
  have hd' : ((r+1 : ℕ) : YY) ≠ 0 := by
    rw [← map_natCast (Polynomial.C : RR →+* YY)]
    exact Polynomial.C_ne_zero.mpr hc
  rw [sub_eq_zero.mp he,polar] at h
  have hk : Q * (((r+1 : ℕ) : YY) * F) = 0 := by linear_combination h
  have hj := (mul_eq_zero.mp hk).resolve_right (mul_ne_zero hd' hf.ne_zero)
  exact ⟨by rw [sub_eq_zero.mp he,hj,zero_mul],hj⟩

def pack (c : Fin r → RR) : YY :=
  ∑ i, Polynomial.C (c i) * Polynomial.X^(i : ℕ)

theorem pack_coeff (c : Fin r → RR) (j : ℕ) :
    (pack c).coeff j = if h : j < r then c ⟨j,h⟩ else 0 := by
  simp only [pack,finsetSum_coeff, C_mul_X_pow_eq_monomial, coeff_monomial, Finsupp.single_apply]
  split
  next h =>
    rw [Finset.sum_eq_single (⟨j,h⟩ : Fin r)]
    · simp
    · intro i _ hi
      rw [if_neg (by exact fun he => hi (Fin.ext he))]
    simp
  next h =>
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg (by omega)]

theorem pack_deg (hr : 0 < r) (c : Fin r → RR) : (pack c).natDegree < r := by
  have hh : (pack c).natDegree ≤ r-1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [pack_coeff,dif_neg (by omega)]
  omega

theorem unpack (hf : F.natDegree < r) : pack (fun i : Fin r => F.coeff i) = F := by
  apply Polynomial.ext
  intro i
  rw [pack_coeff]
  split
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm


def base (r : ℕ) (i : Fin (r+r)) (F : YY) :=
  if i.val < r then derivative F else polar r F

def shift (r : ℕ) (i : Fin (r+r)) :=
  if i.val < r then i.val else i.val - r

def pol (r : ℕ) (i : Fin (r+r)) (F : YY) :=
  base r i F * Polynomial.X^(shift r i)

def disc (r : ℕ) (F : YY) : Matrix (Fin (r+r)) (Fin (r+r)) RR :=
  fun i j => (pol r i F).coeff j

theorem pol_deg (hn : F.natDegree = r+1) (i : Fin (r+r)) :
    (pol r i F).natDegree < r+r := by
  unfold pol
  refine lt_of_le_of_lt natDegree_mul_le ?_
  rw [natDegree_X_pow]
  unfold base shift
  have hh := deg_der hn
  have hu := deg_polar hn
  split <;> omega

theorem combo (c : Fin (r+r) → RR) (F : YY) (j : Fin (r+r)) :
    ∑ i, c i * disc r F i j =
      (pack (fun i : Fin r => c (i.castAdd r)) * derivative F +
       pack (fun i : Fin r => c (i.natAdd r)) * polar r F).coeff j := by
  rw [Fin.sum_univ_add,coeff_add]
  simp only [disc,pol,base,shift,Fin.val_castAdd,Fin.val_natAdd,Fin.isLt,ite_true,
    not_lt.mpr (Nat.le_add_right _ _),ite_false,Nat.add_sub_cancel_left,pack,
    Finset.sum_mul,finsetSum_coeff,mul_assoc,coeff_C_mul]
  simp only [mul_comm (Polynomial.X ^ _) (derivative F), mul_comm (Polynomial.X ^ _) (polar r F)]

theorem disc_ne (hr : 0 < r) (hf : Irreducible F) (hn : F.natDegree = r+1)
    (hc : ((r+1 : ℕ) : RR) ≠ 0) : (disc r F).det ≠ 0 := by
  rw [← Matrix.nonsingular_iff_det_ne_zero,← Matrix.linearIndependent_row_iff,
    Fintype.linearIndependent_iff]
  intro c he i
  have hl := pack_deg hr (fun i : Fin r => c (i.castAdd r))
  have hu := pack_deg hr (fun i : Fin r => c (i.natAdd r))
  obtain ⟨hl',hu'⟩ := polar_free hf hn hc hl hu (by
    apply Polynomial.ext
    intro j
    rw [coeff_zero]
    by_cases hj : j < r+r
    · have hq := congrFun he (⟨j,hj⟩ : Fin (r+r))
      rw [Finset.sum_apply] at hq
      exact (combo c F ⟨j,hj⟩).symm.trans hq
    apply coeff_eq_zero_of_natDegree_lt
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    apply max_lt
    · exact lt_of_le_of_lt natDegree_mul_le
        ((Nat.add_lt_add_of_lt_of_le hl (deg_der hn)).trans_le (le_of_not_gt hj))
    exact lt_of_le_of_lt natDegree_mul_le
      ((Nat.add_lt_add_of_lt_of_le hu (deg_polar hn)).trans_le (le_of_not_gt hj)))
  by_cases hi : i.val < r
  · have hh := pack_coeff (fun j : Fin r => c (j.castAdd r)) i.val
    rw [hl',coeff_zero,dif_pos hi] at hh
    exact hh.symm
  have hh := pack_coeff (fun j : Fin r => c (j.natAdd r)) (i.val - r)
  rw [hu',coeff_zero,dif_pos (by omega)] at hh
  refine Eq.trans (congrArg c ?_) hh.symm
  exact Fin.ext (by simp; omega)

def shear (t : RR) (j : ℕ) : YY := (Polynomial.X + Polynomial.C t)^j

theorem shear_deg (t : RR) (j : ℕ) : (shear t j).natDegree = j := by
  rw [shear,natDegree_pow,natDegree_X_add_C,mul_one]

theorem shear_diag (t : RR) (j : ℕ) : (shear t j).coeff j = 1 := by
  have hh := coeff_natDegree (p := shear t j)
  rw [shear_deg] at hh
  rw [hh,shear,leadingCoeff_pow,leadingCoeff_X_add_C,one_pow]

def right (s : ℕ) (t : RR) : Matrix (Fin s) (Fin s) RR :=
  fun i j => (shear t i).coeff j

def fstRow (t : RR) (i : Fin (r+r)) :=
  if i.val < r then shear t (shift r i) else -Polynomial.C t * shear t (shift r i)

def sndRow (t : RR) (i : Fin (r+r)) : YY :=
  if i.val < r then 0 else shear t (shift r i)

def left (r : ℕ) (t : RR) : Matrix (Fin (r+r)) (Fin (r+r)) RR :=
  fun i j => if j.val < r then (fstRow t i).coeff j else (sndRow t i).coeff (shift r j)

theorem right_det (s : ℕ) (t : RR) : (right s t).det = 1 := by
  rw [Matrix.det_of_lowerTriangular]
  · exact Finset.prod_eq_one fun i _ => shear_diag t i.val
  intro i j hij
  apply coeff_eq_zero_of_natDegree_lt
  rw [shear_deg]
  exact hij

theorem left_det (r : ℕ) (t : RR) : (left r t).det = 1 := by
  rw [Matrix.det_of_lowerTriangular]
  · apply Finset.prod_eq_one
    intro i _
    unfold left fstRow sndRow shift
    split <;> simp only [shear_diag]
  intro i j hij
  change i.val < j.val at hij
  unfold left fstRow sndRow shift
  split
  next hj =>
    rw [if_pos (by omega), if_pos (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by rw [shear_deg]; omega)
  next hj =>
    split
    · rw [coeff_zero]
    next hi =>
      exact coeff_eq_zero_of_natDegree_lt (by rw [shear_deg]; omega)

theorem right_combo (t : RR) (F : YY) (hf : F.natDegree < s) (j : Fin s) :
    ∑ i : Fin s, F.coeff i * right s t i j = (taylor t F).coeff j := by
  have hk := congrArg (taylor t) (unpack hf)
  rw [← hk]
  simp only [pack,map_sum,taylor_mul,taylor_C,taylor_pow,taylor_X,
    finsetSum_coeff,coeff_C_mul,right,shear]

theorem left_combo (t : RR) (G : YY) (i j : Fin (r+r)) :
    (left r t * disc r G) i j =
      (fstRow t i * derivative G + sndRow t i * polar r G).coeff j := by
  have hl : (fstRow t i).natDegree < r := by
    unfold fstRow shift
    split
    · rw [shear_deg]; omega
    apply lt_of_le_of_lt natDegree_mul_le
    rw [natDegree_neg,natDegree_C,shear_deg]
    omega
  have hu : (sndRow t i).natDegree < r := by
    unfold sndRow shift
    split
    · rw [natDegree_zero]; omega
    rw [shear_deg]; omega
  rw [Matrix.mul_apply,combo (fun a => left r t i a) G j]
  simp only [left,shift,Fin.val_castAdd,Fin.isLt,ite_true,Fin.val_natAdd,
    not_lt.mpr (Nat.le_add_right _ _),ite_false,Nat.add_sub_cancel_left,unpack hl,unpack hu]

theorem pol_taylor (t : RR) (i : Fin (r+r)) (F : YY) :
    taylor t (pol r i F) =
      fstRow t i * derivative (taylor t F) + sndRow t i * polar r (taylor t F) := by
  have hh : derivative (taylor t F) = taylor t (derivative F) := by
    rw [taylor_apply,derivative_comp,taylor_apply]
    simp
  have ht (a : ℕ) : taylor t (a : YY) = ↑a := map_natCast (taylorAlgHom t) a
  rw [pol,taylor_mul,taylor_pow,taylor_X,hh]
  unfold base fstRow sndRow
  split
  · rw [zero_mul,add_zero,shear,mul_comm]
  unfold polar
  rw [map_sub,taylor_mul,taylor_mul,ht,taylor_X,hh,shear]
  ring

theorem det_taylor (t : RR) (hn : F.natDegree = r+1) :
    (disc r (taylor t F)).det = (disc r F).det := by
  have he : left r t * disc r (taylor t F) = disc r F * right (r+r) t := by
    apply Matrix.ext
    intro i j
    rw [left_combo,← pol_taylor,Matrix.mul_apply]
    exact (right_combo t _ (pol_deg hn i) j).symm
  have hx := congrArg Matrix.det he
  rwa [Matrix.det_mul,Matrix.det_mul,left_det,right_det,one_mul,mul_one] at hx

def toll (r : ℕ) (i : Fin (r+r)) := if i.val < r then 1 else r

theorem entry (i j : Fin (r+r)) (h : disc r F i j ≠ 0) :
    ∃ (l : ℕ) (c : k), c ≠ 0 ∧ F.coeff l ≠ 0 ∧
      l + i.val = j.val + toll r i ∧ disc r F i j = Polynomial.C c * F.coeff l := by
  suffices hh : ∃ (l : ℕ) (c : k), l + i.val = j.val + toll r i ∧
      disc r F i j = Polynomial.C c * F.coeff l by
    obtain ⟨l,c,hl,hc⟩ := hh
    exact ⟨l,c,fun he => h (by rw [hc,he,map_zero,zero_mul]),
      fun he => h (by rw [hc,he,mul_zero]),hl,hc⟩
  have hx : disc r F i j = if shift r i ≤ j.val then
      (base r i F).coeff (j.val - shift r i) else 0 := coeff_mul_X_pow' _ _ _
  have hm : shift r i ≤ j.val := by
    by_contra ht
    exact h (by rw [hx,if_neg ht])
  rw [if_pos hm] at hx
  by_cases hi : i.val < r
  · refine ⟨j.val - shift r i + 1, (↑(j.val - shift r i) : k) + 1, ?_, ?_⟩
    · simp only [toll,shift,if_pos hi] at *
      omega
    rw [hx,base,if_pos hi,coeff_derivative,map_add Polynomial.C,map_natCast,map_one,mul_comm]
  refine ⟨j.val - shift r i, (↑(r+1 : ℕ) : k) - ↑(j.val - shift r i), ?_, ?_⟩
  · simp only [toll,shift,if_neg hi] at *
    omega
  rw [hx,base,if_neg hi,polar_coeff,map_sub,map_natCast,map_natCast]

theorem root_prod {ι : Type} (s : Finset ι) (P : ι → RR) (hp : ∀ i ∈ s, P i ≠ 0) :
    rootMultiplicity α (∏ i ∈ s, P i) = ∑ i ∈ s, rootMultiplicity α (P i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hh := Finset.prod_ne_zero_iff.mpr hp
    rw [prod_insert ha] at hh
    rw [prod_insert ha,sum_insert ha,rootMultiplicity_mul hh]
    exact congrArg _ (ih fun i hi => hp _ (mem_insert_of_mem hi))

theorem diag_total (σ : Equiv.Perm (Fin (r+r))) {l : Fin (r+r) → ℕ}
    (hl : ∀ i, l i + (σ i).val = i.val + toll r (σ i)) : ∑ i, l i = r*(r+1) := by
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hl i)
  rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp σ Fin.val,Equiv.sum_comp σ (toll r)] at hh
  have hx : ∑ i, toll r i = r*(r+1) := by
    rw [Fin.sum_univ_add]
    simp only [toll,Fin.val_castAdd,Fin.isLt,ite_true,Fin.val_natAdd,
      not_lt.mpr (Nat.le_add_right _ _),ite_false,sum_const,card_univ,
      Fintype.card_fin,smul_eq_mul]
    ring
  omega

def piece (F : YY) (σ : Equiv.Perm (Fin (r+r))) :=
  ∏ i, disc r F (σ i) i

theorem piece_est (d : ℕ) (α : k) (hf : F ≠ 0) (σ : Equiv.Perm (Fin (r+r)))
    (hs : piece F σ ≠ 0) :
    (piece F σ).natDegree + d * (r*(r+1)) ≤ (r+r)*height d F ∧
    (r+r)*weightAt α F ≤ 4 * rootMultiplicity α (piece F σ) + 3*(r*(r+1)) := by
  have hh := Finset.prod_ne_zero_iff.mp hs
  choose l c hc hl ht he using fun i => entry (σ i) i (hh i (mem_univ i))
  have hs' := diag_total σ ht
  have h1 (i) : (disc r F (σ i) i).natDegree + d * l i ≤ height d F := by
    rw [he i,natDegree_C_mul (hc i)]
    exact height_iff.mp le_rfl _ (hl i)
  have h2 (i) : weightAt α F ≤ 4 * rootMultiplicity α (disc r F (σ i) i) + 3*l i := by
    rw [he i,rootMultiplicity_C_mul (hc i)]
    exact (weightAt_iff hf).mp le_rfl _ (hl i)
  constructor
  · have hq := Finset.sum_le_sum (s := Finset.univ) fun i _ => h1 i
    rw [sum_add_distrib,← Finset.mul_sum,hs',sum_const,card_univ,
      Fintype.card_fin,smul_eq_mul] at hq
    rwa [piece,natDegree_prod _ _ hh]
  have hq := Finset.sum_le_sum (s := Finset.univ) fun i _ => h2 i
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hs',sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul] at hq
  rwa [piece,root_prod _ _ hh]

theorem pick {φ : RR →+ RR} (i : ℕ) (hh : (φ (disc r F).det).coeff i ≠ 0) :
    ∃ σ : Equiv.Perm (Fin (r+r)), (φ (piece F σ)).coeff i ≠ 0 := by
  rw [Matrix.det_apply',map_sum,finsetSum_coeff] at hh
  obtain ⟨σ,_,hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
  refine ⟨σ,?_⟩
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with ht|ht <;>
    simpa [ht,piece] using hs

theorem det_degree (d : ℕ) (hf : F ≠ 0) (hd : (disc r F).det ≠ 0) :
    (disc r F).det.natDegree + d * (r*(r+1)) ≤ (r+r)*height d F := by
  have hh := leadingCoeff_ne_zero.mpr hd
  rw [← coeff_natDegree] at hh
  obtain ⟨σ,hσ⟩ := pick (φ := AddMonoidHom.id RR) _ (r := r) (F := F) hh
  change (piece F σ).coeff _ ≠ 0 at hσ
  exact le_trans (Nat.add_le_add_right (le_natDegree_of_ne_zero hσ) _)
    (piece_est d 0 hf σ (fun he => hσ (by rw [he,coeff_zero]))).1

theorem det_weight (α : k) (hf : F ≠ 0) (hd : (disc r F).det ≠ 0) :
    (r+r)*weightAt α F ≤ 4 * rootMultiplicity α (disc r F).det + 3*(r*(r+1)) := by
  have hh := coeff_natTrailingDegree_ne_zero.mpr (mt (taylor_eq_zero α _).mp hd)
  obtain ⟨σ,hσ⟩ := pick (φ := (taylor α).toAddMonoidHom) _ (r := r) (F := F) hh
  change (taylor α (piece F σ)).coeff _ ≠ 0 at hσ
  have hu := natTrailingDegree_le_of_ne_zero hσ
  have hm := (piece_est 0 α hf σ (fun he => hσ (by rw [he,map_zero,coeff_zero]))).2
  rw [rootMultiplicity_eq_natTrailingDegree,← taylor_apply]
  rw [rootMultiplicity_eq_natTrailingDegree,← taylor_apply] at hm
  omega

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {P : Polynomial k} {J : Finset ι}


theorem root_sum (hi : Function.Injective pin) (hn : P ≠ 0) {μ : ι → ℕ}
    (hh : ∀ i ∈ J,(Polynomial.X-Polynomial.C (pin i))^(μ i) ∣ P) :
    ∑ i ∈ J,μ i ≤ P.natDegree := by
  have hd : ∏ i ∈ J,(Polynomial.X-Polynomial.C (pin i))^(μ i) ∣ P := by
    refine prod_dvd_of_coprime ?_ hh
    exact fun _ _ _ _ he => (Polynomial.pairwise_coprime_X_sub_C hi he).pow_left.pow_right
  have ht := Polynomial.natDegree_le_of_dvd hd hn
  rw [Polynomial.natDegree_prod_of_monic _ _
    (fun i _ => (Polynomial.monic_X_sub_C _).pow _)] at ht
  simpa only [Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one] using ht

def Budget (d : ℕ) (pin msg : ι → k) (F : YY) :=
  2 * (∑ i, order (pin i) (msg i) F) + 4*d*F.natDegree ≤
    8*height d F + 786432*F.natDegree

theorem large (d : ℕ) (hi : Function.Injective pin) (hn : Fintype.card ι = 262144)
    (hr : 0 < r) (hf : Irreducible F) (hn' : F.natDegree = r+1)
    (hc : ((r+1 : ℕ) : RR) ≠ 0) : Budget d pin msg F := by
  have hd := disc_ne hr hf hn' hc
  have hu := det_degree d hf.ne_zero hd
  have hl (i : ι) : (r+r)*order (pin i) (msg i) F ≤
      4 * rootMultiplicity (pin i) (disc r F).det + 3*(r*(r+1)) := by
    have hg : taylor (Polynomial.C (msg i)) F ≠ 0 := mt (taylor_eq_zero _ _).mp hf.ne_zero
    have ha := det_taylor (Polynomial.C (msg i)) hn'
    have hh := det_weight (pin i) hg (by rwa [ha] : (disc r (taylor (Polynomial.C (msg i)) F)).det ≠ 0)
    rwa [ha] at hh
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hl i
  rw [← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum,sum_const,card_univ,hn,
    smul_eq_mul] at hs
  have he := root_sum (J:=Finset.univ)
    (μ:=fun i => rootMultiplicity (pin i) (disc r F).det) hi hd
    (fun i _ => pow_rootMultiplicity_dvd _ _)
  unfold Budget
  rw [hn']
  apply Nat.le_of_mul_le_mul_left _ hr
  nlinarith only [hs,he,hu]

theorem linear_eval (hn : F.natDegree = 1) (P : RR) :
    F.eval P = F.leadingCoeff * P + F.coeff 0 := by
  have hh : F.degree = 1 := by
    rw [degree_eq_natDegree (fun hz => by rw [hz,natDegree_zero] at hn; omega),hn]
    simp
  exact (congrArg (Polynomial.eval P) (eq_X_add_C_of_degree_eq_one hh)).trans
    (by rw [eval_add,eval_mul,eval_C,eval_X,eval_C])

theorem linear_local (hf : F ≠ 0) (hn : F.natDegree = 1) (hp : F.eval P ≠ 0)
    (t : ℕ) (ht : P.eval α = β ∨ t = 3) :
    order α β F ≤ 3 * rootMultiplicity α (F.eval P) +
      rootMultiplicity α F.leadingCoeff + t := by
  have hh := (weightAt_iff (mt (taylor_eq_zero (Polynomial.C β) _).mp hf)
    (α := α)).mp le_rfl
  have hl : order α β F ≤ 4 * rootMultiplicity α F.leadingCoeff + 3 := by
    have hv := hh _ (by rw [coeff_natDegree,leadingCoeff_taylor]
                        exact leadingCoeff_ne_zero.mpr hf)
    rw [coeff_natDegree,leadingCoeff_taylor,natDegree_taylor,hn,mul_one] at hv
    exact hv
  by_contra ht'
  let o := rootMultiplicity α (F.eval P)
  have he : 4*o < order α β F := by unfold o; omega
  apply (rootMultiplicity_le_iff hp α o).mp (le_refl _)
  have heq : F.eval P = F.eval (Polynomial.C β) + F.leadingCoeff * (P - Polynomial.C β) := by
    rw [linear_eval hn,linear_eval hn]; ring
  rw [heq]
  apply dvd_add
  · by_cases hz : F.eval (Polynomial.C β) = 0
    · rw [hz]; exact dvd_zero _
    have hq := hh 0 (by rw [taylor_coeff_zero];exact hz)
    rw [taylor_coeff_zero] at hq
    apply (le_rootMultiplicity_iff hz).mp
    unfold order at he
    omega
  have hlead := leadingCoeff_ne_zero.mpr hf
  rcases ht with h|h
  · rw [pow_succ]
    apply mul_dvd_mul
    · exact (le_rootMultiplicity_iff hlead).mp (by unfold o;omega)
    rw [dvd_iff_isRoot,IsRoot.def,eval_sub,eval_C,h,sub_self]
  exact dvd_mul_of_dvd_left ((le_rootMultiplicity_iff hlead).mp (by unfold o;omega)) _

theorem sum_root_orders (hi : Function.Injective pin) (hn : P ≠ 0) :
    ∑ i, rootMultiplicity (pin i) P ≤ P.natDegree :=
  root_sum (J:=Finset.univ)
    (μ:=fun i => rootMultiplicity (pin i) P) hi hn (fun i _ => pow_rootMultiplicity_dvd _ _)

theorem basic (hi : Function.Injective pin) (hf : F ≠ 0)
    (hm : F.natDegree = 0) : Budget d pin msg F := by
  obtain ⟨P₀,rfl⟩ := natDegree_eq_zero.mp hm
  have hp := Polynomial.C_ne_zero.mp hf
  have hv := height_iff.mp (le_refl (height d (Polynomial.C P₀))) 0 (by rw [coeff_C_zero];exact hp)
  rw [coeff_C_zero,mul_zero,add_zero] at hv
  have hq (i : ι) : order (pin i) (msg i) (Polynomial.C P₀) ≤ 4 * rootMultiplicity (pin i) P₀ := by
    rw [order,taylor_C]
    have hu := (weightAt_iff (α:=pin i) hf).mp le_rfl 0 (by rw [coeff_C_zero];exact hp)
    rwa [coeff_C_zero,mul_zero,add_zero] at hu
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hq i
  rw [← Finset.mul_sum] at hh
  unfold Budget
  rw [natDegree_C,mul_zero,mul_zero]
  have hx := sum_root_orders hi hp
  omega

theorem small (hi : Function.Injective pin) (hn : Fintype.card ι = 262144)
    (hj : J.card = 178324) (hJ : ∀ i ∈ J, P.eval (pin i) = msg i)
    (hp : P.natDegree ≤ d) (hd : d ≤ 132200)
    (hf : F ≠ 0) (hn' : F.natDegree = 1) (hev : F.eval P ≠ 0) : Budget d pin msg F := by
  have ha := leadingCoeff_ne_zero.mpr hf
  have hv := height_iff.mp (le_refl (height d F)) F.natDegree (by rw [coeff_natDegree]; exact ha)
  rw [coeff_natDegree,hn',mul_one] at hv
  have he : (F.eval P).natDegree ≤ height d F := by
    rw [linear_eval hn']
    apply (natDegree_add_le _ _).trans
    apply max_le
    · exact natDegree_mul_le.trans ((Nat.add_le_add_left hp _).trans hv)
    by_cases hz : F.coeff 0 = 0
    · rw [hz,natDegree_zero];exact Nat.zero_le _
    exact (Nat.le_add_right _ _).trans (height_iff.mp le_rfl 0 hz)
  have hc : ∑ i : ι, (if i ∈ J then 0 else 3 : ℕ) = 251460 := by
    rw [← sum_filter_not_add_sum_filter (s:=Finset.univ) (fun i => i∈J)]
    have hh := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i => i∈J)
    simp only [filter_mem_eq_inter,univ_inter,hj,card_univ,hn] at hh
    rw [sum_congr rfl (g:=fun _ => 3) (fun i hi => if_neg (mem_filter.mp hi).2),
      sum_congr rfl (g:=fun _ => 0) (fun i hi => if_pos (mem_filter.mp hi).2),
      sum_const,sum_const_zero,smul_eq_mul]
    omega
  have hu := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    linear_local hf hn' hev (α:=pin i) (β:=msg i) (if i∈J then 0 else 3)
      (by split;next he' => exact Or.inl (hJ _ he')
          exact Or.inr rfl))
  rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum,hc] at hu
  have h1 := sum_root_orders hi ha
  have h2 := sum_root_orders hi hev
  unfold Budget
  rw [hn',mul_one,mul_one]
  omega

theorem irreducible [CharP k 2130706433]
    (hi : Function.Injective pin) (hn : Fintype.card ι = 262144)
    (hj : J.card = 178324) (hJ : ∀ i ∈ J, P.eval (pin i) = msg i)
    (hp : P.natDegree ≤ d) (hd : d ≤ 132200)
    (hf : Irreducible F) (hn' : F.natDegree ≤ 15) (hev : F.eval P ≠ 0) : Budget d pin msg F := by
  by_cases hf0 : F.natDegree = 0
  · exact basic hi hf.ne_zero hf0
  by_cases hf1 : F.natDegree = 1
  · exact small hi hn hj hJ hp hd hf.ne_zero hf1 hev
  set r := F.natDegree - 1
  apply large d hi hn (by omega : 0 < r) hf (by omega)
  rw [ne_eq,CharP.cast_eq_zero_iff (Polynomial k) 2130706433]
  intro hx
  have hh := Nat.le_of_dvd (by omega : 0 < r+1) hx
  omega

theorem join (hf : F ≠ 0) (hg : G ≠ 0) (h₁ : Budget d pin msg F) (h₂ : Budget d pin msg G) :
    Budget d pin msg (F*G) := by
  unfold Budget at *
  simp_rw [height_mul hf hg,natDegree_mul hf hg,order_mul hf hg,sum_add_distrib,mul_add]
  omega

theorem budget [CharP k 2130706433]
    (hi : Function.Injective pin) (hn : Fintype.card ι = 262144)
    (hj : J.card = 178324) (hJ : ∀ i ∈ J, P.eval (pin i) = msg i)
    (hp : P.natDegree ≤ d) (hd : d ≤ 132200)
    (hn' : F.natDegree ≤ 15) (hev : F.eval P ≠ 0) : Budget d pin msg F := by
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => exact False.elim (hev eval_zero)
  | unit G hg => exact basic hi hg.ne_zero (natDegree_eq_zero_of_isUnit hg)
  | mul G F hg hf ih =>
    rw [natDegree_mul hf.ne_zero hg] at hn'
    rw [eval_mul] at hev
    exact join hf.ne_zero hg (irreducible hi hn hj hJ hp hd hf (by omega)
      (left_ne_zero_of_mul hev)) (ih (by omega) (right_ne_zero_of_mul hev))


def discriminant (F : YY) : RR := F.coeff 1 ^ 2 - 4 * F.coeff 2 * F.coeff 0
def diff (F : YY) (P : RR) : RR := 2 * F.coeff 2 * P + F.coeff 1

theorem quad_expand (hb : F.natDegree ≤ 2) :
    F = Polynomial.C (F.coeff 2) * Polynomial.X^2 +
      Polynomial.C (F.coeff 1) * Polynomial.X + Polynomial.C (F.coeff 0) := by
  have he := as_sum_range_C_mul_X_pow' F (by omega : F.natDegree < 3)
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,
    sum_range_zero, zero_add,pow_zero,mul_one,pow_one] at he
  exact he.trans (by ring)
theorem quad_shift (hb : F.natDegree ≤ 2) (P : RR) :
    (Polynomial.taylor P F).coeff 2 = F.coeff 2 ∧
    (Polynomial.taylor P F).coeff 1 = diff F P := by
  have he : Polynomial.taylor P F =
      Polynomial.C (F.coeff 2) * Polynomial.X^2 +
      Polynomial.C (diff F P) * Polynomial.X + Polynomial.C (F.eval P) := by
    have hu := congrArg (Polynomial.taylor P) (quad_expand hb)
    have hv := congrArg (Polynomial.eval P) (quad_expand hb)
    simp only [map_add,taylor_mul,taylor_pow,taylor_C,taylor_X] at hu
    simp only [eval_add,eval_mul,eval_pow,eval_C,eval_X] at hv
    rw [hu,hv,diff]
    simp only [map_add Polynomial.C,map_mul Polynomial.C,map_pow Polynomial.C,map_ofNat Polynomial.C]
    ring
  rw [he]
  simp [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]

theorem quadratic_identity (hb : F.natDegree ≤ 2) (P : RR) :
    diff F P ^ 2 = discriminant F + 4 * F.coeff 2 * F.eval P := by
  have hv := congrArg (Polynomial.eval P) (quad_expand hb)
  simp only [eval_add,eval_mul,eval_pow,eval_C,eval_X] at hv
  rw [hv,diff,discriminant]
  ring

theorem quadratic_deg (hh : F.coeff 2 ≠ 0) (hd : discriminant F ≠ 0) :
    (discriminant F).natDegree + 2*d ≤ 2*height d F := by
  have hv := height_iff.mp (le_refl (height d F))
  have hl := hv 2 hh
  have h₀ : (F.coeff 0).natDegree ≤ height d F := by
    by_cases hz : F.coeff 0 = 0
    · simp [hz]
    simpa using hv 0 hz
  have h₁ : (F.coeff 1).natDegree + d ≤ height d F := by
    by_cases hz : F.coeff 1 = 0
    · rw [hz,natDegree_zero];omega
    simpa using hv 1 hz
  have hu : (F.coeff 1 ^ 2).natDegree ≤ 2*(F.coeff 1).natDegree := by rw [natDegree_pow]
  have hw : (4 * F.coeff 2 * F.coeff 0).natDegree ≤ (F.coeff 2).natDegree + (F.coeff 0).natDegree := by
    apply natDegree_mul_le.trans
    have h := natDegree_mul_le (p := (4 : RR)) (q := F.coeff 2)
    have hz : (4 : RR).natDegree = 0 := natDegree_natCast _
    rw [hz] at h
    omega
  unfold discriminant
  have hc := natDegree_sub_le (F.coeff 1 ^ 2) (4 * F.coeff 2 * F.coeff 0)
  omega

def Planes (α β : k) (F : YY) (x y : ℕ) :=
  ∀ i, (Polynomial.X-Polynomial.C α)^max x (y-i) ∣ (taylor (Polynomial.C β) F).coeff i

theorem Planes.price (hb : F.natDegree ≤ 2) (hd : discriminant F ≠ 0)
    (ht : Planes α β F i j) :
    2*j ≤ rootMultiplicity α (discriminant F) + 2 := by
  have hv := ht 0
  have hl := ht 1
  have hm := ht 2
  obtain ⟨hp,hq⟩ := quad_shift hb (Polynomial.C β)
  rw [taylor_coeff_zero] at hv
  rw [hp] at hm
  rw [hq] at hl
  have h : (Polynomial.X-Polynomial.C α)^(2*j-2) ∣ discriminant F := by
    rw [eq_sub_of_add_eq (quadratic_identity hb (Polynomial.C β)).symm]
    apply dvd_sub
    · rw [pow_two]
      refine dvd_trans (pow_dvd_pow _ (show 2*j-2 ≤ max i (j-1) + max i (j-1) by omega)) ?_
      rw [pow_add]
      exact mul_dvd_mul hl hl
    rw [mul_assoc]
    apply dvd_mul_of_dvd_right
    refine dvd_trans (pow_dvd_pow _ (show 2*j-2 ≤ max i (j-2) + max i (j-0) by omega)) ?_
    rw [pow_add]
    exact mul_dvd_mul hm hv
  have hq' := (le_rootMultiplicity_iff hd).mpr h
  omega

theorem diff_height (hp : P.natDegree ≤ d) (hh : F.coeff 2 ≠ 0) :
    (diff F P).natDegree + d ≤ height d F := by
  have hv := height_iff.mp (le_refl (height d F))
  have hl := hv 2 hh
  have h₁ : (F.coeff 1).natDegree + d ≤ height d F := by
    by_cases hz : F.coeff 1 = 0
    · rw [hz,natDegree_zero];omega
    simpa using hv 1 hz
  have hz : (2 : RR).natDegree = 0 := natDegree_natCast _
  have hx := natDegree_mul_le (p := (2 : RR)) (q := F.coeff 2)
  have hy := natDegree_mul_le (p := (2 : RR) * F.coeff 2) (q := P)
  have hw := natDegree_add_le (2 * F.coeff 2 * P) (F.coeff 1)
  unfold diff
  omega

theorem Planes.stem (hb : F.natDegree ≤ 2) (hd : discriminant F = 0)
    (ht : Planes α β F i j) (hn : diff F P ≠ 0)
    (hv : (Polynomial.X-Polynomial.C α)^t ∣ F.eval P) :
    i+t ≤ 2*rootMultiplicity α (diff F P) := by
  have hm := ht 2
  rw [(quad_shift hb _).1] at hm
  have h : (Polynomial.X-Polynomial.C α)^(i+t) ∣ diff F P ^ 2 := by
    rw [quadratic_identity hb,hd,zero_add,mul_assoc]
    apply dvd_mul_of_dvd_right
    rw [pow_add]
    exact mul_dvd_mul (dvd_trans (pow_dvd_pow _ (le_max_left ..)) hm) hv
  have ha := (le_rootMultiplicity_iff (pow_ne_zero _ hn)).mpr h
  rw [pow_two,rootMultiplicity_mul (mul_ne_zero hn hn)] at ha
  omega

theorem price_height (hd : discriminant F ≠ 0) :
    (discriminant F).natDegree + 2*d ≤ 2*height d F := by
  by_cases hh : F.coeff 2 = 0
  · have hh' : F.coeff 1 ≠ 0 := fun hz => hd (by simp [discriminant,hh,hz])
    have hv := height_iff.mp (le_refl (height d F)) 1 hh'
    rw [discriminant,hh,mul_zero,zero_mul,sub_zero,natDegree_pow]
    omega
  exact quadratic_deg hh hd

theorem quad_budget [CharP k 2130706433]
    (hi : Function.Injective pin) (hn : Fintype.card ι = 262144)
    (hj : J.card = 178324) (hp : P.natDegree ≤ d) (hd : d ≤ 132200)
    (hb : F.natDegree ≤ 2) (hev : F.eval P ≠ 0)
    {x y : ι → ℕ} (ht : ∀ i, Planes (pin i) (msg i) F (x i) (y i))
    (hv : ∀ i, (Polynomial.X-Polynomial.C (pin i))^(if i∈J then y i else x i) ∣ F.eval P)
    (t : ℕ) :
    (∑ i,y i) + d ≤ height d F + 262144 ∨
    (∑ i,min (x i+t) ((x i+y i+1)/2)) + d ≤ height d F + 83820*t := by
  by_cases hz : discriminant F = 0
  · by_cases hh : F.coeff 2 = 0
    · have h₁ : F.coeff 1 = 0 := by
        rw [discriminant,hh,mul_zero,zero_mul,sub_zero] at hz
        exact eq_zero_of_pow_eq_zero hz
      have he := quad_expand hb
      rw [hh,h₁,map_zero,zero_mul,zero_mul,zero_add,zero_add] at he
      have h₀ : F.coeff 0 ≠ 0 := by
        intro he'
        exact hev (by rw [he,eval_C,he'])
      have hx := height_iff.mp (le_refl (height d F)) 0 h₀
      have hu := sum_root_orders hi h₀
      have hq : (∑ i,y i) ≤ ∑ i, rootMultiplicity (pin i) (F.coeff 0) := by
        refine sum_le_sum fun i _ => (le_rootMultiplicity_iff h₀).mpr ?_
        have h := ht i 0
        rw [taylor_coeff_zero,he,eval_C] at h
        exact dvd_trans (pow_dvd_pow _ (by omega)) h
      left
      omega
    right
    have hg : diff F P ≠ 0 := by
      have h4 : (4 : RR) ≠ 0 := by
        exact mt (CharP.cast_eq_zero_iff RR 2130706433 4).mp (by decide)
      intro he
      have e := quadratic_identity hb P
      rw [hz,zero_add,he,zero_pow (by decide)] at e
      exact mul_ne_zero (mul_ne_zero h4 hh) hev e.symm
    have he (i : ι) : min (x i+t) ((x i+y i+1)/2) ≤
        rootMultiplicity (pin i) (diff F P) + if i ∈ J then 0 else t := by
      have hr := Planes.stem hb hz (ht i) hg (hv i)
      by_cases hl : i ∈ J <;> simp only [hl,if_true,if_false] at hr ⊢ <;> omega
    have hu := sum_root_orders hi hg
    have hs := diff_height hp hh
    have ht' := Finset.sum_le_sum (s:=Finset.univ) fun i _ => he i
    have hc : ∑ i : ι, (if i ∈ J then 0 else t : ℕ) = 83820*t := by
      rw [← sum_filter_not_add_sum_filter (s:=Finset.univ) (fun i => i∈J)]
      have hh := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i => i∈J)
      simp only [filter_mem_eq_inter,univ_inter,hj,card_univ,hn] at hh
      rw [sum_congr rfl (g:=fun _ => t) (fun i hi => if_neg (mem_filter.mp hi).2),
        sum_congr rfl (g:=fun _ => 0) (fun i hi => if_pos (mem_filter.mp hi).2),
        sum_const,sum_const_zero,smul_eq_mul,add_zero]
      congr 1
      omega
    rw [sum_add_distrib,hc] at ht'
    omega
  left
  have he := sum_root_orders hi hz
  have hh := price_height (d:=d) hz
  have hu := Finset.sum_le_sum (s:=Finset.univ) fun i _ => Planes.price hb hz (ht i)
  rw [← Finset.mul_sum,sum_add_distrib,sum_const,card_univ,hn,smul_eq_mul] at hu
  omega
end Crest
end Aster71.Swell.Lens
end
end UnitCrestValue

section UnitCrestRow
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 19000
noncomputable section
namespace Aster71.Swell.Lens
open Aster71.Contact Aster71.Bevel MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ} {ι₀ : Type}
  {labels : Finset ι₀} {roots : ι₀ → Polynomial k} {C : Frame} {D : Law} {L : Chain} {M : ℕ}
  {P : Polynomial k} {row : Row}
namespace Row
theorem total_height (hp : P.natDegree ≤ d) (hv : total row a q (center P H) ≠ 0) :
    (total row a q (center P H)).natDegree + d*q ≤ altitude d H := by
  induction row with
  | nil => simp [value,total] at hv
  | cons y ys ih =>
    obtain ⟨i,c⟩ := y
    rw [cons_total] at hv ⊢
    let x := (↑(c*i.atLevel a q):Polynomial k) * i.entry q (center P H)
    have h₁ (hx : x≠0) : x.natDegree + d*q ≤ altitude d H := by
      have ha : i.size ≤ q := by
        by_contra ht
        exact hx (by simp [x,Slot.atLevel,show ¬(i.size ≤ a ∧ a ≤ q) by omega])
      have hw : i.col q ∈ (center P H).support := by
        by_contra he
        exact hx (by simp [x,Slot.entry,notMem_support_iff.mp he])
      have hh := local_height hp hw
      rw [Slot.deg ha] at hh
      refine le_trans (Nat.add_le_add_right Polynomial.natDegree_mul_le _) ?_
      rw [Polynomial.natDegree_natCast,zero_add]; exact hh
    by_cases hz : x=0
    · rw [show (↑(c*i.atLevel a q):Polynomial k) * i.entry q (center P H)=0 from hz,zero_add] at hv ⊢
      exact ih hv
    by_cases he : total ys a q (center P H)=0
    · rw [he,add_zero]
      exact h₁ hz
    refine le_trans (Nat.add_le_add_right (Polynomial.natDegree_add_le _ _) _) ?_
    rw [←max_add_add_right]
    exact max_le (h₁ hz) (ih he)


theorem sketch_coeff (row : Row) (F : Form k) (i : ℕ) (a b : ℕ) :
    (sketch row a b F).coeff i = if a+i ≤ b then total row a (a+i) F else 0 := by
  split
  next hi => simpa only [Nat.add_sub_cancel_left] using
    coefficient row F (by omega : a ≤ a+i) hi
  next hi =>
    rw [sketch,Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro q hq
    have hh := Finset.mem_range.mp hq
    by_cases hz : q<a
    · rw [total_zero hz,map_zero,zero_mul,Polynomial.coeff_zero]
    rw [Polynomial.coeff_C_mul_X_pow,if_neg (by omega)]

theorem sketch_shift (row : Row) (a : ℕ) (hb : H.totalDegree ≤ b) (P : Polynomial k) :
    Polynomial.taylor P (sketch row a b (center 0 H)) = sketch row a b (center P H) := by
  apply Polynomial.funext
  intro T
  rw [Polynomial.taylor_eval,translate row a hb,translate row a hb,zero_add,add_comm]

theorem sketch_height (hs : sketch row a b (center 0 H) ≠ 0) :
    Crest.height d (sketch row a b (center 0 H)) + d*a ≤ altitude d H := by
  have hh (i : ℕ) (hi : (sketch row a b (center 0 H)).coeff i ≠ 0) :
      ((sketch row a b (center 0 H)).coeff i).natDegree + d*i + d*a ≤ altitude d H := by
    rw [sketch_coeff] at *
    split at hi
    next ht =>
      rw [if_pos ht]
      have h := total_height (d:=d) (by simp) hi
      rw [mul_add] at h;omega
    exact False.elim (hi rfl)
  have he := hh _ (by rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hs)
  have hy : Crest.height d (sketch row a b (center 0 H)) ≤ altitude d H - d*a :=
    Crest.height_iff.mpr (fun i hi => by have h := hh i hi; omega)
  omega

end Row

namespace Crest

structure Face where
  r : ℕ
  n : ℕ
  mix : Blend

inductive Method
  | regular
  | quadratic
  | weighted
  deriving DecidableEq

structure Schedule where
  V : Probe
  style : Method
  top : ℕ
  shift : ℕ
  profile : List (ℕ × ℕ)
  faces : List (List Face)

namespace Schedule
variable {S : Schedule}

def right (S : Schedule) (m : ℕ) := (S.profile.getD m (0,0)).2
def left (S : Schedule) (m : ℕ) := min (S.profile.getD m (0,0)).1 (S.right m)
def depth (S : Schedule) (m i : ℕ) :=
  if S.style = .weighted then (S.right m+3-3*i)/4
  else max (S.left m) (S.right m-i)
def sheet (S : Schedule) (b : ℕ) (H : Form k) :=
  Row.sketch S.V.row S.V.level b (center 0 H)

def covers (S : Schedule) (i m z : ℕ) :=
  (S.faces.getD i []).any fun w => decide
    (w.r ≤ S.V.weight+1-z ∧ w.n ≤ m+S.V.weight+1-(S.V.level+i+z))

def inspect (S : Schedule) (C : Frame) (L : Chain) (i : ℕ) :=
  (S.faces.getD i []).all (fun w => w.mix.test C L (S.V.level+i) w.r w.n (S.V.num (S.V.level+i))) &&
    (if i>S.top then S.covers i 0 (S.V.weight+1)
     else (List.range (C.B+C.U+1)).all (fun m => S.depth m i == 0 || S.covers i m (S.depth m i)))

def check (S : Schedule) (C : Frame) (L : Chain) :=
  decide (S.V.weight ≤ C.U) &&
  S.V.row.all (fun t => decide (t.1.wt = S.V.weight ∧ t.1.size ≤ S.V.level)) &&
  (List.range (C.B+1-S.V.level)).all (S.inspect C L)

theorem well (ht : S.check C L = true) : S.V.Well C.U := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ht
  exact ⟨ht.1.1,ht.1.2⟩

theorem measure [CharP k 2130706433] (hc : C.Contains H) (hd : lineX α ^ m ∣ tube α β H)
    (hx : L.vanish C.B C.U H) (ht : S.check C L = true) (hq : S.V.level+i ≤ C.B)
    (hm : m ≤ C.B+C.U) (hz : z ≤ S.depth m i ∨ S.top < i) :
    localX α ^ z ∣ Row.total S.V.row S.V.level (S.V.level+i) (center (Polynomial.C β) H) := by
  have he := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ht).2 i (List.mem_range.mpr (by omega))
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp he
  have hv := well ht
  have hw := hv.1
  refine Probe.tested hv _ fun j hj => ?_
  have hcov : ∃ w ∈ S.faces.getD i [], w.r ≤ S.V.weight+1-z ∧
      w.n ≤ m+S.V.weight+1-(S.V.level+i+z) := by
    split at hb
    · simp only [covers,List.any_eq_true,decide_eq_true_eq] at hb
      obtain ⟨w,hw',hr,hn⟩ := hb
      exact ⟨w,hw',by omega,by omega⟩
    have hh := List.all_eq_true.mp hb m (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true,beq_iff_eq,covers,List.any_eq_true,decide_eq_true_eq] at hh
    rcases hh with hh | ⟨w,hw',hr,hn⟩
    · omega
    exact ⟨w,hw',by omega,by omega⟩
  obtain ⟨w,hw',hr,hn⟩ := hcov
  rw [←Probe.action_product (Frame.shift hc _)]
  simpa only [show S.V.num (S.V.level+i) = S.V.factor (S.V.level+i) from funext (Probe.num_eq _ _)] using
    (Blend.test_zero (N:=j+(C.U-S.V.weight)) hc hd hx hq (by omega) (by omega)
      (List.all_eq_true.mp ha w hw'))

theorem bound [CharP k 2130706433] (hc : C.Contains H)
    (hx : L.vanish C.B C.U H) (ht : S.check C L = true) :
    (S.sheet C.B H).natDegree ≤ S.top := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [sheet,Row.sketch_coeff]
  split
  next hq =>
    by_contra hn
    have hh := measure hc (show lineX 0 ^ 0 ∣ tube (0:k) 0 H by simp) hx ht hq
      (Nat.zero_le _) (Or.inr hi) (z:=Polynomial.rootMultiplicity 0
        (Row.total S.V.row S.V.level (S.V.level+i) (center 0 H)) + 1)
    rw [map_zero] at hh
    exact Nat.not_succ_le_self _ ((Polynomial.le_rootMultiplicity_iff hn).mpr hh)
  rfl

theorem shifted [CharP k 2130706433] (hc : C.Contains H) (hb : H.totalDegree ≤ C.B)
    (hd : lineX α ^ m ∣ tube α β H) (hx : L.vanish C.B C.U H) (ht : S.check C L = true)
    (hm : m ≤ C.B+C.U) (i : ℕ) :
    localX α ^ S.depth m i ∣ (Polynomial.taylor (Polynomial.C β) (S.sheet C.B H)).coeff i := by
  rw [sheet,Row.sketch_shift _ _ hb,Row.sketch_coeff]
  split
  next hq => exact measure hc hd hx ht hq hm (Or.inl le_rfl)
  exact dvd_zero _

theorem weighted [CharP k 2130706433] (hc : C.Contains H) (hb : H.totalDegree ≤ C.B)
    (hd : lineX α ^ m ∣ tube α β H) (hx : L.vanish C.B C.U H) (ht : S.check C L = true)
    (hm : m ≤ C.B+C.U) (hw : S.style = .weighted) (hn : S.sheet C.B H ≠ 0) :
    S.right m ≤ order α β (S.sheet C.B H) := by
  refine (weightAt_iff (mt (Polynomial.taylor_eq_zero _ _).mp hn)).mpr fun j hj => ?_
  have h := (Polynomial.le_rootMultiplicity_iff hj).mpr (shifted hc hb hd hx ht hm j)
  rw [depth,if_pos hw] at h
  omega

theorem regular [CharP k 2130706433] (hc : C.Contains H)
    (hd : lineX α ^ m ∣ tube α β H) (hx : L.vanish C.B C.U H) (ht : S.check C L = true)
    (hm : m ≤ C.B+C.U) (hw : S.style ≠ .weighted) :
    Row.zeroOrder S.V.row S.V.level C.B H α β (S.left m) (S.right m) := by
  intro q hq
  by_cases ha : q < S.V.level
  · rw [Row.total_zero ha];exact dvd_zero _
  have hh := measure hc hd hx ht (i:=q-S.V.level) (by omega) hm (Or.inl le_rfl)
  rw [depth,if_neg hw,Nat.add_sub_of_le (by omega : S.V.level ≤ q)] at hh
  exact hh

def points (S : Schedule) (aux : Bool) (m : ℕ) :=
  match S.style with
  | .regular => 4 * min (S.left m + S.shift) (S.right m)
  | .quadratic => if aux then 4 * min (S.left m + S.shift) ((S.left m + S.right m + 1)/2)
                  else 4 * S.right m
  | .weighted => S.right m
def rate (S : Schedule) :=
  4 * S.V.level + match S.style with
    | .regular => 0
    | .quadratic => 4
    | .weighted => 2 * S.top
def extra (S : Schedule) (aux : Bool) :=
  match S.style with
  | .regular => 335280 * S.shift
  | .quadratic => if aux then 335280 * S.shift else 1048576
  | .weighted => 393216 * S.top

def account (S : Schedule) (aux : Bool) (μ : ι → ℕ) (d J : ℕ) : Prop :=
  (∑ i, S.points aux (μ i)) + d*S.rate ≤ 4*J + S.extra aux

theorem four (f : ι → ℕ) :
    (∑ i, 4*f i) = 4*(∑ i, f i) := (Finset.mul_sum ..).symm

theorem charge [CharP k 2130706433] (hc : C.Contains H)
    (hs : Sites pin msg μ H C.B d labels roots) (hd : d ≤ 132200)
    (hx : L.vanish C.B C.U H) (ht : S.check C L = true)
    (hm : ∀ i, μ i ≤ C.B+C.U) (hn : ¬ S.V.Dead C.B H)
    (htop : S.style = .quadratic → S.top ≤ 2) (hb : S.style = .weighted → S.top ≤ 15) :
    S.account false μ d (altitude d H) ∨ S.style = .quadratic ∧ S.account true μ d (altitude d H) := by
  obtain ⟨z,hz,hv⟩ := Row.survives hs.degree hs.distinct hs.many hn
  obtain ⟨J,hc',hJ⟩ := hs.hits z hz
  have he : (S.sheet C.B H).eval (roots z) = Row.value S.V.row S.V.level H (roots z) := by
    rw [sheet,Row.translate _ _ hs.degree,zero_add]
  have hev := he.trans_ne hv
  have hf : S.sheet C.B H ≠ 0 := by
    intro h
    exact hev (by rw [h,Polynomial.eval_zero])
  have hg := Row.sketch_height (d:=d) hf
  have hh := bound hc hx ht
  have hP := hs.heights z hz
  have hsize := hs.count
  by_cases hw : S.style = .weighted
  · left
    have hu := budget hs.inj hs.count hc' hJ hP hd (hh.trans (hb hw)) hev
    have h₁ := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
      weighted hc hs.degree (hs.contact i).divides hx ht (hm i) hw hf)
    have h₃ : 4*d*S.top + 786432*(S.sheet C.B H).natDegree ≤
        4*d*(S.sheet C.B H).natDegree + 786432*S.top := by
      have h := Nat.mul_le_mul_right (S.top-(S.sheet C.B H).natDegree)
        (by omega : 4*d ≤ 786432)
      have hh' : 4*d*(S.sheet C.B H).natDegree ≤ 4*d*S.top := Nat.mul_le_mul_left _ hh
      rw [Nat.mul_sub,Nat.mul_sub] at h
      omega
    simp only [account,points,rate,extra,hw]
    unfold Budget at hu
    change height d (S.sheet C.B H) + d*S.V.level ≤ altitude d H at hg
    nlinarith only [h₁,hg,hu,h₃]
  have hi (i : ι) := regular hc (hs.contact i).divides hx ht (hm i) hw
  have hdiv (i : ι) :
      localX (pin i) ^ (if i∈J then S.right (μ i) else S.left (μ i)) ∣
        (S.sheet C.B H).eval (roots z) := by
    rw [he]
    refine dvd_trans (pow_dvd_pow _ ?_) (Row.order hs.degree (hi i) (roots z))
    by_cases h : i ∈ J
    · rw [if_pos h,if_pos (hJ i h)]
    rw [if_neg h]
    split
    · exact min_le_right _ _
    exact le_rfl
  change height d (S.sheet C.B H) + d*S.V.level ≤ altitude d H at hg
  by_cases hq : S.style = .quadratic
  · have hj : ∀ i, Planes (pin i) (msg i) (S.sheet C.B H) (S.left (μ i)) (S.right (μ i)) := by
      intro i j
      have hh := shifted hc hs.degree (hs.contact i).divides hx ht (hm i) j
      rw [depth,if_neg hw] at hh
      exact hh
    rcases quad_budget hs.inj hs.count hc' hP hd (hh.trans (htop hq)) hev hj hdiv S.shift with ha|ha
    · left
      simp only [account,points,rate,extra,hq,Bool.false_eq_true,if_false,four]
      nlinarith only [ha,hg]
    refine Or.inr ⟨hq,?_⟩
    simp only [account,points,rate,extra,hq,if_true,four]
    nlinarith only [ha,hg]
  have hr : S.style = .regular := by cases h : S.style <;> simp_all only [not_true_eq_false]
  left
  let v (i : ι) := if i ∈ J then S.right (μ i) else S.left (μ i)
  have he' := roots_bound (J:=Finset.univ) (μ:=v) hs.inj hev (fun i _ => hdiv i)
  have hk := Row.height hP hv
  rw [he] at he'
  have hu : ∑ i, min (S.left (μ i) + S.shift) (S.right (μ i)) ≤
      (∑ i, v i) + (∑ i : ι, if i∈J then 0 else S.shift) := by
    rw [←Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold v
    split <;> omega
  have ha : ∑ i : ι, (if i∈J then 0 else S.shift) = 83820 * S.shift := by
    rw [← sum_filter_not_add_sum_filter (s:=Finset.univ) (fun i => i∈J)]
    have hh := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i => i∈J)
    simp only [filter_mem_eq_inter,univ_inter,hc',card_univ,hsize] at hh
    rw [sum_congr rfl (g:=fun _ => S.shift) (fun i hi => if_neg (mem_filter.mp hi).2),
      sum_congr rfl (g:=fun _ => 0) (fun i hi => if_pos (mem_filter.mp hi).2),
      sum_const,sum_const_zero,smul_eq_mul,add_zero]
    congr 1;omega
  rw [ha] at hu
  simp only [account,points,rate,extra,hr,four]
  nlinarith only [he',hk,hu]

end Schedule

structure Ledger where
  cap : ℕ
  degree : ℕ
  price : ℕ
  refund : ℕ
  fees : List ℕ

namespace Ledger

def fee (T : Ledger) (m : ℕ) := T.fees.getD m 0
def total (T : Ledger) (d : ℕ) := T.price + T.refund*(T.degree-d)

variable {T : Ledger} {S : Schedule} {aux : Bool} {v : ℕ}

def contract (T : Ledger) (C : Frame) (S : Schedule) (aux : Bool) (v : ℕ) :=
  decide (v*S.rate ≤ 262144*T.refund) &&
    (List.range (C.B+C.U+1)).all fun m =>
      decide (262144*T.fee m + v*(4*T.cap + S.extra aux) ≤
        262144*T.price + v*(262144*S.points aux m + T.degree*S.rate))

theorem contracted (ht : T.contract C S aux v = true)
    (hd : d ≤ T.degree) (hl : j ≤ T.cap) (hm : m ≤ C.B+C.U) :
    262144*T.fee m + v*(4*j + S.extra aux) ≤
        262144*T.total d + v*(262144*S.points aux m + d*S.rate) := by
  obtain ⟨hr,hh⟩ := Bool.and_eq_true_iff.mp ht
  have hx := of_decide_eq_true (List.all_eq_true.mp hh m (List.mem_range.mpr (by omega)))
  have hy := Nat.mul_le_mul_right (T.degree-d) (of_decide_eq_true hr)
  have he := Nat.mul_le_mul_left v (Nat.mul_le_mul_left 4 hl)
  have hz : v*S.rate*(T.degree-d) + v*S.rate*d = v*S.rate*T.degree := by
    rw [← Nat.mul_add,Nat.sub_add_cancel hd]
  unfold total
  nlinarith only [hx,hy,he,hz]

theorem limit (ht : T.contract C S aux v = true)
    (hd : d ≤ T.degree) (hl : j ≤ T.cap) (hm : ∀ i, μ i ≤ C.B+C.U) (hn : Fintype.card ι = 262144)
    (he : S.account aux μ d j) :
    (∑ i, T.fee (μ i)) ≤ 262144 * T.total d := by
  have hu := Finset.sum_le_sum (s:=Finset.univ) fun i _ => contracted ht hd hl (hm i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,hn,
    smul_eq_mul] at hu
  unfold Schedule.account at he
  have hx := Nat.mul_le_mul_left v (Nat.mul_le_mul_left 262144 he)
  nlinarith only [hu,hx]

end Ledger

structure Bid where
  plan : Schedule
  primary : ℕ
  secondary : ℕ

def Bid.test (B : Bid) (T : Ledger) (C : Frame) (L : Chain) :=
  B.plan.check C L && T.contract C B.plan false B.primary &&
    (if B.plan.style = .quadratic then decide (B.plan.top ≤ 2) && T.contract C B.plan true B.secondary
     else decide (B.plan.style ≠ .weighted ∨ B.plan.top ≤ 15))

variable {T : Ledger} {B : Bid}

theorem Bid.fund [CharP k 2130706433] (hc : C.Contains H)
    (hs : Sites pin msg μ H C.B d labels roots) (hd : d ≤ T.degree) (he : d ≤ 132200)
    (hj : altitude d H ≤ T.cap) (hm : ∀ i, μ i ≤ C.B+C.U)
    (hx : L.vanish C.B C.U H) (ht : B.test T C L = true)
    (hn : 262144*T.total d < ∑ i, T.fee (μ i)) :
    Chain.vanish (B.plan.V::L) C.B C.U H := by
  obtain ⟨hh,h₂⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨ha,h₁⟩ := Bool.and_eq_true_iff.mp hh
  intro V hV
  rcases List.mem_cons.mp hV with hV|hV
  · subst V
    refine ⟨?_,Schedule.well ha⟩
    by_contra hv
    have hu : B.plan.style = .quadratic → B.plan.top ≤ 2 := by
      intro hq
      rw [if_pos hq] at h₂
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp h₂).1
    have hw : B.plan.style = .weighted → B.plan.top ≤ 15 := by
      intro h
      rw [if_neg (by simp [h])] at h₂
      exact (of_decide_eq_true h₂).resolve_left (not_not.mpr h)
    rcases Schedule.charge hc hs he hx ha hm hv hu hw with h | ⟨hq,h⟩
    · exact hn.not_ge (Ledger.limit h₁ hd hj hm hs.count h)
    rw [if_pos hq] at h₂
    exact hn.not_ge (Ledger.limit (Bool.and_eq_true_iff.mp h₂).2 hd hj hm hs.count h)
  exact hx _ hV

namespace Ledger

def run (T : Ledger) (C : Frame) : Chain → List Bid → Bool
  | _, [] => true
  | L, D::T' => D.test T C L && run T C (D.plan.V::L) T'

def history : Chain → List Bid → Chain
  | L, [] => L
  | L, D::T => history (D.plan.V::L) T

theorem process [CharP k 2130706433] (hc : C.Contains H)
    (hs : Sites pin msg μ H C.B d labels roots) (hd : d ≤ T.degree) (he : d ≤ 132200)
    (hj : altitude d H ≤ T.cap) (hm : ∀ i, μ i ≤ C.B+C.U)
    (hn : 262144*T.total d < ∑ i, T.fee (μ i))
    (hx : L.vanish C.B C.U H) (laws : List Bid) (ht : T.run C L laws = true) :
    (history L laws).vanish C.B C.U H := by
  induction laws generalizing L with
  | nil => exact hx
  | cons D laws ih =>
    simp only [run,Bool.and_eq_true] at ht
    exact ih (Bid.fund hc hs hd he hj hm hx ht.1 hn) ht.2

structure Proof where
  bids : List Bid
  last : Witness
  proof : List Witness.Patch

def check (T : Ledger) (C : Frame) (W : Wants) (P : Proof) :=
  T.run C [] P.bids && Witness.finalCheck C W (history [] P.bids) P.last P.proof

theorem sound [CharP k 2130706433] {W : Wants} (hc : C.Contains H) (hw : Witness.Present C W H)
    (hs : Sites pin msg μ H C.B d labels roots) (hd : d ≤ T.degree) (he : d ≤ 132200)
    (hj : altitude d H ≤ T.cap) (hm : ∀ i, μ i ≤ C.B+C.U)
    {P : Proof} (ht : T.check C W P = true) :
    (∑ i, T.fee (μ i)) ≤ 262144*T.total d := by
  by_contra! hn
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ht
  exact Witness.finish hc hw (process hc hs hd he hj hm hn (by simp [Chain.vanish]) _ ha) hb
end Ledger
end Crest
end Aster71.Swell.Lens
end
end UnitCrestRow

section UnitCrestGrant
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 19000
noncomputable section
namespace Aster71.Swell.Lens
open Aster71.Contact Aster71.Bevel MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ} {ι₀ : Type}
  {labels : Finset ι₀} {roots : ι₀ → Polynomial k} {C : Frame} {D : Law} {L : Chain} {M : ℕ}
  {P : Polynomial k} {row : Row}

namespace Crest
variable {T U : Ledger} {S : Schedule} {B : Bid} {v : ℕ}

def Schedule.across (S : Schedule) : Schedule := { S with style := .regular, shift := 2 }

theorem Schedule.across_test (ht : S.check C L = true) (hq : S.style = .quadratic) :
    S.across.check C L = true := by
  have he : S.across.depth = S.depth := by
    funext x i
    simp [depth,across,left,right,hq]
  have hi : S.across.inspect C L = S.inspect C L := by
    funext j
    rw [inspect,inspect,he]
    rfl
  rw [check,hi]
  exact ht

def Ledger.dual (U : Ledger) (C : Frame) (S : Schedule) (v w : ℕ) :=
  (List.range (C.B+C.U+1)).all fun m =>
    decide (262144*U.fee m + v*(4*U.cap + S.extra true) + w*(4*U.cap + S.across.extra false) ≤
      262144*U.price + v*(262144*S.points true m + U.degree*S.rate) +
        w*(262144*S.across.points false m + U.degree*S.across.rate))

theorem Ledger.joint (ht : U.dual C S v w = true)
    (hd : d = U.degree) (hl : j ≤ U.cap) (hm : ∀ i, μ i ≤ C.B+C.U) (hn : Fintype.card ι = 262144)
    (he : S.account true μ d j) (hf : S.across.account false μ d j) :
    (∑ i, U.fee (μ i)) ≤ 262144 * U.total d := by
  have hu := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    of_decide_eq_true (List.all_eq_true.mp ht (μ i) (List.mem_range.mpr (Nat.lt_succ_of_le (hm i))))
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,hn,
    smul_eq_mul] at hu
  subst d
  unfold Schedule.account at he hf
  have hx := Nat.mul_le_mul_left v (Nat.mul_le_mul_left 262144
    (he.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hl) _)))
  have hy := Nat.mul_le_mul_left w (Nat.mul_le_mul_left 262144
    (hf.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hl) _)))
  rw [total,Nat.sub_self,mul_zero,add_zero]
  nlinarith only [hu,hx,hy]
def Bid.double (B : Bid) (w : ℕ) (T U : Ledger) (C : Frame) (L : Chain) :=
  B.plan.check C L && (T.contract C B.plan false B.primary || U.contract C B.plan false B.primary) &&
    (if B.plan.style = .quadratic then decide (B.plan.top ≤ 2) && U.dual C B.plan B.secondary w
     else decide (B.plan.style ≠ .weighted ∨ B.plan.top ≤ 15))



theorem Bid.fundBoth [CharP k 2130706433] (hc : C.Contains H)
    (hs : Sites pin msg μ H C.B d labels roots) (hd : d ≤ T.degree) (he : d ≤ 132200)
    (hj : altitude d H ≤ T.cap) (hm : ∀ i, μ i ≤ C.B+C.U)
    (hx : L.vanish C.B C.U H) (ht : B.double w T U C L = true)
    (hu' : d = U.degree) (hj' : altitude d H ≤ U.cap)
    (hn' : 262144*U.total d < ∑ i, U.fee (μ i))
    (hn : 262144*T.total d < ∑ i, T.fee (μ i)) :
    Chain.vanish (B.plan.V::L) C.B C.U H := by
  obtain ⟨hh,h₂⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨ha,h₁⟩ := Bool.and_eq_true_iff.mp hh
  intro V hV
  rcases List.mem_cons.mp hV with hV|hV
  · subst V
    refine ⟨?_,Schedule.well ha⟩
    by_contra hv
    have hu : B.plan.style = .quadratic → B.plan.top ≤ 2 := by
      intro hq
      rw [if_pos hq] at h₂
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp h₂).1
    have hw : B.plan.style = .weighted → B.plan.top ≤ 15 := by
      intro h
      rw [if_neg (by simp [h])] at h₂
      exact (of_decide_eq_true h₂).resolve_left (not_not.mpr h)
    rcases Schedule.charge hc hs he hx ha hm hv hu hw with h | ⟨hq,h⟩
    · rcases Bool.or_eq_true_iff.mp h₁ with paid | paid
      · exact hn.not_ge (Ledger.limit paid hd hj hm hs.count h)
      · exact hn'.not_ge (Ledger.limit paid hu'.le hj' hm hs.count h)
    rw [if_pos hq] at h₂
    have hg : ¬ B.plan.across.V.Dead C.B H := hv
    have hh := Schedule.charge hc hs he hx (Schedule.across_test ha hq) hm hg
      (by simp [Schedule.across]) (by simp [Schedule.across])
    have hf := hh.resolve_right (by simp [Schedule.across])
    exact hn'.not_ge (Ledger.joint (Bool.and_eq_true_iff.mp h₂).2 hu' hj' hm hs.count h hf)
  exact hx _ hV

namespace Duplex

def run (T U : Ledger) (C : Frame) : Chain → List (Bid × ℕ) → Bool
  | _, [] => true
  | L, D::T' => D.1.double D.2 T U C L && run T U C (D.1.plan.V::L) T'

def history : Chain → List (Bid × ℕ) → Chain
  | L, [] => L
  | L, D::T => history (D.1.plan.V::L) T

theorem process [CharP k 2130706433] (hc : C.Contains H)
    (hs : Sites pin msg μ H C.B d labels roots) (hd : d ≤ T.degree) (he : d ≤ 132200)
    (hj : altitude d H ≤ T.cap) (hm : ∀ i, μ i ≤ C.B+C.U)
    (hu : d = U.degree) (hj' : altitude d H ≤ U.cap)
    (hn' : 262144*U.total d < ∑ i, U.fee (μ i))
    (hn : 262144*T.total d < ∑ i, T.fee (μ i))
    (hx : L.vanish C.B C.U H) (laws : List (Bid × ℕ)) (ht : run T U C L laws = true) :
    (history L laws).vanish C.B C.U H := by
  induction laws generalizing L with
  | nil => exact hx
  | cons D laws ih =>
    simp only [run,Bool.and_eq_true] at ht
    exact ih (Bid.fundBoth hc hs hd he hj hm hx ht.1 hu hj' hn' hn) ht.2

structure Proof where
  bids : List (Bid × ℕ)
  last : Witness
  proof : List Witness.Patch

def check (T U : Ledger) (C : Frame) (W : Wants) (P : Proof) :=
  run T U C [] P.bids && Witness.finalCheck C W (history [] P.bids) P.last P.proof

theorem sound [CharP k 2130706433] {W : Wants} (hc : C.Contains H) (hw : Witness.Present C W H)
    (hs : Sites pin msg μ H C.B d labels roots) (hd : d ≤ T.degree) (he : d ≤ 132200)
    (hj : altitude d H ≤ T.cap) (hm : ∀ i, μ i ≤ C.B+C.U)
    (hu : d = U.degree) (hj' : altitude d H ≤ U.cap)
    {P : Proof} (ht : check T U C W P = true) :
    (∑ i, U.fee (μ i)) ≤ 262144*U.total d ∨
    (∑ i, T.fee (μ i)) ≤ 262144*T.total d := by
  by_contra! hn
  obtain ⟨hn',hn⟩ := hn
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ht
  exact Witness.finish hc hw (process hc hs hd he hj hm hu hj' hn' hn (by simp [Chain.vanish]) _ ha) hb
end Duplex
end Crest
end Aster71.Swell.Lens
end
end UnitCrestGrant
