import ProximityPrize.SubmissionBinaryLower.B6401ContactKerD
import ProximityPrize.SubmissionBinaryLower.B6401QuotInterp
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Polynomial.GaussLemma

-- Source unit HomogeneousContact6407.lean
section UnitOfHomogeneousContact6407
set_option Elab.async false

-- merged module ShearOrdinate6407
section Merged_ShearOrdinate6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ShearOrdinate

open Polynomial B6401ContactKerD

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
local notation (priority := high) "X" => Polynomial.X

/-- Padded resultant invariance under translating the slope when the first
input already has its exact slope degree. -/
theorem slope_resultant_translation {R : Type*} [CommRing R] (f g : R[X]) (a : R) (d s : ℕ)
    (df : f.natDegree=d) (dg : g.natDegree≤ s) :
    (taylor a f).resultant (taylor a g) d s=f.resultant g d s := by
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le dg
  have tf : (taylor a f).natDegree=d := (natDegree_taylor _ _).trans df
  have tg : (taylor a g).natDegree=g.natDegree := natDegree_taylor _ _
  conv_lhs => arg 4; rw [e,←tg]
  conv_rhs => arg 4; rw [e]
  rw [resultant_add_right_deg _ _ _ _ k le_rfl,resultant_add_right_deg _ _ _ _ k le_rfl]
  have lc : (taylor a f).coeff d=f.coeff d := by
    calc
      _ = (taylor a f).leadingCoeff := by rw [←tf,coeff_natDegree]
      _ = f.leadingCoeff := leadingCoeff_taylor _ _
      _ = _ := by rw [←coeff_natDegree,df]
  have e := resultant_taylor f g a
  rw [natDegree_taylor,natDegree_taylor,df] at e
  rw [lc,tg,e]

variable {K : Type*} [Field K] [CharP K 2]

private noncomputable abbrev spatialMap : K[X]→+*RatFunc K := algebraMap K[X] (RatFunc K)

noncomputable def shearOffset (a : K[X]) : (RatFunc K)[X] :=
  C (spatialMap a.derivative / spatialMap a)*X

/-- The top cancellation in the slope-free coefficient of the transformed
factor. The quotient is taken in the spatial fraction field. -/
theorem slope_free_cap (f h : BiPoly K)
    (fdeg : f.natDegree≤5) (hdeg : h.natDegree=4)
    (lead : f.coeff 5=(h.coeff 4).derivative) :
    (f.map spatialMap + shearOffset (h.coeff 4)*h.map spatialMap).natDegree≤4 := by
  let a := h.coeff 4
  let B : RatFunc K := spatialMap a.derivative / spatialMap a
  let g := h.map (spatialMap (K:=K))
  have hn : h≠0 := by intro z; simp [z] at hdeg
  have an : a≠0 := by
    dsimp only [a]
    rw [←hdeg,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hn
  have ae : spatialMap a≠0 := by
    intro z
    exact an ((IsFractionRing.injective K[X] (RatFunc K)) (z.trans (map_zero _).symm))
  have capg : g.natDegree≤4 := natDegree_map_le.trans hdeg.le
  have shape : shearOffset a*g=(C B*g)*X := by unfold shearOffset; dsimp only [B]; ring
  have deg : (f.map spatialMap + shearOffset a*g).natDegree≤5 := by
    rw [shape]
    apply (natDegree_add_le _ _).trans
    apply max_le (natDegree_map_le.trans fdeg)
    apply natDegree_mul_le.trans
    have e : (C B*g).natDegree≤4 := natDegree_C_mul_le _ _ |>.trans capg
    have x : (X : (RatFunc K)[X]).natDegree≤1 := natDegree_X_le
    omega
  change (f.map spatialMap + shearOffset a*g).natDegree≤4
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rcases eq_or_ne j 5 with rfl|ne
  · rw [shape,coeff_add,coeff_map,show (5:ℕ)=4+1 by decide,coeff_mul_X,coeff_C_mul]
    change spatialMap (f.coeff 5) + B*(g.coeff 4)=0
    have cg : g.coeff 4=spatialMap a := coeff_map _ _
    rw [cg,lead]
    have cancel : B*spatialMap a=spatialMap a.derivative := div_mul_cancel₀ _ ae
    rw [cancel]
    exact CharTwo.add_self_eq_zero _
  · exact coeff_eq_zero_of_natDegree_lt (deg.trans_lt (by omega))


end ProximityPrize.SubmissionBinaryLower.B6407ShearOrdinate

end Merged_ShearOrdinate6407

-- merged module ScaledShearPullback6407
section Merged_ScaledShearPullback6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback
open Polynomial B6401ContactKerD B6401QuotInterp
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1200000
local notation (priority := high) "X" => Polynomial.X
variable {K : Type*} [Field K]

/-- The integral pullback obtained by substituting (Y\mapsto aY)
and (R\mapsto aR+a'Y). -/
noncomputable def pullback (a : K[X]) : ContactPoly K →+* ContactPoly K :=
  (compRingHom (C (C a)*X+C (C a.derivative*X))).comp
    (mapRingHom (compRingHom (C a*X)))

private theorem comp_inj {R : Type*} [CommRing R] [IsDomain R] (p : R[X])
    (hn : p.coeff 1≠0) : Function.Injective (compRingHom p) := by
  apply (injective_iff_map_eq_zero (compRingHom p)).mpr
  intro f zero
  change f.comp p=0 at zero
  rcases comp_eq_zero_iff.mp zero with z | ⟨_,e⟩
  · exact z
  · exact False.elim (hn (by rw [e,coeff_C_of_ne_zero (by decide)]))

private theorem affine_inj {R : Type*} [CommRing R] [IsDomain R] (a b : R)
    (an : a≠0) : Function.Injective (compRingHom (C a*X+C b)) :=
  comp_inj _ (by simp [coeff_add,coeff_C_mul,coeff_X,coeff_C_of_ne_zero (by decide : (1:ℕ)≠0),an])

theorem injective_pullback (a : K[X]) (an : a≠0) : Function.Injective (pullback a) := by
  have sy : Function.Injective (compRingHom (C a*X)) := by
    simpa only [map_zero,add_zero] using affine_inj a 0 an
  have sr := affine_inj (C a : BiPoly K) (C a.derivative*X : BiPoly K) (C_ne_zero.mpr an)
  intro f g eq
  have eq' :
      (f.map (compRingHom (C a*X))).comp (C (C a)*X+C (C a.derivative*X)) =
      (g.map (compRingHom (C a*X))).comp (C (C a)*X+C (C a.derivative*X)) := eq
  have same : f.map (compRingHom (C a*X)) = g.map (compRingHom (C a*X)) := sr eq'
  exact Polynomial.map_injective _ sy same



end ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback

end Merged_ScaledShearPullback6407

-- merged module ScaledShearWeight6407
section Merged_ScaledShearWeight6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback
open Polynomial B6401ContactKerD B6401QuotInterp
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
local notation (priority := high) "X" => Polynomial.X
variable {K : Type*} [Field K]

theorem add_weight (w B : ℕ) (F G : ContactPoly K)
    (hf : wdeg w F≤ B) (hg : wdeg w G≤ B) : wdeg w (F+G)≤ B := by
  rw [wdeg_le_iff] at hf hg ⊢
  intro k j i ne
  simp only [coeff_add] at ne
  by_cases z : ((F.coeff k).coeff j).coeff i=0
  · rw [z,zero_add] at ne
    exact hg k j i ne
  · exact hf k j i z

theorem sum_weight {I : Type*} (w B : ℕ) (S : Finset I) (F : I→ ContactPoly K)
    (h : ∀ i∈S,wdeg w (F i)≤ B) : wdeg w (∑ i∈S,F i)≤ B := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [wdeg]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact add_weight w B _ _ (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem mul_weight (w : ℕ) (F G : ContactPoly K) :
    wdeg w (F*G)≤ wdeg w F+wdeg w G := by
  by_cases f : F=0
  · simp [f,wdeg]
  by_cases g : G=0
  · simp [g,wdeg]
  exact (wdeg_mul w f g).le

theorem pow_weight (w : ℕ) (F : ContactPoly K) (n : ℕ) :
    wdeg w (F^n)≤ n*wdeg w F := by
  induction n with
  | zero => simp [wdeg,coeff_one]
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul]
    exact (mul_weight _ _ _).trans (Nat.add_le_add_right ih _)

theorem const_weight (w : ℕ) (p : K[X]) : wdeg w (C (C p) : ContactPoly K)≤ p.natDegree := by
  rw [wdeg_le_iff]
  intro k j i ne
  by_cases hk : k=0
  · subst k
    by_cases hj : j=0
    · subst j
      simp only [coeff_C_zero] at ne
      simpa using le_natDegree_of_ne_zero ne
    · exact False.elim (ne (by simp [coeff_C_of_ne_zero hj]))
  · exact False.elim (ne (by simp [coeff_C_of_ne_zero hk]))

theorem pb_spatial (a p : K[X]) : pullback a (C (C p))=C (C p) := by
  simp [pullback]

theorem pb_y (a : K[X]) : pullback a cY=C (C a)*cY := by
  simp [pullback,cY,Polynomial.map_mul,Polynomial.map_C]

theorem pb_r (a : K[X]) : pullback a cR=C (C a)*cR+C (C a.derivative)*cY := by
  simp [pullback,cY,cR,map_mul]

theorem y_weight (w : ℕ) : wdeg w (cY : ContactPoly K)≤ w := by
  simp [wdeg,cY,coeff_one]

theorem r_weight (w : ℕ) : wdeg w (cR : ContactPoly K)≤ w-1 := by
  simp [wdeg,cR,coeff_one]

theorem weight_pullback (w : ℕ) (hw : 1≤ w) (a : K[X]) (G : ContactPoly K) :
    wdeg w (pullback a G)≤ wdeg (w+a.natDegree) G := by
  let t := a.natDegree
  let B := wdeg (w+t) G
  have hy : wdeg w (pullback a cY)≤ w+t := by
    rw [pb_y]
    exact (mul_weight _ _ _).trans (by have c := const_weight w a; have y := y_weight (K:=K) w; omega)
  have hr : wdeg w (pullback a cR)≤ w+t-1 := by
    rw [pb_r]
    apply add_weight
    · exact (mul_weight _ _ _).trans (by have c := const_weight w a; have y := r_weight (K:=K) w; omega)
    · by_cases hd : a.derivative=0
      · simp [hd,wdeg]
      · have pos : t≠0 := fun e => hd (derivative_of_natDegree_zero e)
        exact (mul_weight _ _ _).trans (by
          have c := const_weight w a.derivative
          have y := y_weight (K:=K) w
          have d := natDegree_derivative_le a
          change a.derivative.natDegree≤ t-1 at d
          omega)
  have base := (wdeg_le_iff (w+t) B G).mp le_rfl
  change wdeg w (pullback a G)≤ B
  rw [G.as_sum_support_C_mul_X_pow,map_sum]
  apply sum_weight
  intro k hk
  have ex : C (G.coeff k)=∑ j∈(G.coeff k).support,
      (C (C ((G.coeff k).coeff j)) : ContactPoly K)*cY^j := by
    nth_rw 1 [(G.coeff k).as_sum_support_C_mul_X_pow]
    simp only [map_sum,map_mul,map_pow,cY]
  rw [ex,Finset.sum_mul,map_sum]
  apply sum_weight
  intro j hj
  let p := (G.coeff k).coeff j
  have pn : p≠0 := mem_support_iff.mp hj
  have bound : p.natDegree+j*(w+t)+k*(w+t-1)≤ B :=
    base k j _ (leadingCoeff_ne_zero.mpr pn)
  simp only [map_mul,map_pow,pb_spatial]
  have hp := const_weight w p
  have y := (pow_weight w (pullback a cY) j).trans (Nat.mul_le_mul_left j hy)
  have r := (pow_weight w (pullback a cR) k).trans (Nat.mul_le_mul_left k hr)
  exact (mul_weight _ _ _).trans ((Nat.add_le_add ((mul_weight _ _ _).trans (Nat.add_le_add hp y)) r).trans bound)

end ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback

end Merged_ScaledShearWeight6407

-- merged module ScaledShearContact6407
section Merged_ScaledShearContact6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback
open Polynomial B6401ContactKerD B6401QuotInterp
set_option autoImplicit false
set_option maxHeartbeats 900000
local notation (priority := high) "X" => Polynomial.X
variable {K : Type*} [Field K] [CharP K 2]

theorem contact_spatial (p : K[X]) :
    contactDeriv (C (C p) : ContactPoly K)=C (C p.derivative) := by
  apply Polynomial.ext
  intro k
  apply Polynomial.ext
  intro j
  rcases k with _|(_|k) <;> rcases j with _|j <;>
    simp [coeff_contactDeriv, coeff_dXBi, coeff_C, Finsupp.single_apply]

theorem commutes_contact (a : K[X]) (squareDerivative : a.derivative.derivative=0)
    (G : ContactPoly K) : contactDeriv (pullback a G)=pullback a (contactDeriv G) := by
  let P (g : ContactPoly K) : Prop := contactDeriv (pullback a g)=pullback a (contactDeriv g)
  have add (g h : ContactPoly K) (hg : P g) (hh : P h) : P (g+h) := by
    dsimp only [P] at *
    rw [map_add,contactDeriv_add,hg,hh,contactDeriv_add,map_add]
  have mul (g h : ContactPoly K) (hg : P g) (hh : P h) : P (g*h) := by
    dsimp only [P] at *
    rw [map_mul,contactDeriv_mul,hg,hh,contactDeriv_mul,map_add,map_mul,map_mul]
  have base (p : K[X]) : P (C (C p)) := by
    dsimp only [P]
    rw [pb_spatial,contact_spatial,pb_spatial]
  have pow (g : ContactPoly K) (hg : P g) (n : ℕ) : P (g^n) := by
    induction n with
    | zero =>
      rw [pow_zero]
      have h := base 1
      simpa only [map_one] using h
    | succ n ih => rw [pow_succ]; exact mul _ _ ih hg
  have hy : P cY := by
    dsimp only [P]
    rw [pb_y,contactDeriv_mul,contact_spatial,contactDeriv_cY,pb_r]
    exact add_comm _ _
  have hr : P cR := by
    dsimp only [P]
    rw [pb_r,contactDeriv_add,contactDeriv_mul,contactDeriv_mul,
      contact_spatial,contact_spatial,squareDerivative,contactDeriv_cY,contactDeriv_cR]
    simpa only [map_zero,mul_zero,zero_mul,add_zero,zero_add] using
      (CharTwo.add_self_eq_zero (C (C a.derivative)*cR : ContactPoly K))
  have inner (p : BiPoly K) : P (C p) := by
    induction p using Polynomial.induction_on' with
    | add x y hx hy => rw [map_add]; exact add _ _ hx hy
    | monomial j p =>
      rw [←C_mul_X_pow_eq_monomial, map_mul, map_pow]
      exact mul _ _ (base p) (pow _ hy _)
  change P G
  induction G using Polynomial.induction_on' with
  | add x y hx hy => exact add _ _ hx hy
  | monomial k p =>
    rw [←C_mul_X_pow_eq_monomial]
    exact mul _ _ (inner p) (pow _ hr _)

end ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback

end Merged_ScaledShearContact6407

-- merged module HomogeneousContact6407
section Merged_HomogeneousContact6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
local notation (priority := high) "X" => Polynomial.X
local notation "PP" R => Polynomial (Polynomial R)

section Ring
variable {R : Type*} [CommRing R]

def Homogeneous (d : ℕ) (P : PP R) : Prop :=
  ∀ k j, k+j≠d → (P.coeff k).coeff j=0

noncomputable def dehom : (PP R)→+*R[X] := mapRingHom (evalRingHom 1)

noncomputable def homogenize (d : ℕ) (p : R[X]) : PP R :=
  ∑ k∈Finset.range (d+1), monomial k (monomial (d-k) (p.coeff k))

theorem homogenize_coeff (d k j : ℕ) (p : R[X]) :
    ((homogenize d p).coeff k).coeff j=if k+j=d then p.coeff k else 0 := by
  classical
  unfold homogenize
  simp only [finsetSum_coeff,coeff_monomial]
  by_cases hk : k∈Finset.range (d+1)
  · rw [Finset.sum_eq_single k]
    · have h : k≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases e : k+j=d
      · have : d-k=j := by omega
        simp [e,this]
      · have : d-k≠j := by omega
        simp [e,this]
    · intro i _ ne
      simp [ne]
    · exact fun e => False.elim (e hk)
  · have h : ¬k+j=d := by
      simp only [Finset.mem_range,not_lt] at hk
      omega
    rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i hi
    have ne : i≠k := fun e => hk (e ▸ hi)
    simp [ne]

theorem homogeneous_homogenize (d : ℕ) (p : R[X]) : Homogeneous d (homogenize d p) := by
  intro k j ne
  rw [homogenize_coeff,if_neg ne]

theorem eval_coeff_of_homogeneous {d : ℕ} {P : PP R}
    (hP : Homogeneous d P) (k : ℕ) :
    (dehom P).coeff k=if k≤ d then (P.coeff k).coeff (d-k) else 0 := by
  change (P.map (evalRingHom 1)).coeff k=_
  rw [coeff_map]
  change (P.coeff k).eval 1=_
  by_cases h : k≤ d
  · rw [if_pos h]
    have e : P.coeff k=monomial (d-k) ((P.coeff k).coeff (d-k)) := by
      ext j
      by_cases e : j=d-k
      · subst j
        simp
      · have ne : d-k≠j := Ne.symm e
        rw [coeff_monomial,Finsupp.single_apply,if_neg ne]
        exact hP k j (by omega)
    conv_lhs => rw [e]
    simp
  · rw [if_neg h]
    have e : P.coeff k=0 := by
      ext j
      exact hP k j (by omega)
    rw [e,eval_zero]

theorem dehom_degree {P : PP R} {d : ℕ} (hP : Homogeneous d P) : (dehom P).natDegree≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [eval_coeff_of_homogeneous hP,if_neg (by omega)]

theorem dehom_homogenize (d : ℕ) (p : R[X]) (hp : p.natDegree≤ d) :
    dehom (homogenize d p)=p := by
  ext k
  rw [eval_coeff_of_homogeneous (homogeneous_homogenize d p)]
  split_ifs with h
  · rw [homogenize_coeff,if_pos (by omega)]
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem dehom_inj_on {P Q : PP R} {d : ℕ}
    (hP : Homogeneous d P) (hQ : Homogeneous d Q) (e : dehom P=dehom Q) : P=Q := by
  ext k j
  by_cases h : k+j=d
  · have eq := congrArg (fun p : R[X] => p.coeff k) e
    rw [eval_coeff_of_homogeneous hP,eval_coeff_of_homogeneous hQ,
      if_pos (by omega),if_pos (by omega),show d-k=j by omega] at eq
    exact eq
  · rw [hP k j h,hQ k j h]

theorem homogeneous_mul {P Q : PP R} {d e : ℕ}
    (hp : Homogeneous d P) (hq : Homogeneous e Q) : Homogeneous (d+e) (P*Q) := by
  intro k j bad
  rw [coeff_mul,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro uv hu
  have outer := Finset.mem_antidiagonal.mp hu
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro xy hx
  have inner := Finset.mem_antidiagonal.mp hx
  by_cases a : uv.1+xy.1=d
  · rw [hq uv.2 xy.2 (by omega),mul_zero]
  · rw [hp uv.1 xy.1 a,zero_mul]

end Ring

end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

end Merged_HomogeneousContact6407
end UnitOfHomogeneousContact6407

-- Source unit HomogeneousShearDivisibility6407.lean
section UnitOfHomogeneousShearDivisibility6407
set_option Elab.async false

-- merged module ReducedDenominator6407
section Merged_ReducedDenominator6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback

open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {K : Type*} [Field K] [CharP K 2]

theorem derivative_twice_zero (a : K[X]) : a.derivative.derivative=0 := by
  ext n
  rw [coeff_derivative,coeff_derivative,coeff_zero]
  rcases Nat.mod_two_eq_zero_or_one n with even | odd
  · have h : ((n+1+1:ℕ):K)=0 := (CharP.cast_eq_zero_iff K 2 _).mpr (by omega)
    simp only [Nat.cast_add,Nat.cast_one] at h
    simp [h]
  · have h : ((n+1:ℕ):K)=0 := (CharP.cast_eq_zero_iff K 2 _).mpr (by omega)
    simp only [Nat.cast_add,Nat.cast_one] at h
    simp [h]

noncomputable def denominator (a : K[X]) : K[X] :=
  a / EuclideanDomain.gcd a a.derivative

theorem denominator_nonzero_and_relation (a : K[X]) (an : a≠0) :
    denominator a≠0 ∧ denominator a*a.derivative=(denominator a).derivative*a := by
  let g := EuclideanDomain.gcd a a.derivative
  have ga : g∣a := EuclideanDomain.gcd_dvd_left _ _
  have gd : g∣a.derivative := EuclideanDomain.gcd_dvd_right _ _
  have gn : g≠0 := fun z => an (by simpa [z] using ga)
  have fact : g*denominator a=a := EuclideanDomain.mul_div_cancel' gn ga
  have eg := congrArg derivative (EuclideanDomain.gcd_eq_gcd_ab a a.derivative)
  simp only [derivative_add,derivative_mul,derivative_twice_zero,zero_mul,zero_add] at eg
  have dg : g∣g.derivative := by
    rw [eg]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left gd _) (dvd_mul_of_dvd_left ga _))
      (dvd_mul_of_dvd_left gd _)
  have zg : g.derivative=0 := by
    by_cases h : g.natDegree=0
    · exact derivative_of_natDegree_zero h
    by_contra nz
    exact ((Nat.not_le_of_lt (natDegree_derivative_lt h))
      (natDegree_le_of_dvd dg nz))
  have rel := congrArg derivative fact
  rw [derivative_mul,zg,zero_mul,zero_add] at rel
  constructor
  · intro z
    apply an
    rw [←fact,z,mul_zero]
  · calc
      denominator a*a.derivative = denominator a*(g*(denominator a).derivative) :=
        congrArg (denominator a * ·) rel.symm
      _ = (denominator a).derivative*(g*denominator a) := by ring
      _ = (denominator a).derivative*a := congrArg ((denominator a).derivative * ·) fact

end ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback

end Merged_ReducedDenominator6407

-- merged module HomogeneousShearDivisibility6407
section Merged_HomogeneousShearDivisibility6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

open Polynomial B6407ScaledShearPullback
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
local notation (priority := high) "X" => Polynomial.X
variable {K : Type*} [Field K] [CharP K 2]

noncomputable def shearLine (a b : K[X]) : K[X][X] := C a*X+C b

theorem shearLine_primitive {a b : K[X]} (hab : IsCoprime a b) :
    (shearLine a b).IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro q hq
  obtain ⟨r,e⟩ := hq
  have div (n : ℕ) : q∣(shearLine a b).coeff n := ⟨r.coeff n,by rw [e,coeff_C_mul]⟩
  have hb : q∣b := by simpa [shearLine,coeff_mul_X] using div 0
  have ha : q∣a := by simpa [shearLine,coeff_mul_X] using div 1
  obtain ⟨x,y,e⟩ := hab
  exact isUnit_of_dvd_one (e ▸ dvd_add (dvd_mul_of_dvd_right ha x) (dvd_mul_of_dvd_right hb y))

theorem reduced_coprime (a : K[X]) (an : a≠0) :
    IsCoprime (denominator a) (denominator a).derivative := by
  let g := EuclideanDomain.gcd a a.derivative
  have ga : g∣a := EuclideanDomain.gcd_dvd_left _ _
  have gn : g≠0 := fun z => an (by simpa [z] using ga)
  have fact : g*denominator a=a := EuclideanDomain.mul_div_cancel' gn ga
  obtain ⟨dn,rel⟩ := denominator_nonzero_and_relation a an
  have gd : g*(denominator a).derivative=a.derivative := by
    apply mul_left_cancel₀ dn
    calc
      _ = (denominator a).derivative*(g*denominator a) := by ring
      _ = (denominator a).derivative*a := by rw [fact]
      _ = _ := rel.symm
  refine ⟨EuclideanDomain.gcdA a a.derivative,EuclideanDomain.gcdB a a.derivative,?_⟩
  apply mul_left_cancel₀ gn
  calc
    _ = a*EuclideanDomain.gcdA a a.derivative +
      a.derivative*EuclideanDomain.gcdB a a.derivative := by
        rw [mul_add]
        nth_rewrite 1 [mul_comm (EuclideanDomain.gcdA a a.derivative)]
        nth_rewrite 1 [mul_comm (EuclideanDomain.gcdB a a.derivative)]
        rw [←mul_assoc,←mul_assoc,fact,gd]
    _ = g := (EuclideanDomain.gcd_eq_gcd_ab _ _).symm
    _ = _ := (mul_one _).symm

private noncomputable abbrev loc : K[X]→+*RatFunc K := algebraMap K[X] (RatFunc K)

/-- Translation of the homogeneous dehomogenization isolates the primitive linear
factor. The power divisibility descends integrally through Gauss's lemma. -/
theorem shearLine_pow_dvd_iff {a b : K[X]} (an : a≠0) (hab : IsCoprime a b)
    (P : K[X][X]) (ell : ℕ) :
    shearLine a b ^ ell ∣ P ↔
      (X : (RatFunc K)[X])^ell ∣ taylor (loc b / loc a) (P.map loc) := by
  have ae : loc a≠0 := fun h => an ((IsFractionRing.injective K[X] (RatFunc K))
    (h.trans (map_zero _).symm))
  have prim : (shearLine a b ^ ell).IsPrimitive := by
    induction ell with
    | zero => simpa only [pow_zero] using (isPrimitive_one : (1 : K[X][X]).IsPrimitive)
    | succ n ih => rw [pow_succ]; exact ih.mul (shearLine_primitive hab)
  rw [prim.dvd_iff_fraction_map_dvd_fraction_map (RatFunc K),Polynomial.map_pow]
  let e : (RatFunc K)[X] ≃ₐ[RatFunc K] (RatFunc K)[X] := taylorEquiv (loc b / loc a)
  have moved : e ((shearLine a b).map loc)=C (loc a)*X := by
    change taylor (loc b / loc a) ((shearLine a b).map loc)=_
    simp only [shearLine,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
      LinearMap.map_add,taylor_mul,taylor_C,taylor_X]
    rw [mul_add,←C_mul,mul_div_cancel₀ (loc b) ae,add_assoc,←map_add,CharTwo.add_self_eq_zero,
      map_zero,add_zero]
  change _ ↔ X^ell ∣ e (P.map loc)
  have ee := map_dvd_iff (a:=((shearLine a b).map loc)^ell) (b:=P.map loc) e
  rw [←ee, map_pow]
  change e ((shearLine a b).map loc)^ell ∣ _ ↔ _
  rw [moved,mul_pow]
  rw [mul_comm]
  exact ((isUnit_C.mpr (isUnit_iff_ne_zero.mpr ae)).pow ell).mul_right_dvd

end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

end Merged_HomogeneousShearDivisibility6407
end UnitOfHomogeneousShearDivisibility6407
