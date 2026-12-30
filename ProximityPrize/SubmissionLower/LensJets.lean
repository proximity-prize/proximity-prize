import ProximityPrize.SubmissionLower.BevelRank
import Mathlib.Algebra.MvPolynomial.Coeff

set_option linter.all false
set_option Elab.async false

section UnitLensJets
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Swell.Lens
open Aster71.Contact Aster71.Bevel MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def four (a b c d : ℕ) : Shape :=
  Finsupp.equivFunOnFinite.symm ![a,b,c,d]

@[simp] theorem four_zero : four a b c d 0 = a := rfl
@[simp] theorem four_one : four a b c d 1 = b := rfl
@[simp] theorem four_two : four a b c d 2 = c := rfl
@[simp] theorem four_three : four a b c d 3 = d := rfl
@[simp] theorem four_id (x : Shape) : four (x 0) (x 1) (x 2) (x 3) = x := by
  ext i
  fin_cases i <;> rfl
@[simp] theorem four_deg : (four a b c d).degree = a+b+c+d := by simp [deg_eq]

theorem four_eq : four a b c d = four p q r s ↔ a=p ∧ b=q ∧ c=r ∧ d=s := by
  constructor
  · intro h
    exact ⟨DFunLike.congr_fun h 0,DFunLike.congr_fun h 1,DFunLike.congr_fun h 2,DFunLike.congr_fun h 3⟩
  rintro ⟨rfl,rfl,rfl,rfl⟩
  rfl

theorem four_le : four a b c d ≤ four p q r s ↔ a≤p ∧ b≤q ∧ c≤r ∧ d≤s := by
  constructor
  · intro h
    exact ⟨h 0,h 1,h 2,h 3⟩
  intro h i
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

theorem four_sub :
    four a b c d - four p q r s = four (a-p) (b-q) (c-r) (d-s) := by
  ext i
  fin_cases i <;> rfl

theorem multinom (x : Shape) : x.multinomial =
    x.degree.choose (x 3) * ((x 0+x 1+x 2).choose (x 2) * (x 0+x 1).choose (x 1)) := by
  rw [Finsupp.multinomial_eq_of_support_subset (subset_univ x.support),
    show (univ : Finset Coord) = {3,2,1,0} from by decide,
    Nat.multinomial_insert (by decide : (3:Coord)∉({2,1,0}:Finset Coord)),
    Nat.multinomial_insert (by decide : (2:Coord)∉({1,0}:Finset Coord)),
    Nat.multinomial_insert (by decide : (1:Coord)∉({0}:Finset Coord))]
  simp [deg_eq,add_comm,add_assoc,add_left_comm]

theorem lead_pow (α : k) (p : ℕ) (x : Shape) :
    (lead α ^ p).coeff x =
    if x.degree=p then (x.multinomial:Polynomial k) * localX α ^ (p+ord x) else 0 := by
  have he : lead α = ∑ i : Coord,(localX α ^ (1+i.val)) • (xx i) := by
    simp [lead,lineX,Fin.sum_univ_succ,smul_eq_C_mul]
    ring
  rw [he,coeff_linearCombination_X_pow_of_fintype]
  have hdeg : (x.sum fun _ m => m)=x.degree := by
    rw [Finsupp.sum_fintype _ _ (by intros;rfl)]
    simp [Fin.sum_univ_succ,deg_eq,add_assoc]
  rw [hdeg]
  split
  next h =>
    rw [← h,Finsupp.prod_fintype _ _ (by simp)]
    congr 1
    simp only [Fin.prod_univ_succ,←pow_mul,←pow_add]
    congr 1
    rw [deg_eq,ord_eq]
    norm_num
    <;> ring
  rfl

def expand (α : k) : Form k →ₐ[Polynomial k] Form k :=
  aeval ![lead α,xx 0,xx 1,xx 2]

def center (P : Polynomial k) : Form k →ₐ[Polynomial k] Form k :=
  aeval ![cc P+xx 0,xx 1,-2*xx 2,6*xx 3]

theorem expand_center (α β : k) (H : Form k) :
    expand α (center (Polynomial.C β) H) = tube α β H := by
  have h : (expand α).comp (center (Polynomial.C β)) = tube α β := by
    ext i : 1
    simp only [AlgHom.comp_apply,center,tube,aeval_X]
    fin_cases i
    · change expand α (cc (Polynomial.C β)+xx 0) = cc (Polynomial.C β)+lead α
      rw [map_add,algHom_C,expand,aeval_X]; rfl
    · change expand α (xx 1) = xx 0
      rw [expand,aeval_X]; rfl
    · change expand α (-2*xx 2) = -2*xx 1
      rw [map_mul,map_neg,map_ofNat,expand,aeval_X]; rfl
    · change expand α (6*xx 3) = 6*xx 2
      rw [map_mul,map_ofNat,expand,aeval_X]; rfl
  exact DFunLike.congr_fun h H

theorem expand_monomial (α : k) (P : Polynomial k) (x : Shape) :
    expand α (monomial x P) =
      monomial (four (x 1) (x 2) (x 3) 0) P * lead α ^ x 0 := by
  rw [expand,aeval_monomial,monomial_eq,
    Finsupp.prod_fintype _ _ (by simp),Finsupp.prod_fintype _ _ (by simp)]
  simp [Fin.prod_univ_succ,algebraMap_eq]
  ring

def axis (x : Shape) := four (x 1) (x 2) (x 3) 0

def transferNo (x y : Shape) : ℕ :=
  if axis x ≤ y ∧ x.degree=y.degree then (y-axis x).multinomial else 0

theorem expand_coeff (α : k) (P : Polynomial k) (x y : Shape) :
    (expand α (monomial x P)).coeff y =
      P * (transferNo x y:Polynomial k) * localX α ^ (y.degree+ord y-ord x) := by
  rw [expand_monomial,coeff_monomial_mul',lead_pow,transferNo]
  rw [←show axis x = four (x 1) (x 2) (x 3) 0 from rfl]
  by_cases he : axis x ≤ y
  · rw [if_pos he];simp only [he,true_and]
    have hv : (y-axis x).degree=x 0 ↔ x.degree=y.degree := by
      simp [axis,deg_eq,Finsupp.tsub_apply]
      have h := four_le.mp (show axis x ≤ four (y 0) (y 1) (y 2) (y 3) by rwa [four_id])
      omega
    simp only [hv]
    split
    next hd =>
      have hz : x 0+ord (y-axis x) = y.degree+ord y-ord x := by
        have h := four_le.mp (show axis x ≤ four (y 0) (y 1) (y 2) (y 3) by rwa [four_id])
        simp [axis,ord_eq,Finsupp.tsub_apply,deg_eq]
        rw [deg_eq,deg_eq] at hd
        omega
      rw [hz,mul_assoc]
    simp
  simp [he]

theorem ord_le (h : axis x ≤ y) : ord x ≤ y.degree + ord y := by
  have ha := four_le.mp (show axis x ≤ four (y 0) (y 1) (y 2) (y 3) by rwa [four_id])
  rw [ord_eq,ord_eq,deg_eq]
  omega

def jet (α : k) (p : ℕ) (P : Polynomial k) :=
  (Polynomial.taylor α P).coeff p

theorem jet_mul_pow (α : k) (P : Polynomial k) (n i : ℕ) :
    jet α i (P*localX α ^ n) = if n ≤ i then jet α (i-n) P else 0 := by
  rw [jet,Polynomial.taylor_mul,Polynomial.taylor_pow,localX,Polynomial.taylor_X_sub_C,
    Polynomial.coeff_mul_X_pow']
  rfl

theorem jet_zero {P : Polynomial k} (h : localX α ^ n ∣ (P : Polynomial k)) (hi : i < n) :
    jet α i P = 0 := by
  obtain ⟨Q,rfl⟩ := h
  rw [mul_comm,jet_mul_pow,if_neg (by omega)]

def localRow (α : k) (U N : ℕ) (F : Form k) (x : Shape) :=
  if U ≤ N+ord x then jet α (N+ord x-U) (F.coeff x) else 0

theorem one_row (α : k) (F : Form k) (x y : Shape) (U N : ℕ) :
    jet α (N+y.degree+ord y)
      ((expand α (monomial x (F.coeff x))).coeff y * localX α ^ U) =
    (transferNo x y:k) * localRow α U N F x := by
  rw [expand_coeff,mul_assoc _ (localX α ^ _),←pow_add, jet_mul_pow]
  by_cases he : axis x ≤ y ∧ x.degree=y.degree
  · have hh := ord_le he.1
    simp only [show y.degree+ord y-ord x+U≤N+y.degree+ord y ↔ U≤N+ord x by omega,localRow]
    split
    next h =>
      rw [show N+y.degree+ord y-(y.degree+ord y-ord x+U)=N+ord x-U by omega]
      rw [jet, jet, mul_comm (F.coeff x)]
      rw [← Polynomial.C_eq_natCast,Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_C_mul]
    rw [mul_zero]
  simp [transferNo,he,jet]

theorem relation {N U : ℕ} (hd : lineX α ^ m ∣ tube α β H)
    (hj : N + y.degree + ord y < m+U) :
    ∑ x ∈ (center (Polynomial.C β) H).support,
      (transferNo x y:k)*localRow α U N (center (Polynomial.C β) H) x = 0 := by
  simp_rw [←one_row]
  have h : (∑ x ∈ (center (Polynomial.C β) H).support,
      (expand α (monomial x ((center (Polynomial.C β) H).coeff x))).coeff y * localX α ^ U) =
      (tube α β H).coeff y * localX α ^ U := by
    rw [←sum_mul,←coeff_sum,←map_sum,←MvPolynomial.as_sum,expand_center]
  unfold jet
  rw [←Polynomial.finsetSum_coeff,←map_sum,h]
  apply jet_zero _ hj
  obtain ⟨F,hF⟩ := hd
  rw [hF,lineX,←map_pow,coeff_C_mul,pow_add,mul_right_comm]
  exact dvd_mul_right _ _

def move (P : Polynomial k) : Form k →ₐ[Polynomial k] Form k :=
  aeval ![xx 0+cc P,xx 1,xx 2,xx 3]

theorem move_center (P Q : Polynomial k) (H : Form k) :
    move Q (center P H) = center (P+Q) H := by
  have h : (move Q).comp (center P) = center (P+Q) := by
    ext i : 1
    simp only [AlgHom.comp_apply,center,aeval_X]
    fin_cases i
    · change move Q (cc P+xx 0) = cc (P+Q)+xx 0
      rw [map_add,algHom_C,move,aeval_X,algebraMap_eq,map_add]
      change cc P+(xx 0+cc Q)=_
      ring
    · change move Q (xx 1) = xx 1
      rw [move,aeval_X];rfl
    · change move Q (-2*xx 2) = -2*xx 2
      rw [map_mul,map_neg,map_ofNat,move,aeval_X];rfl
    · change move Q (6*xx 3) = 6*xx 3
      rw [map_mul,map_ofNat,move,aeval_X];rfl
  exact DFunLike.congr_fun h H

def liftAt (x : Shape) (j : ℕ) := four j (x 1) (x 2) (x 3)

@[simp] theorem liftAt_id (x : Shape) : liftAt x (x 0)=x := four_id x
@[simp] theorem liftAt_lift (x : Shape) (j i : ℕ) : liftAt (liftAt x i) j = liftAt x j := rfl
@[simp] theorem liftAt_zero (x : Shape) (i : ℕ) : liftAt x i 0 = i := rfl
theorem liftAt_deg (x : Shape) (i : ℕ) :
    (liftAt x i).degree = i+x 1+x 2+x 3 := four_deg
theorem liftAt_eq (x y : Shape) (j : ℕ) :
    liftAt x j=y ↔ liftAt y (x 0)=x ∧ j=y 0 := by
  constructor
  · intro h;subst y; simp
  rintro ⟨he,rfl⟩
  conv_lhs => arg 1;rw [←he]
  simp

theorem move_monomial (P T : Polynomial k) (x : Shape) :
    move P (monomial x T) =
      ∑ i ∈ range (x 0+1), monomial (liftAt x i) ((x 0).choose i : Polynomial k) *
        cc (P^(x 0-i)*T) := by
  rw [move,aeval_monomial,Finsupp.prod_fintype _ _ (by simp)]
  simp only [Fin.prod_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    algebraMap_eq,add_pow]
  simp only [mul_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
  simp [liftAt,Fin.prod_univ_succ]
  ring

theorem move_coefficient (P T : Polynomial k) (x y : Shape) :
    (move P (monomial y T)).coeff x =
      if liftAt x (y 0)=y ∧ x 0 ≤ y 0 then
        ((y 0).choose (x 0) : Polynomial k) * P^(y 0-x 0)*T else 0 := by
  rw [move_monomial,coeff_sum]
  simp only [mul_comm _ (cc _),coeff_C_mul,coeff_monomial]
  by_cases hl : x 0 ≤ y 0
  · rw [sum_eq_single_of_mem (x 0) (mem_range.mpr (by omega))]
    · simp [liftAt_eq y x,hl]
      <;> ring
    intro i hi he
    simp [liftAt_eq y x,he]
  simp only [hl,and_false,if_false]
  refine sum_eq_zero fun i hi => ?_
  have hi := mem_range.mp hi
  simp [liftAt_eq y x,show i ≠ x 0 by omega]

theorem move_sum (P : Polynomial k) (F : Form k) (hb : F.totalDegree ≤ b) (x : Shape) :
    (move P F).coeff x =
      ∑ j ∈ range (b+1), (j.choose (x 0) : Polynomial k) * P^(j-x 0) * F.coeff (liftAt x j) := by
  conv_lhs => arg 1;arg 1;rw [F.as_sum]
  rw [map_sum,coeff_sum]
  simp_rw [move_coefficient]
  trans ∑ y ∈ F.support, ∑ j ∈ range (b+1),
     if liftAt x j = y then
       (j.choose (x 0) : Polynomial k) * P^(j-x 0) * F.coeff y else 0
  · refine sum_congr rfl fun y hy => ?_
    have ht := (le_totalDegree hy).trans hb
    change y.degree ≤ b at ht
    rw [deg_eq] at ht
    rw [sum_eq_single_of_mem (y 0) (mem_range.mpr (by omega))]
    · by_cases h : x 0 ≤ y 0
      · simp [h]
      simp [h,Nat.choose_eq_zero_of_lt (by omega : y 0 < x 0)]
    intro j hj h
    exact if_neg (fun he => h (DFunLike.congr_fun he 0))
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_ite_eq]
  split
  · rfl
  next h => rw [notMem_support_iff.mp h,mul_zero]

def scale (x : Shape) : Polynomial k := (-2:Polynomial k)^x 2*6^x 3

theorem origin_monomial (x : Shape) (P : Polynomial k) :
    center 0 (monomial x P) = monomial x (scale x * P) := by
  rw [center,aeval_monomial,monomial_eq,
    Finsupp.prod_fintype _ _ (by simp),Finsupp.prod_fintype _ _ (by simp)]
  simp [algebraMap_eq,scale,Fin.prod_univ_succ,mul_pow,map_ofNat]
  try ring

theorem origin (H : Form k) (x : Shape) :
    (center 0 H).coeff x=scale x*H.coeff x := by
  conv_lhs => arg 1; arg 1; rw [H.as_sum]
  rw [map_sum,coeff_sum]
  simp_rw [origin_monomial,coeff_monomial]
  rw [sum_ite_eq']
  split
  · rfl
  next h => rw [notMem_support_iff.mp h,mul_zero]

theorem origin_sub (H : Form k) : (center 0 H).support ⊆ H.support := by
  intro x hx
  by_contra ht
  rw [MvPolynomial.mem_support_iff,origin,notMem_support_iff.mp ht,mul_zero] at hx
  exact hx rfl

theorem origin_degree (H : Form k) : (center 0 H).totalDegree ≤ H.totalDegree :=
  Finset.sup_le fun x hx => le_totalDegree (origin_sub H hx)

theorem local_sum (P : Polynomial k) (H : Form k) (hb : H.totalDegree≤b) (x : Shape) :
    (center P H).coeff x =
      ∑ j ∈ range (b+1), (j.choose (x 0) : Polynomial k) * P^(j-x 0) *
        (scale (liftAt x j)*H.coeff (liftAt x j)) := by
  have h := move_sum P _ ((origin_degree H).trans hb) x
  rw [move_center,zero_add] at h
  simp_rw [origin] at h
  exact h

theorem local_shape (H : Form k) (P : Polynomial k) (hx : x ∈ (center P H).support) :
    ∃ j, x 0 ≤ j ∧ liftAt x j ∈ H.support := by
  by_contra! h
  rw [MvPolynomial.mem_support_iff,local_sum P H le_rfl] at hx
  refine hx (sum_eq_zero fun j hj => ?_)
  by_cases he : x 0 ≤ j
  · rw [notMem_support_iff.mp (h j he),mul_zero,mul_zero]
  simp [Nat.choose_eq_zero_of_lt (by omega : j<x 0)]

theorem local_degree (H : Form k) (P : Polynomial k) :
    (center P H).totalDegree ≤ H.totalDegree := by
  refine Finset.sup_le fun x hx => ?_
  obtain ⟨j,hj,h⟩ := local_shape H P hx
  refine le_trans ?_ (le_totalDegree h)
  change x.degree ≤ (liftAt x j).degree
  rw [deg_eq,liftAt_deg]
  omega

theorem local_ord (H : Form k) (P : Polynomial k) (hx : x ∈ (center P H).support) :
    ord x ≤ Raw.index H := by
  obtain ⟨j,_,hj⟩ := local_shape H P hx
  have h : ord (liftAt x j) ≤ Raw.index H := Finset.le_sup (f:=fun t : Shape => ord t) hj
  rw [ord_eq] at h ⊢
  exact h

theorem translate_sum (P Q : Polynomial k) (H : Form k) (hb : H.totalDegree≤b) (x : Shape) :
    (center (P+Q) H).coeff x =
      ∑ j ∈ range (b+1), (j.choose (x 0) : Polynomial k) * Q^(j-x 0) *
        (center P H).coeff (liftAt x j) := by
  rw [←move_center]
  exact move_sum Q _ ((local_degree H P).trans hb) x

end Aster71.Swell.Lens
end
end UnitLensJets

section UnitLensValues
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Swell.Lens
open Aster71.Contact Aster71.Bevel MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {P T : Polynomial k}

theorem scale_degree (x : Shape) : (scale x : Polynomial k).natDegree=0 := by
  have he : (scale x : Polynomial k)=Polynomial.C ((-2:k)^x 2*6^x 3) := by
    simp [scale,map_ofNat]
  rw [he,Polynomial.natDegree_C]

theorem local_height (hp : P.natDegree ≤ d) (hx : x ∈ (center P H).support) :
    ((center P H).coeff x).natDegree + d*x.degree ≤ altitude d H := by
  have hb : d*x.degree ≤ altitude d H := by
    obtain ⟨j,hj,h⟩ := local_shape H P hx
    refine le_trans (Nat.mul_le_mul_left d (show x.degree ≤ (liftAt x j).degree by
      rw [liftAt_deg,deg_eq]; omega)) ?_
    have ht := Raw.ceiling d H _ h
    omega
  rw [← Nat.le_sub_iff_add_le hb, local_sum P H le_rfl]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  by_cases le : x 0 ≤ j
  case neg => simp [Nat.choose_eq_zero_of_lt (by omega : j<x 0)]
  by_cases he : liftAt x j ∈ H.support
  case neg => simp [notMem_support_iff.mp he]
  have hw := Raw.ceiling d H _ he
  rw [liftAt_deg] at hw
  have he' : ((j.choose (x 0) : Polynomial k)*P^(j-x 0)).natDegree ≤ d*(j-x 0) := by
    apply Polynomial.natDegree_mul_le.trans
    have hh := Polynomial.natDegree_pow_le_of_le (j-x 0) hp
    simpa [Nat.mul_comm] using hh
  refine Polynomial.natDegree_mul_le.trans ((Nat.add_le_add he' Polynomial.natDegree_mul_le).trans ?_)
  rw [scale_degree,deg_eq,Nat.mul_sub]
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add] at hw ⊢
  have := Nat.mul_le_mul_left d le
  omega

structure Slot where
  one : ℕ
  two : ℕ
  three : ℕ
  deriving DecidableEq, Repr

namespace Slot
variable {J : Slot}
def size (J : Slot) := J.one + J.two + J.three
def wt (J : Slot) := J.one + 2*J.two + 3*J.three
def col (J : Slot) (q : ℕ) := four (q-J.size) J.one J.two J.three
def atLevel (J : Slot) (a q : ℕ) : ℕ :=
  if J.size ≤ a ∧ a ≤ q then (q-J.size).choose (a-J.size) else 0
def entry (J : Slot) (q : ℕ) (F : Form k) : Polynomial k := F.coeff (J.col q)

theorem deg (hl : J.size ≤ q) : (J.col q).degree=q := by
  rw [col,four_deg];unfold size at hl ⊢;omega

theorem weight (J : Slot) (q : ℕ) : ord (J.col q) = J.wt := by
  rw [ord_eq];rfl

theorem diag (hl : J.size ≤ a) : J.atLevel a a = 1 := by simp [atLevel,hl]

theorem shift (hb : H.totalDegree ≤ b) (P T : Polynomial k) (ha : J.size ≤ a) :
    J.entry a (center (P+T) H) =
      ∑ q ∈ range (b+1), (J.atLevel a q:Polynomial k) * J.entry q (center P H) * T^(q-a) := by
  unfold entry
  rw [translate_sum P T H hb]
  let V := fun j => (Nat.choose j (a-J.size):Polynomial k) * T^(j-(a-J.size)) *
    (center P H).coeff (four j J.one J.two J.three)
  change ∑ j ∈ range (b+1), V j = _
  have skip : ∀ j ∈ range (b+1), j+J.size ≥ b+1 → V j = 0 := by
    intro j _ hj
    have hh : four j J.one J.two J.three ∉ (center P H).support := by
      intro hx
      have hh := (le_totalDegree hx).trans ((local_degree H P).trans hb)
      change (four j J.one J.two J.three).degree≤b at hh
      rw [four_deg] at hh
      unfold size at hj;omega
    unfold V
    rw [notMem_support_iff.mp hh,mul_zero]
  let V' := fun q => (J.atLevel a q:Polynomial k)*(center P H).coeff (J.col q)*T^(q-a)
  rw [←sum_filter_of_ne (p:=fun j => j+J.size < b+1) (fun j hj h => by
    by_contra he;exact h (skip j hj (by omega)))]
  change _ = ∑ q ∈ range (b+1), V' q
  symm
  rw [←sum_filter_of_ne (p:=fun q => J.size ≤ q) (fun q hq h => by
    by_contra he;exact h (by simp [V',atLevel,show ¬ a≤q by omega]))]
  symm
  refine sum_bij' (fun j _ => j+J.size) (fun q _ => q-J.size) ?_ ?_ ?_ ?_ ?_
  · intro j hj;simp only [mem_filter,mem_range] at *;omega
  · intro q hq;simp only [mem_filter,mem_range] at *;omega
  · intro j _;omega
  · intro q hq;simp only [mem_filter,mem_range] at *;omega
  intro j hj
  dsimp only [V,V',atLevel,col]
  rw [Nat.add_sub_cancel]
  by_cases hh : a ≤ j+J.size
  · rw [if_pos ⟨ha,hh⟩,show j-(a-J.size)=j+J.size-a by omega]
    ring
  simp [hh,Nat.choose_eq_zero_of_lt (show j<a-J.size by omega)]

end Slot

abbrev Row := List (Slot × ℕ)

namespace Row

def total (row : Row) (a q : ℕ) (F : Form k) : Polynomial k :=
  (row.map fun t => (↑(t.2*t.1.atLevel a q:ℕ):Polynomial k) * t.1.entry q F).sum

def value (row : Row) (a : ℕ) (H : Form k) (P : Polynomial k) :=
  total row a a (center P H)

def sketch (row : Row) (a b : ℕ) (F : Form k) : Polynomial (Polynomial k) :=
  ∑ q ∈ range (b+1), Polynomial.C (total row a q F) * Polynomial.X^(q-a)

variable {row : Row}

theorem cons_total (i : Slot) (c : ℕ) (F : Form k) :
    total ((i,c)::row) a q F =
      (↑(c*i.atLevel a q):Polynomial k) * i.entry q F + total row a q F := by
  simp [total]

theorem total_zero (hq : q<a) (F : Form k) : total row a q F = 0 := by
  simp [total,Slot.atLevel,show ¬ a≤q by omega]

theorem height (hp : P.natDegree ≤ d) (hv : value row a H P ≠ 0) :
    (value row a H P).natDegree + d*a ≤ altitude d H := by
  induction row with
  | nil => simp [value,total] at hv
  | cons y ys ih =>
    obtain ⟨i,c⟩ := y
    unfold value at *
    rw [cons_total] at hv ⊢
    let x := (↑(c*i.atLevel a a):Polynomial k) * i.entry a (center P H)
    have h₁ (hx : x≠0) : x.natDegree + d*a ≤ altitude d H := by
      have ha : i.size ≤ a := by
        by_contra ht
        exact hx (by simp [x,Slot.atLevel,ht])
      have hw : i.col a ∈ (center P H).support := by
        by_contra he
        exact hx (by simp [x,Slot.entry,notMem_support_iff.mp he])
      have hh := local_height hp hw
      rw [Slot.deg ha] at hh
      refine le_trans (Nat.add_le_add_right Polynomial.natDegree_mul_le _) ?_
      rw [Polynomial.natDegree_natCast,zero_add]; exact hh
    by_cases hz : x=0
    · rw [show (↑(c*i.atLevel a a):Polynomial k) * i.entry a (center P H)=0 from hz,zero_add] at hv ⊢
      exact ih hv
    by_cases he : total ys a a (center P H)=0
    · rw [he,add_zero]
      exact h₁ hz
    refine le_trans (Nat.add_le_add_right (Polynomial.natDegree_add_le _ _) _) ?_
    rw [←max_add_add_right]
    exact max_le (h₁ hz) (ih he)

theorem shift (row : Row) (a : ℕ) (hb : H.totalDegree ≤ b) (P T : Polynomial k) :
    value row a H (P+T) =
      ∑ q ∈ range (b+1), total row a q (center P H) * T^(q-a) := by
  induction row with
  | nil => simp [value,total]
  | cons y ys ih =>
    obtain ⟨i,c⟩ := y
    unfold value at *
    simp_rw [cons_total,add_mul]
    rw [sum_add_distrib,ih]
    by_cases ha : i.size ≤ a
    · rw [Slot.diag ha,Nat.mul_one,Slot.shift hb P T ha,mul_sum]
      congr 1
      refine sum_congr rfl fun q _ => ?_
      push_cast
      ring
    simp [Slot.atLevel,ha]

theorem translate (row : Row) (a : ℕ) (hb : H.totalDegree ≤ b) (P T : Polynomial k) :
    (sketch row a b (center P H)).eval T = value row a H (P+T) := by
  rw [shift row a hb,sketch]
  simp [Polynomial.eval_finsetSum]

theorem degree (row : Row) (a b : ℕ) (F : Form k) :
    (sketch row a b F).natDegree ≤ b := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun q hq => ?_
  have hq := mem_range.mp hq
  exact Polynomial.natDegree_mul_le.trans (by
    rw [Polynomial.natDegree_C,Polynomial.natDegree_X_pow]; omega)

theorem coefficient (row : Row) (F : Form k) (hl : a≤q) (hr : q≤b) :
    (sketch row a b F).coeff (q-a) = total row a q F := by
  rw [sketch,Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [sum_eq_single_of_mem q (mem_range.mpr (by omega))]
  · rw [if_pos rfl]
  intro j hj he
  by_cases h : j<a
  · simp [total_zero h]
  exact if_neg (by omega)

end Row

namespace Row

variable {row : Row} {ι₀ : Type} {labels : Finset ι₀} {roots : ι₀ → Polynomial k}

def Dead (row : Row) (a b : ℕ) (H : Form k) : Prop :=
  ∀ (P : Polynomial k) (q : ℕ), q≤b → total row a q (center P H) = 0

theorem dead_of_many (hb : H.totalDegree ≤ b) (hi : Set.InjOn roots ↑labels)
    (hc : b < labels.card) (hz : ∀ z ∈ labels, value row a H (roots z)=0) :
    Dead row a b H := by
  intro P q hq
  by_cases ha : q<a
  · exact total_zero ha _
  have hx : sketch row a b (center P H) = 0 := by
    by_contra ht
    have hu : Set.InjOn (fun z => roots z-P) ↑labels :=
      fun x hx y hy he => hi hx hy (sub_left_inj.mp he)
    have hm := Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero ht hu
      (fun z hz' => by rw [translate row a hb,add_sub_cancel, hz z hz'])
    exact hc.not_ge (hm.trans (degree ..))
  rw [←coefficient row _ (by omega : a≤q) hq,hx,Polynomial.coeff_zero]

theorem survives (hb : H.totalDegree ≤ b) (hi : Set.InjOn roots ↑labels)
    (hc : b < labels.card) (hd : ¬Dead row a b H) :
    ∃ z ∈ labels, value row a H (roots z) ≠ 0 := by
  by_contra! h
  exact hd (dead_of_many hb hi hc h)

def zeroOrder (row : Row) (a b : ℕ) (H : Form k) (α β : k) (x y : ℕ) : Prop :=
  ∀ q ≤ b, localX α ^ max x (y-(q-a)) ∣ total row a q (center (Polynomial.C β) H)

theorem order (hb : H.totalDegree ≤ b)
    (hz : zeroOrder row a b H α β i j) (P : Polynomial k) :
    localX α ^ (if P.eval α=β then j else i) ∣ value row a H P := by
  have he : value row a H P = value row a H (Polynomial.C β+(P-Polynomial.C β)) := by
    rw [add_sub_cancel]
  rw [he,shift row a hb]
  refine Finset.dvd_sum fun q hq => ?_
  have h := hz q (Nat.le_of_lt_succ (mem_range.mp hq))
  split
  next hp =>
    have hh : localX α ∣ P-Polynomial.C β := Polynomial.dvd_iff_isRoot.mpr (by
      simp [Polynomial.IsRoot.def,hp])
    have h₁ := mul_dvd_mul h (pow_dvd_pow_of_dvd hh (q-a))
    rw [←pow_add] at h₁
    exact dvd_trans (pow_dvd_pow _ (by omega)) h₁
  exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow _ (le_max_left ..)) h) _

end Row

theorem power_of_jet (hx : ∀ i < m, jet α i P = 0) : localX α ^ m ∣ P := by
  obtain ⟨Q,hQ⟩ := (Polynomial.X_pow_dvd_iff (f:=Polynomial.taylor α P)).mpr hx
  have hh := congrArg (Polynomial.taylor (-α)) hQ
  rw [Polynomial.taylor_taylor,neg_add_cancel,Polynomial.taylor_zero,
    Polynomial.taylor_mul,Polynomial.taylor_pow,Polynomial.taylor_X] at hh
  refine ⟨Polynomial.taylor (-α) Q,?_⟩
  simpa [localX,sub_eq_add_neg] using hh


end Aster71.Swell.Lens
end
end UnitLensValues

section UnitLensLaws
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Swell.Lens
open Aster71.Contact Aster71.Bevel MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {P T : Polynomial k}

structure Probe where
  level : ℕ
  weight : ℕ
  row : Row

namespace Probe

variable {V : Probe} {U N : ℕ}

def Well (V : Probe) (U : ℕ) : Prop :=
  V.weight ≤ U ∧ ∀ t ∈ V.row, t.1.wt = V.weight ∧ t.1.size ≤ V.level

def Dead (V : Probe) (b : ℕ) (H : Form k) := Row.Dead V.row V.level b H

def action (V : Probe) (q : ℕ) (x : Slot → k) :=
  (V.row.map fun t => (↑(t.2*t.1.atLevel V.level q:ℕ):k)*x t.1).sum

def observed (α : k) (U N q : ℕ) (F : Form k) (J : Slot) :=
  localRow α U N F (J.col q)

theorem jet_add (α : k) (i : ℕ) (P T : Polynomial k) :
    jet α i (P+T) = jet α i P + jet α i T := by simp [jet]

theorem jet_scale (α : k) (i n : ℕ) (P : Polynomial k) :
    jet α i (n*P) = n*jet α i P := by
  rw [jet,jet,←Polynomial.C_eq_natCast,Polynomial.taylor_mul,
    Polynomial.taylor_C,Polynomial.coeff_C_mul]

theorem action_observed (hv : V.Well U) (α : k) (N q : ℕ) (F : Form k) :
    V.action q (observed α U N q F) =
      if U ≤ N+V.weight then
        jet α (N+V.weight-U) (Row.total V.row V.level q F) else 0 := by
  obtain ⟨a,f,L⟩ := V
  change f ≤ U ∧ ∀ t ∈ L, t.1.wt=f ∧ t.1.size ≤ a at hv
  unfold action
  dsimp only
  induction L with
  | nil => simp [Row.total,jet]
  | cons t L ih =>
    obtain ⟨s,c⟩ := t
    have hs : s.wt=f := (hv.2 (s,c) (List.mem_cons_self ..)).1
    have hi := ih ⟨hv.1,fun j hj => hv.2 j (List.mem_cons_of_mem _ hj)⟩
    rw [List.map_cons,List.sum_cons,hi,Row.cons_total]
    simp only [observed,localRow,Slot.weight,hs,jet_add,jet_scale,Slot.entry]
    split <;> simp

theorem action_zero (hv : V.Well U) (hd : V.Dead b H)
    (hq : q ≤ b) (α : k) (N : ℕ) (P : Polynomial k) :
    V.action q (observed α U N q (center P H)) = 0 := by
  rw [action_observed hv,hd P q hq]
  simp [jet]

theorem tested (hv : V.Well U) (F : Form k)
    (hx : ∀ i < m, V.action q (observed α U (i+(U-V.weight)) q F)=0) :
    localX α^m ∣ Row.total V.row V.level q F := by
  refine power_of_jet fun i hi => ?_
  have h := hx i hi
  have hw := hv.1
  rw [action_observed hv,if_pos (by omega),
    show i+(U-V.weight)+V.weight-U=i by omega] at h
  exact h

end Probe

def slotOf (x : Shape) : Slot := ⟨x 1,x 2,x 3⟩
@[simp] theorem slot_col (J : Slot) (q : ℕ) : slotOf (J.col q) = J := by rfl
@[simp] theorem col_slot (x : Shape) : (slotOf x).col x.degree = x := by
  have he : x.degree - (slotOf x).size = x 0 := by
    simp only [deg_eq,slotOf,Slot.size]
    omega
  rw [Slot.col,he]
  exact four_id x

def slots (u : ℕ) : List Slot :=
  (List.range (u+1)).flatMap fun f =>
    (List.range (f/3+1)).flatMap fun j =>
      (List.range ((f-3*j)/2+1)).map fun i => ⟨f-3*j-2*i,i,j⟩

theorem mem_slots (J : Slot) (hu : J.wt ≤ u) : J ∈ slots u := by
  refine List.mem_flatMap.mpr ⟨J.wt,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨J.three,List.mem_range.mpr ?_,?_⟩
  · unfold Slot.wt;omega
  refine List.mem_map.mpr ⟨J.two,List.mem_range.mpr ?_,?_⟩
  · unfold Slot.wt;omega
  · rw [show J.wt - 3*J.three-2*J.two=J.one by unfold Slot.wt;omega]

structure Frame where
  B : ℕ
  U : ℕ
  G : ℕ
  R : ℕ
  T : ℕ

namespace Frame
variable {C : Frame} {J : Slot} {U N : ℕ}

def allowed (C : Frame) (q : ℕ) (J : Slot) : Prop :=
  J.size ≤ q ∧ q + J.size ≤ C.B+C.G ∧ J.two+J.three ≤ C.R ∧ J.wt ≤ C.U ∧ J.three ≤ C.T

instance (C : Frame) (q : ℕ) (J : Slot) : Decidable (C.allowed q J) := by
  unfold allowed; infer_instance

def Contains (C : Frame) (H : Form k) :=
  ∀ x ∈ H.support, x.degree ≤ C.B ∧ C.allowed x.degree (slotOf x)

theorem shift (hc : C.Contains H) (P : Polynomial k) : C.Contains (center P H) := by
  intro x hx
  obtain ⟨j,hj,h⟩ := local_shape H P hx
  have h := hc _ h
  have hle : x.degree ≤ (liftAt x j).degree := by rw [liftAt_deg,deg_eq];omega
  rw [show slotOf (liftAt x j)=slotOf x from rfl] at h
  exact ⟨hle.trans h.1,by simp only [slotOf,Slot.size,deg_eq];omega,
    le_trans (Nat.add_le_add_right hle _) h.2.2.1,h.2.2.2⟩

def live (C : Frame) (q N : ℕ) :=
  ((slots C.U).filter fun J => decide (C.allowed q J ∧ C.U ≤ N+J.wt)).toFinset

theorem mem_live : J ∈ C.live q N ↔ C.allowed q J ∧ C.U ≤ N+J.wt := by
  simp only [live,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun h => h.2,fun h => ⟨mem_slots J h.1.2.2.2.1,h⟩⟩

theorem observed_eq_zero (hc : C.Contains F) (hj : J.size ≤ q) (hn : J ∉ C.live q N) :
    Probe.observed α C.U N q F J = 0 := by
  unfold Probe.observed localRow
  rw [Slot.weight]
  split
  next hN =>
    · have hnot : J.col q ∉ F.support := by
        intro h
        have h := (hc _ h).2
        rw [slot_col,Slot.deg hj] at h
        exact hn (mem_live.mpr ⟨h,hN⟩)
      simp [notMem_support_iff.mp hnot,jet]
  · rfl

theorem projected (hc : C.Contains F) (h : y.degree=q) :
    ∑ J ∈ C.live q N, (transferNo (J.col q) y:k) * Probe.observed α C.U N q F J =
    ∑ x ∈ F.support, (transferNo x y:k) * localRow α C.U N F x := by
  let L := (C.live q N).filter (fun J => J.col q ∈ F.support)
  refine Eq.trans (Finset.sum_subset (s₁:=L) (Finset.filter_subset _ _) ?_).symm ?_
  · intro J hJ hL
    have hj : J.col q ∉ F.support := fun hj => hL (mem_filter.mpr ⟨hJ,hj⟩)
    simp [Probe.observed,localRow,notMem_support_iff.mp hj,jet]
  refine Finset.sum_of_injOn (fun J : Slot => J.col q) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro J _ K _ h
    simpa using congrArg slotOf h
  · exact fun J hJ => (mem_filter.mp hJ).2
  · intro x hx hn
    by_cases he : x.degree=y.degree
    case neg => simp [transferNo,he]
    have hq := he.trans h
    have hv : (slotOf x).col q=x := by rw [←hq,col_slot]
    have ha := (hc x hx).2
    rw [hq] at ha
    have hn' : slotOf x ∉ C.live q N := fun hJ =>
      hn ⟨slotOf x,mem_filter.mpr ⟨hJ,by rwa [hv]⟩,hv⟩
    have hz := observed_eq_zero (α:=α) hc ha.1 hn'
    rw [Probe.observed,hv] at hz
    rw [hz,mul_zero]

end Frame

def pascal (y J : Slot) (q : ℕ) :=
  if J.one ≤ q-y.size ∧ J.two ≤ y.one ∧ J.three ≤ y.two then
    let a := q-y.size-J.one
    let b := y.one-J.two
    let c := y.two-J.three
    (a+b+c+y.three).choose y.three * ((a+b+c).choose c * (a+b).choose b)
  else 0

theorem transfer_col (J K : Slot) (hj : J.size ≤ q) (hk : K.size ≤ q) :
    transferNo (J.col q) (K.col q) = pascal K J q := by
  unfold transferNo
  rw [Slot.deg hj,Slot.deg hk,axis]
  simp [Slot.col,four_le,four_sub,multinom,pascal,and_assoc]

namespace Frame
variable {C : Frame} {J : Slot} {U N : ℕ}

def product (C : Frame) (q N : ℕ) (g : Slot → ℕ) (x : Slot → k) :=
  ∑ J ∈ C.live q N, (g J : k) * x J

theorem tube_product (hc : C.Contains H) (hd : lineX α ^ m ∣ tube α β H)
    (hj : J.size ≤ q) (hk : N + q + J.wt < m+C.U) :
    C.product q N (fun K => pascal J K q)
      (Probe.observed α C.U N q (center (Polynomial.C β) H))=0 := by
  have ha := relation (y:=J.col q) (U:=C.U) (N:=N) hd (by rw [Slot.deg hj,Slot.weight];exact hk)
  rw [←projected (C.shift hc _) (Slot.deg hj)] at ha
  refine Eq.trans (Finset.sum_congr rfl ?_) ha
  intro K hK
  rw [transfer_col K J (mem_live.mp hK).1.1 hj]

end Frame

namespace Probe
variable {C : Frame} {J : Slot} {U N : ℕ} {V : Probe}
def factor (V : Probe) (q : ℕ) (J : Slot) : ℕ :=
  (V.row.map fun t => if J=t.1 then t.2*t.1.atLevel V.level q else 0).sum

theorem action_product (hc : C.Contains F) (α : k) (N q : ℕ) (V : Probe) :
    C.product q N (V.factor q) (observed α C.U N q F) =
      V.action q (observed α C.U N q F) := by
  obtain ⟨a,u,L⟩ := V
  unfold Frame.product action factor
  dsimp only
  induction L with
  | nil => simp
  | cons t L ih =>
    obtain ⟨J,c⟩ := t
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_mul,Finset.sum_add_distrib,ih]
    by_cases hj : J ∈ C.live q N
    · rw [sum_eq_single_of_mem J hj]
      · simp
      · intro K _ hn; simp [hn]
    have hz : (↑(c*J.atLevel a q:ℕ):k)*observed α C.U N q F J=0 := by
      by_cases hl : J.size ≤ q
      · rw [Frame.observed_eq_zero hc hl hj,mul_zero]
      · have : ¬ (J.size ≤ a ∧ a ≤ q) := by omega
        simp [Slot.atLevel,this]
    rw [hz]
    have hzero : (∑ K ∈ C.live q N, (↑(if K=J then c*J.atLevel a q else 0 : ℕ) : k) *
        observed α C.U N q F K) = 0 := by
      refine Finset.sum_eq_zero fun K hK => ?_
      simp [show K≠J from fun h => hj (h ▸ hK)]
    rw [hzero]
end Probe

end Aster71.Swell.Lens
end
end UnitLensLaws

section UnitLensAwards
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Swell.Lens
open Aster71.Contact Aster71.Bevel MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {P T : Polynomial k}

def pick (a b : ℕ) := if b ≤ a then (a-b+1).ascFactorial b / b.factorial else 0
theorem pick_eq (a b : ℕ) : pick a b = a.choose b := by
  unfold pick
  split
  next h => simpa [Nat.sub_add_cancel h] using (Nat.choose_eq_asc_factorial_div_factorial (a-b) b).symm
  next h => exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def tubeNum (y J : Slot) (q : ℕ) :=
  if J.one ≤ q-y.size ∧ J.two ≤ y.one ∧ J.three ≤ y.two then
    let a := q-y.size-J.one
    let b := y.one-J.two
    let c := y.two-J.three
    pick (a+b+c+y.three) y.three * (pick (a+b+c) c * pick (a+b) b)
  else 0

def Probe.num (V : Probe) (q : ℕ) (J : Slot) :=
  (V.row.map fun t => if J=t.1 then t.2*
    (if t.1.size ≤ V.level ∧ V.level ≤ q then pick (q-t.1.size) (V.level-t.1.size) else 0)
     else 0).sum

theorem tubeNum_eq (y J : Slot) (q : ℕ) : tubeNum y J q = pascal y J q := by
  simp [tubeNum,pascal,pick_eq]

theorem Probe.num_eq (V : Probe) (q : ℕ) (J : Slot) : V.num q J = V.factor q J := by
  simp [num,factor,Slot.atLevel,pick_eq]

abbrev Chain := List Probe
def Chain.vanish (L : Chain) (b u : ℕ) (H : Form k) :=
  ∀ V ∈ L, V.Dead b H ∧ V.Well u

def Chain.item (L : Chain) (i : ℕ) := L.getD i ⟨0,0,[]⟩

theorem Chain.item_vanish {L : Chain} (hl : L.vanish b u H) (i : ℕ) :
    (L.item i).Dead b H ∧ (L.item i).Well u := by
  rw [Chain.item,List.getD_eq_getElem?_getD]
  cases h : L[i]? with
  | none => exact ⟨fun P q _ => by simp [Row.total],Nat.zero_le _,by simp⟩
  | some V =>
    obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp h
    exact hl V (he ▸ List.getElem_mem hi)

inductive Wire
  | earlier : ℕ → Wire
  | tube : Slot → Wire

namespace Wire
def valid (q n : ℕ) : Wire → Bool
  | earlier _ => true
  | tube K => decide (K.size≤q ∧ K.wt<n)

def num (L : Chain) (q : ℕ) (J : Slot) : Wire → ℕ
  | earlier i => (L.item i).num q J
  | tube K => tubeNum K J q

variable {C : Frame} {L : Chain} {N : ℕ}
theorem cancel (hc : C.Contains H) (hd : lineX α ^ m ∣ Aster71.Contact.tube α β H)
    (hx : L.vanish C.B C.U H) (hq : q ≤ C.B) (w : Wire)
    (hw : valid q (m+C.U-(N+q)) w = true) :
    C.product q N (fun J => num L q J w) (Probe.observed α C.U N q
      (center (Polynomial.C β) H))=0 := by
  cases w with
  | earlier i =>
    obtain ⟨h₁,h₂⟩ := Chain.item_vanish hx i
    simp only [num,Probe.num_eq]
    rw [Probe.action_product (Frame.shift hc _)]
    exact Probe.action_zero h₂ h₁ hq _ _ _
  | tube K =>
    simp only [valid,decide_eq_true_eq] at hw
    simp only [num,tubeNum_eq]
    exact Frame.tube_product hc hd hw.1 (by omega)
end Wire

abbrev Blend := List (ℕ × Wire)
namespace Blend
variable {C : Frame} {L : Chain} {N : ℕ} {V : Probe} {W : Blend}

def num (W : Blend) (L : Chain) (q : ℕ) (J : Slot) : ℕ :=
  (W.map (fun t => t.1 * Wire.num L q J t.2)).sum

def valid (W : Blend) (q n : ℕ) :=
  W.all (fun t => Wire.valid q n t.2)

def test (W : Blend) (C : Frame) (L : Chain) (q r n : ℕ) (g : Slot → ℕ) :=
  W.valid q n && (slots C.U).all fun J =>
    if C.allowed q J ∧ r ≤ J.wt then decide (W.num L q J % 2130706433 = g J % 2130706433)
    else true

theorem cancel (hc : C.Contains H) (hd : lineX α ^ m ∣ tube α β H)
    (hx : L.vanish C.B C.U H) (hq : q ≤ C.B) (hn : n ≤ m+C.U-(N+q)) (hw : W.valid q n = true) :
    C.product q N (W.num L q) (Probe.observed α C.U N q
      (center (Polynomial.C β) H))=0 := by
  induction W with
  | nil => simp [Frame.product,num]
  | cons t W ih =>
    simp only [valid,List.all_cons,Bool.and_eq_true] at hw
    have ht := Wire.cancel (N:=N) hc hd hx hq t.2 (by
      have hh := hw.1
      cases he : t.2 with
      | earlier i => rfl
      | tube K =>
        simp only [he,Wire.valid,decide_eq_true_eq] at hh ⊢
        exact ⟨hh.1,hh.2.trans_le hn⟩)
    have hi := ih hw.2
    simp only [Frame.product,num,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,add_mul,
      Finset.sum_add_distrib,mul_assoc,←Finset.mul_sum] at ht hi ⊢
    rw [ht,hi,mul_zero,zero_add]

theorem test_zero [CharP k 2130706433] (hc : C.Contains H) (hd : lineX α ^ m ∣ tube α β H)
    (hx : L.vanish C.B C.U H) (hq : q ≤ C.B) (hn : n ≤ m+C.U-(N+q)) (hr : r ≤ C.U-N)
    {g : Slot → ℕ} (ht : W.test C L q r n g = true) :
    C.product q N g (Probe.observed α C.U N q (center (Polynomial.C β) H))=0 := by
  obtain ⟨hw,hh⟩ := Bool.and_eq_true_iff.mp ht
  refine Eq.trans (Finset.sum_congr rfl ?_) (cancel hc hd hx hq hn hw)
  intro J hJ
  obtain ⟨ha,hb⟩ := Frame.mem_live.mp hJ
  have he := List.all_eq_true.mp hh J (mem_slots J ha.2.2.2.1)
  simp only [if_pos (show C.allowed q J ∧ r ≤ J.wt from ⟨ha,by omega⟩),decide_eq_true_eq] at he
  rw [CharP.cast_eq_mod k 2130706433 (g J),CharP.cast_eq_mod k 2130706433 (W.num L q J),he]
end Blend

structure Law where
  probe : Probe
  outside : ℕ
  hit : ℕ
  evidence : List Blend

namespace Law
variable {C : Frame} {L : Chain} {D : Law} {M : ℕ}

def needed (D : Law) (q : ℕ) := max D.outside (D.hit-(q-D.probe.level))
def ofRow (D : Law) (C : Frame) (M : ℕ) (L : Chain) (q : ℕ) :=
  let z := D.needed q
  z == 0 || (D.evidence.getD (q-D.probe.level) []).test C L q
    (D.probe.weight+1-z) (M+D.probe.weight+1-(q+z)) (D.probe.num q)

def test (D : Law) (C : Frame) (M : ℕ) (L : Chain) :=
  decide (D.outside ≤ D.hit ∧ D.probe.weight ≤ C.U) &&
  D.probe.row.all (fun t => decide (t.1.wt = D.probe.weight ∧ t.1.size ≤ D.probe.level)) &&
  (List.range (C.B+1-D.probe.level)).all (fun i => D.ofRow C M L (D.probe.level+i))

theorem well (ht : D.test C M L = true) : D.probe.Well C.U := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ht
  exact ⟨ht.1.1.2,ht.1.2⟩

theorem ordered [CharP k 2130706433] (hc : C.Contains H) (hd : lineX α ^ m ∣ tube α β H)
    (hx : L.vanish C.B C.U H) (ht : D.test C M L = true) :
    Row.zeroOrder D.probe.row D.probe.level C.B H α β (D.outside-(M-m)) (D.hit-(M-m)) := by
  intro q hq
  by_cases ha : q < D.probe.level
  · rw [Row.total_zero ha];exact dvd_zero _
  have hv := well ht
  have hw := hv.1
  have he := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ht).2
    (q-D.probe.level) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le (by omega : D.probe.level ≤ q)] at he
  refine Probe.tested hv _ fun i hi => ?_
  have hi' : i+(M-m)<D.needed q := by unfold needed;omega
  have hz : D.needed q ≠ 0 := by omega
  simp only [ofRow,Bool.or_eq_true,beq_iff_eq,hz,false_or] at he
  rw [←Probe.action_product (Frame.shift hc _)]
  simpa only [show D.probe.num q = D.probe.factor q from funext (Probe.num_eq _ _)] using
    (Blend.test_zero (N:=i+(C.U-D.probe.weight)) hc hd hx hq (by omega) (by omega) he)

end Law

theorem scale_ne [CharP k 2130706433] (x : Shape) : (scale x : Polynomial k) ≠ 0 := by
  have hn : (↑(2:ℕ) : k) ≠ 0 := mt (CharP.cast_eq_zero_iff k 2130706433 2).mp (by decide)
  have hs : (↑(6:ℕ) : k) ≠ 0 := mt (CharP.cast_eq_zero_iff k 2130706433 6).mp (by decide)
  have h : (scale x : Polynomial k)=Polynomial.C ((-2:k)^x 2*6^x 3) := by
    simp [scale,map_ofNat]
  simp only [Nat.cast_ofNat] at hn hs
  rw [h]
  exact Polynomial.C_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hn)) (pow_ne_zero _ hs))

def indicator (J K : Slot) : ℕ := if K=J then 1 else 0
theorem forbidden [CharP k 2130706433] {C : Frame} {L : Chain} {W : Blend}
    (hc : C.Contains H) (hx : L.vanish C.B C.U H) (hy : x ∈ H.support)
    (ht : W.test C L x.degree 0 0 (indicator (slotOf x))=true) : False := by
  have h := hc _ hy
  have hw := h.2.2.2.2.1
  have he : (center 0 H).coeff x=0 := by
    ext i
    let N := i+(C.U-(slotOf x).wt)
    have hN : C.U ≤ N+(slotOf x).wt := by unfold N;omega
    have hm : slotOf x ∈ C.live x.degree N := Frame.mem_live.mpr ⟨h.2,hN⟩
    have hz := Blend.test_zero (N:=N) hc (show lineX 0 ^ 0 ∣ tube (0:k) 0 H by simp)
      hx h.1 (Nat.zero_le _) (Nat.zero_le _) ht
    rw [Frame.product,sum_eq_single_of_mem _ hm] at hz
    · simp [indicator,Probe.observed,localRow,jet] at hz
      have hw' : ord x=(slotOf x).wt := by rw [ord_eq];rfl
      simpa [hw',hN,show N+(slotOf x).wt-C.U=i by unfold N;omega] using hz
    · intro J _ hn; simp [indicator,hn]
  rw [origin] at he
  exact mul_ne_zero (scale_ne x) (mem_support_iff.mp hy) he

structure Wants where
  t : ℕ
  r : ℕ
  mix : Bool

inductive Witness
  | degree
  | weight
  | slope
  | third
  | combined
  | mixed

namespace Witness

def relevant (C : Frame) (D : Wants) (q : ℕ) (J : Slot) : Witness → Bool
  | degree => q == C.B
  | weight => J.wt == C.U
  | slope => q+J.size == C.B+C.G
  | third => decide (D.t ≤ J.three)
  | combined => decide (D.r ≤ J.two+J.three)
  | mixed => !D.mix || decide (if D.t = 2 then 2*J.two+3*J.three = C.U else 0 < J.two ∧ 0 < J.three)

def Present (C : Frame) (D : Wants) (H : Form k) :=
  ∀ w : Witness, ∃ x ∈ H.support, relevant C D x.degree (slotOf x) w = true

abbrev Patch := ℕ × Slot × Blend

def finalCheck (C : Frame) (D : Wants) (L : Chain) (w : Witness) (pw : List Patch) :=
  (List.range (C.B+1)).all fun q => (slots C.U).all fun J =>
    if relevant C D q J w && decide (C.allowed q J) then
      pw.any fun p => p.1 == q && p.2.1 == J && p.2.2.test C L q 0 0 (indicator J)
    else true

theorem finish [CharP k 2130706433] {C : Frame} {D : Wants} {L : Chain} {w : Witness}
    {pw : List Patch} (hc : C.Contains H) (hp : Present C D H) (hx : L.vanish C.B C.U H)
    (ht : finalCheck C D L w pw = true) : False := by
  obtain ⟨x,hx',he⟩ := hp w
  have ha := hc x hx'
  have hz := List.all_eq_true.mp (List.all_eq_true.mp ht _ (List.mem_range.mpr
    (Nat.lt_succ_of_le ha.1))) _ (mem_slots (slotOf x) ha.2.2.2.2.1)
  simp only [he,ha.2,decide_true,Bool.and_self,if_true,List.any_eq_true,
    Bool.and_eq_true] at hz
  obtain ⟨p,_,_,hp⟩ := hz
  exact forbidden hc hx hx' hp
end Witness

section

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ} {ι₀ : Type}
  {labels : Finset ι₀} {roots : ι₀ → Polynomial k} {C : Frame} {D : Law} {L : Chain} {M : ℕ}

structure Sites (pin msg : ι → k) (μ : ι → ℕ) (H : Form k) (b d : ℕ)
    (labels : Finset ι₀) (roots : ι₀ → Polynomial k) : Prop where
  inj : Function.Injective pin
  count : Fintype.card ι = 262144
  contact : ∀ i, Precision (pin i) (msg i) H (μ i)
  degree : H.totalDegree ≤ b
  many : b < labels.card
  distinct : Set.InjOn roots ↑labels
  heights : ∀ z ∈ labels, (roots z).natDegree ≤ d
  hits : ∀ z ∈ labels, ∃ J : Finset ι, J.card=178324 ∧ ∀ i ∈ J, (roots z).eval (pin i) = msg i

def Law.amount (D : Law) (d : ℕ) :=
  D.outside*83820+D.hit*178324+d*D.probe.level

theorem Law.cost [CharP k 2130706433] (hc : C.Contains H)
    (hs : Sites pin msg μ H C.B d labels roots)
    (hx : L.vanish C.B C.U H) (ht : D.test C M L = true) (hn : ¬ D.probe.Dead C.B H) :
    D.amount d ≤ (∑ i, (M-μ i)) + altitude d H := by
  obtain ⟨z,hz,hv⟩ := Row.survives hs.degree hs.distinct hs.many hn
  obtain ⟨J,hc',hJ⟩ := hs.hits z hz
  let v (i : ι) := if (roots z).eval (pin i)=msg i then D.hit-(M-μ i) else D.outside-(M-μ i)
  have he := roots_bound (J:=Finset.univ) (μ:=v) hs.inj hv
    (fun i _ => Row.order hs.degree (ordered hc (hs.contact i).divides hx ht) (roots z))
  have hk := Row.height (hs.heights z hz) hv
  have hh : ∑ i, (if i ∈ J then D.hit else D.outside) ≤ (∑ i, (M-μ i)) + ∑ i, v i := by
    rw [←Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hxy : D.outside ≤ D.hit := (of_decide_eq_true (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp ht).1).1).1
    unfold v
    split
    next hi => rw [if_pos (hJ i hi)];omega
    split <;> omega
  rw [←sum_filter_add_sum_filter_not (s:=Finset.univ) (fun i => i∈J)] at hh
  have hcard : (#(Finset.univ.filter (fun i : ι => i ∉ J))) = 83820 := by
    have hh := card_filter_add_card_filter_not (s:=Finset.univ) (fun i => i ∈ J)
    simp only [filter_mem_eq_inter,univ_inter,hc',card_univ,hs.count] at hh
    omega
  simp only [Finset.sum_ite_of_true (s:=Finset.univ.filter (fun i => i∈J))
     (fun i h => (mem_filter.mp h).2), Finset.sum_ite_of_false
     (s:=Finset.univ.filter (fun i => i∉J)) (fun i h => (mem_filter.mp h).2)] at hh
  simp only [sum_const,smul_eq_mul,hcard,filter_mem_eq_inter,univ_inter,hc'] at hh
  unfold amount
  omega

structure Award where
  trigger : ℕ
  base : ℕ
  rate : ℕ

namespace Award
variable {A : Award} {B : Wants}

def value (A : Award) (h : ℕ) := A.base + A.rate*h
def safe (A : Award) (D : Law) :=
  decide (A.value 0 ≤ D.amount 131071 ∧ A.value 1049 ≤ D.amount 132120)

theorem bound (hs : A.safe D = true) (hh : h ≤ 1049) :
    A.value h ≤ D.amount (131071+h) := by
  obtain ⟨hl,hu⟩ := of_decide_eq_true hs
  unfold value Law.amount at hl hu ⊢
  have hv := Nat.mul_le_mul_right (1049-h) hl
  have hw := Nat.mul_le_mul_right h hu
  rw [Nat.mul_sub,Nat.mul_sub] at hv
  nlinarith only [hl,hu,Nat.mul_le_mul_left (D.outside*83820+D.hit*178324+131071*D.probe.level) hh,
    Nat.mul_le_mul_left (A.base + A.rate*0) hh, hv,hw]

def run (A : Award) (C : Frame) : Chain → List Law → Bool
  | _, [] => true
  | L, D::T => A.safe D && D.test C A.trigger L && run A C (D.probe::L) T

def accumulated : Chain → List Law → Chain
  | L, [] => L
  | L, D::T => accumulated (D.probe::L) T

theorem process [CharP k 2130706433] (hc : C.Contains H)
    (hs : Sites pin msg μ H C.B (131071+h) labels roots) (hh : h ≤ 1049)
    (hn : (∑ i, (A.trigger-μ i)) + altitude (131071+h) H < A.value h)
    (hx : L.vanish C.B C.U H) (laws : List Law) (ht : A.run C L laws = true) :
    (accumulated L laws).vanish C.B C.U H := by
  induction laws generalizing L with
  | nil => exact hx
  | cons D laws ih =>
    simp only [run,Bool.and_eq_true] at ht
    refine ih (L:=D.probe::L) ?_ ht.2
    intro V hV
    rcases List.mem_cons.mp hV with hV|hV
    · subst V
      exact ⟨by
        by_contra he
        exact (not_le_of_gt hn) ((bound ht.1.1 hh).trans (Law.cost hc hs hx ht.1.2 he)),
        Law.well ht.1.2⟩
    exact hx V hV

structure Certificate where
  laws : List Law
  last : Witness
  proof : List Witness.Patch

def check (A : Award) (C : Frame) (B : Wants) (P : Certificate) :=
  A.run C [] P.laws && Witness.finalCheck C B (accumulated [] P.laws) P.last P.proof

theorem sound [CharP k 2130706433] (hc : C.Contains H) (hb : Witness.Present C B H)
    (hs : Sites pin msg μ H C.B (131071+h) labels roots) (hh : h ≤ 1049)
    {P : Certificate} (ht : A.check C B P = true) :
    A.value h ≤ (∑ i, (A.trigger-μ i)) + altitude (131071+h) H := by
  by_contra! hn
  obtain ⟨ha,hb'⟩ := Bool.and_eq_true_iff.mp ht
  exact Witness.finish hc hb (process hc hs hh hn (by simp [Chain.vanish]) _ ha) hb'
end Award
end

end Aster71.Swell.Lens
end
end UnitLensAwards
