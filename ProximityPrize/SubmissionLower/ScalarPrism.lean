import ProximityPrize.SubmissionLower.ScalarDisc
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7109.Prism
open Finset MvPolynomial Aster71 Aster71.Contact Aster71.Bevel Koala73.Geometry.Halyard71
open Scalar7109.Discs
open scoped Classical
variable {k : Type} [Field k] {a b c d i l m n h q u v w y z : ℕ}
variable {P : Biv k} {H : Form k} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (σ:=Fin 4) (R:=Polynomial k)
abbrev Col := ℕ × ℕ × ℕ
def cols : Finset Col := {(0,0,0),(1,0,0),(2,0,0),(3,0,0),(4,0,0),
    (0,1,0),(1,1,0),(2,1,0),(0,0,1),(1,0,1)}
def col (x : Shape) : Col := (x 1,x 2,x 3)
def g (j : Col) := j.1+j.2.1+j.2.2
def r (j : Col) := j.2.1+2*j.2.2
def cap (j : Col) := if g j≤2 then 10 else 8

variable {j : Col} {x : Shape}
theorem inside (hw : ord x≤4) (hp : x 2+x 3≤1) : col x ∈ cols := by
  rw [ord_eq] at hw
  simp only [cols,col,mem_insert,mem_singleton,Prod.mk.injEq]
  omega

theorem stats (hj : j∈cols) : r j≤4 ∧ g j+r j≤4 := by
  have h₁ : ∀ j∈cols,r j≤4 ∧ g j+r j≤4 := by decide +kernel
  exact h₁ j hj

structure Box (H : Form k) : Prop where
  tag : ∀ x∈H.support,col x∈cols
  len : ∀ x∈H.support,x.degree ≤ cap (col x)

theorem mk_box (hb : H.totalDegree=10) (hu : Raw.index H=4) (hs : topSlope H≤12)
    (hp : DoubleCut.topPair H=1) (hh : ∀ x∈H.support,x.degree=9 → x 1+x 2+x 3≤2) :
    Box H := by
  constructor
  · intro x hx
    have hw : ord x ≤ Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
    have hr : Finsupp.weight DoubleCut.tag x ≤ DoubleCut.topPair H :=
      Finset.le_sup (f:=Finsupp.weight DoubleCut.tag) hx
    rw [DoubleCut.tag_eq] at hr
    exact inside (hw.trans_eq hu) (hr.trans_eq hp)
  intro x hx
  have ht : x.degree ≤10 := (le_totalDegree hx).trans_eq hb
  have he : Finsupp.weight slope x ≤ topSlope H := Finset.le_sup (f:=Finsupp.weight slope) hx
  rw [slope_eq] at he
  specialize hh x hx
  unfold cap g col
  split <;> simp only at * <;> omega

def part (H : Form k) (j : Col) : Biv k :=
  ∑ x∈H.support with col x=j,Polynomial.monomial (x 0) (H.coeff x)
def tagVec (i : ℕ) (j : Col) := vec i j.1 j.2.1 j.2.2

theorem reconstruct (x : Shape) : tagVec (x 0) (col x)=x := by
  ext i
  fin_cases i <;> rfl

theorem part_coeff (i : ℕ) (H : Form k) (j : Col) :
    (part H j).coeff i=H.coeff (tagVec i j) := by
  rw [part,Polynomial.finsetSum_coeff,sum_eq_single (tagVec i j)]
  · rw [Polynomial.coeff_monomial,Finsupp.single_apply,if_pos (show tagVec i j 0=i from rfl)]
  · intro x hx hn
    rw [Polynomial.coeff_monomial,Finsupp.single_apply,if_neg]
    intro hh
    apply hn
    conv => lhs;rw [←reconstruct x]
    rw [hh,(mem_filter.mp hx).2]
  · intro hn
    have he : tagVec i j ∉ H.support := fun h => hn (mem_filter.mpr ⟨h,rfl⟩)
    rw [notMem_support_iff.mp he,map_zero,Polynomial.coeff_zero]

theorem tag_deg (i : ℕ) (j : Col) : (tagVec i j).degree=i+g j := by
  rw [deg_eq]
  change i+j.1+j.2.1+j.2.2=i+g j
  unfold g;omega

theorem part_size (hb : Box H) (j : Col) : (part H j).natDegree≤cap j-g j := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  rw [part_coeff]
  by_contra hn
  have he := hb.len _ (mem_support_iff.mpr hn)
  rw [tag_deg] at he
  change i+g j≤cap j at he
  omega

theorem part_top (ht : Raw.altitude 131071 H=1310710+m) (j : Col) :
    top (part H j) (131071*(10-g j)+m) := by
  intro i hi
  rw [part_coeff] at hi ⊢
  have h := (Raw.altitude_iff.mp ht.le) _ (mem_support_iff.mpr hi)
  rw [tag_deg] at h
  omega

def base (j : Col) : Shape := vec j.1 j.2.1 j.2.2 0

def fac (k : Type) [Field k] (j : Col) : Polynomial k :=
  (-2:Polynomial k)^j.2.1*6^j.2.2

theorem at_part (x : Shape) (p : Polynomial k) (α β : k) :
    tube α β (monomial x p) =
      Polynomial.aeval (cc (Polynomial.C β)+lead α) (Polynomial.monomial (x 0) p) *
      cc (fac k (col x)) * monomial (base (col x)) 1 := by
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,tube_C,map_prod]
  simp_rw [map_pow,tube_X]
  rw [Polynomial.aeval_monomial,algebraMap_eq,monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
  simp only [Fin.prod_univ_succ,Fin.succ_zero_eq_one,Matrix.cons_val_zero,Matrix.cons_val_succ,
    fac,col,map_mul,map_pow,map_neg,map_ofNat,map_one]
  change cc p * ((cc (Polynomial.C β) + lead α)^x 0 * (xx 0^x 1 *
      ((-2 * xx 1)^x 2 * ((6 * xx 2)^x 3 * 1)))) =
    cc p * (cc (Polynomial.C β)+lead α)^x 0 * ((-2)^x 2*6^x 3) *
      (1*(xx 0^x 1*(xx 1^x 2*(xx 2^x 3*(xx 3^0*1)))))
  simp only [mul_pow,pow_zero];ring

def shifted (H : Form k) (β : k) (j : Col) :=
  Polynomial.taylor (Polynomial.C β) (part H j)

theorem tube_sum (hb : Box H) (α β : k) :
    tube α β H = ∑ j∈cols,
      Polynomial.aeval (lead α) (shifted H β j) * cc (fac k j) * monomial (base j) 1 := by
  conv => lhs;rw [H.as_sum,map_sum,←sum_fiberwise_of_maps_to hb.tag]
  refine sum_congr rfl fun j hj => ?_
  rw [shifted,Polynomial.taylor_apply,Polynomial.aeval_comp,map_add,Polynomial.aeval_X,
    Polynomial.aeval_C,algebraMap_eq,add_comm,part,map_sum,sum_mul,sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [at_part,(mem_filter.mp hx).2]
set_option maxHeartbeats 260000

def shear (α : k) : Form k →ₐ[Polynomial k] Form k :=
  aeval fun i : Fin 4 => lineX α^i.val * xx i

theorem shear_X (α : k) (i : Fin 4) : shear α (xx i) = lineX α^i.val * xx i := aeval_X _ _

theorem shear_mono (α : k) (x : Shape) (p : Polynomial k) :
    shear α (monomial x p) = monomial x (localX α^(ord x)*p) := by
  have he : ∑ i : Fin 4,i.val*x i=ord x := by rw [ord_eq];simp [Fin.sum_univ_succ];ring
  rw [←C_mul_monomial,monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,
    algHom_C,algebraMap_eq,map_prod]
  simp_rw [map_pow (shear α),shear_X,mul_pow,←pow_mul]
  rw [prod_mul_distrib,Finset.prod_pow_eq_pow_sum,he,lineX,map_pow]
  ring

theorem shear_coeff (α : k) (F : Form k) (x : Shape) :
    (shear α F).coeff x=localX α^(ord x)*F.coeff x := by
  conv => lhs;rw [F.as_sum,map_sum,MvPolynomial.coeff_sum]
  simp_rw [shear_mono,MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split
  · rfl
  next h => rw [notMem_support_iff.mp h,mul_zero]

def wind (k : Type) [Field k] : Form k := MvPolynomial.X 0+MvPolynomial.X 1+MvPolynomial.X 2+MvPolynomial.X 3
def face (k : Type) [Field k] (j : Col) (i : ℕ) : Form k :=
  monomial (base j) 1 * wind k^i

theorem at_wind (α : k) : lead α = lineX α*shear α (wind k) := by
  simp only [wind,lead,map_add,shear_X,Fin.val_zero,Fin.val_one,Fin.val_ofNat]
  change _ = lineX α*(lineX α^0*xx 0+lineX α^1*xx 1+lineX α^2*xx 2+lineX α^3*xx 3)
  ring

theorem at_base (j : Col) (α : k) :
    shear α (monomial (base j) 1) = lineX α^(r j) * monomial (base j) 1 := by
  have he : ord (base j)=r j := by
    rw [ord_eq]
    change j.2.1+2*j.2.2+3*0=r j
    unfold r;omega
  rw [shear_mono,he,lineX,←map_pow,C_mul_monomial]

def input (H : Form k) (α β : k) (j : Col) (i : ℕ) : Polynomial k :=
  (localX α)^(4+i-r j)*fac k j*(shifted H β j).coeff i

def tape (H : Form k) (α β : k) (j : Col) : Form k :=
  ∑ i ∈ range ((shifted H β j).natDegree+1),cc (input H α β j i)*face k j i

theorem rotate {a b c d e f g h : Form k} (he : a*d=g*h) :
    a*b*c*(d*e*f)=g*(c*(h*f)*b*e) := by
  calc
    _ = a*d*(b*c*e*f) := by ring
    _ = _ := by rw [he];ring

theorem at_tape (hj : j∈cols) (H : Form k) (α β : k) :
    shear α (tape H α β j) = lineX α^4 *
      (Polynomial.aeval (lead α) (shifted H β j) * cc (fac k j) * monomial (base j) 1) := by
  rw [tape,map_sum,Polynomial.aeval_eq_sum_range,sum_mul,sum_mul,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [input,face,map_mul,algHom_C,algebraMap_eq,map_mul (shear α),at_base,map_pow (shear α),
    map_mul,map_mul,map_pow,Algebra.smul_def,algebraMap_eq,at_wind,mul_pow (lineX α) (shear α (wind k))]
  have hh := (stats hj).1
  have he : lineX α^(4+i-r j)*lineX α^r j = lineX α^4*lineX α^i := by
    rw [←pow_add,←pow_add,Nat.sub_add_cancel (by omega)]
  change lineX α^(4+i-r j)*cc (fac k j)*cc ((shifted H β j).coeff i) *
      (lineX α^r j*monomial (base j) 1*(shear α (wind k))^i) = _
  exact rotate he

theorem face_degree (k : Type) [Field k] (j : Col) (i : ℕ) :
    (face k j i).IsHomogeneous (g j+i) := by
  have h₀ : (wind k).IsHomogeneous 1 :=
    (((isHomogeneous_X _ _).add (isHomogeneous_X _ _)).add (isHomogeneous_X _ _)).add (isHomogeneous_X _ _)
  have h₁ : (monomial (base j) 1 : Form k).IsHomogeneous (g j) := by
    apply isHomogeneous_monomial
    rw [deg_eq]
    change j.1+j.2.1+j.2.2+0=g j
    rfl
  exact h₁.mul (by simpa using h₀.pow i)

def sig (H : Form k) (α β : k) (n : ℕ) (j : Col) :=
  if g j≤n then input H α β j (n-g j) else 0

theorem at_coeff (H : Form k) (α β : k) (j : Col) (hn : x.degree=n) :
    (tape H α β j).coeff x = sig H α β n j*(face k j (n-g j)).coeff x := by
  rw [tape,MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_C_mul]
  by_cases he : g j≤n
  · rw [sig,if_pos he,sum_eq_single (n-g j)]
    · intro i hi hne
      rw [(face_degree k j i).coeff_eq_zero (by omega : x.degree≠g j+i),mul_zero]
    intro hi
    rw [mem_range] at hi
    rw [input,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (shifted H β j).natDegree<n-g j),mul_zero,zero_mul]
  rw [sig,if_neg he,zero_mul]
  refine sum_eq_zero fun i hi => ?_
  rw [(face_degree k j i).coeff_eq_zero (by omega : x.degree≠g j+i),mul_zero]

theorem read_row (hb : Box H) (hp : lineX α^m ∣ tube α β H)
    (hn : x.degree=n) (hw : q+ord x≤4+m) :
    localX α^q ∣ ∑ j∈cols,sig H α β n j*(face k j (n-g j)).coeff x := by
  have ht : shear α (∑ j∈cols,tape H α β j) = lineX α^4*tube α β H := by
    rw [tube_sum hb,map_sum,mul_sum]
    exact sum_congr rfl fun j hj => at_tape hj H α β
  obtain ⟨F,hF⟩ := hp
  rw [hF,←mul_assoc,←pow_add,lineX,←map_pow] at ht
  have he := congrArg (fun G : Form k => G.coeff x) ht
  simp only [shear_coeff,MvPolynomial.coeff_sum,MvPolynomial.coeff_C_mul,at_coeff H α β _ hn] at he
  have hh := dvd_mul_of_dvd_left (pow_dvd_pow (localX α) hw) (F.coeff x)
  rw [←he,add_comm q,pow_add] at hh
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero α))).mp hh

def ways (j : Col) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,a,b,c,d => if j=(a,b,c) ∧ d=0 then 1 else 0
  | i+1,a,b,c,d =>
    (if a=0 then 0 else ways j i (a-1) b c d) +
    (if b=0 then 0 else ways j i a (b-1) c d) +
    (if c=0 then 0 else ways j i a b (c-1) d) +
    (if d=0 then 0 else ways j i a b c (d-1))

theorem way (k : Type) [Field k] (j : Col) (i a b c d : ℕ) :
    (face k j i).coeff (vec a b c d) = (ways j i a b c d:Polynomial k) := by
  induction i generalizing a b c d with
  | zero =>
    have hh : base j=vec a b c d ↔ j=(a,b,c) ∧ d=0 := by
      constructor
      · intro he
        have h₀ : j.1=a := congrArg (fun x : Shape => x 0) he
        have h₁ : j.2.1=b := congrArg (fun x : Shape => x 1) he
        have h₂ : j.2.2=c := congrArg (fun x : Shape => x 2) he
        have h₃ : 0=d := congrArg (fun x : Shape => x 3) he
        rw [←h₀,←h₁,←h₂,←h₃]
        exact ⟨rfl,rfl⟩
      rintro ⟨rfl,rfl⟩
      rfl
    simp only [face,pow_zero,mul_one,MvPolynomial.coeff_monomial,hh,ways]
    split <;> simp
  | succ i ih =>
    have ha : vec a b c d-Finsupp.single 0 1=vec (a-1) b c d := by
      ext u;fin_cases u <;> simp [vec,Finsupp.single_apply]
    have hb : vec a b c d-Finsupp.single 1 1=vec a (b-1) c d := by
      ext u;fin_cases u <;> simp [vec,Finsupp.single_apply]
    have hc : vec a b c d-Finsupp.single 2 1=vec a b (c-1) d := by
      ext u;fin_cases u <;> simp [vec,Finsupp.single_apply]
    have hd : vec a b c d-Finsupp.single 3 1=vec a b c (d-1) := by
      ext u;fin_cases u <;> simp [vec,Finsupp.single_apply]
    have hh : face k j (i+1)=face k j i*(MvPolynomial.X 0+MvPolynomial.X 1+MvPolynomial.X 2+MvPolynomial.X 3) := by
      rw [face,face,pow_succ,←mul_assoc];rfl
    rw [hh,ways]
    simp only [mul_add,MvPolynomial.coeff_add,MvPolynomial.coeff_mul_X',Finsupp.mem_support_iff,ha,hb,hc,hd,
      show vec a b c d 0=a from rfl,show vec a b c d 1=b from rfl,show vec a b c d 2=c from rfl,
      show vec a b c d 3=d from rfl,ih,ite_not,Nat.cast_add,apply_ite Nat.cast,Nat.cast_zero]

def num (n : ℕ) (x j : Col) :=
  ways j (n-g j) (n-g x) x.1 x.2.1 x.2.2

abbrev Paper := List (ℤ × Col)

def total (n : ℕ) (j : Col) : Paper → ℤ
  | [] => 0
  | (p,x)::L => p*(num n x j:ℤ) + total n j L

def good (n m e : ℕ) (x : Col) :=
  g x≤n ∧ n+e+g x+r x≤4+m
instance (n m e : ℕ) (x : Col) : Decidable (good n m e x) := by unfold good;infer_instance

theorem one_line {x : Col} {e : ℕ} (hb : Box H) (hp : lineX α^m ∣ tube α β H) (hx : good n m e x) :
    localX α^(n+e) ∣ ∑ j∈cols,(num n x j:Polynomial k)*sig H α β n j := by
  have h₀ : (tagVec (n-g x) x).degree=n := by rw [tag_deg,Nat.sub_add_cancel hx.1]
  have h₁ : n+e+ord (tagVec (n-g x) x)≤4+m := by
    rw [ord_eq]
    change n+e+(x.1+2*x.2.1+3*x.2.2)≤4+m
    have hh := hx.2
    unfold g r at hh
    omega
  have hh := read_row hb hp h₀ h₁
  simp only [tagVec,way] at hh
  simp only [num,mul_comm _ (sig H α β n _)]
  exact hh

theorem many_lines {L : Paper} {e : ℕ} (hb : Box H) (hp : lineX α^m ∣ tube α β H)
    (hx : ∀ p∈L,good n m e p.2) :
    localX α^(n+e) ∣ ∑ j∈cols,(total n j L:Polynomial k)*sig H α β n j := by
  induction L with
  | nil => simp [total]
  | cons p L ih =>
    rcases p with ⟨p,x⟩
    have h₀ : good n m e x := hx (p,x) (by simp)
    specialize ih (fun i hi => hx i (List.mem_cons_of_mem _ hi))
    have h₁ := dvd_add (dvd_mul_of_dvd_right (one_line hb hp h₀) (p:Polynomial k)) ih
    simpa only [total,Int.cast_add,Int.cast_mul,Int.cast_natCast,add_mul,mul_assoc,
      sum_add_distrib,←mul_sum] using h₁

variable {e : ℕ} {A : Finset Col} {L : Paper}
def live (A : Finset Col) (n e : ℕ) (j : Col) :=
  g j≤n ∧ n≤cap j ∧ j∉A ∧ 4<g j+r j+e
instance (A : Finset Col) (n e : ℕ) (j : Col) : Decidable (live A n e j) :=
  by unfold live;infer_instance

def ticket (A : Finset Col) (j : Col) (n m e u : ℕ) (L : Paper) :=
  j∈cols ∧ g j≤n ∧ g j+r j=4 ∧ (u=1 ∨ u=2) ∧
    (∀ p∈L,good n m e p.2) ∧ (∀ x∈cols,live A n e x →
      total n x L = if x=j then (u:ℤ) else 0)
instance (A : Finset Col) (j : Col) (n m e u : ℕ) (L : Paper) : Decidable (ticket A j n m e u L) :=
  by unfold ticket;infer_instance

theorem skipped (hb : Box H) (ha : ∀ x∈A,part H x=0)
    (hc : j∈cols) (hj : ¬live A n e j) (α β : k) : localX α^(n+e) ∣ sig H α β n j := by
  unfold sig
  split
  case isFalse => exact dvd_zero _
  case isTrue h =>
    unfold input
    by_cases h₁ : j∈A
    · rw [shifted,ha _ h₁,map_zero,Polynomial.coeff_zero,mul_zero]
      exact dvd_zero _
    by_cases h₂ : cap j<n
    · have he : (shifted H β j).natDegree<n-g j := by
        have hh : g j ≤ cap j := by have := (stats hc).2;unfold cap;split <;> omega
        rw [shifted,Polynomial.natDegree_taylor];have := part_size hb j;omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt he,mul_zero]
      exact dvd_zero _
    have hl : g j+r j+e≤4 := le_of_not_gt fun h₃ => hj ⟨h,by omega,h₁,h₃⟩
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _

theorem isolate (hb : Box H) (ha : ∀ x∈A,part H x=0)
    (hp : lineX α^m ∣ tube α β H) (ht : ticket A j n m e u L) :
    localX α^(n+e) ∣ (u:Polynomial k)*sig H α β n j := by
  obtain ⟨hj,_,_,_,hx,hy⟩ := ht
  have hh := many_lines hb hp hx
  have he : localX α^(n+e) ∣ ∑ x∈cols,
      (((total n x L:Polynomial k) - (if x=j then (u:Polynomial k) else 0))*sig H α β n x) := by
    refine Finset.dvd_sum fun x hx' => ?_
    by_cases h : live A n e x
    · rw [hy x hx' h]
      split <;> simp
    exact dvd_mul_of_dvd_right (skipped hb ha hx' h _ _) _
  simp only [sub_mul,sum_sub_distrib,ite_mul,zero_mul,sum_ite_eq',if_pos hj] at he
  simpa only [sub_sub_cancel] using dvd_sub hh he

variable [CharP k 2130706433]
theorem small_unit (k : Type) [Field k] [CharP k 2130706433] (u : ℕ) (hu : 0<u) (hs : u<2130706433) :
    IsUnit (u:Polynomial k) := by
  have he : (u:k)≠0 := (CharP.cast_eq_zero_iff k 2130706433 u).not.mpr (Nat.not_dvd_of_pos_of_lt hu hs)
  simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr he).map (Polynomial.C : k →+* Polynomial k)

theorem extract (hb : Box H) (ha : ∀ x∈A,part H x=0) (hp : lineX α^m ∣ tube α β H)
    (ht : ticket A j n m e u L) :
    localX α^e ∣ (shifted H β j).coeff (n-g j) := by
  have hh := isolate hb ha hp ht
  obtain ⟨hj,hg,hr,hu,_⟩ := ht
  have hv : IsUnit ((u:Polynomial k)*fac k j) := by
    refine (small_unit k u (by omega) (by omega)).mul ?_
    have h₀ : IsUnit (2:Polynomial k) := by simpa using small_unit k 2 (by decide) (by decide)
    have h₁ : IsUnit (6:Polynomial k) := by simpa using small_unit k 6 (by decide) (by decide)
    exact (h₀.neg.pow _).mul (h₁.pow _)
  rw [sig,if_pos hg,input,show 4+(n-g j)-r j=n by omega,pow_add,
    show ∀ a b c d : Polynomial k,a*(b*c*d)=a*c*(b*d) by intros;ring] at hh
  have hm := (hv.dvd_mul_left).mp hh
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero α))).mp hm
set_option maxHeartbeats 4500000
def tier (a i m x y t : ℕ) :=
    a ≤ 2*t+i+(8-m) ∧
    (a=8 → 6 ≤ t+i+(8-m)) ∧ (7≤m → x≤t) ∧ (8≤m → y≤t)

theorem ticket_out (hb : Box H) (ha : ∀ x∈A,part H x=0) (hp : lineX α^m ∣ tube α β H)
    {b : ℕ} (ht : ticket A j n b e u L)
    (hn : (shifted H β j).coeff (n-g j)≠0) :
    b≤m → e≤Polynomial.rootMultiplicity α ((shifted H β j).coeff (n-g j)) :=
  fun hh => (Polynomial.le_rootMultiplicity_iff hn).mpr (extract hb ha ((pow_dvd_pow _ hh).trans hp) ht)

theorem proof101_0 (hb : Box H) (ha : ∀ x∈(∅:Finset Col),part H x=0)
    (hp : lineX α^m ∣ tube α β H) (hn : (shifted H β (1,0,1)).coeff 0≠0) :
    tier 8 0 m 5 6 (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 0)) := by
  have h1 : 1 ≤ m → 1 ≤ Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 0) :=
    ticket_out (j:=(1,0,1)) (n:=2) (b:=1) (e:=1) (u:=1) (L:=[(1,(0,1,0))]) hb ha hp (by decide +kernel) hn
  have h3 : 3 ≤ m → 2 ≤ Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 0) :=
    ticket_out (j:=(1,0,1)) (n:=2) (b:=3) (e:=2) (u:=1) (L:=[(1,(0,1,0)),(-1,(1,1,0))]) hb ha hp (by decide +kernel) hn
  have h5 : 5 ≤ m → 3 ≤ Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 0) :=
    ticket_out (j:=(1,0,1)) (n:=2) (b:=5) (e:=3) (u:=1) (L:=[(1,(0,1,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp (by decide +kernel) hn
  have h6 : 6 ≤ m → 4 ≤ Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 0) :=
    ticket_out (j:=(1,0,1)) (n:=2) (b:=6) (e:=4) (u:=1) (L:=[(1,(0,1,0)),(1,(2,0,0)),(-1,(0,0,1)),(-1,(1,1,0))]) hb ha hp (by decide +kernel) hn
  have h7 : 7 ≤ m → 5 ≤ Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 0) :=
    ticket_out (j:=(1,0,1)) (n:=2) (b:=7) (e:=5) (u:=1) (L:=[(1,(0,1,0)),(-1,(0,0,1)),(-1,(1,1,0)),(1,(1,0,1))]) hb ha hp (by decide +kernel) hn
  have h8 : 8 ≤ m → 6 ≤ Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 0) :=
    ticket_out (j:=(1,0,1)) (n:=2) (b:=8) (e:=6) (u:=1) (L:=[(1,(0,1,0)),(-1,(0,0,1)),(-1,(1,1,0)),(1,(1,0,1))]) hb ha hp (by decide +kernel) hn
  unfold tier; omega

theorem proof101_1 (hb : Box H) (ha : ∀ x∈(∅:Finset Col),part H x=0)
    (hp : lineX α^m ∣ tube α β H) (hn : (shifted H β (1,0,1)).coeff 1≠0) :
    tier 8 1 m 4 5 (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 1)) := by
  have h2 : 2 ≤ m → 1 ≤ Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 1) :=
    ticket_out (j:=(1,0,1)) (n:=3) (b:=2) (e:=1) (u:=1) (L:=[(1,(0,1,0))]) hb ha hp (by decide +kernel) hn
  have h4 : 4 ≤ m → 2 ≤ Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 1) :=
    ticket_out (j:=(1,0,1)) (n:=3) (b:=4) (e:=2) (u:=1) (L:=[(2,(0,1,0)),(1,(2,0,0)),(-1,(1,1,0))]) hb ha hp (by decide +kernel) hn
  have h6 : 6 ≤ m → 3 ≤ Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 1) :=
    ticket_out (j:=(1,0,1)) (n:=3) (b:=6) (e:=3) (u:=1) (L:=[(2,(0,1,0)),(1,(2,0,0)),(-2,(0,0,1)),(-1,(1,1,0))]) hb ha hp (by decide +kernel) hn
  have h7 : 7 ≤ m → 4 ≤ Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 1) :=
    ticket_out (j:=(1,0,1)) (n:=3) (b:=7) (e:=4) (u:=1) (L:=[(2,(0,1,0)),(-2,(0,0,1)),(-1,(1,1,0)),(1,(1,0,1))]) hb ha hp (by decide +kernel) hn
  have h8 : 8 ≤ m → 5 ≤ Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 1) :=
    ticket_out (j:=(1,0,1)) (n:=3) (b:=8) (e:=5) (u:=1) (L:=[(2,(0,1,0)),(-2,(0,0,1)),(-1,(1,1,0)),(1,(1,0,1))]) hb ha hp (by decide +kernel) hn
  unfold tier; omega

theorem proof101_2 (hb : Box H) (ha : ∀ x∈(∅:Finset Col),part H x=0)
    (hp : lineX α^m ∣ tube α β H) (hn : (shifted H β (1,0,1)).coeff 2≠0) :
    tier 8 2 m 3 4 (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 2)) := by
  have h3 : 3 ≤ m → 1 ≤ Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 2) :=
    ticket_out (j:=(1,0,1)) (n:=4) (b:=3) (e:=1) (u:=1) (L:=[(1,(0,1,0))]) hb ha hp (by decide +kernel) hn
  have h5 : 5 ≤ m → 2 ≤ Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 2) :=
    ticket_out (j:=(1,0,1)) (n:=4) (b:=5) (e:=2) (u:=1) (L:=[(3,(0,1,0)),(1,(2,0,0)),(-3,(0,0,1)),(-1,(1,1,0))]) hb ha hp (by decide +kernel) hn
  have h7 : 7 ≤ m → 3 ≤ Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 2) :=
    ticket_out (j:=(1,0,1)) (n:=4) (b:=7) (e:=3) (u:=1) (L:=[(3,(0,1,0)),(-3,(0,0,1)),(-1,(1,1,0)),(1,(1,0,1))]) hb ha hp (by decide +kernel) hn
  have h8 : 8 ≤ m → 4 ≤ Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 2) :=
    ticket_out (j:=(1,0,1)) (n:=4) (b:=8) (e:=4) (u:=1) (L:=[(3,(0,1,0)),(-3,(0,0,1)),(-1,(1,1,0)),(1,(1,0,1))]) hb ha hp (by decide +kernel) hn
  unfold tier; omega

theorem proof101_3 (hb : Box H) (ha : ∀ x∈(∅:Finset Col),part H x=0)
    (hp : lineX α^m ∣ tube α β H) (hn : (shifted H β (1,0,1)).coeff 3≠0) :
    tier 8 3 m 2 3 (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 3)) := by
  have h4 : 4 ≤ m → 1 ≤ Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 3) :=
    ticket_out (j:=(1,0,1)) (n:=5) (b:=4) (e:=1) (u:=1) (L:=[(-1,(0,0,0)),(1,(0,1,0))]) hb ha hp (by decide +kernel) hn
  have h6 : 6 ≤ m → 2 ≤ Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 3) :=
    ticket_out (j:=(1,0,1)) (n:=5) (b:=6) (e:=2) (u:=1) (L:=[(-1,(0,0,0)),(4,(0,1,0)),(1,(2,0,0)),(-3,(0,0,1)),(-1,(1,1,0))]) hb ha hp (by decide +kernel) hn
  have h8 : 8 ≤ m → 3 ≤ Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 3) :=
    ticket_out (j:=(1,0,1)) (n:=5) (b:=8) (e:=3) (u:=1) (L:=[(4,(0,1,0)),(-4,(0,0,1)),(-1,(1,1,0)),(1,(1,0,1))]) hb ha hp (by decide +kernel) hn
  unfold tier; omega

theorem proof101_4 (hb : Box H) (ha : ∀ x∈(∅:Finset Col),part H x=0)
    (hp : lineX α^m ∣ tube α β H) (hn : (shifted H β (1,0,1)).coeff 4≠0) :
    tier 8 4 m 2 2 (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 4)) := by
  have h5 : 5 ≤ m → 1 ≤ Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 4) :=
    ticket_out (j:=(1,0,1)) (n:=6) (b:=5) (e:=1) (u:=1) (L:=[(-2,(0,0,0)),(1,(0,1,0))]) hb ha hp (by decide +kernel) hn
  have h7 : 7 ≤ m → 2 ≤ Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 4) :=
    ticket_out (j:=(1,0,1)) (n:=6) (b:=7) (e:=2) (u:=1) (L:=[(-3,(0,0,0)),(5,(0,1,0)),(1,(2,0,0)),(-3,(0,0,1)),(-1,(1,1,0))]) hb ha hp (by decide +kernel) hn
  unfold tier; omega

theorem proof101_5 (hb : Box H) (ha : ∀ x∈(∅:Finset Col),part H x=0)
    (hp : lineX α^m ∣ tube α β H) (hn : (shifted H β (1,0,1)).coeff 5≠0) :
    tier 8 5 m 1 2 (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 5)) := by
  have h6 : 6 ≤ m → 1 ≤ Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 5) :=
    ticket_out (j:=(1,0,1)) (n:=7) (b:=6) (e:=1) (u:=1) (L:=[(-3,(0,0,0)),(1,(0,1,0))]) hb ha hp (by decide +kernel) hn
  have h8 : 8 ≤ m → 2 ≤ Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 5) :=
    ticket_out (j:=(1,0,1)) (n:=7) (b:=8) (e:=2) (u:=1) (L:=[(-6,(0,0,0)),(6,(0,1,0)),(1,(2,0,0)),(-3,(0,0,1)),(-1,(1,1,0))]) hb ha hp (by decide +kernel) hn
  unfold tier; omega

theorem proof101_6 (hb : Box H) (ha : ∀ x∈(∅:Finset Col),part H x=0)
    (hp : lineX α^m ∣ tube α β H) (hn : (shifted H β (1,0,1)).coeff 6≠0) :
    tier 8 6 m 1 1 (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 6)) := by
  have h7 : 7 ≤ m → 1 ≤ Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 6) :=
    ticket_out (j:=(1,0,1)) (n:=8) (b:=7) (e:=1) (u:=1) (L:=[(-4,(0,0,0)),(1,(0,1,0))]) hb ha hp (by decide +kernel) hn
  unfold tier; omega

theorem proof101_7 (hb : Box H) (ha : ∀ x∈(∅:Finset Col),part H x=0)
    (hp : lineX α^m ∣ tube α β H) (hn : (shifted H β (1,0,1)).coeff 7≠0) :
    tier 8 7 m 0 1 (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 7)) := by
  have h8 : 8 ≤ m → 1 ≤ Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 7) :=
    ticket_out (j:=(1,0,1)) (n:=9) (b:=8) (e:=1) (u:=1) (L:=[(1,(0,1,0))]) hb ha hp (by decide +kernel) hn
  unfold tier; omega

theorem proof101_8 (hb : Box H) (ha : ∀ x∈(∅:Finset Col),part H x=0)
    (hp : lineX α^m ∣ tube α β H) (hn : (shifted H β (1,0,1)).coeff 8≠0) :
    tier 8 8 m 0 0 (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff 8)) := by
  unfold tier; omega

theorem all101 (hb : Box H) (ha : ∀ x∈(∅:Finset Col),part H x=0)
    (hp : lineX α^m ∣ tube α β H) (i : ℕ) (hn : (shifted H β (1,0,1)).coeff i≠0) :
    tier 8 i m (([5,4,3,2,2,1,1,0,0]:List ℕ).getD i 0) (([6,5,4,3,2,2,1,1,0]:List ℕ).getD i 0)
      (Polynomial.rootMultiplicity α ((shifted H β (1,0,1)).coeff i)) := by
  have he : i≤8 := by
    have h₀ := Polynomial.le_natDegree_of_ne_zero hn
    rw [shifted,Polynomial.natDegree_taylor] at h₀
    exact h₀.trans (show (part H (1,0,1)).natDegree ≤ 8 from part_size hb (1,0,1))
  interval_cases i
  · exact proof101_0 hb ha hp hn
  · exact proof101_1 hb ha hp hn
  · exact proof101_2 hb ha hp hn
  · exact proof101_3 hb ha hp hn
  · exact proof101_4 hb ha hp hn
  · exact proof101_5 hb ha hp hn
  · exact proof101_6 hb ha hp hn
  · exact proof101_7 hb ha hp hn
  · exact proof101_8 hb ha hp hn

theorem proof210_0 (hb : Box H) (ha : ∀ x∈({(1,0,1)}:Finset Col),part H x=0)
    (hp : lineX α^m ∣ tube α β H) (hn : (shifted H β (2,1,0)).coeff 0≠0) :
    tier 7 0 m 4 5 (Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 0)) := by
  have h2 : 2 ≤ m → 1 ≤ Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 0) :=
    ticket_out (j:=(2,1,0)) (n:=3) (b:=2) (e:=1) (u:=1) (L:=[(1,(1,0,0))]) hb ha hp (by decide +kernel) hn
  have h4 : 4 ≤ m → 2 ≤ Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 0) :=
    ticket_out (j:=(2,1,0)) (n:=3) (b:=4) (e:=2) (u:=1) (L:=[(1,(1,0,0)),(-1,(2,0,0))]) hb ha hp (by decide +kernel) hn
  have h6 : 6 ≤ m → 3 ≤ Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 0) :=
    ticket_out (j:=(2,1,0)) (n:=3) (b:=6) (e:=3) (u:=1) (L:=[(1,(1,0,0)),(-1,(2,0,0)),(-1,(0,0,1)),(1,(3,0,0))]) hb ha hp (by decide +kernel) hn
  have h7 : 7 ≤ m → 4 ≤ Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 0) :=
    ticket_out (j:=(2,1,0)) (n:=3) (b:=7) (e:=4) (u:=1) (L:=[(1,(1,0,0)),(-2,(0,1,0)),(-2,(2,0,0)),(1,(0,0,1)),(1,(1,1,0)),(1,(3,0,0))]) hb ha hp (by decide +kernel) hn
  have h8 : 8 ≤ m → 5 ≤ Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 0) :=
    ticket_out (j:=(2,1,0)) (n:=3) (b:=8) (e:=5) (u:=1) (L:=[(1,(1,0,0)),(-1,(0,1,0)),(-2,(2,0,0)),(1,(1,1,0)),(3,(3,0,0)),(-1,(2,1,0))]) hb ha hp (by decide +kernel) hn
  unfold tier; omega

theorem proof210_1 (hb : Box H) (ha : ∀ x∈({(1,0,1)}:Finset Col),part H x=0)
    (hp : lineX α^m ∣ tube α β H) (hn : (shifted H β (2,1,0)).coeff 1≠0) :
    tier 7 1 m 3 4 (Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 1)) := by
  have h3 : 3 ≤ m → 1 ≤ Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 1) :=
    ticket_out (j:=(2,1,0)) (n:=4) (b:=3) (e:=1) (u:=1) (L:=[(1,(1,0,0))]) hb ha hp (by decide +kernel) hn
  have h5 : 5 ≤ m → 2 ≤ Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 1) :=
    ticket_out (j:=(2,1,0)) (n:=4) (b:=5) (e:=2) (u:=1) (L:=[(2,(1,0,0)),(-1,(2,0,0)),(-2,(0,0,1))]) hb ha hp (by decide +kernel) hn
  have h7 : 7 ≤ m → 3 ≤ Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 1) :=
    ticket_out (j:=(2,1,0)) (n:=4) (b:=7) (e:=3) (u:=1) (L:=[(3,(1,0,0)),(-6,(0,1,0)),(-4,(2,0,0)),(3,(0,0,1)),(2,(1,1,0)),(1,(3,0,0))]) hb ha hp (by decide +kernel) hn
  have h8 : 8 ≤ m → 4 ≤ Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 1) :=
    ticket_out (j:=(2,1,0)) (n:=4) (b:=8) (e:=4) (u:=1) (L:=[(3,(1,0,0)),(-3,(0,1,0)),(-4,(2,0,0)),(2,(1,1,0)),(3,(3,0,0)),(-1,(2,1,0))]) hb ha hp (by decide +kernel) hn
  unfold tier; omega

theorem proof210_2 (hb : Box H) (ha : ∀ x∈({(1,0,1)}:Finset Col),part H x=0)
    (hp : lineX α^m ∣ tube α β H) (hn : (shifted H β (2,1,0)).coeff 2≠0) :
    tier 7 2 m 3 3 (Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 2)) := by
  have h4 : 4 ≤ m → 1 ≤ Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 2) :=
    ticket_out (j:=(2,1,0)) (n:=5) (b:=4) (e:=1) (u:=1) (L:=[(-1,(0,0,0)),(1,(1,0,0))]) hb ha hp (by decide +kernel) hn
  have h6 : 6 ≤ m → 2 ≤ Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 2) :=
    ticket_out (j:=(2,1,0)) (n:=5) (b:=6) (e:=2) (u:=1) (L:=[(-1,(0,0,0)),(3,(1,0,0)),(-1,(2,0,0)),(-2,(0,0,1))]) hb ha hp (by decide +kernel) hn
  have h7 : 7 ≤ m → 3 ≤ Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 2) :=
    ticket_out (j:=(2,1,0)) (n:=5) (b:=7) (e:=3) (u:=1) (L:=[(-1,(0,0,0)),(6,(1,0,0)),(-8,(0,1,0)),(-5,(2,0,0)),(3,(0,0,1)),(2,(1,1,0)),(1,(3,0,0))]) hb ha hp (by decide +kernel) hn
  unfold tier; omega

theorem proof210_3 (hb : Box H) (ha : ∀ x∈({(1,0,1)}:Finset Col),part H x=0)
    (hp : lineX α^m ∣ tube α β H) (hn : (shifted H β (2,1,0)).coeff 3≠0) :
    tier 7 3 m 2 3 (Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 3)) := by
  have h5 : 5 ≤ m → 1 ≤ Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 3) :=
    ticket_out (j:=(2,1,0)) (n:=6) (b:=5) (e:=1) (u:=1) (L:=[(-2,(0,0,0)),(1,(1,0,0))]) hb ha hp (by decide +kernel) hn
  have h7 : 7 ≤ m → 2 ≤ Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 3) :=
    ticket_out (j:=(2,1,0)) (n:=6) (b:=7) (e:=2) (u:=1) (L:=[(-3,(0,0,0)),(4,(1,0,0)),(-1,(2,0,0)),(-2,(0,0,1))]) hb ha hp (by decide +kernel) hn
  have h8 : 8 ≤ m → 3 ≤ Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 3) :=
    ticket_out (j:=(2,1,0)) (n:=6) (b:=8) (e:=3) (u:=1) (L:=[(-4,(0,0,0)),(10,(1,0,0)),(-10,(0,1,0)),(-6,(2,0,0)),(3,(0,0,1)),(2,(1,1,0)),(1,(3,0,0))]) hb ha hp (by decide +kernel) hn
  unfold tier; omega

theorem proof210_4 (hb : Box H) (ha : ∀ x∈({(1,0,1)}:Finset Col),part H x=0)
    (hp : lineX α^m ∣ tube α β H) (hn : (shifted H β (2,1,0)).coeff 4≠0) :
    tier 7 4 m 1 2 (Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 4)) := by
  have h6 : 6 ≤ m → 1 ≤ Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 4) :=
    ticket_out (j:=(2,1,0)) (n:=7) (b:=6) (e:=1) (u:=1) (L:=[(-3,(0,0,0)),(1,(1,0,0))]) hb ha hp (by decide +kernel) hn
  have h8 : 8 ≤ m → 2 ≤ Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 4) :=
    ticket_out (j:=(2,1,0)) (n:=7) (b:=8) (e:=2) (u:=1) (L:=[(-6,(0,0,0)),(5,(1,0,0)),(-1,(2,0,0)),(-2,(0,0,1))]) hb ha hp (by decide +kernel) hn
  unfold tier; omega

theorem proof210_5 (hb : Box H) (ha : ∀ x∈({(1,0,1)}:Finset Col),part H x=0)
    (hp : lineX α^m ∣ tube α β H) (hn : (shifted H β (2,1,0)).coeff 5≠0) :
    tier 7 5 m 1 1 (Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 5)) := by
  have h7 : 7 ≤ m → 1 ≤ Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff 5) :=
    ticket_out (j:=(2,1,0)) (n:=8) (b:=7) (e:=1) (u:=1) (L:=[(-4,(0,0,0)),(1,(1,0,0))]) hb ha hp (by decide +kernel) hn
  unfold tier; omega

theorem all210 (hb : Box H) (ha : ∀ x∈({(1,0,1)}:Finset Col),part H x=0)
    (hp : lineX α^m ∣ tube α β H) (i : ℕ) (hn : (shifted H β (2,1,0)).coeff i≠0) :
    tier 7 i m (([4,3,3,2,1,1]:List ℕ).getD i 0) (([5,4,3,3,2,1]:List ℕ).getD i 0)
      (Polynomial.rootMultiplicity α ((shifted H β (2,1,0)).coeff i)) := by
  have he : i≤5 := by
    have h₀ := Polynomial.le_natDegree_of_ne_zero hn
    rw [shifted,Polynomial.natDegree_taylor] at h₀
    exact h₀.trans (show (part H (2,1,0)).natDegree ≤ 5 from part_size hb (2,1,0))
  interval_cases i
  · exact proof210_0 hb ha hp hn
  · exact proof210_1 hb ha hp hn
  · exact proof210_2 hb ha hp hn
  · exact proof210_3 hb ha hp hn
  · exact proof210_4 hb ha hp hn
  · exact proof210_5 hb ha hp hn

theorem proof400_0 (hb : Box H) (ha : ∀ x∈({(1,0,1),(2,1,0)}:Finset Col),part H x=0)
    (hp : lineX α^m ∣ tube α β H) (hn : (shifted H β (4,0,0)).coeff 0≠0) :
    tier 7 0 m 0 0 (Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 0)) := by
  have h2 : 2 ≤ m → 1 ≤ Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 0) :=
    ticket_out (j:=(4,0,0)) (n:=4) (b:=2) (e:=1) (u:=1) (L:=[(1,(0,0,0))]) hb ha hp (by decide +kernel) hn
  have h4 : 4 ≤ m → 2 ≤ Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 0) :=
    ticket_out (j:=(4,0,0)) (n:=4) (b:=4) (e:=2) (u:=2) (L:=[(2,(0,0,0)),(-2,(1,0,0)),(1,(2,0,0))]) hb ha hp (by decide +kernel) hn
  have h6 : 6 ≤ m → 3 ≤ Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 0) :=
    ticket_out (j:=(4,0,0)) (n:=4) (b:=6) (e:=3) (u:=1) (L:=[(1,(0,0,0)),(-3,(0,1,0)),(-1,(2,0,0)),(2,(0,0,1)),(1,(1,1,0))]) hb ha hp (by decide +kernel) hn
  have h8 : 8 ≤ m → 4 ≤ Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 0) :=
    ticket_out (j:=(4,0,0)) (n:=4) (b:=8) (e:=4) (u:=1) (L:=[(1,(0,0,0)),(-3,(1,0,0)),(3,(0,1,0)),(3,(2,0,0)),(-1,(0,0,1)),(-1,(1,1,0)),(-1,(3,0,0))]) hb ha hp (by decide +kernel) hn
  unfold tier; omega

theorem proof400_1 (hb : Box H) (ha : ∀ x∈({(1,0,1),(2,1,0)}:Finset Col),part H x=0)
    (hp : lineX α^m ∣ tube α β H) (hn : (shifted H β (4,0,0)).coeff 1≠0) :
    tier 7 1 m 0 0 (Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 1)) := by
  have h3 : 3 ≤ m → 1 ≤ Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 1) :=
    ticket_out (j:=(4,0,0)) (n:=5) (b:=3) (e:=1) (u:=1) (L:=[(1,(0,0,0))]) hb ha hp (by decide +kernel) hn
  have h5 : 5 ≤ m → 2 ≤ Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 1) :=
    ticket_out (j:=(4,0,0)) (n:=5) (b:=5) (e:=2) (u:=2) (L:=[(5,(0,0,0)),(-3,(1,0,0)),(1,(2,0,0))]) hb ha hp (by decide +kernel) hn
  have h7 : 7 ≤ m → 3 ≤ Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 1) :=
    ticket_out (j:=(4,0,0)) (n:=5) (b:=7) (e:=3) (u:=1) (L:=[(3,(0,0,0)),(-4,(0,1,0)),(-1,(2,0,0)),(2,(0,0,1)),(1,(1,1,0))]) hb ha hp (by decide +kernel) hn
  unfold tier; omega

theorem proof400_2 (hb : Box H) (ha : ∀ x∈({(1,0,1),(2,1,0)}:Finset Col),part H x=0)
    (hp : lineX α^m ∣ tube α β H) (hn : (shifted H β (4,0,0)).coeff 2≠0) :
    tier 7 2 m 0 0 (Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 2)) := by
  have h4 : 4 ≤ m → 1 ≤ Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 2) :=
    ticket_out (j:=(4,0,0)) (n:=6) (b:=4) (e:=1) (u:=1) (L:=[(1,(0,0,0))]) hb ha hp (by decide +kernel) hn
  have h6 : 6 ≤ m → 2 ≤ Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 2) :=
    ticket_out (j:=(4,0,0)) (n:=6) (b:=6) (e:=2) (u:=2) (L:=[(9,(0,0,0)),(-4,(1,0,0)),(1,(2,0,0))]) hb ha hp (by decide +kernel) hn
  have h8 : 8 ≤ m → 3 ≤ Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 2) :=
    ticket_out (j:=(4,0,0)) (n:=6) (b:=8) (e:=3) (u:=1) (L:=[(6,(0,0,0)),(-5,(0,1,0)),(-1,(2,0,0)),(2,(0,0,1)),(1,(1,1,0))]) hb ha hp (by decide +kernel) hn
  unfold tier; omega

theorem proof400_3 (hb : Box H) (ha : ∀ x∈({(1,0,1),(2,1,0)}:Finset Col),part H x=0)
    (hp : lineX α^m ∣ tube α β H) (hn : (shifted H β (4,0,0)).coeff 3≠0) :
    tier 7 3 m 0 0 (Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 3)) := by
  have h5 : 5 ≤ m → 1 ≤ Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 3) :=
    ticket_out (j:=(4,0,0)) (n:=7) (b:=5) (e:=1) (u:=1) (L:=[(1,(0,0,0))]) hb ha hp (by decide +kernel) hn
  have h7 : 7 ≤ m → 2 ≤ Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 3) :=
    ticket_out (j:=(4,0,0)) (n:=7) (b:=7) (e:=2) (u:=2) (L:=[(14,(0,0,0)),(-5,(1,0,0)),(1,(2,0,0))]) hb ha hp (by decide +kernel) hn
  unfold tier; omega

theorem proof400_4 (hb : Box H) (ha : ∀ x∈({(1,0,1),(2,1,0)}:Finset Col),part H x=0)
    (hp : lineX α^m ∣ tube α β H) (hn : (shifted H β (4,0,0)).coeff 4≠0) :
    tier 7 4 m 0 0 (Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 4)) := by
  have h6 : 6 ≤ m → 1 ≤ Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 4) :=
    ticket_out (j:=(4,0,0)) (n:=8) (b:=6) (e:=1) (u:=1) (L:=[(1,(0,0,0))]) hb ha hp (by decide +kernel) hn
  have h8 : 8 ≤ m → 2 ≤ Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff 4) :=
    ticket_out (j:=(4,0,0)) (n:=8) (b:=8) (e:=2) (u:=2) (L:=[(20,(0,0,0)),(-6,(1,0,0)),(1,(2,0,0))]) hb ha hp (by decide +kernel) hn
  unfold tier; omega

theorem all400 (hb : Box H) (ha : ∀ x∈({(1,0,1),(2,1,0)}:Finset Col),part H x=0)
    (hp : lineX α^m ∣ tube α β H) (i : ℕ) (hn : (shifted H β (4,0,0)).coeff i≠0) :
    tier 7 i m (([0,0,0,0,0]:List ℕ).getD i 0) (([0,0,0,0,0]:List ℕ).getD i 0)
      (Polynomial.rootMultiplicity α ((shifted H β (4,0,0)).coeff i)) := by
  have he : i≤4 := by
    have h₀ := Polynomial.le_natDegree_of_ne_zero hn
    rw [shifted,Polynomial.natDegree_taylor] at h₀
    exact h₀.trans (show (part H (4,0,0)).natDegree ≤ 4 from part_size hb (4,0,0))
  interval_cases i
  · exact proof400_0 hb ha hp hn
  · exact proof400_1 hb ha hp hn
  · exact proof400_2 hb ha hp hn
  · exact proof400_3 hb ha hp hn
  · exact proof400_4 hb ha hp hn

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Aster71.Family} {ρ : K →+* k}

theorem notes_of (ρ : K →+* k) (hd : Scalar7109.Contact.Fits fam 131071)
    (F : Biv k) (hf : F≠0) (hb : 0<F.natDegree) (hu : F.natDegree≤8) :
    Notes (Scalar7109.Contact.grid ρ) (Scalar7109.Contact.word ρ fam) F := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp fam.many
  have hex : ∃ z∈fam.labels,tr F ((fam.g z).map ρ) ≠ 0 := by
    by_contra! hh
    have h := (hh x hx).trans (hh y hy).symm
    unfold tr at h
    have ht : F.natDegree<2130706433 := by omega
    have h₀ := (small_unit k F.natDegree hb ht).ne_zero
    have h₁ := mul_ne_zero h₀ (Polynomial.leadingCoeff_ne_zero.mpr hf)
    exact hxy (fam.inj hx hy (Polynomial.map_injective _ ρ.injective
      (mul_left_cancel₀ h₁ (add_left_cancel h))))
  obtain ⟨z,hz,hn⟩ := hex
  refine ⟨(fam.g z).map ρ,(Polynomial.natDegree_map_le ..).trans (hd z hz),hn,?_⟩
  obtain ⟨s,hs,hh⟩ := Scalar7109.Contact.chosen ρ fam hz
  rw [←hs]
  calc
    _ = ∑ i ∈ s,(1:ℕ) := by simp
    _ ≤ ∑ i∈s,if ((fam.g z).map ρ).eval (Scalar7109.Contact.grid ρ i) =
        Scalar7109.Contact.word ρ fam i then 1 else 0 := by
          exact sum_le_sum fun i hi => by rw [if_pos (hh i hi)]
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

theorem land {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}
    {w v : List ℕ} {a : ℕ}
    (ht : ∀ b i, (Polynomial.taylor (Polynomial.C (msg b)) P).coeff i≠0 →
        tier a i (μ b) (w.getD i 0) (v.getD i 0)
          (Polynomial.rootMultiplicity (pin b) ((Polynomial.taylor (Polynomial.C (msg b)) P).coeff i))) :
    Landscape pin msg μ w v P := by
  constructor
  · intro b hb i hi
    by_cases he : (Polynomial.taylor (Polynomial.C (msg b)) P).coeff i=0
    · rw [he];exact dvd_zero _
    exact (Polynomial.le_rootMultiplicity_iff he).mp ((ht b i he).2.2.1 hb)
  intro b hb i hi
  by_cases he : (Polynomial.taylor (Polynomial.C (msg b)) P).coeff i=0
  · rw [he];exact dvd_zero _
  exact (Polynomial.le_rootMultiplicity_iff he).mp ((ht b i he).2.2.2 hb)

theorem any_part (hu : Raw.index H=4) (hb : Box H) :
    part H (1,0,1)≠0 ∨ part H (2,1,0)≠0 ∨ part H (4,0,0)≠0 := by
  have hn : H≠0 := by intro he;rw [he,Raw.index,weightedTotalDegree] at hu;simp at hu
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn) ord
  have hw : ord x=4 := he.symm.trans hu
  have hv : part H (col x) ≠ 0 := by
    intro hz
    have hh := part_coeff (x 0) H (col x)
    rw [hz,Polynomial.coeff_zero,reconstruct] at hh
    exact mem_support_iff.mp hx hh.symm
  have hc : col x=(1,0,1) ∨ col x=(2,1,0) ∨ col x=(4,0,0) := by
    have h₀ := hb.tag x hx
    rw [ord_eq] at hw
    simp only [cols,col,mem_insert,mem_singleton,Prod.mk.injEq] at h₀ ⊢
    omega
  rcases hc with h|h|h
  · exact Or.inl (h ▸ hv)
  · exact Or.inr (Or.inl (h ▸ hv))
  · exact Or.inr (Or.inr (h ▸ hv))

variable (E : Type) [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP E 2130706433]
include E in
theorem forbid (ρ : K →+* k) (hd : Scalar7109.Contact.Fits fam 131071)
    (hb : Box H) (hu : Raw.index H=4)
    (ht : Raw.altitude 131071 H=1310710+m) (hm : m≤78629)
    (μ : I → ℕ) (hp : ∀ i,Aster71.Contact.Precision (Scalar7109.Contact.grid ρ i)
        (Scalar7109.Contact.word ρ fam i) H (μ i))
    (hq : (∑ i,(8-μ i)) < 118100-3*m/2)
    (hr : (∑ i,if μ i<7 then 1 else 0 : ℕ)<16325) : False := by
  have hi := Scalar7109.Contact.grid_inj ρ
  have hc := IRSProfile.card_index
  by_cases h₀ : part H (1,0,1)=0
  · by_cases h₁ : part H (2,1,0)=0
    · have hn := ((any_part hu hb).resolve_left (not_not.mpr h₀)).resolve_left (not_not.mpr h₁)
      have ha : ∀ x∈({(1,0,1),(2,1,0)} : Finset Col),part H x=0 := by
        simp only [mem_insert,mem_singleton]
        rintro x (rfl|rfl) <;> assumption
      exact excess hi hc hn (part_top ht (4,0,0))
        (fun i l hl => (all400 hb ha (hp i).divides l hl).1) hq
    have ha : ∀ x∈({(1,0,1)} : Finset Col),part H x=0 := by simpa using h₀
    have ht₁ i := all210 hb ha (hp i).divides
    have hs : (part H (2,1,0)).natDegree≤5 := part_size hb (2,1,0)
    refine finish E hi hc h₁ (part_top ht (2,1,0)) (by decide) (hs.trans (by decide))
      (fun i l hl => (ht₁ i l hl).1) (fun h => False.elim ((by decide : ¬(7:ℕ)=8) h)) hq hr (notes_of ρ hd) ?_
    intro hd₁
    exact blocked210 (part_top ht (2,1,0)) hs hd₁ hi hc
      (land (a:=7) (msg:=Scalar7109.Contact.word ρ fam) ht₁) hm hq hr
  have ha : ∀ x∈(∅ : Finset Col),part H x=0 := by simp
  have ht₁ i := all101 hb ha (hp i).divides
  have hs : (part H (1,0,1)).natDegree≤8 := part_size hb (1,0,1)
  refine finish E hi hc h₀ (part_top ht (1,0,1)) (by decide) hs
    (fun i l hl => (ht₁ i l hl).1) (fun _ i l hl => (ht₁ i l hl).2.1 rfl)
    hq hr (notes_of ρ hd) ?_
  intro hd₁
  exact blocked101 (part_top ht (1,0,1)) hs hd₁ hi hc
    (land (a:=8) (msg:=Scalar7109.Contact.word ρ fam) ht₁) hm hq hr

end Scalar7109.Prism
end
