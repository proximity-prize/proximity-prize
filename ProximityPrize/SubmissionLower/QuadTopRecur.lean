import ProximityPrize.SubmissionLower.QuadEulerGrid
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Div
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Euler
section
open MvPolynomial Finset
variable {k ι : Type} [Field k]
set_option maxHeartbeats 1250000
set_option maxRecDepth 7500
def theta (f : Polynomial k) := Polynomial.X * f.derivative

theorem theta_coeff (f : Polynomial k) (n : ℕ) :
    (theta f).coeff n = f.coeff n * n := by
  cases n with
  | zero => simp [theta]
  | succ j => rw [theta,Polynomial.coeff_X_mul,Polynomial.coeff_derivative,Nat.cast_succ]

namespace Grid

structure Series (c : Grid ι k) (b r : ℕ) (F : ι → Polynomial k) : Prop where
  low : ∀ n < r, ∀ z∈c.labels, (F z).coeff n = 0
  fits : ∀ n < r+b, c.Can (n-r) n (fun z => (F z).coeff n)

variable {c : Grid ι k} {r s b : ℕ} {F G : ι → Polynomial k}

theorem Series.theta (h : c.Series b r F) :
    c.Series b r (fun z => Euler.theta (F z)) := by
  constructor
  · intro n hn z hz
    rw [theta_coeff,h.low _ hn z hz,zero_mul]
  intro n hn
  simpa only [theta_coeff] using (h.fits n hn).scale (n:k)

theorem Series.prod (h : c.Series b r F) (g : c.Series b s G) :
    c.Series b (r+s) (fun z => F z * G z) := by
  constructor
  · intro n hn z hz
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun u hu => ?_
    have := Finset.mem_antidiagonal.mp hu
    by_cases h₀ : u.1 < r
    · rw [h.low _ h₀ _ hz,zero_mul]
    · rw [g.low _ (by omega : u.2<s) _ hz,mul_zero]
  intro n hn
  simp only [Polynomial.coeff_mul]
  refine can_sum (F:=fun (u : ℕ × ℕ) z => (F z).coeff u.1 * (G z).coeff u.2) ?_
  intro u hu
  have he := Finset.mem_antidiagonal.mp hu
  by_cases h₀ : u.1 < r
  · exact (c.zero ..).like fun z hz => by rw [h.low _ h₀ _ hz,zero_mul]
  by_cases h₁ : u.2 < s
  · exact (c.zero ..).like fun z hz => by rw [g.low _ h₁ _ hz,mul_zero]
  have hp := (h.fits u.1 (by omega)).mul (g.fits u.2 (by omega))
  rw [show u.1 - r + (u.2 - s) = n-(r+s) by omega, he] at hp
  exact hp

theorem X_series (c : Grid ι k) (b : ℕ) : c.Series b 1 (fun _ => Polynomial.X) := by
  constructor
  · intro n hn z hz
    rw [Nat.eq_zero_of_le_zero (by omega : n≤0)]
    simp
  · intro n hn
    exact (c.const n ((Polynomial.X:Polynomial k).coeff n)).raise (Nat.zero_le _)

theorem Series.pow (h : c.Series b 1 F) (m : ℕ) :
    c.Series b m (fun z => F z ^ m) := by
  induction m with
  | zero =>
    simp only [pow_zero]
    exact ⟨fun n hn => False.elim (Nat.not_lt_zero _ hn), fun n _ =>
      (c.const n ((1:Polynomial k).coeff n)).raise (Nat.zero_le _)⟩
  | succ j ih => simpa only [pow_succ] using ih.prod h

theorem Series.pack {n : ℕ} (h : c.Series b r F) (hr : 2 ≤ r)
    (hn : n ≤ b + 1) (hn₀ : 0 < n) (a : k) {m : ℕ} (hm : m ≤ 2) :
    c.Can (n-1) n (fun z => (F z).coeff n * (a*c.s z^m) / c.denom z) := by
  by_cases hsmall : n < r
  · exact (c.zero ..).like fun z hz => by rw [h.low _ hsmall _ hz,zero_mul,zero_div]
  have hs := (h.fits n (by omega)).mul (c.term a hm)
  rw [Nat.add_zero] at hs
  exact (hs.raise (by omega : n-r+1 ≤ n-1)).like fun z _ => by simp only [div_eq_mul_inv, mul_assoc]

end Grid
end
section
set_option maxHeartbeats 1550000
set_option maxRecDepth 7000
section
namespace Simple
open MvPolynomial
variable {k ι κ : Type} [Field k]
abbrev PairPoly (k : Type) [Field k] := MvPolynomial (Fin 2) k
abbrev Row (k : Type) [Field k] := Polynomial (PairPoly k)
def jet (A : ℕ → Row k) (n : ℕ) : Polynomial (Row k) :=
  ∑ i∈Finset.range n, Polynomial.C (A i) * Polynomial.X^i
def euler {R : Type} [CommRing R] (f : Polynomial R) := Polynomial.X * f.derivative
def product {R : Type} [CommRing R] (a b c : ℕ) (f : Polynomial R) : Polynomial R :=
  Polynomial.X^a * f^b * (euler f)^c
def slot (a b c n : ℕ) («Y» : Polynomial (Row k)) := (product a b c «Y»).coeff n
def Regular (Γ : Finset ι) (S T v : ι → k) (δ : ι → Polynomial k)
    (D : PairPoly k) (j : ℕ) (R : κ → PairPoly k) (a b c : κ → ℕ)
    (γ : Finset κ) : Prop :=
  ∀ z∈Γ, Polynomial.X^132187 ∣
    Polynomial.C (eval ![S z,T z] D) *
      (theta (δ z) - Polynomial.C (j:k) * δ z) -
    ∑ u∈γ, Polynomial.C (eval ![S z,T z] (R u)) * product (a u) (b u) (c u) (δ z)
def Tight (D : PairPoly k) (R : κ → PairPoly k) (a b c : κ → ℕ) (γ : Finset κ) : Prop :=
  ∀ u∈γ, a u=0 → b u+c u=2 → ∃ x:k, R u = C x * D


variable {D : PairPoly k} {tight : Prop} {j n m r p q i : ℕ}
variable {P Q : Row k} {x y : PairPoly k}

structure Admits (D : PairPoly k) (tight : Prop) (j m r n i : ℕ) (x : PairPoly k) : Prop where
  left : x ≠ 0 → j * i ≤ n
  right : x ≠ 0 → ∃ (u : ℕ) (B : PairPoly k), x = D^u*B ∧
    (∀ l, degreeOf l B + u + m ≤ n) ∧ (tight → i ≤ 2*u+r)

theorem admits_zero (D : PairPoly k) (tight : Prop) (j m r n i : ℕ) :
    Admits D tight j m r n i 0 :=
  ⟨fun h => False.elim (h rfl),fun h => False.elim (h rfl)⟩

private theorem factor_of_le (hd : ∀ l, degreeOf l D ≤ 1) {u u' : ℕ} {B : PairPoly k}
    (hs : ∀ l, degreeOf l B + u + m ≤ n) (h : u' ≤ u) :
    D^u'*(D^(u-u')*B) = D^u*B ∧
      ∀ l, degreeOf l (D^(u-u')*B) + u' + m ≤ n := by
  constructor
  · rw [←mul_assoc,←pow_add,Nat.add_sub_of_le h]
  intro l
  have hpow := (degreeOf_pow_le l D (u-u')).trans (Nat.mul_le_mul_left _ (hd l))
  have hj := degreeOf_mul_le l (D^(u-u')) B
  have := hs l
  omega

theorem Admits.add (h : Admits D tight j m r n i x)
    (g : Admits D tight j m r n i y) (hd : ∀ l, degreeOf l D ≤ 1) :
    Admits D tight j m r n i (x+y) := by
  by_cases hx : x=0
  · simpa [hx] using g
  by_cases hy : y=0
  · simpa [hy] using h
  obtain ⟨u,U,he,hU,hgu⟩ := h.right hx
  obtain ⟨v,V,hf,hV,hgv⟩ := g.right hy
  obtain ⟨h₁,h₁'⟩ := factor_of_le hd hU (min_le_left u v)
  obtain ⟨h₂,h₂'⟩ := factor_of_le hd hV (min_le_right u v)
  refine ⟨fun _ => h.left hx,fun _ => ⟨min u v,D^(u-min u v)*U + D^(v-min u v)*V,?_,?_,?_⟩⟩
  · rw [mul_add]
    exact congrArg₂ (·+·) (he.trans h₁.symm) (hf.trans h₂.symm)
  · intro l
    have := h₁' l
    have := h₂' l
    exact (Nat.add_le_add_right (Nat.add_le_add_right (degreeOf_add_le ..) _) _).trans (by omega)
  · intro ht
    have := hgu ht
    have := hgv ht
    omega

theorem admits_sum {α : Type} {s : Finset α} {f : α → PairPoly k}
    (hd : ∀ l, degreeOf l D ≤ 1)
    (h : ∀ a∈s, Admits D tight j m r n i (f a)) :
    Admits D tight j m r n i (∑ a∈s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact admits_zero ..
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih (fun _ h₀ => h _ (Finset.mem_insert_of_mem h₀))) hd

theorem Admits.mul {n' i' : ℕ} (h : Admits D tight j m r n i x)
    (g : Admits D tight j p q n' i' y) :
    Admits D tight j (m+p) (r+q) (n+n') (i+i') (x*y) := by
  by_cases hn : x*y=0
  · rw [hn];exact admits_zero ..
  obtain ⟨u,U,he,hU,hgu⟩ := h.right (left_ne_zero_of_mul hn)
  obtain ⟨v,V,hf,hV,hgv⟩ := g.right (right_ne_zero_of_mul hn)
  constructor
  · intro _
    rw [Nat.mul_add]
    exact Nat.add_le_add (h.left (left_ne_zero_of_mul hn)) (g.left (right_ne_zero_of_mul hn))
  · refine fun _ => ⟨u+v,U*V,?_,?_,?_⟩
    · rw [he,hf,pow_add]
      ring
    · intro l
      have := hU l
      have := hV l
      have := degreeOf_mul_le l U V
      omega
    · intro ht
      have := hgu ht
      have := hgv ht
      omega

def Good (D : PairPoly k) (tight : Prop) (j m r n : ℕ) (P : Row k) : Prop :=
  ∀ i, Admits D tight j m r n i (P.coeff i)

theorem good_zero (D : PairPoly k) (tight : Prop) (j m r n : ℕ) :
    Good D tight j m r n 0 := fun i => by rw [Polynomial.coeff_zero];exact admits_zero ..

theorem Good.mul {n' : ℕ} (h : Good D tight j m r n P)
    (g : Good D tight j p q n' Q) (hd : ∀ l, degreeOf l D ≤ 1) :
    Good D tight j (m+p) (r+q) (n+n') (P*Q) := by
  intro i
  rw [Polynomial.coeff_mul]
  apply admits_sum hd
  intro a ha
  have he := Finset.mem_antidiagonal.mp ha
  have H := (h a.1).mul (g a.2)
  rw [he] at H
  exact H

theorem good_const (x : k) (D : PairPoly k) (tight : Prop) (j m : ℕ) :
    Good D tight j m 0 m (Polynomial.C (C x)) := by
  intro i
  by_cases hi : i=0
  · subst i
    rw [Polynomial.coeff_C_zero]
    exact ⟨by simp,fun _ => ⟨0,C x,by simp,by simp,by simp⟩⟩
  · rw [Polynomial.coeff_C_ne_zero hi]
    exact admits_zero ..

theorem Good.scale (h : Good D tight j m r n P) (hd : ∀ l, degreeOf l D ≤ 1)
    (a : k) : Good D tight j m r n (Polynomial.C (C a) * P) := by
  simpa only [zero_add] using (good_const a D tight j 0).mul h hd

theorem good_sum {α : Type} {s : Finset α} {f : α → Row k}
    (hd : ∀ l, degreeOf l D ≤ 1)
    (h : ∀ a∈s, Good D tight j m r n (f a)) :
    Good D tight j m r n (∑ a∈s,f a) := by
  intro i
  rw [Polynomial.finsetSum_coeff]
  exact admits_sum hd fun a ha => h a ha i

end Simple
end
section
namespace Simple
open MvPolynomial
variable {k ι κ : Type} [Field k]

variable {D : PairPoly k} {tight : Prop} {j n m r p q i : ℕ}
variable {P Q : Row k} {x y : PairPoly k}

theorem Good.condense (h : Good D tight j m r n P)
    (hm : 2≤m) (hr : r≤m) (hx : ∀ l, degreeOf l x ≤ 1)
    (ht : tight → m=2 → r=2 → ∃ z:k, x=C z * D) :
    Good D tight j 1 1 n (Polynomial.C (D^(m-2)*x)*P) := by
  intro i
  rw [Polynomial.coeff_C_mul]
  constructor
  · exact fun hne => (h i).left (right_ne_zero_of_mul hne)
  intro hne
  obtain ⟨u,U,he,hU,hru⟩ := (h i).right (right_ne_zero_of_mul hne)
  by_cases small : tight ∧ m=2 ∧ r=2
  · obtain ⟨z,hz⟩ := ht small.1 small.2.1 small.2.2
    refine ⟨u+1,C z*U,?_,?_,?_⟩
    · rw [he,hz,small.2.1,pow_succ]
      simp only [Nat.sub_self,pow_zero]
      ring
    · intro l
      have := hU l
      have := degreeOf_C_mul_le U l z
      omega
    · intro hh
      have := hru hh
      omega
  refine ⟨m-2+u,x*U,?_,?_,?_⟩
  · rw [he,pow_add]
    ring
  · intro l
    have := degreeOf_mul_le l x U
    have := hU l
    have := hx l
    omega
  · intro hh
    have hnot : m=2 → r≠2 := fun hm hr => small ⟨hh,hm,hr⟩
    have := hru hh
    omega

theorem good_start (hd : ∀ l, degreeOf l D ≤ 1) (hj : 0<j) :
    Good D tight j 1 1 j (Polynomial.C (D^(j-1))*Polynomial.X) := by
  intro i
  rw [Polynomial.coeff_C_mul,Polynomial.coeff_X]
  split
  · next hi =>
    subst i
    rw [mul_one]
    refine ⟨by simp,fun _ => ⟨j-1,1,by simp,?_,by omega⟩⟩
    intro l
    rw [degreeOf_one]
    omega
  · rw [mul_zero]; exact admits_zero ..

theorem Good.small (h : Good D tight j m r n P) (hn : n<m) : P=0 := by
  apply Polynomial.ext
  intro i
  rw [Polynomial.coeff_zero]
  by_contra he
  obtain ⟨u,U,_,hU,_⟩ := (h i).right he
  have := hU 0
  omega

theorem Good.cap (h : Good D tight j 1 1 n P) : j*P.natDegree ≤ n := by
  by_cases hp : P=0
  · simp [hp]
  exact (h P.natDegree).left (Polynomial.leadingCoeff_ne_zero.mpr hp)

theorem Good.deg (h : Good D tight j 1 1 n P) (hd : ∀ l,degreeOf l D ≤ 1)
    (i : ℕ) (l : Fin 2) : degreeOf l (P.coeff i) ≤ n-1 := by
  by_cases hp : P.coeff i=0
  · simp [hp]
  obtain ⟨u,U,he,hU,_⟩ := (h i).right hp
  rw [he]
  have := hU l
  have := (degreeOf_pow_le l D u).trans (Nat.mul_le_mul_left _ (hd l))
  have := degreeOf_mul_le l (D^u) U
  omega

theorem Good.factor (h : Good D tight j 1 1 n P) (hd : ∀ l,degreeOf l D ≤ 1)
    (ht : tight) (i : ℕ) :
    ∃ B : PairPoly k, (∀ l,degreeOf l B ≤ n-(i+1)/2) ∧ P.coeff i = D^((i-1)/2)*B := by
  by_cases hp : P.coeff i=0
  · exact ⟨0,by simp, by simp [hp]⟩
  obtain ⟨u,U,he,hU,hv⟩ := (h i).right hp
  have := hv ht
  have hu : (i-1)/2 ≤ u := by omega
  refine ⟨D^(u-(i-1)/2)*U,?_,?_⟩
  · intro l
    have := hU l
    have := (degreeOf_pow_le l D (u-(i-1)/2)).trans (Nat.mul_le_mul_left _ (hd l))
    have := degreeOf_mul_le l (D^(u-(i-1)/2)) U
    omega
  · rw [he,←mul_assoc,←pow_add,Nat.add_sub_of_le hu]

end Simple
end
section
namespace Simple
open MvPolynomial
variable {k ι κ : Type} [Field k]

variable {A : Type} [CommRing A] {D : PairPoly k} {tight : Prop} {j n m r p q b : ℕ}
  {φ : Row k →+* A} {d : A} {P Q : Polynomial (Row k)} {f g : Polynomial A}

structure Tracks (D : PairPoly k) (tight : Prop) (j b : ℕ) (φ : Row k →+* A)
    (d : A) (m r : ℕ) (P : Polynomial (Row k)) (f : Polynomial A) : Prop where
  low : ∀ i<m, f.coeff i=0
  fit : ∀ i<m+b, Good D tight j m r i (P.coeff i)
  val : ∀ i<m+b, φ (P.coeff i) = d^(i-m) * f.coeff i

theorem Tracks.low' (h : Tracks D tight j b φ d m r P f) (i : ℕ) (hi : i<m) :
    P.coeff i=0 := (h.fit i (by omega)).small hi

theorem Tracks.prod (h : Tracks D tight j b φ d m r P f)
    (g' : Tracks D tight j b φ d p q Q g) (hd : ∀ l,degreeOf l D ≤ 1) :
    Tracks D tight j b φ d (m+p) (r+q) (P*Q) (f*g) := by
  constructor
  · intro i hi
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun u hu => ?_
    have := Finset.mem_antidiagonal.mp hu
    by_cases h₀ : u.1 < m
    · rw [h.low _ h₀,zero_mul]
    · rw [g'.low _ (by omega : u.2<p),mul_zero]
  · intro i hi
    rw [Polynomial.coeff_mul]
    apply good_sum hd
    intro u hu
    have hh := Finset.mem_antidiagonal.mp hu
    by_cases h₀ : u.1 < m
    · rw [h.low' _ h₀,zero_mul]
      exact good_zero D tight j _ _ _
    by_cases h₁ : u.2 < p
    · rw [g'.low' _ h₁,mul_zero]
      exact good_zero D tight j _ _ _
    have H := (h.fit u.1 (by omega)).mul (g'.fit u.2 (by omega)) hd
    rw [hh] at H
    exact H
  · intro i hi
    rw [Polynomial.coeff_mul,Polynomial.coeff_mul,map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hh := Finset.mem_antidiagonal.mp hu
    by_cases h₀ : u.1 < m
    · rw [h.low' _ h₀,h.low _ h₀,zero_mul,zero_mul,mul_zero,map_zero]
    by_cases h₁ : u.2 < p
    · rw [g'.low' _ h₁,g'.low _ h₁,mul_zero,mul_zero,mul_zero,map_zero]
    rw [map_mul,h.val _ (by omega : u.1<m+b),g'.val _ (by omega : u.2<p+b),
      show i-(m+p)=u.1-m+(u.2-p) by omega,pow_add]
    ring

theorem track_X (D : PairPoly k) (tight : Prop) (j b : ℕ) (φ : Row k →+* A)
    (d : A) : Tracks D tight j b φ d 1 0 Polynomial.X Polynomial.X := by
  constructor
  · intro i hi
    rw [show i=0 by omega]
    simp
  · intro i hi
    rw [Polynomial.coeff_X]
    split
    · next he =>
      subst i
      simpa using (good_const (1:k) D tight j 1)
    · exact good_zero D tight j _ _ _
  · intro i hi
    rw [Polynomial.coeff_X, Polynomial.coeff_X]
    split <;> simp_all

theorem Tracks.pow (h : Tracks D tight j b φ d 1 r P f)
    (hd : ∀ l,degreeOf l D ≤ 1) (u : ℕ) :
    Tracks D tight j b φ d u (u*r) (P^u) (f^u) := by
  induction u with
  | zero =>
    simp only [pow_zero,zero_mul]
    constructor
    · intro i hi
      omega
    · intro i hi
      rw [Polynomial.coeff_one]
      split
      · next he =>
        subst i
        simpa using (good_const (1:k) D tight j 0)
      · exact good_zero D tight j _ _ _
    · intro i hi
      rw [Polynomial.coeff_one,Polynomial.coeff_one]
      split <;> simp_all
  | succ u ih =>
    rw [pow_succ,pow_succ,Nat.succ_mul]
    exact ih.prod h hd

theorem euler_coeff (f : Polynomial A) (n : ℕ) :
    (euler f).coeff n = f.coeff n * (n:A) := by
  cases n with
  | zero => simp [euler]
  | succ j => rw [euler,Polynomial.coeff_X_mul,Polynomial.coeff_derivative,Nat.cast_succ]

theorem Tracks.euler (h : Tracks D tight j b φ d m r P f)
    (hd : ∀ l,degreeOf l D ≤ 1) :
    Tracks D tight j b φ d m r (Simple.euler P) (Simple.euler f) := by
  constructor
  · intro i hi
    rw [euler_coeff,h.low _ hi,zero_mul]
  · intro i hi
    rw [euler_coeff,mul_comm]
    simpa only [map_natCast] using (h.fit i hi).scale hd (i:k)
  · intro i hi
    rw [euler_coeff,euler_coeff,map_mul,map_natCast,h.val _ hi,mul_assoc]

theorem Tracks.product (h : Tracks D tight j b φ d 1 1 P f)
    (hd : ∀ l,degreeOf l D ≤ 1) (a u v : ℕ) :
    Tracks D tight j b φ d (a+u+v) (u+v)
      (Simple.product a u v P) (Simple.product a u v f) := by
  simpa only [Simple.product,mul_zero,mul_one,zero_add] using
    (((track_X D tight j b φ d).pow hd a).prod (h.pow hd u) hd).prod ((h.euler hd).pow hd v) hd

end Simple
end
section
namespace Simple
open MvPolynomial
variable {k ι κ : Type} [Field k]

theorem jet_coeff (A : ℕ → Row k) {n i : ℕ} (hi : i<n) : (jet A n).coeff i = A i := by
  simp only [jet, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  simp [hi,Finset.mem_range]

def advance (D : PairPoly k) (j : ℕ) (R : κ → PairPoly k) (a b c : κ → ℕ)
    (γ : Finset κ) (n : ℕ) (P : Polynomial (Row k)) : Row k :=
  if n=0 then 0 else if n=j then Polynomial.C (D^(j-1))*Polynomial.X else
    Polynomial.C (C ((n:k)-j)⁻¹) *
      ∑ u∈γ, Polynomial.C (D^(a u+b u+c u-2) * R u) * slot (a u) (b u) (c u) n P

theorem generate (D : PairPoly k) (j : ℕ) (R : κ → PairPoly k) (a b c : κ → ℕ)
    (γ : Finset κ) :
    ∃ A : ℕ → Row k, ∀ n, A n = advance D j R a b c γ n (jet A n) := by
  let F : ∀ n:ℕ,(∀ i:ℕ,i<n → Row k) → Row k :=
    fun n g => advance D j R a b c γ n
      (∑ i:Fin n, Polynomial.C (g i i.isLt) * Polynomial.X^(i.val))
  let A := fun n => Nat.strongRecOn (motive:=fun _ => Row k) n F
  refine ⟨A,fun n => ?_⟩
  unfold jet
  rw [← Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (A i) * Polynomial.X^i)]
  exact Nat.strongRecOn_eq F n

variable {D : PairPoly k} {tight : Prop} {j n : ℕ} {A : ℕ → Row k}
    {R : κ → PairPoly k} {a b c : κ → ℕ} {γ : Finset κ}

theorem tracks_jet (hn : 0<n) (hn' : n≤132187) (hz : A 0 = 0)
    (h : ∀ i<n, Good D tight j 1 1 i (A i)) :
    Tracks D tight j (n-1) (RingHom.id _) 1 1 1 (jet A n) (jet A 132187) := by
  have h' (i : ℕ) (hi : i<1+(n-1)) : i<n := by omega
  constructor
  · intro i hi
    rw [show i=0 by omega,jet_coeff A (by decide),hz]
  · intro i hi
    rw [jet_coeff A (h' i hi)]
    exact h _ (h' i hi)
  · intro i hi
    rw [jet_coeff A (h' i hi),jet_coeff A ((h' i hi).trans_le hn'),one_pow,one_mul]
    rfl

theorem good_all (hj : 0<j) (hd : ∀ l, degreeOf l D ≤ 1)
    (hF : ∀ u∈γ, 2≤a u+b u+c u ∧ (∀ l, degreeOf l (R u) ≤ 1))
    (h : ∀ n, A n = advance D j R a b c γ n (jet A n))
    (n : ℕ) (hn : n≤132186) :
    Good D (Tight D R a b c γ) j 1 1 n (A n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hz : A 0 = 0 := by rw [h 0];simp [advance]
    rw [h n,advance]
    split
    · exact good_zero D _ j _ _ _
    next nz =>
      split
      · next he =>
        subst n
        exact good_start hd hj
      have ht := tracks_jet (Nat.pos_of_ne_zero nz) (by omega) hz (fun i hi => ih i hi (by omega))
      apply Good.scale _ hd
      apply good_sum hd
      intro u hu
      have hslot := (ht.product hd (a u) (b u) (c u)).fit n (by have := (hF u hu).1; omega)
      refine hslot.condense (hF u hu).1 (by omega) (hF u hu).2 ?_
      intro hT hm hr
      exact hT u hu (by omega) hr

theorem sub_ne [CharP k 2130706433] (hn : n ≤ 132186) (hj : j ≤ 132162) (hne : n≠j) :
    (n:k) - j ≠ 0 := by
  rw [sub_ne_zero]
  intro he
  rcases lt_or_gt_of_ne hne with ht|ht
  · have hu : ((j-n:ℕ):k) = 0 := by rw [Nat.cast_sub ht.le,he,sub_self]
    have := Nat.le_of_dvd (show 0<j-n by omega) ((CharP.cast_eq_zero_iff k 2130706433 _).mp hu)
    omega
  · have hu : ((n-j:ℕ):k) = 0 := by rw [Nat.cast_sub ht.le,he,sub_self]
    have := Nat.le_of_dvd (show 0<n-j by omega) ((CharP.cast_eq_zero_iff k 2130706433 _).mp hu)
    omega

theorem recurrence [CharP k 2130706433] (hj : 0<j) (hj' : j ≤ 132162)
    (hd : ∀ l,degreeOf l D ≤ 1)
    (hF : ∀ u∈γ, 2≤a u+b u+c u ∧ (∀ l, degreeOf l (R u) ≤ 1))
    (h : ∀ n, A n = advance D j R a b c γ n (jet A n))
    (n : ℕ) (hn : n≤132186) (hn₀ : 0<n) (hne : n≠j) :
    ((n:Row k)-(j:Row k))*A n = ∑ u∈γ, Polynomial.C (D^(a u+b u+c u-2)*R u) *
      slot (a u) (b u) (c u) n (jet A 132187) := by
  have hz : A 0 = 0 := by rw [h 0];simp [advance]
  have ht := tracks_jet hn₀ (by omega) hz (fun i hi => good_all hj hd hF h i (by omega))
  have hunit : ((n:Row k)-(j:Row k)) * Polynomial.C (C ((n:k)-j)⁻¹) = 1 := by
    rw [show ((n:Row k)-(j:Row k)) = Polynomial.C (C ((n:k)-j)) by simp only [map_sub,map_natCast],
      ←map_mul,←map_mul,mul_inv_cancel₀ (sub_ne hn hj' hne),map_one,map_one]
  rw [h n,advance,if_neg (ne_of_gt hn₀),if_neg hne,←mul_assoc,hunit,one_mul]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' := (ht.product hd (a u) (b u) (c u)).val n (by have := (hF u hu).1;omega)
  simp only [RingHom.id_apply,one_pow,one_mul] at hu'
  rw [slot,slot,hu']

end Simple
end
section
namespace Simple
open MvPolynomial
variable {k ι κ : Type} [Field k]

variable {D : PairPoly k} {j n : ℕ} {A : ℕ → Row k}
    {R : κ → PairPoly k} {a b c : κ → ℕ} {γ : Finset κ}
    {Γ : Finset ι} {S T v : ι → k} {δ : ι → Polynomial k}

theorem transport {φ : Row k →+* k} {d : k} {f : Polynomial k} {tight : Prop}
    {P : Polynomial (Row k)} (hn : 0<n) (hd : ∀ l,degreeOf l D ≤ 1)
    (h : Tracks D tight j (n-1) φ d 1 1 P f)
    (hD : φ (Polynomial.C D) = d)
    {x : PairPoly k} {a b c : ℕ} (hm : 2 ≤ a+b+c) :
    d * φ (Polynomial.C (D^(a+b+c-2)*x)*slot a b c n P) =
    d^(n-1) * (φ (Polynomial.C x) * (product a b c f).coeff n) := by
  have hh := h.product hd a b c
  have hu := hh.val n (by omega)
  rw [map_mul,slot,hu,map_mul,map_pow,map_mul,map_pow,hD]
  by_cases hi : n<a+b+c
  · rw [hh.low _ hi]
    ring
  have hw : d*(d^(a+b+c-2)*d^(n-(a+b+c))) = d^(n-1) := by
    rw [←pow_add,←pow_succ',show a+b+c-2+(n-(a+b+c))+1=n-1 by omega]
  rw [←hw]
  ring

theorem specialize [CharP k 2130706433] (hj₀ : 0<j) (hj : j ≤ 132162)
    (hd : ∀ l,degreeOf l D ≤ 1)
    (hF : ∀ u∈γ, 2≤a u+b u+c u ∧ (∀ l, degreeOf l (R u) ≤ 1))
    (h : ∀ n, A n = advance D j R a b c γ n (jet A n))
    (hs : ∀ z∈Γ, eval ![S z,T z] D ≠ 0)
    (hz : ∀ z∈Γ, (δ z).coeff 0=0)
    (hv : ∀ z∈Γ, (δ z).coeff j=v z)
    (he : Regular Γ S T v δ D j R a b c γ)
    (n : ℕ) (hn : n≤132186) (z : ι) (hΓ : z∈Γ) :
    Polynomial.eval₂ (eval ![S z,T z]) (v z) (A n) = (eval ![S z,T z] D)^(n-1) * (δ z).coeff n := by
  let ψ := eval ![S z,T z]
  let φ : Row k →+* k := Polynomial.eval₂RingHom ψ (v z)
  let d := ψ D
  have hφ (x : PairPoly k) : φ (Polynomial.C x)=ψ x := by
    change Polynomial.eval₂ ψ _ _ = _
    rw [Polynomial.eval₂_C]
  have had : A 0=0 := by rw [h 0]; simp [advance]
  have hzero := hz z hΓ
  change φ (A n) = d^(n-1) * (δ z).coeff n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h₀ : n=0
    · subst n
      rw [had,hzero,map_zero,mul_zero]
    by_cases h₁ : n=j
    · subst n
      rw [h j,advance,if_neg (ne_of_gt hj₀),if_pos rfl,map_mul,hφ,map_pow,hv z hΓ]
      have hx : φ Polynomial.X = v z := Polynomial.eval₂_X ..
      rw [hx]
    have inds : Tracks D (Tight D R a b c γ) j (n-1) φ d 1 1
        (jet A 132187) (δ z) := by
      constructor
      · intro i hi
        rw [show i=0 by omega,hzero]
      · intro i hi
        rw [jet_coeff A (by omega : i<132187)]
        exact good_all hj₀ hd hF h i (by omega)
      · intro i hi
        rw [jet_coeff A (by omega : i<132187)]
        exact ih i (by omega) (by omega)
    have hu := congrArg φ (recurrence hj₀ hj hd hF h n hn (Nat.pos_of_ne_zero h₀) h₁)
    simp only [map_mul φ, map_sub, map_natCast, map_sum] at hu
    have hf := (Polynomial.X_pow_dvd_iff.mp (he z hΓ)) n (by omega)
    rw [Polynomial.coeff_sub,sub_eq_zero,Polynomial.coeff_C_mul,Polynomial.coeff_sub,
      theta_coeff,Polynomial.coeff_C_mul,Polynomial.finsetSum_coeff] at hf
    simp only [Polynomial.coeff_C_mul] at hf
    have hd' : d≠0 := hs z hΓ
    apply mul_left_cancel₀ (mul_ne_zero hd' (sub_ne (k:=k) hn hj h₁))
    calc
      _ = d * (((n:k) - j) * φ (A n)) := mul_assoc _ _ _
      _ = d^(n-1) * (∑ u∈γ, ψ (R u) * (product (a u) (b u) (c u) (δ z)).coeff n) := by
        rw [hu,Finset.mul_sum,Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu' => ?_
        have ht := transport (x:=R u) (Nat.pos_of_ne_zero h₀) hd inds (hφ D) (hF u hu').1
        rw [map_mul φ,hφ (R u)] at ht
        exact ht
      _ = _ := by
        rw [show (∑ u∈γ, ψ (R u) * (product (a u) (b u) (c u) (δ z)).coeff n) =
          d*((δ z).coeff n*n-j*(δ z).coeff n) from hf.symm]
        ring

end Simple
end
end
end Aster71.Plane.QuadTaylor.Euler
end
set_option maxHeartbeats 1550000
set_option maxRecDepth 7000

noncomputable section
namespace Aster71.Plane.QuadTaylor.Euler
namespace Simple
open MvPolynomial
variable {k ι κ : Type} [Field k]
structure Expansion (Γ : Finset ι) (S T v : ι → k) (δ : ι → Polynomial k)
    (D : PairPoly k) (j : ℕ) (R : κ → PairPoly k) (a b c : κ → ℕ)
    (γ : Finset κ) (A : ℕ → Row k) : Prop where
  zero : A 0 = 0
  start : A j = Polynomial.C (D^(j-1)) * Polynomial.X
  degree : ∀ n≤132186, j * (A n).natDegree ≤ n
  width : ∀ n≤132186, ∀ i l, degreeOf l ((A n).coeff i) ≤ n-1
  tight : Tight D R a b c γ → ∀ n≤132186, ∀ i, ∃ B : PairPoly k,
    (∀ l, degreeOf l B ≤ n-(i+1)/2) ∧
    (A n).coeff i = D^((i-1)/2) * B
  val : ∀ n≤132186, ∀ z∈Γ,
    Polynomial.eval₂ (eval ![S z,T z]) (v z) (A n) = (eval ![S z,T z] D)^(n-1) * (δ z).coeff n
  recur : ∀ n≤132186, 0<n → n≠j →
    ((n:Row k)-(j:Row k))*A n =
      ∑ u∈γ, Polynomial.C (D^(a u+b u+c u-2) * R u) * slot (a u) (b u) (c u) n (jet A 132187)

theorem packet [CharP k 2130706433]
    (Γ : Finset ι) (S T v : ι → k) (δ : ι → Polynomial k)
    (D : PairPoly k) (j : ℕ) (R : κ → PairPoly k) (a b c : κ → ℕ)
    (γ : Finset κ)
    (hj₀ : 0<j) (hj : j≤132162) (hd : ∀ l, degreeOf l D ≤ 1)
    (hF : ∀ u∈γ, 2≤a u+b u+c u ∧ (∀ l, degreeOf l (R u) ≤ 1))
    (hs : ∀ z∈Γ, eval ![S z,T z] D ≠ 0)
    (hz : ∀ z∈Γ, (δ z).coeff 0=0)
    (hv : ∀ z∈Γ, (δ z).coeff j=v z)
    (he : Regular Γ S T v δ D j R a b c γ) :
    ∃ A : ℕ → Row k, Expansion Γ S T v δ D j R a b c γ A := by

  obtain ⟨A,h⟩ := generate D j R a b c γ
  have hg := good_all hj₀ hd hF h
  refine ⟨A,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [h 0];simp [advance]
  · rw [h j,advance,if_neg (ne_of_gt hj₀),if_pos rfl]
  · exact fun n hn => (hg n hn).cap
  · exact fun n hn => (hg n hn).deg hd
  · exact fun ht n hn => (hg n hn).factor hd ht
  · exact specialize hj₀ hj hd hF h hs hz hv he
  · exact recurrence hj₀ hj hd hF h

end Simple
end Aster71.Plane.QuadTaylor.Euler
end
