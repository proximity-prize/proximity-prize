-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart085

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
universe u
open IsLocalRing
variable {F K L : Type u} [Field F] [Field K] [Field L]
    [Algebra F[X] K] [IsFractionRing F[X] K]
    [Algebra K L] [Algebra F[X] L] [IsScalarTower F[X] K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra.EssFiniteType ℤ F[X]] {p : ℕ}
local notation "ρ" => algebraMap F[X] L
omit [Algebra.EssFiniteType ℤ F[X]] in
include K in
theorem smooth_tower : Algebra.FormallySmooth F[X] L := by
  have : Algebra.FormallySmooth F[X] K :=
    .of_isLocalization (nonZeroDivisors F[X])
  have := Algebra.FormallyEtale.of_isSeparable K L
  exact Algebra.FormallySmooth.comp F[X] K L
omit [Algebra.EssFiniteType ℤ F[X]] in
include K in
theorem build_frame [Differential F] :
    ∃ D R : Derivation ℤ L L, Frame F D R ∧
      (∀ b, D (ρ b) = ρ (derivative b)) ∧
      (∀ b, R (ρ b) = ρ (Differential.implicitDeriv 0 b)) := by
  have := smooth_tower (F:=F) (K:=K) (L:=L)
  obtain ⟨D,hd⟩ := prolong L ((derivative' (R:=F)).restrictScalars ℤ)
  obtain ⟨R,hr⟩ := prolong L (Differential.implicitDeriv (0 : F[X]))
  have he (b : F[X]) : D (ρ b) = ρ (derivative b) := hd b
  refine ⟨D,R,⟨fun c => ?_,fun c => ?_,?_,?_⟩,he,hr⟩
  · rw [he,derivative_C,map_zero]
  · refine ⟨Differential.deriv c,?_⟩
    rw [hr,Differential.implicitDeriv_C]
  · rw [he,derivative_X,map_one]
  · rw [hr,Differential.implicitDeriv_X,map_zero]
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {A B L : Type*} [CommRing A] [CommRing B] [Field L]
variable {a b c d q : A[X]} {h : A →+* L} {m n : ℕ}
def arrow (x y z t : A) : A[X] := form x y z + C t * X^3
def cubic (a b c d : A[X]) : Polynomial (A[X]) :=
  a.map C + b.map C * C X + c.map C * C (X^2) + d.map C * C (X^3)
def output (m n : ℕ) (q a b c d : A[X]) : A[X] :=
  resultant (q.map C) (cubic a b c d) m n
theorem cubic_le (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n)
    (hc : c.natDegree ≤ n) (hd : d.natDegree ≤ n) :
    (cubic a b c d).natDegree ≤ n := by
  have h (p : A[X]) (s : A[X]) (hp : p.natDegree ≤ n) :
      (p.map C * C s).natDegree ≤ n :=
    (natDegree_mul_C_le ..).trans (natDegree_map_le.trans hp)
  exact natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (natDegree_map_le.trans ha) (h _ _ hb)) (h _ _ hc)) (h _ _ hd)
theorem cube_map (ψ : A →+* B) (p : A[X]) :
    (p.map C).map (mapRingHom ψ) = (p.map ψ).map C := by
  rw [Polynomial.map_map,Polynomial.map_map]
  have he : (mapRingHom ψ).comp C = (C (R:=B)).comp ψ := by
    apply RingHom.ext
    exact fun x => map_C ψ
  rw [he]
theorem cubic_map (ψ : A →+* B) :
    (cubic a b c d).map (mapRingHom ψ) =
      cubic (a.map ψ) (b.map ψ) (c.map ψ) (d.map ψ) := by
  simp only [cubic,Polynomial.map_add,Polynomial.map_mul,cube_map,map_C,
    coe_mapRingHom,Polynomial.map_pow,Polynomial.map_X]
theorem output_map (ψ : A →+* B) :
    (output m n q a b c d).map ψ =
      output m n (q.map ψ) (a.map ψ) (b.map ψ) (c.map ψ) (d.map ψ) := by
  unfold output
  rw [← coe_mapRingHom,← resultant_map_map,cube_map,cubic_map]
  rfl
theorem cubic_eval (x : A) :
    (cubic a b c d).eval (C x) =
      arrow (a.eval x) (b.eval x) (c.eval x) (d.eval x) := by
  unfold cubic arrow form
  simp only [eval_add,eval_mul,eval_C,eval_map,eval₂_hom]
theorem output_product {q a b c d : L[X]}
    (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n)
    (hc : c.natDegree ≤ n) (hd : d.natDegree ≤ n) (hs : q.Splits) :
    output q.natDegree n q a b c d =
      C (q.leadingCoeff^n) *
      (q.roots.map fun y => arrow (a.eval y) (b.eval y) (c.eval y) (d.eval y)).prod := by
  have he := resultant_eq_prod_eval _ _ _ (cubic_le ha hb hc hd) (hs.map C)
  rw [natDegree_map_eq_of_injective C_injective,
    leadingCoeff_map_of_injective C_injective,hs.roots_map,
    Multiset.map_map] at he
  rw [output,he,map_pow]
  congr 2
  exact Multiset.map_congr rfl (fun y hy => cubic_eval y)
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {A B : Type*} [CommRing A] [CommRing B]
variable {d : Derivation ℤ A A} {e : Derivation ℤ B B}
variable {ψ : A →+* B}
def byCoeff (d : Derivation ℤ A A) : Derivation ℤ A[X] A[X] :=
  letI : Differential A := ⟨d⟩
  Differential.mapCoeffs
def speed (A : Type*) [CommRing A] : Derivation ℤ A[X] A[X] :=
  derivative'.restrictScalars ℤ
theorem speed_eq (q : A[X]) : speed A q = derivative q := rfl
theorem byCoeff_at (d : Derivation ℤ A A) (q : A[X]) (i : ℕ) :
    (byCoeff d q).coeff i = d (q.coeff i) := rfl
theorem byCoeff_le (d : Derivation ℤ A A) (q : A[X]) :
    (byCoeff d q).natDegree ≤ q.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [byCoeff_at,coeff_eq_zero_of_natDegree_lt hi,map_zero]
theorem byCoeff_commute (hd : ∀ a, e (ψ a) = ψ (d a)) (q : A[X]) :
    byCoeff e (q.map ψ) = (byCoeff d q).map ψ := by
  ext i
  rw [byCoeff_at,coeff_map,coeff_map,byCoeff_at,hd]
theorem rule [Algebra A B] (hd : ∀ a, e (algebraMap A B a) = algebraMap A B (d a))
    (q : A[X]) (x : B) :
    e (eval x (q.map (algebraMap A B))) =
      eval x ((byCoeff d q).map (algebraMap A B)) +
      eval x ((derivative q).map (algebraMap A B)) * e x := by
  letI : Differential A := ⟨d⟩
  letI : Differential B := ⟨e⟩
  have : DifferentialAlgebra A B := ⟨hd⟩
  simp only [eval_map,← aeval_def]
  exact Differential.deriv_aeval_eq x q
theorem rule_root [Algebra A B] (hd : ∀ a, e (algebraMap A B a) = algebraMap A B (d a))
    {q : A[X]} {x : B} (hx : eval x (q.map (algebraMap A B)) = 0) :
    eval x ((byCoeff d q).map (algebraMap A B)) +
      eval x ((derivative q).map (algebraMap A B)) * e x = 0 := by
  rw [← rule hd,hx,map_zero]
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {A B L : Type*} [CommRing A] [CommRing B] [Field L]
variable {a b c d q : A[X]} {h : A →+* L} {m n : ℕ}
def probe (m n : ℕ) (l u : A) (q a b c : A[X]) : A[X] :=
  output m n q ((X - C u)*a) (C l*b) (C l*a) c
theorem probe_map (ψ : A →+* B) {l u : A} :
    (probe m n l u q a b c).map ψ =
      probe m n (ψ l) (ψ u) (q.map ψ) (a.map ψ) (b.map ψ) (c.map ψ) := by
  simp only [probe,output_map,Polynomial.map_mul,Polynomial.map_sub,
    Polynomial.map_X,Polynomial.map_C]
theorem probe_product (l u : A)
    (he : q.natDegree = m) (hh : Function.Injective h)
    (ha : a.natDegree < n) (hb : b.natDegree ≤ n)
    (hc : c.natDegree ≤ n) (hs : (q.map h).Splits) :
    (probe m n l u q a b c).map h =
      C ((q.map h).leadingCoeff^n) *
      ((q.map h).roots.map fun y => arrow
        ((y - h u) * eval y (a.map h)) (h l * eval y (b.map h))
        (h l * eval y (a.map h)) (eval y (c.map h))).prod := by
  have hx : ((X - C (h u)) * a.map h).natDegree ≤ n := by
    refine (natDegree_mul_le).trans ?_
    rw [natDegree_X_sub_C, natDegree_map_eq_of_injective hh]
    omega
  have hy : (C (h l) * b.map h).natDegree ≤ n :=
    (natDegree_C_mul_le ..).trans (natDegree_map_le.trans hb)
  have hz : (C (h l) * a.map h).natDegree ≤ n :=
    (natDegree_C_mul_le ..).trans (natDegree_map_le.trans ha.le)
  rw [probe_map,probe,← he,← natDegree_map_eq_of_injective hh q,
    output_product hx hy hz (natDegree_map_le.trans hc) hs]
  simp only [eval_mul,eval_sub,eval_X,eval_C]
theorem arrow_zero (x y z : A) : arrow x y z 0 = form x y z := by
  rw [arrow,map_zero,zero_mul,add_zero]
end Koala73.Polar
end
end
