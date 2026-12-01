import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Localization.FractionRing

section ZMerged_R6966ProofQuadraticWeight
set_option Elab.async false

namespace Research6966.QuadraticWeight
open Polynomial
open scoped Polynomial Differential
noncomputable section

/-- The cleared numerator for the (j+1)st derivative of an ODE solution. -/
def numerator {R : Type*} [CommRing R] [Differential R] (A B : R[X]) :
    ℕ → R[X]
  | 0 => B
  | j+1 =>
    let Q := numerator A B j
    let v := fun F : R[X] => A * Differential.mapCoeffs F + B * F.derivative
    A * v Q - ((2*j+1:ℕ):R[X]) * Q * v A

private theorem power_rule {S : Type*} [CommRing S] [Differential S] (a:S) (n:ℕ) :
    a * Differential.deriv (a^n) = n * a^n * Differential.deriv a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Differential.deriv.leibniz,Nat.cast_succ]
    simp only [smul_eq_mul] at *
    linear_combination a*ih

/-- Differential identity before specialization at a physical coordinate.
No divisions, including by a possibly vanishing separant, are performed. -/
theorem cleared {R S : Type*} [CommRing R] [Differential R] [CommRing S] [Differential S]
    [Algebra R S] [DifferentialAlgebra R S] (A B : R[X]) (y:S)
    (law : aeval y A * Differential.deriv y = aeval y B) (j:ℕ) :
    (aeval y A)^(2*j+1) * Differential.deriv^[j+1] y = aeval y (numerator A B j) := by
  let a := aeval y A
  let v (F : R[X]) := A*Differential.mapCoeffs F+B*F.derivative
  have chain (F:R[X]) : a*Differential.deriv (aeval y F) = aeval y (v F) := by
    rw [Differential.deriv_aeval_eq]
    dsimp [a,v]
    simp only [map_add,map_mul]
    linear_combination (aeval y F.derivative)*law
  induction j with
  | zero => simpa [numerator] using law
  | succ j ih =>
    let q := numerator A B j
    let z := Differential.deriv^[j+1] y
    let k := 2*j+1
    change a^k*z=aeval y q at ih
    have diff := congrArg (fun t:S => Differential.deriv t) ih
    simp only [Differential.deriv.leibniz,smul_eq_mul] at diff
    have target : 2*(j+1)+1=k+2 := by dsimp [k];omega
    rw [target, pow_add,Function.iterate_succ_apply' (n:=j+1),numerator]
    change a^k*a^2*Differential.deriv z=aeval y (A*v q-(k:R[X])*q*v A)
    simp only [map_sub,map_mul,map_natCast]
    change a^k*a^2*Differential.deriv z=a*aeval y (v q)-(k:S)*aeval y q*aeval y (v A)
    linear_combination a^2*diff + a*chain q - a*z*power_rule a k
      - (k:S)*z*a^k*chain A - (k:S)*aeval y (v A)*ih

/-- A word whose raw separant is nonzero has at most its physical degree
many singular agreements, irrespective of how many received nodes are base points. -/
theorem regular_hits {F I : Type*} [Field F] [DecidableEq F] [DecidableEq I]
    (nodes:I→F) (distinct:Function.Injective nodes) (T:Finset I)
    (separant:F[X]) (nz:separant≠0) :
    T.card ≤ (T.filter (fun i => separant.eval (nodes i) ≠ 0)).card + separant.natDegree := by
  let bad:=T.filter (fun i=>separant.eval (nodes i)=0)
  have sub : bad.image nodes ⊆ separant.roots.toFinset := by
    intro x hx
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((mem_roots nz).mpr (Finset.mem_filter.mp hi).2)
  have bound : bad.card ≤ separant.natDegree := by
    rw [←Finset.card_image_of_injective bad distinct]
    exact (Finset.card_le_card sub).trans
      ((Multiset.toFinset_card_le _).trans (card_roots' _))
  have split:=T.card_filter_add_card_filter_not (fun i=>separant.eval (nodes i)=0)
  change (T.filter (fun i=>separant.eval (nodes i)=0)).card ≤ _ at bound
  rw [← split, Nat.add_comm (T.filter (fun i=>separant.eval (nodes i)=0)).card]
  exact Nat.add_le_add_left bound _

#print axioms cleared
#print axioms regular_hits

/-- Applying the raw slope coefficient to a degree-w word charges just its
physical weight after removing the slope-variable weight. Zero coefficients
are allowed even if the budget contains no slot of their nominal weight. -/
theorem regular_hits_of_raw_line {F I : Type*} [Field F] [DecidableEq F] [DecidableEq I]
    (nodes:I→F) (distinct:Function.Injective nodes) (T:Finset I) (a b R:F[X]) (w cap:ℕ)
    (word:R.natDegree≤w) (hw:a=0 ∨ a.natDegree+w≤cap)
    (constant:b.natDegree≤cap) (nz:a*R+b≠0) :
    T.card ≤ (T.filter (fun i=>(a*R+b).eval (nodes i)≠0)).card + cap := by
  apply (regular_hits nodes distinct T _ nz).trans
  apply Nat.add_le_add_left
  apply (natDegree_add_le ..).trans
  apply max_le _ constant
  rcases hw with rfl|bound
  · simp
  · exact (natDegree_mul_le ..).trans ((Nat.add_le_add_left word _).trans bound)

/-- The determinant used to charge the identically singular words, valid
even at labels where the leading ordinate coefficient drops. -/
theorem exceptional_determinant {R : Type*} [CommRing R] (a c b₂ b₁ b₀ y:R)
    (singular:a*y+c=0) (root:b₂*y^2+b₁*y+b₀=0) :
    a^2*b₀-a*c*b₁+c^2*b₂=0 := by
  linear_combination a^2*root - (a*b₂*y+a*b₁-c*b₂)*singular

#print axioms regular_hits_of_raw_line
#print axioms exceptional_determinant

section SeedDegrees
variable {σ k : Type*} [CommRing k] [Nontrivial k]
abbrev Seeds := MvPolynomial σ k
private abbrev Row := (Seeds (σ:=σ) (k:=k))[X]
private def Bounded (Q : Row (σ:=σ) (k:=k)) (u:ℕ) := ∀ i, (Q.coeff i).totalDegree ≤ u

private theorem bound_add {F G : Row (σ:=σ) (k:=k)} {u : ℕ}
    (hf:Bounded F u) (hg:Bounded G u) : Bounded (F+G) u := by
  intro i
  rw [coeff_add]
  exact (MvPolynomial.totalDegree_add ..).trans (max_le (hf i) (hg i))

private theorem bound_sub {F G : Row (σ:=σ) (k:=k)} {u : ℕ}
    (hf:Bounded F u) (hg:Bounded G u) : Bounded (F-G) u := by
  intro i
  rw [coeff_sub]
  exact (MvPolynomial.totalDegree_sub ..).trans (max_le (hf i) (hg i))

private theorem bound_mul {F G : Row (σ:=σ) (k:=k)} {u v : ℕ}
    (hf:Bounded F u) (hg:Bounded G v) : Bounded (F*G) (u+v) := by
  intro i
  rw [coeff_mul]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro ij _
  exact (MvPolynomial.totalDegree_mul ..).trans (Nat.add_le_add (hf ij.1) (hg ij.2))

private theorem cast_degree (n:ℕ) : (n:Seeds (σ:=σ) (k:=k)).totalDegree=0 := by
  rw [← map_natCast (MvPolynomial.C : k →+* Seeds) n,MvPolynomial.totalDegree_C]

private theorem bound_dy {F : Row (σ:=σ) (k:=k)} {u:ℕ} (hf:Bounded F u) :
    Bounded F.derivative u := by
  intro i
  rw [coeff_derivative,← Nat.cast_succ]
  apply (MvPolynomial.totalDegree_mul ..).trans
  rw [cast_degree,Nat.add_zero]
  exact hf (i+1)

private theorem bound_const_mul (n:ℕ) {F : Row (σ:=σ) (k:=k)} {u:ℕ} (hf:Bounded F u) :
    Bounded ((n:Row)*F) u := by
  intro i
  rw [← map_natCast (C : Seeds →+* Row) n,coeff_C_mul]
  exact (MvPolynomial.totalDegree_mul ..).trans (by simpa [cast_degree] using hf i)

variable [Differential (Seeds (σ:=σ) (k:=k))]

/-- Degrees of all ordinate coefficients in the actual rational ODE numerator.
Physical coefficient differentiation fixes the two seeds. -/
theorem coefficient_degree (A B : Row (σ:=σ) (k:=k)) (u : ℕ)
    (dx:∀ f:Seeds (σ:=σ) (k:=k), (Differential.deriv f).totalDegree ≤ f.totalDegree)
    (ha:∀ i,(A.coeff i).totalDegree≤u) (hb:∀ i,(B.coeff i).totalDegree≤u)
    (j i:ℕ) : ((numerator A B j).coeff i).totalDegree≤(2*j+1)*u := by
  have direction {F : Row (σ:=σ) (k:=k)} {v:ℕ} (hf:Bounded F v) :
      Bounded (A*Differential.mapCoeffs F+B*F.derivative) (u+v) := by
    apply bound_add
    · apply bound_mul ha
      intro n
      simpa only [Differential.coeff_mapCoeffs] using (dx (F.coeff n)).trans (hf n)
    · exact bound_mul hb (bound_dy hf)
  suffices h:Bounded (numerator A B j) ((2*j+1)*u) from h i
  induction j with
  | zero => simpa [numerator,Bounded] using hb
  | succ j ih =>
    rw [numerator]
    apply bound_sub
    · convert bound_mul ha (direction ih) using 1
      ring
    · convert bound_mul (bound_const_mul (2*j+1) ih) (direction ha) using 1
      ring

#print axioms coefficient_degree
end SeedDegrees
end
end Research6966.QuadraticWeight

end ZMerged_R6966ProofQuadraticWeight

section ZMerged_R6966ProofGenericPhysicalCentre
set_option Elab.async false

namespace Research6966.GenericPhysicalCentre
open Polynomial
open scoped Polynomial nonZeroDivisors Differential
noncomputable section
variable {K:Type*} [Field K]

abbrev Frac (K:Type*) [Field K] := FractionRing K[X]
private abbrev Dual (R:Type*) := TrivSqZeroExt R R

private def jetPoly : K[X]→+*Dual (Frac K) where
  toFun P := (algebraMap K[X] (Frac K) P,algebraMap K[X] (Frac K) P.derivative)
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_add' P Q := by
    apply TrivSqZeroExt.ext
    · exact map_add _ _ _
    · change algebraMap K[X] (Frac K) (P+Q).derivative=_
      rw [map_add,map_add];rfl
  map_mul' P Q := by
    apply TrivSqZeroExt.ext
    · exact map_mul _ _ _
    · change algebraMap K[X] (Frac K) (P*Q).derivative=
        algebraMap _ _ P*algebraMap _ _ Q.derivative+algebraMap _ _ P.derivative*algebraMap _ _ Q
      rw [derivative_mul,map_add,map_mul,map_mul,add_comm]

private def jetFrac : Frac K→+*Dual (Frac K) :=
  IsLocalization.lift (M:=nonZeroDivisors K[X]) (g:=jetPoly) (fun d=>
    TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (show IsUnit (algebraMap K[X] (Frac K) d.val) from
      ((map_ne_zero_iff _ (IsFractionRing.injective K[X] (Frac K))).mpr (nonZeroDivisors.ne_zero d.property)).isUnit))
-- A rational function at the generic physical centre has its original value
-- in the first coordinate and its ordinary derivative in the second.
private theorem jet_poly (P:K[X]) : jetFrac (algebraMap K[X] (Frac K) P)=jetPoly P :=
  IsLocalization.lift_eq _ _

private theorem jet_value (x:Frac K) : (jetFrac x).fst=x := by
  let fst: Dual (Frac K)→+*Frac K:=(TrivSqZeroExt.fstHom (Frac K) (Frac K) (Frac K)).toRingHom
  have eq:fst.comp jetFrac=RingHom.id _ := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors K[X])
    apply RingHom.ext
    intro P
    change (jetFrac (algebraMap K[X] (Frac K) P)).fst=_
    rw [jet_poly];rfl
  exact RingHom.congr_fun eq x

private def ofJet {R:Type*} [CommRing R] (jet:R→+*Dual R) (fst:∀ x:R,(jet x).fst=x) : Differential R where
  deriv:=Derivation.mk' (((TrivSqZeroExt.sndHom (R:=R) (M:=R)).toAddMonoidHom.comp
    jet.toAddMonoidHom).toIntLinearMap) (by
      intro x y
      change (jet (x*y)).snd=x*(jet y).snd+y*(jet x).snd
      rw [map_mul]
      change (jet x).fst*(jet y).snd+(jet x).snd*(jet y).fst=_
      rw [fst,fst,mul_comm (jet x).snd y])

@[instance_reducible] def physical (K:Type*) [Field K] : Differential (Frac K) :=
  ofJet jetFrac jet_value

attribute [local instance] physical

theorem physical_poly (P:K[X]) : Differential.deriv (algebraMap K[X] (Frac K) P) =
    algebraMap K[X] (Frac K) P.derivative := by
  change (jetFrac (algebraMap K[X] (Frac K) P)).snd=_
  rw [jet_poly];rfl

theorem physical_iterate (P:K[X]) (j:ℕ) : Differential.deriv^[j] (algebraMap K[X] (Frac K) P)=
    algebraMap K[X] (Frac K) (Polynomial.derivative^[j] P) := by
  induction j with
  | zero=>rfl
  | succ j ih=>rw [Function.iterate_succ_apply',ih,physical_poly,Function.iterate_succ_apply']

section Coefficients
variable {F σ:Type*} [CommRing F] [Differential F]

private def onCoeffs (P:MvPolynomial σ F) : MvPolynomial σ F :=
  AddMonoidAlgebra.ofCoeff (P.coeff.mapRange Differential.deriv (map_zero _))

private theorem onCoeffs_coeff (P:MvPolynomial σ F) (e:σ→₀ℕ) :
    (onCoeffs P).coeff e = Differential.deriv (P.coeff e) := rfl

@[instance_reducible] def seeds (σ F:Type*) [CommRing F] [Differential F] : Differential (MvPolynomial σ F) where
  deriv:=Derivation.mk' (({
    toFun:=onCoeffs
    map_zero' := by ext e;simp only [onCoeffs_coeff,MvPolynomial.coeff_zero,Finsupp.zero_apply,map_zero]
    map_add' := by intro P Q;ext e;simp only [onCoeffs_coeff,MvPolynomial.coeff_add,map_add]
    } : MvPolynomial σ F →+ MvPolynomial σ F).toIntLinearMap) (by
      intro P Q
      classical
      ext e
      change (onCoeffs (P*Q)).coeff e=((P*onCoeffs Q)+(Q*onCoeffs P)).coeff e
      rw [mul_comm Q (onCoeffs P)]
      simp only [onCoeffs_coeff,MvPolynomial.coeff_add,MvPolynomial.coeff_mul,map_sum,Derivation.leibniz,
        smul_eq_mul,Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro ab _
      exact mul_comm _ _)

attribute [local instance] seeds

theorem deriv_coeff (P:MvPolynomial σ F) (e:σ→₀ℕ) :
    (Differential.deriv P).coeff e = Differential.deriv (P.coeff e) := rfl

private theorem deriv_C_seed (c:F) : Differential.deriv (MvPolynomial.C c : MvPolynomial σ F)=
    MvPolynomial.C (Differential.deriv c) := by
  classical
  ext e
  rw [deriv_coeff]
  by_cases eq:0=e <;> simp [MvPolynomial.coeff_C,eq]

private theorem deriv_X_seed (i:σ) : Differential.deriv (MvPolynomial.X i:MvPolynomial σ F)=0 := by
  classical
  ext e
  rw [deriv_coeff]
  by_cases eq:Finsupp.single i 1=e <;> simp [MvPolynomial.coeff_X,eq]

theorem deriv_eval (p:σ→F) (fixed:∀i,Differential.deriv (p i)=0) (P:MvPolynomial σ F) :
    Differential.deriv (MvPolynomial.eval p P)=MvPolynomial.eval p (Differential.deriv P) := by
  induction P using MvPolynomial.induction_on with
  | C c=>simp [deriv_C_seed]
  | add P Q hp hq=>simp [hp,hq]
  | mul_X P i hp=>simp [Derivation.leibniz,smul_eq_mul,hp,deriv_X_seed,fixed,mul_comm]

theorem deriv_axis (P:MvPolynomial σ F) (i:σ) :
    (Differential.deriv P).degreeOf i≤P.degreeOf i := by
  apply MvPolynomial.degreeOf_le_iff.mpr
  intro e he
  apply MvPolynomial.le_degreeOf_of_mem_support
  apply MvPolynomial.mem_support_iff.mpr
  intro zero
  exact (MvPolynomial.mem_support_iff.mp he) (by rw [deriv_coeff,zero,map_zero])

#print axioms deriv_axis
#print axioms deriv_eval
end Coefficients
#print axioms physical_iterate
end
end Research6966.GenericPhysicalCentre

end ZMerged_R6966ProofGenericPhysicalCentre
