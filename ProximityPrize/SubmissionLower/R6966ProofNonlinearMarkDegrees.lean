import ProximityPrize.SubmissionLower.WeightedWeight68
import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.R6966ProofGenericPhysicalCentre
import ProximityPrize.SubmissionLower.R6966ProofAffineODE
set_option Elab.async false

-- merged module R6966ProofNonlinearMarkRows
section Merged_R6966ProofNonlinearMarkRows

set_option Elab.async false

-- Source: ProximityPrize.SubmissionLower.R6966ProofNonlinearMarkRows
set_option autoImplicit true
set_option Elab.async false

namespace Research6966.NonlinearMarkRows
open Polynomial Finset
open scoped Polynomial Differential
noncomputable section
set_option maxHeartbeats 600000
variable {σ F:Type*} [Field F] [Differential F]
attribute [local instance] GenericPhysicalCentre.seeds

private abbrev S (σ F:Type*) [Field F] := MvPolynomial σ F
abbrev Eqn (σ F:Type*) [Field F] := (S σ F)[X]

def coeffRow (A B:Eqn σ F) (d:ℕ) : ℕ→Eqn σ F
  | 0=>Polynomial.X*A^(2*d-1)
  | j+1=>QuadraticWeight.numerator A B j*A^(2*d-1-(2*j+1))

def node (A B:Eqn σ F) (d:ℕ) (centre x received:F) : Eqn σ F :=
  (∑ j∈range (d+1),C (MvPolynomial.C ((x-centre)^j/(j.factorial:F)))*coeffRow A B d j)-
    C (MvPolynomial.C received)*A^(2*d-1)

def evaluate (p:σ→F) (y:F) : Eqn σ F→+*F:=eval₂RingHom (MvPolynomial.eval p) y

/-- A linear readout of the shortened jet, with the same common denominator
as the standard Taylor evaluation. -/
def weightedRow (A B : Eqn σ F) (t : ℕ) (c : F) (w : Fin (t+1) → F) : Eqn σ F :=
  C (MvPolynomial.C c)*A^(2*t-1) +
    ∑ j, C (MvPolynomial.C (w j))*coeffRow A B t j.val

private theorem coeffRow_at (p:σ→F) (fixed:∀i,Differential.deriv (p i)=0) (y:F)
    (A B:Eqn σ F) (law:evaluate p y A*Differential.deriv y=evaluate p y B) (d j:ℕ) (le:j≤d) :
    evaluate p y (coeffRow A B d j)=(evaluate p y A)^(2*d-1)*Differential.deriv^[j] y := by
  cases j with
  | zero=>
    rw [coeffRow,map_mul,map_pow]
    change evaluate p y Polynomial.X*_=_*y
    rw [show evaluate p y Polynomial.X=y by simp [evaluate],mul_comm]
  | succ j=>
    letI : Algebra (S σ F) F := (MvPolynomial.eval p).toAlgebra
    letI : DifferentialAlgebra (S σ F) F := ⟨fun c=>GenericPhysicalCentre.deriv_eval p fixed c⟩
    have step:=QuadraticWeight.cleared A B y law j
    change (evaluate p y A)^(2*j+1)*Differential.deriv^[j+1] y=evaluate p y (QuadraticWeight.numerator A B j) at step
    rw [coeffRow,map_mul,map_pow,←step]
    have add:2*j+1+(2*d-1-(2*j+1))=2*d-1:=by omega
    rw [mul_right_comm,←pow_add,add]

theorem weightedRow_at (p : σ → F) (fixed : ∀ i, Differential.deriv (p i)=0) (y : F)
    (A B : Eqn σ F) (law : evaluate p y A * Differential.deriv y = evaluate p y B)
    (t : ℕ) (c : F) (w : Fin (t+1) → F) :
    evaluate p y (weightedRow A B t c w) =
      (evaluate p y A)^(2*t-1) * (c + ∑ j, w j*Differential.deriv^[j.val] y) := by
  classical
  let ev:=evaluate p y
  have scalar (v:F) : ev (C (MvPolynomial.C v)) = v := by simp [ev,evaluate]
  change ev (weightedRow A B t c w) = _
  rw [weightedRow, map_add, map_sum, map_mul, scalar, map_pow, mul_add, Finset.mul_sum]
  congr 1
  · exact mul_comm ..
  · apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, scalar, show ev (coeffRow A B t j.val) = _ from
      coeffRow_at p fixed y A B law t j.val (Nat.le_of_lt_succ j.isLt)]
    ring

variable {K:Type*} [Field K]
private abbrev Q:=GenericPhysicalCentre.Frac K
attribute [local instance] GenericPhysicalCentre.physical
private abbrev xi : Q (K:=K):=algebraMap K[X] (GenericPhysicalCentre.Frac K) Polynomial.X

private theorem generic_eval (P:K[X]) :
    (P.map (algebraMap K (GenericPhysicalCentre.Frac K))).eval xi=algebraMap K[X] (GenericPhysicalCentre.Frac K) P := by
  let E:=GenericPhysicalCentre.Frac K
  have eq:(evalRingHom (xi (K:=K))).comp (mapRingHom (algebraMap K E))=algebraMap K[X] E := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply,coe_mapRingHom,Polynomial.map_C,coe_evalRingHom,eval_C]
      exact IsScalarTower.algebraMap_apply K K[X] E c
    · simp only [RingHom.comp_apply,coe_mapRingHom,Polynomial.map_X,coe_evalRingHom,eval_X];rfl
  exact RingHom.congr_fun eq P

theorem taylor_at_generic (P:K[X]) (x:GenericPhysicalCentre.Frac K) (d:ℕ) (degree:P.natDegree≤d)
    (fac:∀ j≤d,(j.factorial:GenericPhysicalCentre.Frac K)≠0) :
    (P.map (algebraMap K _)).eval x=∑i∈range (d+1),((x-xi)^i/(i.factorial:GenericPhysicalCentre.Frac K))*
      Differential.deriv^[i] (algebraMap K[X] (GenericPhysicalCentre.Frac K) P) := by
  let E:=GenericPhysicalCentre.Frac K
  let y:=algebraMap K[X] E P
  have tay:=AffineODE.evaluation_from_derivatives (P.map (algebraMap K E)) xi x d
    (natDegree_map_le.trans degree) fac
  have jets (j:ℕ) : (Polynomial.derivative^[j] (P.map (algebraMap K E))).eval xi=Differential.deriv^[j] y := by
    have comm (l:ℕ) : (Polynomial.derivative^[l] (P.map (algebraMap K E)))=
        (Polynomial.derivative^[l] P).map (algebraMap K E) := by
      induction l with
      | zero=>rfl
      | succ l ih=>rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (f:=Polynomial.derivative) (x:=P),ih,derivative_map]
    rw [comm,generic_eval,GenericPhysicalCentre.physical_iterate]
  simp_rw [jets] at tay
  exact tay

theorem detects (p:σ→GenericPhysicalCentre.Frac K) (fixed:∀i,Differential.deriv (p i)=0)
    (A B:Eqn σ (GenericPhysicalCentre.Frac K)) (P:K[X]) (d:ℕ) (degree:P.natDegree≤d)
    (fac:∀ j≤d,(j.factorial:GenericPhysicalCentre.Frac K)≠0) (x received:GenericPhysicalCentre.Frac K)
    (law:evaluate p (algebraMap K[X] _ P) A * algebraMap K[X] _ P.derivative =
      evaluate p (algebraMap K[X] _ P) B) (regular:evaluate p (algebraMap K[X] _ P) A≠0) :
    evaluate p (algebraMap K[X] _ P) (node A B d xi x received)=0 ↔
    (P.map (algebraMap K _)).eval x=received := by
  let E:=GenericPhysicalCentre.Frac K
  let y:=algebraMap K[X] E P
  let ev:=evaluate p y
  have ode: ev A*Differential.deriv y=ev B := by
    rw [show Differential.deriv y=algebraMap K[X] E P.derivative from GenericPhysicalCentre.physical_poly P]
    exact law
  have wt (c:E) : ev (C (MvPolynomial.C c))=c := by simp [ev,evaluate]
  have tay:=taylor_at_generic P x d degree fac
  change ev (node A B d xi x received)=0 ↔ _
  rw [node,map_sub,map_sum,map_mul,wt,map_pow]
  have sum:(∑j∈range (d+1),ev (C (MvPolynomial.C ((x-xi)^j/(j.factorial:E)))*coeffRow A B d j))=
      (ev A)^(2*d-1)*(P.map (algebraMap K E)).eval x := by
    rw [tay,Finset.mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [map_mul,wt,show ev (coeffRow A B d j)=(ev A)^(2*d-1)*Differential.deriv^[j] y from
      coeffRow_at p fixed y A B ode d j (by simpa using hj)]
    ring
  rw [sum,mul_comm received,←mul_sub,mul_eq_zero,or_iff_right (pow_ne_zero _ regular),sub_eq_zero]

end
end Research6966.NonlinearMarkRows

end Merged_R6966ProofNonlinearMarkRows

-- merged module R6966ProofNonlinearMarkDegrees
section Merged_R6966ProofNonlinearMarkDegrees

set_option Elab.async false

-- Source: ProximityPrize.SubmissionLower.R6966ProofNonlinearMarkDegrees
set_option autoImplicit true
set_option Elab.async false

namespace Research6966.NonlinearMarkDegrees
open Polynomial Finset
open NonlinearMarkRows
open scoped Polynomial Differential
noncomputable section
set_option maxHeartbeats 600000
variable {σ F:Type*} [Field F] [Differential F]
attribute [local instance] GenericPhysicalCentre.seeds

/-- Degree across any chosen seed coordinates. Taking one indicator
measures one seed, while weight one measures total seed degree. -/
def cap (w:σ→ℕ) (u:ℕ) (P:Eqn σ F) : Prop :=
  ∀ i,P.coeff i∈MvPolynomial.restrictWeightAtMost w u

private theorem cap_add (w:σ→ℕ) {u:ℕ} {P Q:Eqn σ F} (p:cap w u P) (q:cap w u Q) :
    cap w u (P+Q) := fun i=>by rw [coeff_add];exact Submodule.add_mem _ (p i) (q i)

private theorem cap_sub (w:σ→ℕ) {u:ℕ} {P Q:Eqn σ F} (p:cap w u P) (q:cap w u Q) :
    cap w u (P-Q) := fun i=>by rw [coeff_sub];exact Submodule.sub_mem _ (p i) (q i)

private theorem cap_mul {w:σ→ℕ} {u v:ℕ} {P Q:Eqn σ F} (p:cap w u P) (q:cap w v Q) :
    cap w (u+v) (P*Q) := by
  intro i
  rw [coeff_mul]
  exact Submodule.sum_mem _ (fun ab _=>MvPolynomial.mul_mem_restrictWeightAtMost (p ab.1) (q ab.2))

private theorem cap_C (w:σ→ℕ) (c:F) : cap w 0 (C (MvPolynomial.C c)) := by
  intro i
  by_cases zero:i=0
  · subst i;rw [coeff_C_zero];exact MvPolynomial.C_mem_restrictWeightAtMost _ le_rfl _
  · rw [coeff_C,ite_eq_right zero];exact Submodule.zero_mem _

private theorem cap_X (w:σ→ℕ) : cap (F:=F) w 0 Polynomial.X := by
  intro i
  rw [coeff_X]
  split
  · exact MvPolynomial.C_mem_restrictWeightAtMost _ le_rfl (1:F)
  · exact Submodule.zero_mem _

private theorem cap_pow {w:σ→ℕ} {u:ℕ} {P:Eqn σ F} (p:cap w u P) (j:ℕ) :
    cap w (j*u) (P^j) := by
  induction j with
  | zero=>simpa only [pow_zero,zero_mul,map_one] using cap_C w (1:F)
  | succ j ih=>rw [pow_succ,Nat.succ_mul];exact cap_mul ih p

private theorem cap_deriv {w:σ→ℕ} {u:ℕ} {P:Eqn σ F} (p:cap w u P) :
    cap w u P.derivative := by
  intro i
  rw [coeff_derivative]
  rw [show (↑i+1:MvPolynomial σ F)=MvPolynomial.C (i+1:F) by simp,
    mul_comm,←MvPolynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (p _)

private theorem cap_dx {w:σ→ℕ} {u:ℕ} {P:Eqn σ F} (p:cap w u P) :
    cap w u (Differential.mapCoeffs P) := by
  intro i
  rw [Differential.coeff_mapCoeffs]
  apply MvPolynomial.mem_restrictWeightAtMost.mpr
  intro e he
  apply MvPolynomial.mem_restrictWeightAtMost.mp (p i) e
  apply MvPolynomial.mem_support_iff.mpr
  intro zero
  exact (MvPolynomial.mem_support_iff.mp he) (by rw [GenericPhysicalCentre.deriv_coeff,zero,map_zero])

theorem numerator_seeds {w:σ→ℕ} {u:ℕ} {A B:Eqn σ F} (ha:cap w u A) (hb:cap w u B) (j:ℕ) :
    cap w ((2*j+1)*u) (QuadraticWeight.numerator A B j) := by
  have dir {P:Eqn σ F} {l:ℕ} (p:cap w l P) :
      cap w (u+l) (A*Differential.mapCoeffs P+B*P.derivative) :=
    cap_add _ (cap_mul ha (cap_dx p)) (cap_mul hb (cap_deriv p))
  induction j with
  | zero=>simpa [QuadraticWeight.numerator] using hb
  | succ j ih=>
    rw [QuadraticWeight.numerator]
    apply cap_sub
    · convert cap_mul ha (dir ih) using 1 <;> ring
    · have constant:cap w 0 ((↑(2*j+1):Eqn σ F)):=by
        simpa only [map_natCast] using cap_C w (↑(2*j+1):F)
      convert cap_mul (cap_mul constant ih) (dir ha) using 1 <;> ring

private theorem dx_degree (P:Eqn σ F) : (Differential.mapCoeffs P).natDegree≤P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n above
  rw [Differential.coeff_mapCoeffs,coeff_eq_zero_of_natDegree_lt above,map_zero]

theorem numerator_ordinate {r:ℕ} (rp:1≤r) {A B:Eqn σ F} (ha:A.natDegree≤r) (hb:B.natDegree≤r+1) (j:ℕ) :
    (QuadraticWeight.numerator A B j).natDegree≤(2*j+1)*r+1 := by
  have dir {P:Eqn σ F} {l:ℕ} (pos:0<l) (p:P.natDegree≤l) :
      (A*Differential.mapCoeffs P+B*P.derivative).natDegree≤r+l := by
    apply (natDegree_add_le ..).trans (max_le _ _)
    · exact natDegree_mul_le.trans (Nat.add_le_add ha ((dx_degree P).trans p))
    · exact (natDegree_mul_le.trans (Nat.add_le_add hb ((natDegree_derivative_le P).trans
        (Nat.sub_le_sub_right p 1)))).trans (by omega)
  induction j with
  | zero=>simpa [QuadraticWeight.numerator] using hb
  | succ j ih=>
    rw [QuadraticWeight.numerator]
    apply (natDegree_sub_le ..).trans (max_le _ _)
    · exact (natDegree_mul_le.trans (Nat.add_le_add ha (dir (Nat.succ_pos _) ih))).trans (by ring_nf;omega)
    · have num:((↑(2*j+1):Eqn σ F)).natDegree=0:=natDegree_natCast _
      have left:=natDegree_mul_le.trans (Nat.add_le_add num.le ih)
      exact (natDegree_mul_le.trans (Nat.add_le_add left (dir rp ha))).trans (by ring_nf;omega)

private theorem common_seed {w:σ→ℕ} {u:ℕ} {A B:Eqn σ F} (ha:cap w u A) (hb:cap w u B)
    (d j:ℕ) (le:j≤d) : cap w ((2*d-1)*u) (coeffRow A B d j) := by
  cases j with
  | zero=>simpa only [coeffRow,zero_add] using cap_mul (cap_X w) (cap_pow ha (2*d-1))
  | succ j=>
    have eq:(2*j+1)*u+(2*d-1-(2*j+1))*u=(2*d-1)*u:=by rw [←Nat.add_mul];congr 1;omega
    simpa only [coeffRow,eq] using cap_mul (numerator_seeds ha hb j) (cap_pow ha (2*d-1-(2*j+1)))

theorem node_seeds {w:σ→ℕ} {u:ℕ} {A B:Eqn σ F} (ha:cap w u A) (hb:cap w u B)
    (d:ℕ) (c x received:F) : cap w ((2*d-1)*u) (node A B d c x received) := by
  unfold node
  apply cap_sub
  · intro i
    rw [finsetSum_coeff]
    apply Submodule.sum_mem
    intro j hj
    exact (show cap w ((2*d-1)*u) _ from by
      simpa only [zero_add] using cap_mul (cap_C w ((x-c)^j/(j.factorial:F)))
        (common_seed ha hb d j (Nat.le_of_lt_succ (mem_range.mp hj)))) i
  · simpa only [zero_add] using cap_mul (cap_C w received) (cap_pow ha (2*d-1))

private theorem common_ordinate {r:ℕ} (rp:1≤r) {A B:Eqn σ F}
    (ha:A.natDegree≤r) (hb:B.natDegree≤r+1) (d j:ℕ) (le:j≤d) :
    (coeffRow A B d j).natDegree≤(2*d-1)*r+1 := by
    cases j with
    | zero=>exact (natDegree_mul_le.trans (Nat.add_le_add natDegree_X.le
        ((natDegree_pow_le ..).trans (Nat.mul_le_mul_left _ ha)))).trans (by omega)
    | succ j=>
      have add:2*j+1+(2*d-1-(2*j+1))=2*d-1:=by omega
      have cost:=natDegree_mul_le.trans (Nat.add_le_add (numerator_ordinate rp ha hb j)
        ((natDegree_pow_le ..).trans (Nat.mul_le_mul_left (2*d-1-(2*j+1)) ha)))
      simpa only [coeffRow] using cost.trans (show (2*j+1)*r+1+(2*d-1-(2*j+1))*r≤(2*d-1)*r+1 from
        by calc
          _ = ((2*j+1)+(2*d-1-(2*j+1)))*r+1 := by ring
          _ ≤ _ := by rw [add])
theorem node_ordinate {r:ℕ} (rp:1≤r) {A B:Eqn σ F} (ha:A.natDegree≤r) (hb:B.natDegree≤r+1)
    (d:ℕ) (c x received:F) : (node A B d c x received).natDegree≤(2*d-1)*r+1 := by
  unfold node
  apply (natDegree_sub_le ..).trans (max_le _ _)
  · apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_C_mul_le _ _).trans (common_ordinate rp ha hb d j (Nat.le_of_lt_succ (mem_range.mp hj)))
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_pow_le ..).trans ((Nat.mul_le_mul_left _ ha).trans (by omega)))

theorem weightedRow_ordinate {r:ℕ} (rp:1≤r) {A B:Eqn σ F}
    (ha:A.natDegree≤r) (hb:B.natDegree≤r+1) (t:ℕ) (c:F) (w:Fin (t+1) → F) :
    (weightedRow A B t c w).natDegree≤(2*t-1)*r+1 := by
  unfold weightedRow
  apply (natDegree_add_le ..).trans (max_le _ _)
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_pow_le ..).trans ((Nat.mul_le_mul_left _ ha).trans (by omega)))
  · apply natDegree_sum_le_of_forall_le
    intro j _
    exact (natDegree_C_mul_le _ _).trans (common_ordinate rp ha hb t j.val (Nat.le_of_lt_succ j.isLt))

theorem weightedRow_seeds {axis:σ→ℕ} {u:ℕ} {A B:Eqn σ F}
    (ha:cap axis u A) (hb:cap axis u B) (t:ℕ) (c:F) (w:Fin (t+1) → F) :
    cap axis ((2*t-1)*u) (weightedRow A B t c w) := by
  unfold weightedRow
  apply cap_add
  · simpa only [zero_add] using cap_mul (cap_C axis c) (cap_pow ha (2*t-1))
  · intro i
    rw [finsetSum_coeff]
    apply Submodule.sum_mem
    intro j _
    exact (show cap axis ((2*t-1)*u) _ from by
      simpa only [zero_add] using cap_mul (cap_C axis (w j))
        (common_seed ha hb t j.val (Nat.le_of_lt_succ j.isLt))) i


end
end Research6966.NonlinearMarkDegrees

end Merged_R6966ProofNonlinearMarkDegrees
