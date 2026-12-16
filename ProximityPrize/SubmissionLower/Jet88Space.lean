import ProximityPrize.SubmissionLower.Jet88Weights

noncomputable section
namespace Research6969.Jet88
open MvPolynomial
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1500000

open Research6966
open scoped Differential
attribute [local instance] GenericPhysicalCentre.seeds
variable {F : Type*} [Field F] [Differential F]

theorem test_eval (p : Fin 2 → F) (fixed : ∀ i, Differential.deriv (p i) = 0)
    (y : F) (A B : Word F) (az : pderiv dz A=0) (bz : pderiv dz B=0)
    (law : eval (node88 p y) A * Differential.deriv y = eval (node88 p y) B)
    (t : ℕ) (c : F) (f : Fin (t+1) → F) :
    eval (node88 p y) (test A B t c f) =
     eval (node88 p y) A ^ t * (c + ∑ i : Fin (t+1), f i * Differential.deriv^[i.val] y) := by
  let e := eval (node88 p y)
  have term_eval (i : ℕ) (hi : i ≤ t) : e (term A B t i) = e A ^ t * Differential.deriv^[i] y := by
    cases i with
    | zero => simp [term,e,yy,node88,dy]
    | succ i =>
      rw [term,map_mul,map_pow, show e (numer A B i) = e A ^ i * Differential.deriv^[i+1] y
        from numer_eval p fixed y A B az bz law i, ←mul_assoc, ←pow_add,Nat.sub_add_cancel (by omega)]
  change e (test A B t c f) = e A ^ t * _
  rw [test,map_add,map_sum,map_mul,map_pow,show e (MvPolynomial.C c)=c from eval_C ..,
    mul_add, Finset.mul_sum]
  congr 1
  · exact mul_comm _ _
  · apply Finset.sum_congr rfl
    intro i hi
    rw [map_mul,term_eval i.val (by omega),show e (MvPolynomial.C (f i))=f i from eval_C ..]
    ring
end Research6969.Jet88

noncomputable section
namespace Research6969.Jet88
open MvPolynomial
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1500000

open Research6966 _root_.Research6966.NonlinearMarkRows _root_.Research6966.NonlinearMarkDegrees
open K1_14 (Equation Jet FX atX)
open K1 (K I p node)
open scoped Differential
attribute [local instance] GenericPhysicalCentre.physical GenericPhysicalCentre.seeds
set_option maxRecDepth 7000


def plane (P : Equation) : Word FX :=
  (optionEquivLeft FX Base).symm (Polynomial.C (OdeEmbedding.poly P))
def space : Jet ≃+* Word FX :=
  (Polynomial.mapEquiv (optionEquivLeft FX (Fin 2)).symm.toRingEquiv).trans
    (optionEquivLeft FX Base).symm.toRingEquiv

theorem plane_eval (p : Fin 2 → FX) (y : FX) (P : Equation) :
    eval (node88 p y) (plane P) = evaluate p y P := by
  change eval (fun i : Coord => i.elim (Differential.deriv y) (OdeEmbedding.point p y)) _ = _
  rw [optionEquivLeft_elim_eval]
  simp only [plane,AlgEquiv.apply_symm_apply,Polynomial.map_C,Polynomial.eval_C]
  exact OdeEmbedding.evaluate_poly P p y

theorem plane_cap {P:Equation} {r s : ℕ} (a : P.natDegree ≤ r)
    (b : cap (fun _=>1) s P) : plane P ∈ box FX 0 r s := by
  intro m hm
  have nz : ((Polynomial.C (OdeEmbedding.poly P)).coeff (m none)).coeff m.some ≠ 0 := by
    have eq := optionEquivLeft_coeff_some_coeff_none FX Base m (plane P)
    simpa [plane] using eq.trans_ne (MvPolynomial.mem_support_iff.mp hm)
  have no : m none = 0 := by
    by_contra ng
    exact nz (by simp [Polynomial.coeff_C,ng])
  simp only [no, Polynomial.coeff_C_zero] at nz
  obtain ⟨ny,nu⟩ := mem_bidegreeExponents.mp (OdeEmbedding.poly_bound a b (MvPolynomial.mem_support_iff.mpr nz))
  exact ⟨no.le, by rw [no,zero_add]; exact ny, nu⟩

theorem plane_flat (P : Equation) : pderiv dz (plane P)=0 := by
  unfold plane
  generalize OdeEmbedding.poly P = q
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hp hq => simp [hp,hq]
  | mul_X P i hp => simp [Derivation.leibniz,hp,dz]

def cylinder (A B : Equation) : Word FX := plane A * zz FX - plane B
theorem cylinder_cap {A B:Equation} {r s:ℕ} (ay:A.natDegree≤r) (byD:B.natDegree≤r+1)
    (az:cap (fun _=>1) s A) (bz:cap (fun _=>1) s B) :
    cylinder A B ∈ box FX 1 (r+1) s := by
  have z : zz FX ∈ box FX 1 1 0 := by
    rw [mem_box]
    exact ⟨mem_bag.mp (X_mem_restrictWeightAtMost _ _ (le_refl _)),
      mem_bag.mp (X_mem_restrictWeightAtMost _ _ (le_refl _)),
      mem_bag.mp (X_mem_restrictWeightAtMost _ _ (le_refl _))⟩
  apply Submodule.sub_mem
  · have m := box_mul (plane_cap ay az) z
    apply mem_box.mpr
    obtain ⟨m1,m2,m3⟩ := mem_box.mp m
    exact ⟨by omega,by omega,by omega⟩
  · obtain ⟨m1,m2,m3⟩ := mem_box.mp (plane_cap byD bz)
    exact mem_box.mpr ⟨by omega,m2,m3⟩

theorem cylinder_prime {P:Jet} (deg:P.natDegree=1) (pr:Prime P) :
    Prime (cylinder (P.coeff 1) (-P.coeff 0)) := by
  suffices e : space P = cylinder (P.coeff 1) (-P.coeff 0) by
    rw [← e]; exact (MulEquiv.prime_iff space).mpr pr
  rw [show space P = _ from congrArg space (Polynomial.eq_X_add_C_of_natDegree_le_one deg.le)]
  simp [space,plane,cylinder,OdeEmbedding.poly,zz,dz,sub_eq_add_neg,Polynomial.mapEquiv_apply]

theorem cylinder_ndvd {A B H : Equation} (an : A≠0) (hn : H≠0) :
    ¬ cylinder A B ∣ plane H := by
  intro h
  have d := map_dvd (optionEquivLeft FX Base) h
  simp only [cylinder,plane,zz,dz,map_sub,map_mul,AlgEquiv.apply_symm_apply,
    optionEquivLeft_X_none] at d
  have nz : OdeEmbedding.poly H ≠ 0 := by
    exact (map_ne_zero_iff _ (optionEquivLeft FX (Fin 2)).symm.injective).mpr hn
  have l := Polynomial.natDegree_le_of_dvd d (Polynomial.C_ne_zero.mpr nz)
  rw [Polynomial.natDegree_C] at l
  have c := Polynomial.coeff_eq_zero_of_natDegree_lt (l.trans_lt (by decide : 0<1))
  have a : OdeEmbedding.poly A ≠ 0 := by
    exact (map_ne_zero_iff _ (optionEquivLeft FX (Fin 2)).symm.injective).mpr an
  exact a (by simpa using c)
end Research6969.Jet88

