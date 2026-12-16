import ProximityPrize.SubmissionLower.Jet88Lift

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
abbrev dy : Coord := some none
abbrev dz : Coord := none
abbrev zz (F : Type*) [Field F] : Word F := MvPolynomial.X dz
abbrev yy (F : Type*) [Field F] : Word F := MvPolynomial.X dy

def node88 (p : Fin 2 → F) (y : F) : Coord → F :=
  fun i => i.elim (Differential.deriv y) (fun j => j.elim y p)
def tick (P : Word F) := Differential.deriv P + zz F * pderiv dy P
def turn (A B : Word F) := tick B - zz F * tick A

theorem chain (p : Fin 2 → F) (fixed : ∀ i, Differential.deriv (p i) = 0)
    (y : F) (P : Word F) :
    Differential.deriv (eval (node88 p y) P) = eval (node88 p y) (tick P) +
      Differential.deriv (Differential.deriv y) * eval (node88 p y) (pderiv dz P) := by
  have dc (c:F) : Differential.deriv (MvPolynomial.C c : Word F) =
      MvPolynomial.C (Differential.deriv c) := by
    ext e
    rw [GenericPhysicalCentre.deriv_coeff]
    by_cases eq:0=e <;> simp [MvPolynomial.coeff_C,eq]
  have dx (i:Coord) : Differential.deriv (MvPolynomial.X i : Word F)=0 := by
    ext e
    rw [GenericPhysicalCentre.deriv_coeff]
    by_cases eq:Finsupp.single i 1=e <;> simp [MvPolynomial.coeff_X,eq]
  induction P using MvPolynomial.induction_on with
  | C c => simp [tick,dc]
  | add P Q hp hq =>
    simp only [tick,map_add,hp,hq,map_mul]
    ring
  | mul_X P i hp =>
    rw [map_mul,Derivation.leibniz,hp]
    rcases i with _|(_|i) <;>
      simp only [tick,Derivation.leibniz,smul_eq_mul,dx,pderiv_X,dz,dy,Pi.single_apply,zz,
        map_add,map_mul,map_zero,eval_X,node88,Option.elim_none,Option.elim_some,
        fixed] <;> simp <;> ring

def stepper (A B : Word F) (n : ℕ) (P : Word F) :=
  A * tick P + turn A B * pderiv dz P - MvPolynomial.C (n:F) * tick A * P

def numer (A B : Word F) : ℕ → Word F
  | 0 => zz F
  | n+1 => stepper A B n (numer A B n)

theorem numer_eval (p : Fin 2 → F) (fixed : ∀ i, Differential.deriv (p i) = 0)
    (y : F) (A B : Word F) (az : pderiv dz A=0) (bz : pderiv dz B=0)
    (law : eval (node88 p y) A * Differential.deriv y = eval (node88 p y) B) (n : ℕ) :
    eval (node88 p y) (numer A B n) = eval (node88 p y) A ^ n * Differential.deriv^[n+1] y := by
  let e := eval (node88 p y)
  have da : Differential.deriv (e A) = e (tick A) := by
    simpa [e,az] using chain p fixed y A
  have db : Differential.deriv (e B) = e (tick B) := by
    simpa [e,bz] using chain p fixed y B
  have law' : e A * Differential.deriv (Differential.deriv y) = e (turn A B) := by
    change e A * Differential.deriv y = e B at law
    have d := congrArg Differential.deriv law
    rw [Derivation.leibniz,da,db,smul_eq_mul,smul_eq_mul] at d
    rw [turn,map_sub,map_mul,show e (zz F) = Differential.deriv y from eval_X ..]
    linear_combination d
  change e (numer A B n) = e A ^ n * _
  induction n with
  | zero => simp [numer,e,node88,zz,dz]
  | succ n ih =>
    let P := numer A B n
    have ch : Differential.deriv (e P) = e (tick P) +
        Differential.deriv (Differential.deriv y) * e (pderiv dz P) := chain p fixed y P
    have d := congrArg Differential.deriv ih
    rw [ch,Derivation.leibniz,Derivation.leibniz_pow,da,smul_eq_mul,smul_eq_mul,smul_eq_mul] at d
    rw [numer,stepper,map_sub,map_add,map_mul,map_mul,map_mul,map_mul,
      show e (MvPolynomial.C (n:F)) = (n:F) from eval_C .., ih,← law',
      Function.iterate_succ_apply' (n:=n+1),pow_succ]
    change e A * e (tick P) + e A * Differential.deriv (Differential.deriv y) * e (pderiv dz P) -
      (n:F) * e (tick A) * (e A ^ n * _) = _
    cases n with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,zero_smul] at d ⊢
      linear_combination e A * d
    | succ n =>
      simp only [Nat.add_sub_cancel,pow_succ,nsmul_eq_mul,Nat.cast_succ] at d ⊢
      linear_combination e A * d

end Research6969.Jet88
