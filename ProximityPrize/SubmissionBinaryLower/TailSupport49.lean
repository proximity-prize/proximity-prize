import ProximityPrize.SubmissionBinaryLower.GroupOfRegularSystem

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6402ExceptionalSystem
def testBox49 (s J T H i : ℕ) := box (s+2*i) (J+5*i) (T+i*H)
def auxBox49 (s J T H d i : ℕ) := box (s+2*i) (J+5*i-d) (T+i*H-H)

end ProximityPrize.SubmissionBinaryLower.B6402ExceptionalSystem

namespace ProximityPrize.SubmissionBinaryLower.B6402ExceptionalSupport
open Polynomial P64Found B6402ExceptionalSystem
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {K : Type*} [Field K]
noncomputable local instance : CommRing (Polynomial K) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial K)) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Fibre K) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing ((Fibre K)[X]) := AddMonoidAlgebra.commRing

variable {U : Type*} [AddCommGroup U] [Module K U]

theorem covered49 (F : (Fibre K)[X]) (a L : Fibre K)
    (g : U →ₗ[K] (Fibre K)[X]) (Q : ℕ → U →ₗ[K] Fibre K) (u : U)
    (mR J T H d b : ℕ) (hT : H≤ T) (hd : d≤ J)
    (hF : ∀ j, Bounds (F.coeff (j+1)) (2*(j+1)) 5 H)
    (ha : Bounds a 0 5 0) (hL : Bounds L 0 d H)
    (hG : ∀ j, Bounds ((g u).coeff j) (mR+2*j) J T)
    (hQ : ∀ i< b, Bounds (Q i u) (mR+2*i) (J+5*i-d) (T+i*H-H)) :
    ∀ i< b, errorTerm F a L g Q i u ∈ supp (testBox49 mR J T H i) := by
  have step (i : ℕ) (hi : i≤ b) (j : ℕ) :
      Bounds ((layer F a g Q i u).coeff j) (mR+2*(i+j)) (J+5*i) (T+i*H) := by
    induction i generalizing j with
    | zero => simpa [layer] using hG j
    | succ i ih =>
      have ha' := ha.mul (ih (by omega) (j+1))
      have hf' := (hF j).mul (hQ i (by omega))
      change Bounds (((C a*(layer F a g Q i u)-F*C (Q i u)).divX).coeff j) _ _ _
      rw [coeff_divX,coeff_sub,coeff_C_mul,coeff_mul_C]
      apply (ha'.mono (by omega) (by omega) (by rw [Nat.succ_mul]; omega)).sub
      apply hf'.mono (by omega) (by omega) (by rw [Nat.succ_mul]; omega)
  intro i hi
  apply (in_box _ _ _ _).mpr
  have one := step i hi.le 0
  have two := hL.mul (hQ i hi)
  change Bounds (((layer F a g Q i u).coeff 0)-L*(Q i u)) _ _ _
  apply (one.mono (by omega) le_rfl le_rfl).sub
  exact two.mono (by omega) (by omega) (by omega)

end ProximityPrize.SubmissionBinaryLower.B6402ExceptionalSupport

namespace ProximityPrize.SubmissionBinaryLower.B6402ExceptionalInterpolation
open Polynomial P64Found B6401ContactKerD B6401QuotInterp B6402SeedCoordinates B6402QuotientSpace
open B6402PrimarySystem B6402ExceptionalSystem B6402ExceptionalSupport B6402ExceptionalFibres
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {K : Type*} [Field K]
noncomputable local instance : CommRing (Polynomial K) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial K)) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Fibre K) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing ((Fibre K)[X]) := AddMonoidAlgebra.commRing

abbrev ACols49 (K : Type*) (s J T H d b : ℕ) := B6402ExceptionalSystem.Aux K b (auxBox49 s J T H d)
abbrev Eqs49 (K : Type*) (s J T H b : ℕ) := B6402ExceptionalSystem.Aux K b (testBox49 s J T H)

variable {U : Type*} [AddCommGroup U] [Module K U]
variable {s J T H d b : ℕ}

noncomputable def quotient49 (i : ℕ) : (U × ACols49 K s J T H d b) →ₗ[K] Fibre K :=
  if hi : i< b then
    (comb3 (auxBox49 s J T H d i)).comp ((LinearMap.proj (⟨i,hi⟩ : Fin b)).comp (LinearMap.snd K _ _))
  else 0

noncomputable def tests49 (F : (Fibre K)[X]) (a L : Fibre K) (g : U →ₗ[K] (Fibre K)[X]) :
    (U × ACols49 K s J T H d b) →ₗ[K] Eqs49 K s J T H b :=
  equations F a L (g.comp (LinearMap.fst K _ _)) quotient49 b (testBox49 s J T H)

theorem quotient_bounds49 (u : U × ACols49 K s J T H d b) (i : ℕ) (hi : i< b) :
    Bounds (quotient49 i u) (s+2*i) (J+5*i-d) (T+i*H-H) := by
  apply (in_box _ _ _ _).mp
  rw [quotient49,dite_eq_left hi]
  change comb3 (auxBox49 s J T H d i) (u.2 ⟨i,hi⟩) ∈ supp (auxBox49 s J T H d i)
  exact comb3_mem_supp _ _

theorem detects49 (F : (Fibre K)[X]) (a L : Fibre K) (g : U →ₗ[K] (Fibre K)[X])
    (v : U × ACols49 K s J T H d b) (hH : H≤ T) (hd : d≤ J)
    (hF : ∀ j, Bounds (F.coeff (j+1)) (2*(j+1)) 5 H)
    (ha : Bounds a 0 5 0) (hL : Bounds L 0 d H)
    (hG : ∀ j, Bounds ((g v.1).coeff j) (s+2*j) J T)
    (zero : tests49 F a L g v=0) : remainderConditions F a L b (g v.1) :=
  by
    let gg := g.comp (LinearMap.fst K U (ACols49 K s J T H d b))
    let qq := quotient49 (K:=K) (U:=U) (s:=s) (J:=J) (T:=T) (H:=H) (d:=d) (b:=b)
    have cov := covered49 F a L gg qq v s J T H d b hH hd hF ha hL hG (quotient_bounds49 v)
    exact kernel_remainder F a L gg qq b (testBox49 s J T H) v cov zero

theorem unique_aux49 (F : (Fibre K)[X]) (a L : Fibre K) (g : U →ₗ[K] (Fibre K)[X])
    (v : U × ACols49 K s J T H d b) (hH : H≤ T) (hd : d≤ J) (hLne : L≠0)
    (hF : ∀ j, Bounds (F.coeff (j+1)) (2*(j+1)) 5 H)
    (ha : Bounds a 0 5 0) (hL : Bounds L 0 d H)
    (hG : ∀ j, Bounds ((g v.1).coeff j) (s+2*j) J T)
    (zero : tests49 F a L g v=0) (hg : g v.1=0) : v.2=0 := by
  funext i c
  let gg := g.comp (LinearMap.fst K U (ACols49 K s J T H d b))
  let qq := quotient49 (K:=K) (U:=U) (s:=s) (J:=J) (T:=T) (H:=H) (d:=d) (b:=b)
  have cov := covered49 F a L gg qq v s J T H d b hH hd hF ha hL hG (quotient_bounds49 v)
  have hz := zero_quotients F a L hLne gg qq b (testBox49 s J T H) v cov zero hg i.val i.isLt
  have hq : comb3 (auxBox49 s J T H d i) (v.2 i)=0 := by
    simpa only [qq,quotient49,dite_eq_left i.isLt,LinearMap.comp_apply,LinearMap.proj_apply,LinearMap.snd_apply] using hz
  have eq := congrArg (extr3 (auxBox49 s J T H d i)) hq
  rw [extr3_comb3,map_zero] at eq
  exact congrFun eq c

end ProximityPrize.SubmissionBinaryLower.B6402ExceptionalInterpolation

namespace ProximityPrize.SubmissionBinaryLower.B6402LocalInput
open Polynomial B6401ContactKerD B6401QuotInterp B6402MixedDegree B6402SeedCoordinates B6402QuotientSpace
open B6402PrimarySystem B6402ExceptionalSystem B6402ExceptionalSupport B6402ExceptionalInterpolation B6402LocalSupport
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {K : Type*} [Field K] [CharP K 2]

theorem shifted_source49 {w W s q T : ℕ} (hw : 1< w) (x : K) (y : K[X]) (hy : y.natDegree≤ q)
    (u : Global K w W s q T) (j : ℕ) :
    Bounds ((localSource x y u).coeff j) (s+2*j) (W/(w-1)) T := by
  have h := B6402LocalSupport.sum (J:=W/(w-1)) (T:=T) x y q hy (by omega : 0< w) (decode (width q T) u)
  have wt (e : KerDIdx w W s) (hn : decode (width q T) u e≠0) :
      (decode (width q T) u e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)≤ T := by
    have hg := decode_with_grade (fun e : KerDIdx w W s => q*grade e.1) T u e hn
    change (decode (width q T) u e).natDegree+q*grade e.1≤ T at hg
    have he : 2*e.1.2.2.1+e.1.2.1≤ grade e.1 := by unfold grade; omega
    have := Nat.mul_le_mul_left q he; omega
  have wy (e : KerDIdx w W s) (_ : decode (width q T) u e≠0) : 2*e.1.2.2.1+e.1.2.1≤ W/(w-1) := by
    have hh := B6402Moments.global_grade_le w W s hw e
    unfold grade at hh; omega
  exact (h wt wy j).mono (by omega) le_rfl le_rfl

end ProximityPrize.SubmissionBinaryLower.B6402LocalInput

