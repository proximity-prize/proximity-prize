import ProximityPrize.SubmissionBinaryLower.MixedGradedFibre6407
import ProximityPrize.SubmissionBinaryLower.RegularExceptions
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402SeedCoordinates B6402PrimarySystem B6402MixedDegree B6402FibreSlice
open B6402ExceptionalSystem B6402ExceptionalSupport B6407LabelFibre B6402RegularWitness
open P64LineOrder P64Found
open B6401Params (wY)
open B6407HybridP64 (linePow)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X


private theorem derivative_free_shape (F : ContactPoly (Polynomial K)) (slope : F.natDegree=1)
    (inv : contactDeriv F=0) :
    (F.coeff 1).derivative=0 ∧ (F.coeff 0).derivative=dXBi (F.coeff 1) := by
  have f2 : F.coeff 2=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have z : dXBi (0 : BiPoly (Polynomial K))=0 := by ext j a; simp [coeff_dXBi]
  constructor
  · have h := congrArg (fun g : ContactPoly (Polynomial K) => g.coeff 2) inv
    simpa [coeff_contactDeriv,f2,z] using h
  · have h := congrArg (fun g : ContactPoly (Polynomial K) => g.coeff 1) inv
    simp only [coeff_contactDeriv,one_ne_zero,ite_false,Nat.sub_self,coeff_zero] at h
    linear_combination h-CharTwo.add_self_eq_zero (dXBi (F.coeff 1))

private theorem quartic_shape {R : Type*} [CommRing R] [CharP R 2]
    (p : R[X]) (dg : p.natDegree≤4) (even : p.derivative=0) (middle : p.coeff 2=0) :
    p=C (p.coeff 0)+C (p.coeff 4)*X^4 := by
  have first : p.coeff 1=0 := by
    have h := congrArg (fun q : R[X] => q.coeff 0) even
    simpa [coeff_derivative] using h
  have third : p.coeff 3=0 := by
    have h := congrArg (fun q : R[X] => q.coeff 2) even
    simpa only [coeff_derivative,show 2+1=3 by decide,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_add,mul_one,coeff_zero] using h
  rw [C_mul_X_pow_eq_monomial]
  apply Polynomial.ext
  intro n
  by_cases hi : n≤4
  · interval_cases n <;> simp [first,third,middle,coeff_monomial]
  · simp [coeff_eq_zero_of_natDegree_lt (dg.trans_lt (by omega : 4<n)),coeff_monomial,coeff_C,
      show n≠0 by omega,show n≠4 by omega,show 4≠n by omega]

private theorem shifted_quartic (x : K) (y : K[X]) (p : BiPoly (Polynomial K))
    (form : p=C (p.coeff 0)+C (p.coeff 4)*X^4) :
    ordinateHom x y p=
      C (((p.coeff 0).eval (C x))+((p.coeff 4).eval (C x))*y^4)+
      C ((p.coeff 4).eval (C x))*X^4 := by
  have t : (X+C y : K[X][X])^4=X^4+(C y)^4 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,←pow_mul,←pow_mul]
  calc
    ordinateHom x y p=ordinateHom x y (C (p.coeff 0)+C (p.coeff 4)*X^4) :=
      congrArg (ordinateHom x y) form
    _=_ := by
      unfold ordinateHom
      simp only [RingHom.comp_apply,coe_compRingHom,Polynomial.coe_mapRingHom,Polynomial.map_add,
        Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
        Polynomial.coe_evalRingHom,add_comp,mul_comp,C_comp,pow_comp,X_comp,t,map_mul,map_pow,map_add]
      ring

/-- With zero middle coefficient, the shifted slope fibre at either
positive order is a pure fourth power in the received coordinate. -/
theorem regular_fibre_of_zero_middle {w WF : ℕ} (hw : 0<w) (x : K) (y : K[X])
    (fc : KerDIdx w WF 1→K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (ord : twOrdGE (localized x y fc) 1)
    (slope : F.natDegree=1) (inv : contactDeriv F=0) (deg : (F.coeff 1).natDegree≤4)
    (zeroMiddle : (F.coeff 1).coeff 2=0) :
    ordinateHom x y (F.coeff 1)=monomial 4 (quartic F x) := by
  have form := quartic_shape (F.coeff 1) deg (derivative_free_shape F slope inv).1 zeroMiddle
  have c0 : (ordinateHom x y (F.coeff 1)).coeff 0=0 := by
    have h := biOrdGE_sf0_sf1_of_twOrdGE (k:=1) hw x y fc ord
    rw [heq,ordinate_coeff]
    exact h.2 0 0 (by decide)
  have eq := shifted_quartic x y _ form
  have h (a b : K[X]) : (C a+C b*X^4 : K[X][X]).coeff 0=a := by
    rw [coeff_add,coeff_C_zero,coeff_C_mul_X_pow,ite_eq_right (by decide : (0:ℕ)≠4),add_zero]
  rw [eq,h] at c0
  rw [eq,c0,C_0,zero_add,C_mul_X_pow_eq_monomial]
  rfl

private theorem shifted_free_cubic (F : ContactPoly (Polynomial K)) (x : K) (y : K[X])
    (slope : F.natDegree=1) (inv : contactDeriv F=0)
    (deg : (F.coeff 1).natDegree≤4) (mid : (F.coeff 1).coeff 2=0) :
    (ordinateHom x y (F.coeff 0)).coeff 3=0 := by
  have sd := derivative_free_shape F slope inv
  have form := quartic_shape (F.coeff 1) deg sd.1 mid
  have dx : dXBi (F.coeff 1)=C ((dXBi (F.coeff 1)).coeff 0)+C ((dXBi (F.coeff 1)).coeff 4)*X^4 := by
    rw [C_mul_X_pow_eq_monomial]
    apply Polynomial.ext
    intro j
    simp only [coeff_dXBi]
    have h := congrArg (fun p : BiPoly (Polynomial K) => p.coeff j) form
    rw [C_mul_X_pow_eq_monomial] at h
    by_cases a : j=0
    · subst j; simp
    by_cases b : j=4
    · subst j; simp
    · simp [a,b,show 4≠j from Ne.symm b] at h
      simp [h,coeff_C,a,b,show 4≠j from Ne.symm b]
  have ds : (ordinateHom x y (F.coeff 0)).derivative=ordinateHom x y ((F.coeff 0).derivative) := by
    change (taylor y (evalXAt (F.coeff 0) x)).derivative =
      taylor y (evalXAt ((F.coeff 0).derivative) x)
    unfold evalXAt
    rw [←taylor_derivative,derivative_map]
  rw [sd.2,shifted_quartic x y _ dx] at ds
  have h (a b : K[X]) : (C a+C b*X^4 : K[X][X]).coeff 2=0 := by
    rw [coeff_add,coeff_C,ite_eq_right (by decide : (2:ℕ)≠0),coeff_C_mul_X_pow,
      ite_eq_right (by decide : (2:ℕ)≠4),zero_add]
  have e := (congrArg (fun p : K[X][X] => p.coeff 2) ds).trans (h _ _)
  simpa [coeff_derivative,CharTwo.two_eq_zero] using e

/-- At an exceptional order-two node, the cubic coefficient of the free
fibre also vanishes, leaving a nonzero tail of degree at most one. -/
theorem exceptional_two_of_zero_middle {u₀ u₁ : I→K} {q H : ℕ} (f : Model u₀ u₁ q)
    (height : mixed q f.F≤H) (mid : (f.F.coeff 1).coeff 2=0) (i : I)
    (two : f.k i=2) (exception : exceptional f i) :
    ∃ L : Fibre K,L≠0 ∧ Bounds L 0 1 H ∧
      (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=(X:Fibre K)^4*L := by
  let x := BinaryIRSProfile.domain i
  let y := linePow u₀ u₁ q i
  let g := ordinateHom x y (f.F.coeff 0)
  obtain ⟨A,ad,al,ae⟩ := tail_data f i exception
  have z : g.coeff 3=0 := shifted_free_cubic f.F x y f.slope f.invariant f.quartic.le mid
  have expr : g=X^3*A := by simpa only [two] using ae
  rw [expr,coeff_X_pow_mul',ite_eq_left le_rfl,show 3-3=0 by decide] at z
  obtain ⟨L,Lf⟩ := X_dvd_iff.mpr z
  have Ln : L≠0 := by
    intro h
    have a : A=0 := by rw [Lf,h,mul_zero]
    exact leading_ne f i exception (by rw [←al,a,leadingCoeff_zero])
  have hd : L.natDegree≤1 := by
    rw [Lf,natDegree_mul X_ne_zero Ln,natDegree_X,two] at ad
    omega
  have hz (j : ℕ) : (L.coeff j).natDegree≤H := by
    have h := tail_seed_cap f i height exception A ae (j+1)
    rw [Lf,coeff_X_mul] at h
    exact h
  let Q : Fibre K := L.map C
  have hp : (localized x y f.fc).coeff 0=g.map C := by
    have ex : ordinateHom x y (f.F.coeff 1)=0 := by
      change taylor y (evalXAt (f.F.coeff 1) x)=0
      rw [show evalXAt (f.F.coeff 1) x=0 from exception,map_zero]
    change (localized x y f.fc).coeff 0=_
    rw [localized_slice,←f.eq,linear_slice _ _ f.F f.slope.le,ex,Polynomial.map_zero,zero_mul,add_zero]
  have eq : g=X^4*L := by
    rw [expr,Lf,←mul_assoc,←pow_succ]
  refine ⟨Q,(Polynomial.map_ne_zero_iff C_injective).mpr Ln,?_,?_⟩
  · have support (a j l : ℕ) (nz : c3 Q a j l≠0) : a=0 ∧ j≤1 ∧ l≤H := by
      have a0 : a=0 := by
        by_contra n
        apply nz
        simp [Q,c3,coeff_map,coeff_C,n]
      have ne : (L.coeff j).coeff l≠0 := by
        simpa only [Q,c3,coeff_map,coeff_C_zero,a0] using nz
      exact ⟨a0,(le_natDegree_of_ne_zero (fun h => ne (by rw [h,coeff_zero]))).trans hd,
        (le_natDegree_of_ne_zero ne).trans (hz j)⟩
    exact ⟨fun a j l e => by simp [(support a j l e).1],
      fun a j l e => by simpa using (support a j l e).2.1,
      fun a j l e => by simpa using (support a j l e).2.2⟩
  · change (localized x y f.fc).coeff 0=_
    rw [hp,eq,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]

end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
