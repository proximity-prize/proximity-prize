import ProximityPrize.SubmissionBinaryLower.ScalarConcentration6407
import ProximityPrize.SubmissionBinaryLower.ScalarSecant6407
import ProximityPrize.SubmissionBinaryLower.FibreSlice
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ScalarFibre

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6401FactorBound (cLiftZ cLiftZ_natDegree)
open B6402FibreSlice P64LineOrder

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

noncomputable def fibre (g : BiPoly K) (x : K) : K[X] := g.map (evalRingHom x)

private noncomputable def liftBi (g : BiPoly K) : BiPoly (Polynomial K) :=
  g.map (Polynomial.mapRingHom (Polynomial.C : K→+*K[X]))

private theorem lift_coeff (F₀ : ContactPoly K) (j : ℕ) :
    (cLiftZ F₀).coeff j=liftBi (F₀.coeff j) := by
  simp only [cLiftZ,coeff_map,Polynomial.coe_mapRingHom,liftBi]

private theorem lift_fibre (g : BiPoly K) (x : K) :
    evalXAt (liftBi g) x=(fibre g x).map (Polynomial.C : K→+*K[X]) := by
  apply Polynomial.ext
  intro j
  simp only [evalXAt,liftBi,fibre,coeff_map,Polynomial.coe_mapRingHom]
  exact Polynomial.eval_map_apply (p:=g.coeff j) (Polynomial.C : K→+*K[X]) x

private theorem lift_ordinate (g : BiPoly K) (x y : K) :
    ordinateHom x (C y) (liftBi g)=(taylor y (fibre g x)).map (Polynomial.C : K→+*K[X]) := by
  change taylor (C y) (evalXAt (liftBi g) x)=_
  rw [Polynomial.map_taylor,lift_fibre]

private theorem degree_bound {u : I→K} {F₀ : ContactPoly K} (f : Model u (fun _=>0) 1)
    (lift : f.F=cLiftZ F₀) (j : ℕ) : (F₀.coeff j).natDegree=(f.F.coeff j).natDegree := by
  rw [lift,lift_coeff,liftBi]
  exact (natDegree_map_eq_of_injective (Polynomial.map_injective _ Polynomial.C_injective) _).symm

private theorem lower_coeff {u : I→K} {F₀ : ContactPoly K} (f : Model u (fun _=>0) 1)
    (lift : f.F=cLiftZ F₀) (i : I) (j : ℕ) (hj : j<2*f.k i-1) :
    (taylor (u i) (fibre (F₀.coeff 0) (BinaryIRSProfile.domain i))).coeff j=0 ∧
      (taylor (u i) (fibre (F₀.coeff 1) (BinaryIRSProfile.domain i))).coeff j=0 := by
  let x := BinaryIRSProfile.domain i
  let y := B6407HybridP64.linePow u (fun _=>0) 1 i
  have hy : y=C (u i) := by simp [y,B6407HybridP64.linePow]
  have ord := biOrdGE_sf0_sf1_of_twOrdGE (by decide : 0<wY) x y f.fc (f.ord i)
  rw [←f.eq] at ord
  have low (a : ℕ) (h :
      ((lineShiftHom x y (f.F.coeff a)).coeff j).coeff 0=0) :
      (taylor (u i) (fibre (F₀.coeff a) x)).coeff j=0 := by
    rw [←ordinate_coeff,lift,lift_coeff,hy,lift_ordinate,coeff_map] at h
    exact Polynomial.C_injective (by simpa only [map_zero] using h)
  exact ⟨low 0 (ord.1 0 j (by simpa using hj)),low 1 (ord.2 0 j (by simpa using hj))⟩

private theorem nonzero {u : I→K} {F₀ : ContactPoly K} (f : Model u (fun _=>0) 1)
    (lift : f.F=cLiftZ F₀) (i : I)
    (exception : fibre (F₀.coeff 1) (BinaryIRSProfile.domain i)=0) :
    taylor (u i) (fibre (F₀.coeff 0) (BinaryIRSProfile.domain i))≠0 := by
  let x := BinaryIRSProfile.domain i
  have bad : evalXAt (f.F.coeff 1) x=0 := by
    rw [lift,lift_coeff,lift_fibre,exception,Polynomial.map_zero]
  have n := nonzero_slice x (C (u i)) f.F f.irreducible f.slope bad
  rw [lift,lift_coeff,lift_ordinate] at n
  exact fun e => n (by rw [e,Polynomial.map_zero])

private theorem root_shift {u : I→K} {F₀ : ContactPoly K} (f : Model u (fun _=>0) 1)
    (lift : f.F=cLiftZ F₀) (i : I)
    (exception : fibre (F₀.coeff 1) (BinaryIRSProfile.domain i)=0)
    (P : K[X]) (root : evalContact F₀ P=0) :
    (taylor (u i) (fibre (F₀.coeff 0) (BinaryIRSProfile.domain i))).eval
        (P.eval (BinaryIRSProfile.domain i)-u i)=0 := by
  have slope : F₀.natDegree=1 := by
    have s := f.slope
    rw [lift,cLiftZ_natDegree] at s
    exact s
  rw [B6407ScalarSecant.eval_linear F₀ slope.le] at root
  let x := BinaryIRSProfile.domain i
  change (taylor (u i) (fibre (F₀.coeff 0) x)).eval (P.eval x-u i)=0
  rw [taylor_eval_sub]
  have h := congrArg (Polynomial.eval x) root
  have sp (b : BiPoly K) : (fibre b x).eval (P.eval x)=(b.eval P).eval x :=
    Polynomial.eval_map_apply (p:=b) (evalRingHom x) P
  rw [eval_add,eval_mul,eval_zero,←sp (F₀.coeff 0),←sp (F₀.coeff 1)] at h
  change (fibre (F₀.coeff 0) x).eval (P.eval x)+
    (fibre (F₀.coeff 1) x).eval (P.eval x)*P.derivative.eval x=0 at h
  rw [exception,eval_zero,zero_mul,add_zero] at h
  exact h

/-- At an exceptional scalar fibre, any wrong value is a root of the remaining
ordinate factor after the guaranteed power at the received value is removed. -/
theorem exceptional_alphabet {u : I→K} {F₀ : ContactPoly K} (f : Model u (fun _=>0) 1)
    (lift : f.F=cLiftZ F₀) (i : I)
    (exception : fibre (F₀.coeff 1) (BinaryIRSProfile.domain i)=0) :
    ∃ wrong : Finset K, wrong.card≤5-(2*f.k i-1) ∧
      ∀ P : K[X],evalContact F₀ P=0 →
        P.eval (BinaryIRSProfile.domain i)=u i ∨ P.eval (BinaryIRSProfile.domain i)∈wrong := by
  classical
  let x := BinaryIRSProfile.domain i
  let g := taylor (u i) (fibre (F₀.coeff 0) x)
  let n := 2*f.k i-1
  have nz : g≠0 := nonzero f lift i exception
  have gd : g.natDegree≤5 := by
    change (taylor _ _).natDegree≤5
    rw [natDegree_taylor]
    apply natDegree_map_le.trans
    rw [degree_bound f lift]
    exact f.degree 0
  have h : X^n ∣ g := by
    rw [X_pow_dvd_iff]
    exact fun j hj => (lower_coeff f lift i j hj).1
  obtain ⟨p,hp⟩ := h
  have pn : p≠0 := by intro hz; exact nz (by rw [hp,hz,mul_zero])
  have pd : p.natDegree≤5-n := by
    have eq := natDegree_mul (pow_ne_zero n Polynomial.X_ne_zero) pn
    rw [←hp,natDegree_X_pow] at eq
    omega
  let wrong := p.roots.toFinset.image (fun v => v+u i)
  refine ⟨wrong,Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans pd)),?_⟩
  intro P onF
  by_cases hit : P.eval x=u i
  · exact Or.inl hit
  · right
    have r := root_shift f lift i exception P onF
    change g.eval (P.eval x-u i)=0 at r
    rw [hp,eval_mul,eval_pow,eval_X] at r
    have nr : (P.eval x-u i)^n≠0 := pow_ne_zero _ (sub_ne_zero.mpr hit)
    have hr := (mul_eq_zero.mp r).resolve_left nr
    apply Finset.mem_image.mpr
    exact ⟨P.eval x-u i,Multiset.mem_toFinset.mpr ((mem_roots pn).mpr hr),sub_add_cancel _ _⟩

theorem order_two_alphabet {u : I→K} {F₀ : ContactPoly K} (f : Model u (fun _=>0) 1)
    (lift : f.F=cLiftZ F₀) (i : I) (two : f.k i=2)
    (exception : fibre (F₀.coeff 1) (BinaryIRSProfile.domain i)=0) :
    ∃ wrong : Finset K, wrong.card≤2 ∧
      ∀ P : K[X],evalContact F₀ P=0 →
        P.eval (BinaryIRSProfile.domain i)=u i ∨ P.eval (BinaryIRSProfile.domain i)∈wrong := by
  simpa only [two,show 5-(2*2-1 : ℕ)=2 by decide] using exceptional_alphabet f lift i exception

theorem order_three_fits {u : I→K} {F₀ : ContactPoly K} (f : Model u (fun _=>0) 1)
    (lift : f.F=cLiftZ F₀) (i : I) (three : f.k i=3)
    (P : K[X]) (root : evalContact F₀ P=0) : P.eval (BinaryIRSProfile.domain i)=u i := by
  let x := BinaryIRSProfile.domain i
  have deg : (taylor (u i) (fibre (F₀.coeff 1) x)).natDegree≤4 := by
    rw [natDegree_taylor]
    exact natDegree_map_le.trans ((degree_bound f lift 1).le.trans f.quartic.le)
  have tz : taylor (u i) (fibre (F₀.coeff 1) x)=0 := by
    apply Polynomial.ext
    intro j
    rw [coeff_zero]
    by_cases sm : j<5
    · exact (lower_coeff f lift i j (by simpa [three] using sm)).2
    · exact coeff_eq_zero_of_natDegree_lt (deg.trans_lt (by omega))
  have ex : fibre (F₀.coeff 1) x=0 := (taylor_eq_zero _ _).mp tz
  obtain ⟨wrong,hw,hr⟩ := exceptional_alphabet f lift i ex
  rw [three] at hw
  have empty : wrong=∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hw)
  simpa only [empty,Finset.notMem_empty,or_false] using hr P root

end ProximityPrize.SubmissionBinaryLower.B6407ScalarFibre
