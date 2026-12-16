import ProximityPrize.SubmissionLower.AxisHigh89
import ProximityPrize.SubmissionLower.AxisHighCost89

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {q : Surface} {H F : Equation} {P Q : Jet}
open K1_14_2_2_2_1 (jetDegree jetDegree_le jetDegree_mul jetDegree_C)
open KoalaRect (rectPower rectEvaluated)

/-- Leading slope coefficients in a shifted overlap have to carry the remaining powers of H. -/
def overlap (k : ℕ) := ∑ i ∈ range 601, if k ≤ i + 28 then 601-i else 0

variable {k : ℕ}

theorem overlap_bound (prod : ProjectedProduct {q} H) (hz : 2100 ≤ axisDegree H 1)
    (V : Submodule FX Jet)
    (shape : ∀ P∈V, Rows P 600 600 431000 60000)
    (ord : ∀ P∈V, OrderAt q P k) :
    finrank FX V ≤ 431001 * 60001 * overlap k := by
  refine grade_bound V shape 601 le_rfl (fun i => if k ≤ i+28 then 601-i else 0) ?_
  intro P pv i cap nz
  have pn : P ≠ 0 := by rintro rfl; simp at nz
  have top : P.natDegree=i :=
    le_antisymm cap (le_natDegree_of_ne_zero nz)
  have pay := prod.divides_leading P k pn (by simpa using ord P pv)
  rw [← coeff_natDegree, top] at pay
  obtain ⟨R,t⟩ := pay
  have rn : R≠0 := right_ne_zero_of_mul (t ▸ nz)
  have hc : axisDegree (P.coeff i) 1 ≤ 60000 := (shape P pv).axcap i 1
  rw [t,axisDegree_mul (pow_ne_zero _ prod.primitive.ne_zero) rn,
    axisDegree_pow prod.primitive.ne_zero] at hc
  have est := Nat.mul_le_mul_left (k-i) hz
  have c := (shape P pv).cap i nz
  rw [if_pos (by omega)]
  omega

private theorem clash (prod : ProjectedProduct {q} H) (hz : 2100 ≤ axisDegree H 1)
    (V T : Submodule FX Jet) [Module.Finite FX T]
    (shape : ∀ P∈V,Rows P 4145 900 431000 60000)
    (ord : ∀ P∈T,OrderAt q P k)
    (L : Jet) (nz : L≠0) (ld : jetDegree L=3545) :
    finrank FX (V ⊓ T.map (LinearMap.mulLeft FX L) : Submodule FX Jet) ≤
      431001 * 60001 * overlap k := by
  let f := LinearMap.mulLeft FX L
  have fi : Function.Injective f := fun _ _ e => mul_left_cancel₀ nz e
  let U := T ⊓ V.comap f
  have hu (P : Jet) (p : P∈U) : Rows P 600 600 431000 60000 := by
    by_cases pn : P = 0
    · subst P; exact Rows.zero
    have a := shape (L*P) p.2
    have tot := a.tot
    rw [jetDegree_mul nz pn,ld] at tot
    have x := a.fst
    have y := a.snd
    rw [axis_mul nz pn] at x y
    have cap := a.cap (L*P).natDegree (by
      rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr (mul_ne_zero nz pn))
    rw [natDegree_mul nz pn] at cap
    have z : jetDegree P ≤ 600 := by omega
    have top : P.natDegree ≤ 600 := by
      have s : Rows P 600 P.natDegree 431000 60000 := ⟨z,le_rfl,by omega,by omega⟩
      have := s.cap P.natDegree (by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr pn)
      omega
    exact ⟨z,top,by omega,by omega⟩
  have eq : V ⊓ T.map f = U.map f := by
    ext P
    constructor
    · intro h
      obtain ⟨Q,a,rfl⟩ := Submodule.mem_map.mp h.2
      exact Submodule.mem_map.mpr ⟨Q,⟨a,h.1⟩,rfl⟩
    · intro h
      obtain ⟨Q,a,rfl⟩ := Submodule.mem_map.mp h
      exact ⟨a.2,Submodule.mem_map.mpr ⟨Q,a.1,rfl⟩⟩
  change finrank FX (V ⊓ T.map f : Submodule FX Jet) ≤ _
  rw [eq,← (Submodule.equivMapOfInjective f fi U).finrank_eq]
  exact overlap_bound prod hz U hu (fun P p => ord P p.1)

theorem tile (prod : ProjectedProduct {q} H) (hz : 2100 ≤ axisDegree H 1)
    (V : Submodule FX Jet) [Module.Finite FX V]
    (m:∀ P∈V,Rows P 4145 900 431000 60000)
    (ord:∀ P∈V,OrderAt q P k) (t:ℕ) :
    ∃ T : Submodule FX Jet, Module.Finite FX T ∧
      (t+1)*(finrank FX V-431001*60001*overlap k) ≤ finrank FX T ∧
      (∀ P∈T,Rows P (4145+t*3545) 900 431000 60000) ∧ (∀ P∈T,OrderAt q P k) := by
  induction t with
  | zero => exact ⟨V,inferInstance,by simp,by simpa using m,ord⟩
  | succ t ih =>
    obtain ⟨T,finite,dim,mt,ot⟩:=ih
    obtain ⟨L,nz,sz,ld⟩:=shift_old 3545
    let f:= LinearMap.mulLeft FX L
    have fi : Function.Injective f := fun _ _ h=>mul_left_cancel₀ nz h
    let B:=T.map f
    have me (P:Jet) (p:P∈B): ∃ Q∈T,P=L*Q := by
      obtain ⟨Q,h,rfl⟩:=Submodule.mem_map.mp p
      exact ⟨Q,h,rfl⟩
    letI : Module.Finite FX T:=finite
    letI : Module.Finite FX B:=by unfold B;infer_instance
    refine ⟨V ⊔ B,inferInstance,?_,?_,?_⟩
    · have dd:=Submodule.finrank_sup_add_finrank_inf_eq V B
      have db : finrank FX B = finrank FX T :=
        (Submodule.equivMapOfInjective f fi T).finrank_eq.symm
      have hit : finrank FX (V ⊓ B : Submodule FX Jet) ≤ 431001*60001*overlap k :=
        clash prod hz V T m ot L nz ld
      rw [Nat.succ_mul]
      have z := Nat.sub_le (finrank FX V) (431001*60001*overlap k)
      by_cases h : finrank FX V ≤ 431001*60001*overlap k
      · simp [Nat.sub_eq_zero_of_le h]
      omega
    · intro P h
      obtain ⟨A,hA,B,hB,rfl⟩:=Submodule.mem_sup.mp h
      obtain ⟨Q,hQ,rfl⟩:=me _ hB
      exact ((m A hA).mono (by omega) le_rfl le_rfl le_rfl).add
        ((sz.mul (mt Q hQ)).mono (by omega) (by omega) (by omega) (by omega))
    · intro P h
      obtain ⟨A,hA,B,hB,rfl⟩:=Submodule.mem_sup.mp h
      obtain ⟨Q,hQ,rfl⟩:=me _ hB
      exact order_add (ord A hA) (order_mul (ot Q hQ) L)

end Research6966.AxisWitness89
end
