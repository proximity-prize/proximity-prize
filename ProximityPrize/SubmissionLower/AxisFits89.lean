import ProximityPrize.SubmissionLower.AxisRows89

section MergedAxisCube89

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 250000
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

open K1_14_4 (seedView seedView_coeff flatten)
open MvPolynomial (restrictSupport)
abbrev Index (b x y:ℕ):=Fin b × Fin x × Fin y
abbrev Mon := Option (Fin 2) →₀ ℕ
variable {b x y:ℕ}

def expon (u:Index b x y) : Mon :=
  Finsupp.equivFunOnFinite.symm (fun z=>z.elim u.1.val (fun i=>![u.2.1.val,u.2.2.val] i))

def slots (b x y:ℕ) := univ.image (expon (b:=b) (x:=x) (y:=y))

theorem mem_slots (r:Mon) : r∈slots b x y ↔
    r none<b ∧ r (some 0)<x ∧ r (some 1)<y := by
  constructor
  · intro h
    obtain ⟨p,_,rfl⟩:=mem_image.mp h
    simp [expon]
  · rintro ⟨a,c,d⟩
    refine mem_image.mpr ⟨(⟨_,a⟩,⟨_,c⟩,⟨_,d⟩),mem_univ _,?_⟩
    ext z
    cases z with
    | none=>simp [expon]
    | some i=>fin_cases i <;>simp [expon]

theorem card_slots (b x y:ℕ) : (slots b x y).card=b*x*y := by
  have inj:Function.Injective (expon (b:=b) (x:=x) (y:=y)):=by
    intro u v h
    have d:=congrArg (fun m:Mon=>m none) h
    have e:=congrArg (fun m:Mon=>m (some 0)) h
    have f:=congrArg (fun m:Mon=>m (some 1)) h
    simp [expon] at d e f
    exact Prod.ext (Fin.ext d) (Prod.ext (Fin.ext e) (Fin.ext f))
  unfold slots
  rw [card_image_of_injective _ inj]
  simp [Index,Nat.mul_assoc]

def cube (b x y:ℕ) : Submodule FX Equation :=
  (restrictSupport FX (↑(slots b x y) : Set Mon)).map flatten.symm.toLinearMap

instance cube_finite (b x y:ℕ) : Module.Finite FX (cube b x y) := by
  let T:=restrictSupport FX (↑(slots b x y):Set Mon)
  letI : Module.Finite FX T:=MvPolynomial.restrictSupport_finite (slots b x y).finite_toSet
  exact show Module.Finite FX (T.map flatten.symm.toLinearMap) by infer_instance

theorem cube_dim (b x y:ℕ) : finrank FX (cube b x y)=b*x*y := by
  unfold cube
  rw [←(Submodule.equivMapOfInjective flatten.symm.toLinearMap flatten.symm.injective _).finrank_eq]
  rw [MvPolynomial.finrank_restrictSupport_finset,card_slots]

theorem cube_mem {F:Equation} : F∈cube b x y ↔
    ∀ i:ℕ,∀ r : Fin 2 →₀ ℕ, (F.coeff i).coeff r ≠ 0 →
    i<b ∧ r 0<x ∧ r 1<y := by
  constructor
  · intro h i r nz
    obtain ⟨P,hP,rfl⟩:=Submodule.mem_map.mp h
    let m:=Finsupp.optionElim i r
    have hs:P.coeff m≠0:=by
      change ((flatten.symm P).coeff i).coeff r≠0 at nz
      rw [←seedView_coeff] at nz
      unfold seedView at nz
      erw [AlgEquiv.trans_apply,AlgEquiv.apply_symm_apply,MvPolynomial.optionEquivRight_coeff_coeff] at nz
      exact nz
    have z:= (MvPolynomial.mem_restrictSupport_iff FX).mp hP
      (MvPolynomial.mem_support_iff.mpr hs)
    simpa [m] using (mem_slots m).mp z
  · intro cap
    refine Submodule.mem_map.mpr ⟨flatten F,?_,flatten.symm_apply_apply F⟩
    apply (MvPolynomial.mem_restrictSupport_iff FX).mpr
    intro m hm
    have hc : ((seedView F).coeff m.some).coeff (m none) ≠ 0 := by
      change ((MvPolynomial.optionEquivRight FX (Fin 2) (flatten F)).coeff m.some).coeff (m none) ≠ 0
      rw [MvPolynomial.optionEquivRight_coeff_coeff, Finsupp.optionElim_some]
      exact MvPolynomial.mem_support_iff.mp hm
    rw [seedView_coeff] at hc
    exact (mem_slots m).mpr (cap (m none) m.some hc)

end Research6966.AxisWitness89
end


end MergedAxisCube89

section MergedAxisFits89

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 250000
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

structure Fits (F:Equation) (b x y:ℕ) : Prop where
  deg : F.natDegree ≤ b
  fst : axisDegree F 0 ≤ x
  snd : axisDegree F 1 ≤ y
variable {b x y:ℕ}

theorem mem_cube : F∈cube (b+1) (x+1) (y+1) ↔ Fits F b x y := by
  rw [cube_mem]
  constructor
  · intro h
    constructor
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      by_contra hn
      obtain ⟨r,rr⟩:= MvPolynomial.support_nonempty.mpr hn
      have q:=(h i r (MvPolynomial.mem_support_iff.mp rr)).1
      omega
    · apply (axisDegree_le_iff ..).mpr
      intro i
      exact MvPolynomial.degreeOf_le_iff.mpr fun r hr=>
        Nat.le_of_lt_succ (h i r (MvPolynomial.mem_support_iff.mp hr)).2.1
    · apply (axisDegree_le_iff ..).mpr
      intro i
      exact MvPolynomial.degreeOf_le_iff.mpr fun r hr=>
        Nat.le_of_lt_succ (h i r (MvPolynomial.mem_support_iff.mp hr)).2.2
  · intro h i r hr
    have ne:F.coeff i≠0:=by intro he;rw [he] at hr;simp at hr
    have mem:=MvPolynomial.mem_support_iff.mpr hr
    exact ⟨Nat.lt_succ_of_le ((le_natDegree_of_ne_zero ne).trans h.deg),
      Nat.lt_succ_of_le ((MvPolynomial.le_degreeOf_of_mem_support 0 mem).trans
        ((axisDegree_le_iff ..).mp h.fst i)),
      Nat.lt_succ_of_le ((MvPolynomial.le_degreeOf_of_mem_support 1 mem).trans
        ((axisDegree_le_iff ..).mp h.snd i))⟩

theorem Fits.mul {b' x' y':ℕ} (a:Fits F b x y) (c:Fits H b' x' y') :
    Fits (F*H) (b+b') (x+x') (y+y') := by
  by_cases n:F=0
  · rw [n,zero_mul];constructor <;>simp [axisDegree]
  by_cases m:H=0
  · rw [m,mul_zero];constructor <;>simp [axisDegree]
  refine ⟨?_,?_,?_⟩
  · rw [natDegree_mul n m];exact Nat.add_le_add a.deg c.deg
  · rw [axisDegree_mul n m];exact Nat.add_le_add a.fst c.fst
  · rw [axisDegree_mul n m];exact Nat.add_le_add a.snd c.snd

theorem Fits.mono {b' x' y':ℕ} (a:Fits F b x y) (hb:b≤b') (hx:x≤x') (hy:y≤y'):
    Fits F b' x' y' := ⟨a.deg.trans hb,a.fst.trans hx,a.snd.trans hy⟩

end Research6966.AxisWitness89
end


end MergedAxisFits89
