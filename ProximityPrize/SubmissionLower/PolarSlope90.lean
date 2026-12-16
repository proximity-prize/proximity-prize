import ProximityPrize.SubmissionLower.Fast051

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Band78A1.Chart90
open Finset Polynomial Module
open scoped Classical
open K1_14 (FX Jet)
open K1_14_2 (Ambient)
open K1_14_2_2 (SectionField sliceParameter)
open K1_14_2_2_2_4
open K1_14_3 (Slice)
open MvPolynomial
variable {I : Ideal Ambient}
abbrev PP := Plane SectionField
def pm : Ambient →+* PP := MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap FX SectionField))
   ![MvPolynomial.C (sliceParameter 2) - MvPolynomial.C (sliceParameter 0) * MvPolynomial.X 0,
     MvPolynomial.X 0, MvPolynomial.C (sliceParameter 3),MvPolynomial.X 1]
theorem pm_eq : pm = planeMap .ordinate := rfl
@[simp] theorem pm_C (c : FX) :
    pm (MvPolynomial.C c)= MvPolynomial.C (algebraMap Ambient SectionField (MvPolynomial.C c)) := by
  rw [pm,MvPolynomial.eval₂Hom_C,RingHom.comp_apply,IsScalarTower.algebraMap_apply FX Ambient]
  rfl
@[simp] theorem pm_X (i : Fin 4) :
    pm (MvPolynomial.X i)=
      ![MvPolynomial.C (sliceParameter 2) - MvPolynomial.C (sliceParameter 0) * MvPolynomial.X 0,
     MvPolynomial.X 0, MvPolynomial.C (sliceParameter 3),MvPolynomial.X 1] i :=
  MvPolynomial.eval₂Hom_X' _ _ _
abbrev subplane (I:Ideal Ambient) : Ideal PP := I.map pm
abbrev PZ (I:Ideal Ambient) := PP ⧸ subplane I
local instance (priority := 1100) quotientSemiring (J:Ideal Ambient) : CommSemiring (Ambient ⧸ J) :=
  (Ideal.Quotient.commRing J).toCommSemiring
abbrev SR (I:Ideal Ambient) := MvPolynomial (Fin 2) (Ambient ⧸ I)
def zb (I:Ideal Ambient) := (MvPolynomial.C : Ambient ⧸ I →+* SR I).comp (Ideal.Quotient.mk I)
def place (I:Ideal Ambient) : Ambient →+* SR I :=
  MvPolynomial.eval₂Hom ((zb I).comp MvPolynomial.C)
    ![MvPolynomial.X 0, MvPolynomial.X 1,
      zb I (MvPolynomial.X 0)+MvPolynomial.X 0*zb I (MvPolynomial.X 1),
      zb I (MvPolynomial.X 2)]
variable [hp:I.IsPrime] [ht:(subplane I).IsPrime]
def rewind (I:Ideal Ambient) : SR I →+* PZ I :=
  MvPolynomial.eval₂Hom (Ideal.quotientMap (subplane I) pm
    (I:=I) (fun _ h => Ideal.mem_map_of_mem pm h))
    (fun j => Ideal.Quotient.mk _ (MvPolynomial.C (sliceParameter j.castSucc.castSucc)))

theorem rewind_zb (I:Ideal Ambient) (a:Ambient) :
    rewind I (zb I a) = Ideal.Quotient.mk _ (pm a) := by
  simp [rewind,zb,Ideal.quotientMap]

theorem rewind_place (I:Ideal Ambient) :
    (rewind I).comp (place I) =
      ((Ideal.Quotient.mk _).comp (MvPolynomial.C:SectionField →+* PP)).comp
      (algebraMap Ambient SectionField) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [place,rewind_zb]
  · intro i
    have u (j:Fin 2): rewind I (MvPolynomial.X j) =
       Ideal.Quotient.mk _ (MvPolynomial.C (sliceParameter j.castSucc.castSucc)) := by
      simp [rewind]
    fin_cases i <;>
      simp [place,rewind_zb,u,sliceParameter]

theorem place_inj (I:Ideal Ambient) [ih:(subplane I).IsPrime] :
   Function.Injective (place I) := by
  intro a b h
  have hh:=congrArg (rewind I) h
  rw [← RingHom.comp_apply,← RingHom.comp_apply,rewind_place] at hh
  exact IsFractionRing.injective Ambient SectionField
    (((Ideal.Quotient.mk _).comp (MvPolynomial.C:SectionField →+* PP)).injective hh)

abbrev FR (I:Ideal Ambient) := FractionRing (SR I)
def loc (I:Ideal Ambient) := algebraMap (SR I) (FR I)
def fixedFrac (I:Ideal Ambient) [I.IsPrime] [(subplane I).IsPrime] : SectionField →+* FR I :=
  IsFractionRing.lift (g:=(loc I).comp (place I))
    ((IsFractionRing.injective (SR I) (FR I)).comp (place_inj I))

def setting (I:Ideal Ambient) [I.IsPrime] [(subplane I).IsPrime] : PP →+* FR I :=
  MvPolynomial.eval₂Hom (fixedFrac I)
    ![loc I (zb I (MvPolynomial.X 1)),loc I (zb I (MvPolynomial.X 3))]

lemma fixed_base (m:Ambient) :
   fixedFrac I (algebraMap Ambient SectionField m) = loc I (place I m) :=
  IsFractionRing.lift_algebraMap _ _
lemma fixed_par (i:Fin 4) :
   fixedFrac I (sliceParameter i) = loc I (place I (MvPolynomial.X i)) := fixed_base _

lemma setting_eq (I:Ideal Ambient) [I.IsPrime] [(subplane I).IsPrime] :
    (setting I).comp pm = (loc I).comp (zb I) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,pm_C]
    simp [setting,fixed_base,place]
  · intro i
    fin_cases i <;> simp [setting,fixed_par,place]
lemma separate {a b:Ambient}
    (h : pm b-MvPolynomial.C (sliceParameter 0)*pm a ∈ subplane I) : a∈I ∧ b∈I := by
  have sm : subplane I ≤ RingHom.ker (setting I) := by
    refine Ideal.map_le_iff_le_comap.mpr ?_
    intro z hz
    change setting I (pm z)=0
    rw [← RingHom.comp_apply,setting_eq,RingHom.comp_apply]
    simp [zb,Ideal.Quotient.eq_zero_iff_mem.mpr hz]
  have e := RingHom.mem_ker.mp (sm h)
  have hc : setting I (MvPolynomial.C (sliceParameter 0))=loc I (MvPolynomial.X 0) := by
    simp [setting,fixed_par,place]
  rw [map_sub,map_mul,hc,← RingHom.comp_apply,← RingHom.comp_apply,
      setting_eq,RingHom.comp_apply,RingHom.comp_apply,← map_mul,← map_sub,← map_zero (loc I)] at e
  have z := IsFractionRing.injective (SR I) (FR I) e
  have o := congrArg (MvPolynomial.eval (fun _ => (0:Ambient ⧸ I))) z
  have p := congrArg (MvPolynomial.eval (fun _ => (1:Ambient ⧸ I))) z
  simp [zb] at o
  simp [zb,o] at p
  exact ⟨Ideal.Quotient.eq_zero_iff_mem.mp p,Ideal.Quotient.eq_zero_iff_mem.mp o⟩

end Band78A1.Chart90
end

