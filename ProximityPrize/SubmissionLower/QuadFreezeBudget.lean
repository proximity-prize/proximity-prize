import ProximityPrize.SubmissionLower.QuadLoomImage
import ProximityPrize.SubmissionLower.QuadPivotLead
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.Tactic.FinCases
import ProximityPrize.SubmissionLower.QuadFreezeExact
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import ProximityPrize.SubmissionLower.ContactOrders
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Nat.Find
import ProximityPrize.SubmissionLower.QuadFreezeTwoMinor
import ProximityPrize.SubmissionLower.QuadReliefGrade
import ProximityPrize.SubmissionLower.QuadFreezeKernel
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Coprime.Lemmas
set_option linter.all false

set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option linter.all false
open Polynomial
open MvPolynomial (pderiv degreeOf)
local notation "c₄" => MvPolynomial.C
variable {k K : Type} [Field k] [Field K] {i j : Fin 4}
variable {A B D : Form k} {m : Form k →+* K}
open LocalRow
set_option maxHeartbeats 1500000
theorem axis_all [CharP k 2130706433] (hm : Function.Injective m) (hi : i=2 ∨ i=3)
    (hs : RowStable m i A B) (ξ : k) :
    ∃ (U V : k[X]) (c d : k), BasisPair U V ∧
      ∀ D : Form k, InPlane m i A B D → First.Sized 170 359 359 D → ∀ (z w : k) (Y₁ : k[X]),
        (Polynomial.X-C ξ)^2130706433 ∣ First.sample z w Y₁ D -
          (C (U.eval (if i=2 then z else w)) *
            First.sample (if i=2 then c else z) (if i=3 then c else w) Y₁ D +
           C (V.eval (if i=2 then z else w)) *
            First.sample (if i=2 then d else z) (if i=3 then d else w) Y₁ D) := by
  have hi₀ : i ≠ 0 := by rcases hi with rfl|rfl <;> decide
  obtain ⟨U,V,c,d,hUV,he⟩ := choose_pair m hm i A B ![ξ,0,0,0]
  refine ⟨U,V,c,d,hUV,fun D hD hw₀ z w Y₁ => ?_⟩
  let a := if i=2 then z else w
  let φ := error i a c d (U.eval a) (V.eval a)
  let T : Set (Form k) := {E | E=0 ∨ ∃ F : Form k, InPlane m i A B F ∧
    (∀ j : Fin 4, j ≠ 0 → degreeOf j F ≤ 359) ∧ E=φ F}
  have hp (j : Fin 4) (E : Form k) (hE : E ∈ T) : pderiv j E ∈ T := by
    rcases hE with rfl|⟨F,hF,hb,rfl⟩
    · exact Or.inl (map_zero _)
    by_cases hj : j=i
    · have hz : degreeOf j (φ F) ≤ 0 := by
        simpa only [φ,hj,if_true] using error_width i j a c d (U.eval a) (V.eval a) F
      exact Or.inl (MvPolynomial.pderiv_eq_zero_of_notMem_vars fun hx =>
        MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hx (Nat.eq_zero_of_le_zero hz))
    refine Or.inr ⟨pderiv j F,InPlane.pd hm hj (inPlane_of_span (hs j hj).1)
      (inPlane_of_span (hs j hj).2) hF,fun l hl => (pd_width ..).trans (hb l hl),?_⟩
    simp only [φ,error,map_sub,map_add,MvPolynomial.pderiv_C_mul,dpin hj]
  have hw (j : Fin 4) (hj : j ≠ 0) (E : Form k) (hE : E ∈ T) : degreeOf j E ≤ 359 := by
    rcases hE with rfl|⟨F,hF,hb,rfl⟩
    · simp
    apply (error_width ..).trans
    split
    · exact Nat.zero_le _
    exact hb j hj
  have hz (E : Form k) (hE : E ∈ T) : MvPolynomial.eval ![ξ,0,0,0] E = 0 := by
    rcases hE with rfl|⟨F,hF,hb,rfl⟩
    · exact map_zero _
    simp only [φ,error,map_sub,map_add,map_mul,MvPolynomial.eval_C,he F hF (hb i hi₀) a,
      sub_self]
  have hφ : φ D ∈ T := Or.inr ⟨D,hD,sized_width hw₀,rfl⟩
  have hh := all_paths T hp hw ξ hz z w Y₁ _ hφ
  have ha : (if i=2 then a else z) = z ∧ (if i=3 then a else w) = w := by
    rcases hi with rfl|rfl <;> simp [a]
  have hc (u : k) : First.sample z w Y₁ (c₄ u) = C u := by simp [First.sample]
  simpa only [φ,error,map_sub,map_add,map_mul,hc,sample_pin hi,ha.1,ha.2] using hh

private theorem scale_columns (u v r s : k) (hu : u ≠ 0) (hr : r ≠ 0) (P Q F G : k[X]) :
    C (u*r) * (P + C (s/r) * Q + C (v/u) * (F + C (s/r) * G)) =
      C u * (C r * P + C s * Q) + C v * (C r * F + C s * G) := by
  have hu' : C u * C (v/u) = C v := by rw [←map_mul,mul_div_cancel₀ _ hu]
  have hr' : C r * C (s/r) = C s := by rw [←map_mul,mul_div_cancel₀ _ hr]
  rw [map_mul C,←hu',←hr']
  ring

theorem two_axes_all [CharP k 2130706433] (hm : Function.Injective m)
    (h₂ : RowStable m 2 A B) (h₃ : RowStable m 3 A B) (ξ : k) :
    ∃ U V R S : k[X], BasisPair U V ∧ BasisPair R S ∧
      ∀ D : Form k, InPlane m 2 A B D → InPlane m 3 A B D → First.Sized 170 359 359 D →
        ∃ H : Form k, First.Sized 170 1 1 H ∧ BilinearFull ξ U V R S D H := by
  obtain ⟨U,V,a,b,hUV,he⟩ := axis_all hm (Or.inl rfl) h₂ ξ
  obtain ⟨R,S,c,d,hRS,hf⟩ := axis_all hm (Or.inr rfl) h₃ ξ
  refine ⟨U,V,R,S,hUV,hRS,fun D hD hD' hw => ⟨_,patch_width a b c d hw,?_⟩⟩
  intro z w Y₁ hu hr
  rw [patch_sample,scale_columns _ _ _ _ hu hr]
  have h₁ := he D hD hw z w Y₁
  have h₂ := hf D hD' hw a w Y₁
  have h₃ := hf D hD' hw b w Y₁
  simp only [show (2 : Fin 4) ≠ 3 by decide,show (3 : Fin 4) ≠ 2 by decide,
    if_true,if_false] at h₁ h₂ h₃
  convert dvd_add h₁ (dvd_add (dvd_mul_of_dvd_right h₂ (C (U.eval z)))
    (dvd_mul_of_dvd_right h₃ (C (V.eval z)))) using 1
  ring

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Shore
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
section
open MvPolynomial
variable {k : Type} [Field k] [CharP k 2130706433]
variable {P Q D A B : Form k} {i : Fin 4}
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
private theorem fix_axis (h : degreeOf i P<2130706433) (hd : P∣pderiv i P) :
    degreeOf i P=0 := by
  by_contra! hn
  have hP : P≠0 := by rintro rfl;simp at hn
  have hp : 0<degreeOf i P := Nat.pos_of_ne_zero hn
  have hz : pderiv i P=0 := by
    by_contra hh
    exact (partial_lt hp).not_ge (by
      obtain ⟨R,hR⟩ := hd
      have hR' : R≠0 := right_ne_zero_of_mul (hR ▸ hh)
      rw [hR,degreeOf_mul_eq hP hR'];omega)
  obtain ⟨m,hm,ht⟩ := Finset.exists_mem_eq_sup P.support
    (support_nonempty.mpr hP) (fun m => m i)
  rw [←degreeOf_eq_sup] at ht
  let e := m-Finsupp.single i 1
  have he : e+Finsupp.single i 1=m := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
  have hm' : e i + 1 = m i := by
    simpa only [Finsupp.add_apply,Finsupp.single_eq_same] using
      congrArg (fun u : Fin 4 →₀ ℕ => u i) he
  have hc : (m i:k)≠0 := by
    rw [ne_eq,CharP.cast_eq_zero_iff k 2130706433]
    exact fun e => (show m i<2130706433 by omega).not_ge (Nat.le_of_dvd (by omega) e)
  have hx : (pderiv i P).coeff e=0 := by rw [hz];rfl
  rw [coeff_pderiv,he,←Nat.cast_succ,show (e i).succ=m i by omega] at hx
  exact (mul_ne_zero (mem_support_iff.mp hm) hc) hx

private theorem factor_axis (hd : D≠0) (h : degreeOf i (D*P)<2130706433) :
    degreeOf i P<2130706433 := by
  by_cases hz : P=0
  · simp [hz]
  rw [degreeOf_mul_eq hd hz] at h;omega

theorem fixed_fraction (hd : D≠0) (hr : IsRelPrime P Q)
    (hp : degreeOf i (D*P)<2130706433) (hq : degreeOf i (D*Q)<2130706433)
    (h : pderiv i (D*P)*(D*Q)=(D*P)*pderiv i (D*Q)) :
    degreeOf i P=0 ∧ degreeOf i Q=0 := by
  have hx : pderiv i P*Q=P*pderiv i Q := by
    rw [pderiv_mul,pderiv_mul] at h
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    linear_combination h
  exact ⟨fix_axis (factor_axis hd hp) (hr.dvd_of_dvd_mul_right ⟨_,hx⟩),
    fix_axis (factor_axis hd hq) (hr.symm.dvd_of_dvd_mul_left ⟨_,hx.symm.trans (mul_comm ..)⟩)⟩

def Static (P : Form k) := degreeOf 2 P=0 ∧ degreeOf 3 P=0

omit [CharP k 2130706433] in
theorem Static.factor (h : Static P) (hp : P≠0) (hd : D∣P) : Static D := by
  obtain ⟨R,hR⟩ := hd
  have hne := hR ▸ hp
  obtain ⟨h₂,h₃⟩ := h
  rw [hR,degreeOf_mul_eq (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)] at h₂ h₃
  exact ⟨by omega,by omega⟩

structure Triple (F : Polynomial (Form k)) (A B L D : Form k) : Prop where
  content : D≠0
  leading : L≠0
  base : F.coeff 0=D*A
  middle : F.coeff 1=D*B
  top : F.coeff 2=D*L
  primitive : ∀ G : Form k, G∣A → G∣B → G∣L → IsUnit G

theorem centered {F : Polynomial (Form k)} (hn : F.coeff 2≠0)
    (hw : ∀ i : Fin 4, i=2 ∨ i=3 → ∀ j, degreeOf i (F.coeff j)<2130706433)
    (hf : ∀ i : Fin 4, i=2 ∨ i=3 →
      pderiv i (F.coeff 1)*F.coeff 2=F.coeff 1*pderiv i (F.coeff 2)) :
    ∃ A B L D U V J : Form k, Triple F A B L D ∧
      B=J*U ∧ L=J*V ∧ IsRelPrime A J ∧ IsRelPrime U V ∧ Static U ∧ Static V := by
  letI : GCDMonoid (Form k) := UniqueFactorizationMonoid.toGCDMonoid _
  obtain ⟨U,V,hU,hV,h₀⟩ := extract_gcd (F.coeff 1) (F.coeff 2)
  let E := gcd (F.coeff 1) (F.coeff 2)
  change F.coeff 1=E*U at hU
  change F.coeff 2=E*V at hV
  have hr : IsRelPrime U V := gcd_isUnit_iff_isRelPrime.mp h₀
  have hE : E≠0 := left_ne_zero_of_mul (hV ▸ hn)
  have hV₀ : V≠0 := right_ne_zero_of_mul (hV ▸ hn)
  have hs (i : Fin 4) (hi : i=2 ∨ i=3) : degreeOf i U=0 ∧ degreeOf i V=0 := by
    apply fixed_fraction hE hr
    · rw [←hU];exact hw i hi 1
    · rw [←hV];exact hw i hi 2
    rw [←hU,←hV];exact hf i hi
  obtain ⟨A,J,hA,hJ,h₁⟩ := extract_gcd (F.coeff 0) E
  let D := gcd (F.coeff 0) E
  change F.coeff 0=D*A at hA
  change E=D*J at hJ
  have hr' : IsRelPrime A J := gcd_isUnit_iff_isRelPrime.mp h₁
  obtain ⟨h₂,h₂'⟩ := hs 2 (Or.inl rfl)
  obtain ⟨h₃,h₃'⟩ := hs 3 (Or.inr rfl)
  have hD : D≠0 := left_ne_zero_of_mul (hJ ▸ hE)
  have hJ₀ : J≠0 := right_ne_zero_of_mul (hJ ▸ hE)
  refine ⟨A,J*U,J*V,D,U,V,J,⟨hD,mul_ne_zero hJ₀ hV₀,hA,
    by rw [hU,hJ,mul_assoc],by rw [hV,hJ,mul_assoc],?_⟩,rfl,rfl,hr',hr,⟨h₂,h₃⟩,⟨h₂',h₃'⟩⟩
  intro G hg hgu hgv
  have hrel : IsRelPrime G J := fun _ h h' => hr' (dvd_trans h hg) h'
  exact hr (hrel.dvd_of_dvd_mul_left hgu) (hrel.dvd_of_dvd_mul_left hgv)

end
section
open Arrow Arrow.LocalRow MvPolynomial
variable {k K : Type} [Field k] [Field K]
variable {A B L D P Q U V R J : Form k} {i : Fin 4} {m : Form k →+* K}
variable {F : Polynomial (Form k)}
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
theorem Static.pin (h : Static D) (hi : i=2 ∨ i=3) (z : k) : LocalRow.pin i z D=D := by
  have hd : degreeOf i D=0 := by rcases hi with rfl|rfl;exact h.1;exact h.2
  change LocalRow.pin i z D=RingHom.id _ D
  refine MvPolynomial.hom_congr_vars ?_ (fun j hj _ => ?_) rfl
  · ext a;simp [LocalRow.pin]
  have hj' : j≠i := by rintro rfl;exact mem_vars_iff_degreeOf_ne_zero.mp hj hd
  simp [LocalRow.pin,hj']

structure Supports (F : Polynomial (Form k)) (A B L P Q : Form k) : Prop where
  nonzero : Q≠0
  reduced : IsRelPrime P Q
  cross : F.coeff 0*Q+F.coeff 2*P=0
  common : ∀ (K : Type) [Field K] (m : Form k →+* K), Function.Injective m →
    ∀ i : Fin 4, i=2 ∨ i=3 → ∀ E : Form k, E=A ∨ E=B ∨ E=L → InPlane m i P Q E

theorem support_triple (h : Triple F A B L D)
    (hb : B=J*U) (hl : L=J*V) (hrp : IsRelPrime A J)
    (hu : Static U) (hv : Static V) : ∃ P Q : Form k, Supports F A B L P Q := by
  letI : GCDMonoid (Form k) := UniqueFactorizationMonoid.toGCDMonoid _
  obtain ⟨P,Q,hP,hQ,h₀⟩ := extract_gcd (-A) L
  let R := gcd (-A) L
  change -A=R*P at hP
  change L=R*Q at hQ
  have hR : R≠0 := left_ne_zero_of_mul (hQ ▸ h.leading)
  have hq : Q≠0 := right_ne_zero_of_mul (hQ ▸ h.leading)
  have hv₀ : V≠0 := right_ne_zero_of_mul (hl ▸ h.leading)
  have ha : A= -(R*P) := neg_eq_iff_eq_neg.mp hP
  have hrel : IsRelPrime R J := by
    intro X₀ h₁ h₂
    exact hrp (dvd_trans h₁ (dvd_neg.mp ⟨P,hP⟩)) h₂
  have hr : Static R := hv.factor hv₀ (hrel.dvd_of_dvd_mul_left (show R∣J*V by rw [←hl,hQ];exact dvd_mul_right ..))
  refine ⟨P,Q,hq,gcd_isUnit_iff_isRelPrime.mp h₀,?_,?_⟩
  · rw [h.base,h.top,ha,hQ];ring
  intro K _ m hm i hi E he
  rcases he with hE|hE|hE <;> subst E
  · refine ⟨-(m R),0,fun z => ?_⟩
    rw [ha,map_neg,map_mul,hr.pin hi,map_neg,map_mul,zero_mul,add_zero,neg_mul]
  · have ht : B*V=R*Q*U := by rw [hb,←hQ,hl];ring
    refine ⟨0,m R*m U/m V,fun z => ?_⟩
    have he := congrArg (m.comp (LocalRow.pin i z)) ht
    simp only [RingHom.comp_apply,map_mul,hv.pin hi,hr.pin hi,hu.pin hi] at he
    rw [zero_mul,zero_add,div_mul_eq_mul_div,eq_div_iff ((map_ne_zero_iff _ hm).mpr hv₀)]
    linear_combination he
  refine ⟨0,m R,fun z => ?_⟩
  rw [hQ,map_mul,hr.pin hi,map_mul,zero_mul,zero_add]

end
section
open Polynomial FormalFlow Arrow Vertical
open MvPolynomial (degreeOf weightedTotalDegree)
variable {k : Type} [Field k] [Infinite k] [CharP k 2130706433]
variable {P Q A B L D : Form k}
variable {H : MvPolynomial (Fin 4) (Polynomial k)}
set_option maxHeartbeats 1650000
set_option maxRecDepth 16500
section
theorem centered_physical (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (hh : degreeOf 3 H=2) (hprime : Prime H)
    (he : part H 2 1=0) (hc : part H 3 0=0) (ha : discQuad H≠0)
    (hp : degreeOf 2 P≤2) (hq : degreeOf 2 Q=0) (hQ : Q≠0)
    (py : degreeOf 1 P≤85) (qy : degreeOf 1 Q≤85)
    (pz : degreeOf 3 P≤359) (qz : degreeOf 3 Q≤359)
    (hvar : Aster71.Plane.Quad.Dense.Prepared P Q)
    (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (has : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (hcut : ¬StrongCut (physicalF σ P Q) (physicalG σ P Q H)) :
    ∃ A B L D U V J : Form k, Triple (physicalF σ P Q) A B L D ∧
      B=J*U ∧ L=J*V ∧ IsRelPrime A J ∧ IsRelPrime U V ∧ Static U ∧ Static V := by
  apply centered (apart_physical σ hp hq hcut).no
  · intro i hi n
    have hi' : i≠0 := by rcases hi with rfl|rfl <;> decide
    have hd := raw_across σ py qy pz qz i hi' n
    exact hd.trans_lt (by split <;> decide)
  exact Flat.physical_fixed h hw hh hprime he hc hQ hq hp hvar
    (pz.trans_lt (by decide)) (qz.trans_lt (by decide)) σ hσ has ha hcut

def StableTriple (A B L : Form k) :=
  ∀ ξ : k, ∃ U V R S : k[X], BasisPair U V ∧ BasisPair R S ∧
    ∀ E : Form k, E=A ∨ E=B ∨ E=L → ∃ E₀ : Form k, First.Sized 170 1 1 E₀ ∧ BilinearFull ξ U V R S E E₀

end
section
theorem arc_whole (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (hh : degreeOf 3 H=2) (hprime : Prime H)
    (he : part H 2 1=0) (hc : part H 3 0=0) (ha : discQuad H≠0)
    (hp : degreeOf 2 P≤2) (hq : degreeOf 2 Q=0) (hQ : Q≠0)
    (py : degreeOf 1 P≤85) (qy : degreeOf 1 Q≤85)
    (pz : degreeOf 3 P≤359) (qz : degreeOf 3 Q≤359)
    (hvar : Aster71.Plane.Quad.Dense.Prepared P Q) (hspace : Quad.Compressed P Q)
    (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (has : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (hcut : ¬StrongCut (physicalF σ P Q) (physicalG σ P Q H)) :
    ∃ A B L D : Form k, Triple (physicalF σ P Q) A B L D ∧
      First.Sized 170 359 359 A ∧ First.Sized 170 359 359 B ∧ First.Sized 170 359 359 L ∧
      StableTriple A B L ∧
      ∃ U V J : Form k, B=J*U ∧ L=J*V ∧ IsRelPrime A J ∧ IsRelPrime U V ∧ Static U ∧ Static V := by
  obtain ⟨A,B,L,D,U,V,J,ht,hb,hl,hj,huv,hu,hv⟩ :=
    centered_physical h hw hh hprime he hc ha hp hq hQ py qy pz qz hvar σ hσ has hcut
  obtain ⟨P₁,Q₁,hs⟩ := support_triple ht hb hl hj hu hv
  have ha' := arc_sized σ py qy pz qz ht.content ht.base
  have hb' := arc_sized σ py qy pz qz ht.content ht.middle
  have hl' := arc_sized σ py qy pz qz ht.content ht.top
  refine ⟨A,B,L,D,ht,ha',hb',hl',?_,U,V,J,hb,hl,hj,huv,hu,hv⟩
  let E := FractionRing (Form k)
  let K := AlgebraicClosure E
  let m := (algebraMap E K).comp (algebraMap (Form k) E)
  have hm : Function.Injective m := (algebraMap E K).injective.comp (IsFractionRing.injective ..)
  letI : CharP K 2130706433 := charP_of_injective_ringHom
    (show Function.Injective (m.comp MvPolynomial.C) from hm.comp (MvPolynomial.C_injective _ _)) _
  have hbad := apart_physical σ hp hq hcut
  obtain ⟨h₁,h₂⟩ := arc_rows hm h hw hh hprime he hc ha hp hq hQ hvar σ hσ has
    (loom_space hspace m 2 (.inl rfl)) (loom_space_map hspace σ hσ m 3 (.inr rfl)) hbad
    hs.nonzero hs.reduced hbad.no hs.cross
  intro ξ
  obtain ⟨X₁,X₂,X₃,X₄,h₃,h₄,hform⟩ := two_axes_all hm h₁ h₂ ξ
  refine ⟨X₁,X₂,X₃,X₄,h₃,h₄,fun T hT => hform T
    (hs.common K m hm 2 (.inl rfl) T hT) (hs.common K m hm 3 (.inr rfl) T hT) ?_⟩
  rcases hT with hT|hT|hT <;> subst T <;> assumption

end
end
end Aster71.Plane.QuadTaylor.Singular.Fine.Shore
end
noncomputable section
namespace Aster71.Plane.Cramer
set_option linter.all false
section
open Polynomial
abbrev Salt (k : Type) [Field k] := MvPolynomial (Fin 2) k
abbrev Frozen (k : Type) [Field k] := FractionRing (Salt k)
def incl (k : Type) [Field k] : k →+* Frozen k :=
  (algebraMap (Salt k) (Frozen k)).comp MvPolynomial.C
def polar (k : Type) [Field k] : MvPolynomial (Fin 4) k →+* (Frozen k)[X][X] :=
  MvPolynomial.eval₂Hom (C.comp (C.comp (incl k)))
    ![C «X»,«X»,C (C (algebraMap (Salt k) (Frozen k) (MvPolynomial.X 0))),
            C (C (algebraMap (Salt k) (Frozen k) (MvPolynomial.X 1)))]
end
section
open MvPolynomial Finset QuadTaylor.Euler.Simple
open scoped Classical
variable {k : Type} [Field k] {A B : Four k}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
private theorem law_coeff_formula (G:Poly k) (i:ℕ) :
    (velocity k G).coeff i = ∑ u∈G.support,
      if i=u 1 then base k (G.coeff u) * («X» 1^u 0 * («X» 2^u 2 * «X» 3^u 3)) else 0 := by
  conv_lhs => rw [G.as_sum,map_sum,Polynomial.finsetSum_coeff]
  refine sum_congr rfl fun u hu => ?_
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by intro i; simp),Fin.prod_univ_four]
  have he : velocity k (C (G.coeff u) * («X» 0 ^ u 0 * «X» 1 ^ u 1 * «X» 2 ^ u 2 * «X» 3 ^ u 3)) =
      pc (base k (G.coeff u) * («X» 1^u 0 * («X» 2^u 2 * «X» 3^u 3))) * px^(u 1) := by
    simp only [map_mul,map_pow,velocity_C,velocity_X]
    simp
    <;> ring
  rw [he,Polynomial.coeff_C_mul_X_pow]

private theorem law_visible {G:Poly k} {i:ℕ} (hn : (velocity k G).coeff i≠0) :
    ∃ u∈G.support, i=u 1 ∧ degreeOf 1 ((velocity k G).coeff i) ≤ u 0 := by
  have hG : ((G.support).filter (fun u => i=u 1)).Nonempty := by
    by_contra h
    apply hn
    rw [law_coeff_formula]
    refine sum_eq_zero (fun u hu => if_neg (fun he => h ⟨u,mem_filter.mpr ⟨hu,he⟩⟩))
  obtain ⟨u,hu,hm⟩ := exists_max_image _ (fun u => u 0) hG
  refine ⟨u,(mem_filter.mp hu).1,(mem_filter.mp hu).2,?_⟩
  rw [law_coeff_formula]
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun v hv => ?_)
  split
  · rename_i h
    refine (degreeOf_mul_le ..).trans ((Nat.add_le_add (base_degree _ _ (by decide)).le
      ((degreeOf_mul_le ..).trans (Nat.add_le_add (degreeOf_pow_le ..)
        ((degreeOf_mul_le ..).trans (Nat.add_le_add (degreeOf_pow_le ..) (degreeOf_pow_le ..)))))).trans ?_)
    simpa [degreeOf_X] using hm v (mem_filter.mpr ⟨hv,h⟩)
  simp

private theorem height_term {G : Poly k} {u : Fin 4 →₀ ℕ} (hu : u∈G.support) (N : ℕ) :
    (G.coeff u).natDegree + (u 0+u 1)*N ≤ altitude N G := by
  rw [mul_comm]
  exact Finset.le_sup (f:=fun v => (G.coeff v).natDegree+N*(v 0+v 1)) hu

private theorem height_visible {G : Poly k} {i : ℕ} (hn : (velocity k G).coeff i≠0) (N : ℕ) :
    (degreeOf 1 ((velocity k G).coeff i)+i)*N ≤ altitude N G := by
  obtain ⟨u,hu,h₀,h₁⟩ := law_visible hn
  exact (Nat.mul_le_mul_right N (Nat.add_le_add h₁ h₀.le)).trans
    ((Nat.le_add_left _ _).trans (height_term hu N))

theorem law_altitude (A : Four k) (hB : B≠0) (N : ℕ) :
    max (degreeOf 1 A) (degreeOf 1 B+1)*N ≤ altitude N (law A B) := by
  rw [max_mul_of_nonneg _ _ (Nat.zero_le N)]
  refine max_le ?_ ?_
  · by_cases ha : A=0
    · simp [ha]
    have he : (velocity k (law A B)).coeff 0 = -A := by simp [law]
    simpa only [he,degreeOf_neg,Nat.add_zero] using
      height_visible (show (velocity k (law A B)).coeff 0 ≠ 0 by simpa [he]) N
  have he : (velocity k (law A B)).coeff 1 = B := by simp [law]
  simpa only [he] using height_visible (show (velocity k (law A B)).coeff 1≠0 by rwa [he]) N

private theorem polar_of_base (p : Polynomial k) :
    polar k (base k p) = pc (p.map (incl k)) := by
  have he : (polar k).comp (base k) = Polynomial.C.comp (Polynomial.mapRingHom (incl k)) := by
    apply Polynomial.ringHom_ext
    · intro a; simp [polar,base]
    simp [polar,base]
  exact DFunLike.congr_fun he p

private def frozen_axis (k : Type) [Field k] (i : Fin 2) : Frozen k :=
  algebraMap (Salt k) (Frozen k) («X» i)

private theorem polar_coeff (G : Poly k) (i j : ℕ) :
    (polar k ((velocity k G).coeff i)).coeff j =
      ∑ u∈G.support, if i=u 1 ∧ j=u 0 then (G.coeff u).map (incl k) *
        pc (frozen_axis k 0^u 2 * frozen_axis k 1^u 3) else 0 := by
  rw [law_coeff_formula,map_sum,Polynomial.finsetSum_coeff]
  refine sum_congr rfl fun u _ => ?_
  by_cases hi : i=u 1
  · rw [if_pos hi,map_mul,polar_of_base]
    have he : polar k («X» 1 ^ u 0 * («X» 2 ^ u 2 * «X» 3 ^ u 3)) =
        pc (pc (frozen_axis k 0^u 2 * frozen_axis k 1^u 3)) * px ^ (u 0) := by
      simp [polar,frozen_axis] <;> ring
    rw [he,←mul_assoc,←map_mul,Polynomial.coeff_C_mul_X_pow]
    simp [hi]
  simp [hi]

private theorem capped_sum {ι : Type} {s : Finset ι} {f : ι → Polynomial k} {D L : ℕ}
    (hn : ∑ u∈s, f u ≠ 0)
    (h : ∀ u∈s, f u ≠ 0 → (f u).natDegree+D≤L) :
    (∑ u∈s, f u).natDegree+D≤L := by
  obtain ⟨u,hu,hn'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  apply Nat.add_le_of_le_sub ((Nat.le_add_left _ _).trans (h u hu hn'))
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro v hv
  by_cases hz : f v=0
  · simp [hz]
  exact Nat.le_sub_of_add_le (h v hv hz)

theorem polar_height (G : Poly k) (N i j : ℕ)
    (h : (polar k ((velocity k G).coeff i)).coeff j≠0) :
    ((polar k ((velocity k G).coeff i)).coeff j).natDegree+(j+i)*N≤altitude N G := by
  rw [polar_coeff] at h ⊢
  apply capped_sum h
  intro u hu hn
  split at hn
  · rename_i hij
    rw [if_pos hij,hij.1,hij.2]
    refine (Nat.add_le_add_right ?_ _).trans (height_term hu N)
    apply Polynomial.natDegree_mul_le.trans
    rw [Polynomial.natDegree_C,Nat.add_zero]
    exact Polynomial.natDegree_map_le
  contradiction

end
section
open Polynomial QuadTaylor.Euler.Simple Koala29.Contact.Syl
open MvPolynomial (degreeOf)
variable {k : Type} [Field k] {A B : Four k} {δ : ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
private theorem polar_a (A B : Four k) (N : ℕ) :
    weighted (polar k A) N (altitude N (law A B)) := by
  intro j hj
  have he : (velocity k (law A B)).coeff 0 = -A := by simp [law]
  simpa only [he,map_neg,coeff_neg,natDegree_neg,Nat.add_zero] using
    polar_height (law A B) N 0 j (by simpa [he] using hj)

private theorem polar_b (A B : Four k) (N : ℕ) :
    weighted (polar k B) N (altitude N (law A B)-N) := by
  intro j hj
  have he : (velocity k (law A B)).coeff 1 = B := by simp [law]
  apply Nat.le_sub_of_add_le
  simpa only [he,Nat.add_mul,Nat.one_mul,Nat.add_assoc] using
    polar_height (law A B) N 1 j (by rwa [he])

theorem resultant_altitude (hB : B≠0) (hδ : δ=max (degreeOf 1 A) (degreeOf 1 B+1)) (N : ℕ) :
    (resultant (polar k A) (polar k B) δ (δ-1)).natDegree + δ^2*N ≤
        (2*δ-1)*altitude N (law A B) ∧
    δ*N ≤ altitude N (law A B) := by
  have hN : δ*N ≤ altitude N (law A B) := hδ ▸ law_altitude A hB N
  refine ⟨?_,hN⟩
  obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero (show δ≠0 by omega)
  clear hδ
  subst δ
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hN
  have ha := polar_a A B N
  have hb := polar_b A B N
  rw [hd] at ha hb ⊢
  rw [show q.succ*N+d-N=q*N+d by rw [Nat.succ_mul];omega] at hb
  rw [show q.succ-1=q by omega,show 2*q.succ-1=2*q+1 by omega]
  apply (Nat.add_le_add_right (degree_resultant ha hb) _).trans
  rw [Nat.succ_eq_add_one]
  exact le_of_eq (by ring)

end
end Aster71.Plane.Cramer
end
namespace Aster71.Plane.Cramer
set_option linter.all false
open Finset
open scoped Classical
set_option maxHeartbeats 600000
def tri (n : ℕ) := n*(n+1)/2
def sq (n : ℕ) := tri n*(2*n+1)/3

def price (D B n : ℕ) :=
  let a := min B (n/2)
  let u := n-(D-B)
  let c := min B (u/2)
  (B+1)*((n+1)^2/4)+(a+1)*(n^2/4)+sq a+(2*u-1)*tri c-
    (n*tri a+(c+1)*tri (u-1)+2*sq c)

theorem tri_succ (n : ℕ) : tri (n+1)=tri n+(n+1) := by
  unfold tri
  rw [show (n+1)*(n+1+1)=n*(n+1)+(n+1)*2 by ring]
  omega

theorem tri_two (n : ℕ) : 2*tri n=n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tri_succ,mul_add,ih]; ring

theorem sum_tri (n : ℕ) : ∑ i ∈ range (n+1), i = tri n := by
  induction n with
  | zero => simp [tri]
  | succ n ih => rw [sum_range_succ,ih,tri_succ]

theorem sq_succ (n : ℕ) : sq (n+1) = sq n + (n+1)^2 := by
  unfold sq
  rw [tri_succ,show (tri n+(n+1))*(2*(n+1)+1) =
      tri n*(2*n+1)+(n+1)^2*3 by
    calc
      _ = tri n*(2*n+1)+2*tri n+(n+1)*(2*n+3) := by ring
      _ = _ := by rw [tri_two]; ring]
  omega

theorem sum_sq (n : ℕ) : ∑ i ∈ range (n+1), i^2 = sq n := by
  induction n with
  | zero => simp [sq,tri]
  | succ n ih => rw [sum_range_succ,ih,sq_succ]

theorem box_sum (D B L : ℕ) (h : B≤D) (f : ℕ → ℕ → ℕ) :
    (∑ e : Col D B L, f e.val.1.1 e.val.1.2) =
    (L+1)^2 * ∑ j ∈ range (B+1), ∑ i ∈ range (D-j+1), f i j := by
  change (∑ e ∈ (box D B L).attach, f e.val.1.1 e.val.1.2) = _
  rw [Finset.sum_attach (f:=fun e : Index => f e.1.1 e.1.2)]
  rw [box,Finset.sum_product]
  simp only [Finset.sum_const,card_product,card_range,smul_eq_mul,←pow_two,
    ←Finset.mul_sum]
  rw [Finset.sum_filter,Finset.sum_product,Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [←Finset.sum_filter]
  have he : (range (D+1)).filter (fun i => i+j ≤ D) = range (D-j+1) := by
    ext i
    simp only [mem_filter,mem_range] at hj ⊢
    omega
  rw [he]

end Aster71.Plane.Cramer
noncomputable section
namespace Aster71.Plane.Cramer
set_option linter.all false
open MvPolynomial Finset
open scoped Classical
variable {k : Type} [Field k] {D B L : ℕ}
section
set_option maxHeartbeats 1000000
abbrev total : Fin 4 → ℕ := ![1,1,0,0]

theorem total_eq (u : Fin 4 →₀ ℕ) : Finsupp.weight total u = u 0+u 1 := by
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by intro i; simp)]
  simp [total,Fin.sum_univ_succ]

theorem size_iff (F : Poly k) (D B L : ℕ) :
    (∀ u∈F.support,u 0+u 1≤D ∧ u 1≤B ∧ u 2≤L ∧ u 3≤L) ↔
    weightedTotalDegree total F ≤ D ∧ degreeOf 1 F ≤ B ∧ degreeOf 2 F ≤ L ∧ degreeOf 3 F ≤ L := by
  simp only [weightedTotalDegree,degreeOf_eq_sup,Finset.sup_le_iff,total_eq]
  constructor
  · exact fun h => ⟨fun u hu => (h u hu).1,fun u hu => (h u hu).2.1,
      fun u hu => (h u hu).2.2.1,fun u hu => (h u hu).2.2.2⟩
  · exact fun h u hu => ⟨h.1 u hu,h.2.1 u hu,h.2.2.1 u hu,h.2.2.2 u hu⟩

theorem divide_size {F G : Poly k} {δ : ℕ} (hf : F ≠ 0)
    (hδ : weightedTotalDegree total F=δ)
    (hV : degreeOf 1 F=1) (hS : degreeOf 2 F=1) (hT : degreeOf 3 F=1)
    (hp : ∀ u∈(F*G).support,u 0+u 1≤D ∧ u 1≤B ∧ u 2≤L ∧ u 3≤L) :
    ∀ u∈G.support,u 0+u 1≤D-δ ∧ u 1≤B-1 ∧ u 2≤L-1 ∧ u 3≤L-1 := by
  by_cases hg : G = 0
  · simp [hg]
  rw [size_iff] at hp ⊢
  rw [weight_mul _ hf hg,degreeOf_mul_eq hf hg,degreeOf_mul_eq hf hg,
    degreeOf_mul_eq hf hg,hδ,hV,hS,hT] at hp
  omega

theorem divide_ord {M : Type} [CommMonoidWithZero M] [IsCancelMulZero M] {p F G : M}
    (hp : Prime p) (n μ : ℕ) (hμ : ¬p^(μ+1) ∣ F) (h : p^n ∣ F*G) : p^(n-μ) ∣ G := by
  induction μ generalizing F n with
  | zero =>
    simp only [Nat.sub_zero,zero_add,pow_one] at *
    exact hp.pow_dvd_of_dvd_mul_left _ hμ h
  | succ μ ih =>
    by_cases hd : p ∣ F
    · obtain ⟨f,rfl⟩ := hd
      cases n with
      | zero => simp
      | succ n =>
        rw [pow_succ',mul_assoc,mul_dvd_mul_iff_left hp.ne_zero] at h
        rw [pow_succ',mul_dvd_mul_iff_left hp.ne_zero] at hμ
        rw [Nat.succ_sub_succ_eq_sub]
        exact ih _ hμ h
    · exact dvd_trans (pow_dvd_pow p (Nat.sub_le n _)) (hp.pow_dvd_of_dvd_mul_left _ hd h)

theorem divide_tube (α r : k) {F G : Poly k} (n μ : ℕ)
    (hμ : ¬C (Polynomial.X-Polynomial.C α)^(μ+1) ∣ tube α r F)
    (h : C (Polynomial.X-Polynomial.C α)^n ∣ tube α r (F*G)) :
    C (Polynomial.X-Polynomial.C α)^(n-μ) ∣ tube α r G := by
  rw [map_mul] at h
  exact divide_ord ((prime_C_iff _).mpr (Polynomial.prime_X_sub_C α)) n μ hμ h

theorem divide_height {F G : Poly k} (N R : ℕ) (hf : F ≠ 0)
    (h : altitude N (F*G) ≤ R) : altitude N G ≤ R-altitude N F := by
  by_cases hg : G = 0
  · simp [hg,altitude]
  rw [altitude_mul hf hg] at h
  omega

theorem altitude_pack (f : Col D B L → Polynomial k) (N R : ℕ) (hr : N*D ≤ R) :
    altitude N (pack f) ≤ R ↔ ∀ e, (f e).natDegree + N*(e.val.1.1+e.val.1.2) ≤ R := by
  rw [altitude,Finset.sup_le_iff]
  constructor
  · intro h e
    by_cases he : f e = 0
    · rw [he,Polynomial.natDegree_zero,zero_add]
      exact le_trans (Nat.mul_le_mul_left N (mem_box.mp e.property).1) hr
    have hm : key e ∈ (pack f).support := mem_support_iff.mpr (by rwa [pack_coeff])
    have he' := h (key e) hm
    rw [pack_coeff] at he'
    change (f e).natDegree + N*((indexOf (key e)).1.1+(indexOf (key e)).1.2) ≤ R at he'
    rwa [indexOf_key] at he'
  · intro h u hu
    have ht : indexOf u ∈ box D B L := mem_box.mpr (pack_support f u hu)
    have he := h ⟨indexOf u,ht⟩
    rw [← pack_coeff f,key_indexOf] at he
    exact he

end
section
open Module
variable {κ : Type}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
set_option maxHeartbeats 1000000
theorem sections (I : Finset κ) (site value : κ → k) (hs : Set.InjOn site ↑I)
    (D B L N n R : ℕ) (q : κ → ℕ) (hq : ∀ i∈I, q i ≤ n)
    (hr : N*D + I.card*n ≤ R) :
    ∃ U : Submodule k (Col D B L → Polynomial k), Module.Finite k U ∧
      (∀ f, f ∈ U ↔ (∀ e, (f e).natDegree + N*(e.val.1.1+e.val.1.2) ≤ R) ∧
        ∀ i∈I, C (px-pc (site i))^(q i) ∣ tube (site i) (value i) (pack f)) ∧
      finrank k U + N * (∑ e:Col D B L,(e.val.1.1 + e.val.1.2)) +
      (∑ i∈I, ∑ e:Col D B L,(q i - wt B e.val)) = Fintype.card (Col D B L) * (R+1) := by
  choose T hT using fun i : κ => change D B L (site i) (value i)
  obtain ⟨U,hfin,hmem,hcard⟩ := dim_crt I site hs
    (fun e : Col D B L => N*(e.val.1.1+e.val.1.2))
    (fun i e => q i - wt B e.val) T n R
    (fun i hi e => le_trans (Nat.sub_le _ _) (hq i hi))
    (fun e => le_trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left N (mem_box.mp e.property).1) _) hr)
  refine ⟨U,hfin,?_,?_⟩
  · intro f
    simp only [hmem,hT]
  · simpa only [Finset.mul_sum] using hcard

private theorem via_image {M M' V : Type} [AddCommGroup M] [AddCommGroup M']
    [AddCommGroup V] [Module k M] [Module k M'] [Module k V]
    {U : Submodule k M} {U' : Submodule k M'} [Module.Finite k U']
    (E : U →ₗ[k] V) (J : M' →ₗ[k] M)
    (h : ∀ f:U, E f = 0 → ∃ g∈U', J g = f.val) :
    finrank k (LinearMap.ker E) ≤ finrank k U' := by
  let W := J.comp U'.subtype
  let T := U.subtype.comp (LinearMap.ker E).subtype
  have hi : Function.Injective T := Subtype.val_injective.comp Subtype.val_injective
  have he : LinearMap.range T ≤ LinearMap.range W := by
    rintro _ ⟨f,rfl⟩
    obtain ⟨g,hg,e⟩ := h f.val (LinearMap.mem_ker.mp f.property)
    exact ⟨⟨g,hg⟩,e⟩
  exact (LinearMap.finrank_range_of_inj hi).symm.le.trans
    ((Submodule.finrank_mono he).trans (LinearMap.finrank_range_le W))

theorem kernel_le {V : Type} [AddCommGroup V] [Module k V]
    {I : Finset κ} {site value : κ→k} {μ : κ→ℕ}
    {δ N R n : ℕ} {F : Poly k}
    (hd:δ≤D) (hb:1≤B) (hl:1≤L) (hf:F≠0)
    (hδ : weightedTotalDegree total F=δ)
    (hV : degreeOf 1 F=1) (hS : degreeOf 2 F=1) (hT : degreeOf 3 F=1)
    (hμ : ∀ i∈I, ¬C (px-pc (site i))^(μ i+1) ∣ tube (site i) (value i) F)
    (hr : N*D+altitude N F ≤ R)
    {U : Submodule k (Col D B L→Polynomial k)}
    {U' : Submodule k (Col (D-δ) (B-1) (L-1)→Polynomial k)} [Module.Finite k U']
    (hu : ∀ f∈U, (∀ e, (f e).natDegree + N*(e.val.1.1+e.val.1.2) ≤ R) ∧
          ∀ i∈I,C (px-pc (site i))^n ∣ tube (site i) (value i) (pack f))
    (hu' : ∀ f, f ∈ U' ↔ (∀ e,(f e).natDegree + N*(e.val.1.1+e.val.1.2) ≤ R-altitude N F) ∧
          ∀ i∈I,C (px-pc (site i))^(n-μ i) ∣ tube (site i) (value i) (pack f))
    (E : U →ₗ[k] V) (hv : ∀ f:U, E f = 0 → F ∣ pack f.val) :
    finrank k (LinearMap.ker E) ≤ finrank k U' := by
  have hw := (size_iff F δ 1 1).mpr ⟨hδ.le,hV.le,hS.le,hT.le⟩
  obtain ⟨H,_,hH⟩ := mul_pack F δ D B L hd hb hl hf hw
  apply via_image E (H.restrictScalars k)
  intro f he
  obtain ⟨G,hg⟩ := hv f he
  have hs := pack_support f.val
  rw [hg] at hs
  have eq := unpack_eq G (divide_size hf hδ hV hS hT hs)
  refine ⟨fun e => G.coeff (key e),?_,?_⟩
  · have hh := hu f.val f.property
    apply (hu' _).mpr
    constructor
    · have hx := (altitude_pack f.val N R (by omega)).mpr hh.1
      rw [hg] at hx
      rw [← altitude_pack,eq]
      · exact divide_height _ _ hf hx
      · exact (Nat.mul_le_mul_left N (Nat.sub_le _ _)).trans (by omega)
    · intro i hi
      rw [eq]
      apply divide_tube _ _ _ _ (hμ i hi)
      rw [← hg]
      exact hh.2 i hi
  · apply pack_inj
    change pack (H _) = pack f.val
    rw [hH,eq,hg]

end
section
set_option maxHeartbeats 1000000
def cells (D B L : ℕ) := (L+1)^2*((B+1)*(D+1)-tri B)
def degrees (D B L : ℕ) := (L+1)^2*((B+1)*tri D+sq B-B*tri B)
def toll (D B L n : ℕ) := (L+1)^2*price D B n

def Residual {κ : Type} (I : Finset κ) (μ : κ→ℕ) (H δ : ℕ) : Prop :=
  ∀ D B L n q : ℕ, δ≤D → 1≤B → 1≤L → B-1≤D-δ → B≤D →
    0<q → δ*q≤49500 → D+B*δ≤δ*q → L+B≤q →
    H * cells (D-δ) (B-1) (L-1) +
      132162 * degrees (D-δ) (B-1) (L-1) +
      n*178305 * (cells D B L - cells (D-δ) (B-1) (L-1)) +
      (∑ i∈I, toll (D-δ) (B-1) (L-1) (n-μ i)) ≤
      132162 * degrees D B L + I.card * toll D B L n

end
section
open Module
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
set_option maxHeartbeats 1000000
private theorem arithmetic {C K u v W «Z» P Q R H r t : ℕ} (hc : r+K ≤ C)
    (hh : H ≤ R) (ht : t ≤ R)
    (hu : u+W+P=C*(R+1)) (hv : v+«Z»+Q=K*(R-H+1))
    (he : u ≤ r*(R+1-t)+v) :
    H*K+«Z»+t*(C-K)+Q ≤ W+P := by
  have hmul := Nat.mul_le_mul_right (R+1-t) (show r ≤ C-K by omega)
  have h₁ := congrArg (fun x => (C-K)*x) (show R+1-t+t=R+1 by omega)
  have h₂ := congrArg (fun x => K*x) (show R-H+1+H=R+1 by omega)
  have h₃ := congrArg (fun x => x*(R+1)) (show C-K+K=C by omega)
  rw [mul_add _ _ t,mul_comm _ t] at h₁
  rw [mul_add _ _ H,mul_comm _ H] at h₂
  rw [add_mul] at h₃
  omega

theorem charge {ι κ : Type} (Γ : Finset ι) (g : ι→Polynomial k) (S T : ι→k)
    (F : Poly k) (δ D B L : ℕ) (I : Finset κ) (site value : κ→k) (μ : κ→ℕ)
    (N A n : ℕ) (hd : δ≤D) (hb : 1≤B) (hl : 1≤L) (hf : F≠0)
    (hδ : weightedTotalDegree total F=δ)
    (hV : degreeOf 1 F=1) (hS : degreeOf 2 F=1) (hT : degreeOf 3 F=1)
    (hμ : ∀ i∈I, ¬C (px-pc (site i))^(μ i+1) ∣ tube (site i) (value i) F)
    (hs : Set.InjOn site ↑I) (hdeg : ∀ z∈Γ,(g z).natDegree ≤ N)
    (hit : ∀ z∈Γ, A ≤ (I.filter fun i => (g z).eval (site i)=value i).card)
    (hv : ∀ z∈Γ,eval ![g z,(g z).derivative,pc (S z),pc (T z)] F=0)
    (hvan : ∀ G : Poly k, (∀ u∈G.support,u 0+u 1≤D ∧ u 1≤B ∧ u 2≤L ∧ u 3≤L) →
      (∀ z∈Γ,eval ![g z,(g z).derivative,pc (S z),pc (T z)] G=0) → F ∣ G) :
    altitude N F * Fintype.card (Col (D-δ) (B-1) (L-1)) +
      N * (∑ e : Col (D-δ) (B-1) (L-1), (e.val.1.1 + e.val.1.2)) +
      n*A * (Fintype.card (Col D B L)-Fintype.card (Col (D-δ) (B-1) (L-1))) +
      (∑ i∈I,∑ e : Col (D-δ) (B-1) (L-1), (n-μ i-wt (B-1) e.val)) ≤
      N * (∑ e : Col D B L, (e.val.1.1 + e.val.1.2)) +
      I.card * (∑ e : Col D B L, (n-wt B e.val)) := by
  let R := N*D+altitude N F+I.card*n+n*A
  have hD : N*(D-δ) ≤ N*D := Nat.mul_le_mul_left N (Nat.sub_le D δ)
  obtain ⟨U,hU,hu,du⟩ := sections I site value hs D B L N n R (fun _ => n)
    (fun _ _ => le_rfl) (by unfold R; omega)
  obtain ⟨U',hU',hu',du'⟩ := sections I site value hs (D-δ) (B-1) (L-1) N n
    (R-altitude N F) (fun i => n-μ i)
    (fun _ _ => Nat.sub_le _ _) (by unfold R; omega)
  letI : Module.Finite k U := hU
  letI : Module.Finite k U' := hU'
  have hw := (size_iff F δ 1 1).mpr ⟨hδ.le,hV.le,hS.le,hT.le⟩
  obtain ⟨Δ,hΔ,hc,hdet⟩ := rows_pick Γ g S T F δ D B L hd hb hl hf hw hv
  obtain ⟨E,hE,himage⟩ := image_le Δ g S T I site value D B L N A n R hs
    (fun z hz => hdeg z (hΔ hz)) (fun z hz => hit z (hΔ hz))
    (by unfold R; omega) U (fun f => (hu f).mp)
  have hker := kernel_le hd hb hl hf hδ hV hS hT hμ (show N*D+altitude N F ≤ R by
    unfold R; omega) (fun f => (hu f).mp) hu' E (by
      intro f he
      apply hvan _ (pack_support _)
      apply hdet
      intro z hz
      exact (hE f ⟨z,hz⟩).symm.trans (congrFun he ⟨z,hz⟩))
  rw [Finset.sum_const,smul_eq_mul] at du
  apply arithmetic hc (by unfold R; omega) (by unfold R; omega) du du'
  rw [← LinearMap.finrank_range_add_finrank_ker E]
  exact Nat.add_le_add himage hker

end
end Aster71.Plane.Cramer
end
namespace Aster71.Plane.Cramer
set_option linter.all false
open Finset
open scoped Classical
section
set_option maxHeartbeats 600000
private theorem tri_prev (n : ℕ) : tri (n-1)+n=tri n := by
  cases n with
  | zero => rfl
  | succ n => rw [Nat.succ_sub_one,tri_succ]

private theorem even_next (n : ℕ) : (n+1)^2/4 = n + ((n-2)+1)^2/4 := by
  rcases n with _ | (_ | n)
  · rfl
  · rfl
  rw [show n+1+1=n+2 by omega,Nat.add_sub_cancel,show (n+2+1)^2 = 4*(n+2)+(n+1)^2 by ring]
  omega

private theorem decomposition (n : ℕ) : tri n = (n+1)^2/4 + n^2/4 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tri_succ,ih,even_next (n+1)]
    have h₀ : ((n+1-2)+1)^2/4 = n^2/4 := by
      cases n with
      | zero => rfl
      | succ n => rw [show n+1+1-2+1 = n+1 by omega]
    rw [h₀]; omega

private theorem sumBase17 (n q : ℕ) :
    (∑ i ∈ range (q+1), (n-i)) + tri (n-q-1) = tri n := by
  induction q with
  | zero =>
    simpa [Nat.add_comm] using tri_prev n
  | succ q ih =>
    rw [sum_range_succ]
    have h := tri_prev (n-q-1)
    rw [show n-(q+1)-1 = n-q-1-1 by omega,show n-(q+1)=n-q-1 by omega]
    omega

theorem cost_row (n q m : ℕ) :
    (∑ i ∈ range (q+m+1), (n-(i+min i m))) + tri ((n-q)-2*m-1) =
      (n+1)^2/4 + (n-2*m)^2/4 := by
  induction m generalizing n with
  | zero =>
    simpa using (sumBase17 n q).trans (decomposition n)
  | succ m ih =>
    have hh := ih (n-2)
    rw [show q+m.succ+1 = (q+m+1)+1 by omega,Finset.sum_range_succ']
    rw [show n-q-2*m.succ-1=n-2-q-2*m-1 by omega,
      show n-2*m.succ=n-2-2*m by omega,even_next n]
    have hu (i : ℕ) : n-(i+1+min (i+1) m.succ) = n-2-(i+min i m) := by omega
    simp only [hu,zero_add,_root_.min_zero,_root_.zero_min,Nat.sub_zero]
    omega

private theorem clip (n B : ℕ) (f : ℕ → ℕ) (hf : f 0=0) :
    ∑ i ∈ range (B+1), f (n-2*i) =
      ∑ i ∈ range (min B (n/2)+1), f (n-2*i) := by
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro i hi h
  rw [mem_range] at hi
  rw [mem_range] at h
  rw [Nat.sub_eq_zero_of_le (by omega : n ≤ 2*i),hf]

theorem cost_sq (n B : ℕ) :
    let a := min B (n/2)
    (∑ i ∈ range (B+1), (n-2*i)^2/4) + n*tri a = (a+1)*(n^2/4)+sq a := by
  intro a
  rw [clip n B (fun t => t^2/4) rfl,← sum_tri a,Finset.mul_sum,←sum_add_distrib,
    ← sum_sq a,show (a+1)*(n^2/4) = ∑ _ ∈ range (a+1), n^2/4 by simp,←sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hu : 2*i ≤ n := by unfold a at hi; rw [mem_range] at hi; omega
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hu
  rw [Nat.add_sub_cancel_left,show (2*i+x)^2 = 4*(i*i+x*i)+x^2 by ring]
  rw [show (2*i+x)*i=2*(i*i)+x*i by ring,pow_two i]
  omega

private theorem tail_id (n i : ℕ) (hi : 2*i ≤ n) :
    tri (n-2*i-1)+(2*n-1)*i = tri (n-1)+2*i^2 := by
  by_cases hz : n=0
  · have he : i=0 := by omega
    subst n i; rfl
  have hh : (2*n-1)*i+i = 2*n*i := by
    rw [← Nat.succ_mul, show (2*n-1).succ=2*n by omega]
  have h := tri_two (n-2*i)
  let x := n-2*i
  have h₂ : 2*tri (n-1) + (2*i+4*i^2) = 2*tri (x-1) + 2*(2*n*i) := by
    have ht := tri_prev n
    have ha := tri_prev x
    have hs := tri_two n
    have hu : n*(n+1)+4*i^2 = x*(x+1) + 2*(2*n*i)+2*i := by
      rw [show n=x+2*i by unfold x;omega];ring
    change 2*tri x = x*(x+1) at h
    have hv : n=x+2*i := by unfold x;omega
    omega
  change tri (x-1)+(2*n-1)*i = tri (n-1)+2*i^2
  omega

theorem cost_tri (u B : ℕ) :
    let c := min B (u/2)
    (∑ i ∈ range (B+1), tri (u-2*i-1)) + (2*u-1)*tri c =
      (c+1)*tri (u-1)+2*sq c := by
  intro c
  rw [clip u B (fun t => tri (t-1)) rfl,←sum_tri c,Finset.mul_sum,←sum_add_distrib,
    ←sum_sq c,Finset.mul_sum,show (c+1)*tri (u-1) = ∑ _ ∈ range (c+1), tri (u-1) by simp,←sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => tail_id u i ?_
  unfold c at hi
  rw [mem_range] at hi
  omega

end
section
set_option maxHeartbeats 650000
theorem card_formula (D B L : ℕ) (h : B≤D) :
    Fintype.card (Col D B L) = (L+1)^2*((B+1)*(D+1)-tri B) := by
  have hb := box_sum D B L h (fun _ _ => 1)
  simp only [sum_const,card_univ,card_range,smul_eq_mul,mul_one] at hb
  rw [hb]
  congr 1
  have he : (∑ j ∈ range (B+1), (D-j+1)) + tri B = (B+1)*(D+1) := by
    rw [←sum_tri B,←sum_add_distrib]
    calc
      _ = ∑ _ ∈ range (B+1), (D+1) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        omega
      _ = _ := by simp
  omega

private theorem weight_aux (D j : ℕ) (hj : j ≤ D) :
    (∑ i ∈ range (D-j+1), (i+j)) + tri j = tri D + j := by
  rw [sum_add_distrib,sum_tri,sum_const,card_range,smul_eq_mul]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
  rw [mul_add,mul_add,tri_two,tri_two,mul_add 2 (tri D),tri_two]
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_sub_cancel_left]
  ring

private theorem weight_rows (D B : ℕ) (h : B≤D) :
    (∑ j ∈ range (B+1), ∑ i ∈ range (D-j+1), (i+j)) + B*tri B =
      (B+1)*tri D + sq B := by
  induction B with
  | zero => simp [sum_tri,sq,tri]
  | succ B ih =>
    specialize ih (by omega)
    have he := weight_aux D (B+1) h
    rw [sum_range_succ,tri_succ,sq_succ]
    rw [tri_succ] at he
    have hl : (B+1)*(tri B+(B+1)) = B*tri B+tri B+(B+1)^2 := by ring
    have hr : (B+1+1)*tri D = (B+1)*tri D+tri D := by ring
    rw [hl,hr]
    omega

theorem weight_formula (D B L : ℕ) (h : B≤D) :
    (∑ e : Col D B L, (e.val.1.1+e.val.1.2)) =
    (L+1)^2*((B+1)*tri D+sq B-B*tri B) := by
  rw [box_sum D B L h (fun i j => i+j)]
  congr 1
  have hh := weight_rows D B h
  omega

private theorem price_rows (D B n : ℕ) (h : B≤D) :
    (∑ j ∈ range (B+1), ∑ i ∈ range (D-j+1), (n-(i+min i (B-j)))) = price D B n := by
  let q := D-B
  let u := n-q
  let a := min B (n/2)
  let c := min B (u/2)
  let f := fun m => ∑ i ∈ range (q+m+1), (n-(i+min i m))
  have hr : (∑ j ∈ range (B+1), ∑ i ∈ range (D-j+1), (n-(i+min i (B-j)))) =
      ∑ m ∈ range (B+1), f m := by
    rw [←Finset.sum_range_reflect f (B+1)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    unfold f
    rw [Nat.add_sub_cancel,show q+(B-j)+1=D-j+1 by unfold q;omega]
  rw [hr]
  have hh : (∑ m ∈ range (B+1), f m) + (∑ m ∈ range (B+1), tri (u-2*m-1)) =
      (B+1)*((n+1)^2/4) + ∑ m ∈ range (B+1), (n-2*m)^2/4 := by
    rw [show (B+1)*((n+1)^2/4) = ∑ _ ∈ range (B+1), (n+1)^2/4 by simp,
      ←sum_add_distrib,←sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => cost_row n q m
  have hs := cost_sq n B
  have ht := cost_tri u B
  change _ = (B+1)*((n+1)^2/4)+(a+1)*(n^2/4)+sq a+(2*u-1)*tri c-
    (n*tri a+(c+1)*tri (u-1)+2*sq c)
  dsimp only at hs ht
  unfold a c
  omega

theorem price_formula (D B L n : ℕ) (h : B≤D) :
    (∑ e : Col D B L, (n-wt B e.val)) = (L+1)^2*price D B n := by
  unfold wt
  rw [box_sum D B L h (fun i j => n-(i+min i (B-j))),price_rows D B n h]

end
end Aster71.Plane.Cramer
noncomputable section
namespace Aster71.Plane.Cramer
set_option linter.all false
open MvPolynomial Finset
open scoped Classical
variable {k : Type} [Field k] {D B L : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
set_option maxHeartbeats 1000000
theorem residual {ι κ : Type} (Γ : Finset ι) (g : ι→Polynomial k) (S T : ι→k)
    (F : Poly k) (δ : ℕ) (I : Finset κ) (site value : κ→k) (μ : κ→ℕ)
    (hf : F≠0)
    (hδ : weightedTotalDegree total F=δ)
    (hV : degreeOf 1 F=1) (hS : degreeOf 2 F=1) (hT : degreeOf 3 F=1)
    (hμ : ∀ i∈I, ¬C (px-pc (site i))^(μ i+1) ∣ tube (site i) (value i) F)
    (hs : Set.InjOn site ↑I) (hdeg : ∀ z∈Γ,(g z).natDegree ≤ 132162)
    (hit : ∀ z∈Γ, 178305 ≤ (I.filter fun i => (g z).eval (site i)=value i).card)
    (hv : ∀ z∈Γ,eval ![g z,(g z).derivative,pc (S z),pc (T z)] F=0)
    (hvan : ∀ D B L q : ℕ, 0<q → δ*q≤49500 → D+B*δ≤δ*q → L+B≤q →
      ∀ G : Poly k, (∀ u∈G.support,u 0+u 1≤D ∧ u 1≤B ∧ u 2≤L ∧ u 3≤L) →
      (∀ z∈Γ,eval ![g z,(g z).derivative,pc (S z),pc (T z)] G=0) → F ∣ G) : Residual I μ (altitude 132162 F) δ := by
  intro D B L n q hd hb hl h₁ h₂ hq hq' hy hs'
  have he := charge Γ g S T F δ D B L I site value μ 132162 178305 n hd hb hl hf
    hδ hV hS hT hμ hs hdeg hit hv (hvan D B L q hq hq' hy hs')
  simp only [card_formula D B L h₂,card_formula _ _ (L-1) h₁,weight_formula D B L h₂,
    weight_formula _ _ (L-1) h₁,price_formula D B L _ h₂,price_formula _ _ (L-1) _ h₁] at he
  exact he

end Aster71.Plane.Cramer
end
namespace Aster71.Plane.Cramer
section
def contact (D B c d n u : ℕ) : ℕ :=
  c*(u^2-u-1) + d*price D B (n-u)

end
section
open Finset
private theorem price_as_sum (D B n : ℕ) (h : B ≤ D) :
    price D B n = (∑ e : Col D B 0, (n-wt B e.val)) := by
  simpa using (price_formula D B 0 n h).symm


private theorem reverse_price_convex (D B n u : ℕ) (h : B ≤ D) :
    2*price D B (n-(u+1)) ≤ price D B (n-u) + price D B (n-(u+2)) := by
  simp_rw [price_as_sum D B _ h]
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  omega

private theorem quadratic_convex (u : ℕ) :
    2*((u+1)^2-(u+1)-1) ≤ (u^2-u-1)+((u+2)^2-(u+2)-1) := by
  obtain rfl | rfl | hu : u = 0 ∨ u = 1 ∨ 2 ≤ u := by omega
  · decide
  · decide
  have hq (a : ℕ) : (a+2)^2-(a+2)-1 = a^2+3*a+1 := by
    rw [show (a+2)^2 = (a^2+3*a+1)+(a+2)+1 by ring]
    omega
  let m := u-2
  rw [show u = m+2 by dsimp [m]; omega,show m+2+1 = (m+1)+2 by omega]
  simp only [hq]
  nlinarith

theorem contact_convex (D B c d n u : ℕ) (h : B ≤ D) :
    2*contact D B c d n (u+1) ≤ contact D B c d n u + contact D B c d n (u+2) := by
  let G (a : ℕ) := a^2-a-1
  let P (a : ℕ) := price D B (n-a)
  change 2*(c*G (u+1)+d*P (u+1)) ≤ (c*G u+d*P u)+(c*G (u+2)+d*P (u+2))
  calc
    _ = c*(2*G (u+1))+d*(2*P (u+1)) := by ring
    _ ≤ c*(G u+G (u+2))+d*(P u+P (u+2)) :=
      Nat.add_le_add (Nat.mul_le_mul_left c (quadratic_convex u))
        (Nat.mul_le_mul_left d (reverse_price_convex D B n u h))
    _ = _ := by ring

private theorem local_min_of_convex (f : ℕ → ℕ) (hc : ∀ j, 2*f (j+1) ≤ f j+f (j+2))
    {u : ℕ} (hu : 1 ≤ u) (h₁ : f u ≤ f (u-1)) (h₂ : f u ≤ f (u+1)) :
    ∀ v, f u ≤ f v := by
  have hm : Monotone (fun j : ℕ => (f (j+1) : ℤ)-f j) := by
    apply monotone_nat_of_le_succ
    intro j
    have h := hc j
    rw [show j+1+1 = j+2 by omega]
    omega
  have hright (k : ℕ) : f u ≤ f (u+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      apply ih.trans
      have h := hm (show u ≤ u+k by omega)
      dsimp only at h
      change f (u+k) ≤ f (u+(k+1))
      rw [← Nat.add_assoc]
      omega
  have hleft (k : ℕ) (hk : k ≤ u) : f u ≤ f (u-k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      apply (ih (by omega)).trans
      have h := hm (show u-(k+1) ≤ u-1 by omega)
      dsimp only at h
      rw [show u-(k+1)+1 = u-k by omega,show u-1+1 = u by omega] at h
      omega
  intro v
  by_cases hv : u ≤ v
  · simpa only [show u+(v-u) = v by omega] using hright (v-u)
  · simpa only [show u-(u-v) = v by omega] using hleft (u-v) (by omega)

theorem contact_min (D B c d n u : ℕ) (h : B ≤ D) (hu : 1 ≤ u)
    (h₁ : contact D B c d n u ≤ contact D B c d n (u-1))
    (h₂ : contact D B c d n u ≤ contact D B c d n (u+1)) :
    ∀ v, contact D B c d n u ≤ contact D B c d n v :=
  local_min_of_convex _ (fun j => contact_convex D B c d n j h) hu h₁ h₂

end
end Aster71.Plane.Cramer
noncomputable section
namespace Aster71.Plane.Cramer
set_option linter.all false
open MvPolynomial Finset
open scoped Classical
variable {k : Type} [Field k] {D B L : ℕ}
set_option maxHeartbeats 1000000
section
set_option maxRecDepth 12000

def Pays (δ D B L n u : ℕ) : Prop :=
  let K := cells (D-δ) (B-1) (L-1)
  let m := 2*δ-1
  let e := contact (D-δ) (B-1) (4*K) (5*m*(L-1+1)^2) n
  1≤u ∧ e u ≤ e (u-1) ∧ e u ≤ e (u+1) ∧
    5*m*(132162*degrees D B L) + 262144*(5*m*toll D B L n - e u) <
    (4*(δ^2*132162)+m*(δ*132162))*K +
      5*m*(132162*degrees (D-δ) (B-1) (L-1)+n*178305*(cells D B L-K))

private instance (δ D B L n u : ℕ) : Decidable (Pays δ D B L n u) := by
  unfold Pays
  infer_instance

private def check (δ u : ℕ) : Bool :=
  let q := 49500/δ
  let L := q-237
  let P := δ≤645 ∧ 1≤L ∧ 236≤645-δ ∧ 0<q ∧ δ*q≤49500 ∧ 645+237*δ≤δ*q ∧
    L+237≤q ∧ Pays δ 645 237 L 432 u
  decide P

private def checks : List ℕ → ℕ → Bool
  | [], _ => true
  | u::l, d => check d u && checks l (d+1)

private theorem covers (l : List ℕ) (a d : ℕ) (ha : a≤d) (hb : d<a+l.length)
    (h : checks l a = true) : ∃ u, check d u = true := by
  induction l generalizing a with
  | nil => simp at hb; omega
  | cons u l ih =>
    rw [checks,Bool.and_eq_true] at h
    by_cases he : a=d
    · exact ⟨u,he ▸ h.1⟩
    · rw [List.length_cons] at hb
      exact ih (a+1) (by omega) (by omega) h.2

private def tags : List ℕ := [11,11,12,13,13,14,15,16,16,17,18,19,19,20,21,21,22,23,24,24,25,26,27,27,28,29,29,30,31,32,32,33,34,35,35,36,37,37,38,39,40,40,41,42,42,43,44,45,45,46,47,47,48,49,50,50,51,52,52,53,54,55,55,56,57,57,58,59,59,60,61,62,62,63,64,64,65,66,66,67,68,69,69,70,71,71,72,73,74,74,75,76,76,77,78,78,79,80,80,81,82,83,83,84,85,85,86,87,87,88,89,89,90,91,92,92,93,94,94,95,96,96,97,98,98,99,100,100,101,102,102,103,104,105,105,106,107,107,108,109,109,110,111,111,112,113,113,114,115,116,116,117,118,118,119,120,120,121,122]

private theorem checked : checks tags 14 = true := by decide +kernel

theorem certificate {δ : ℕ} (hd : 14≤δ) (hd' : δ≤172) :
    ∃ q L u, δ≤645 ∧ 1≤L ∧ 236≤645-δ ∧ 0<q ∧ δ*q≤49500 ∧ 645+237*δ≤δ*q ∧
      L+237≤q ∧ Pays δ 645 237 L 432 u := by
  obtain ⟨u,hu⟩ := covers tags 14 δ hd (by
    rw [show tags.length=159 by decide +kernel]
    omega) checked
  refine ⟨49500/δ,49500/δ-237,u,?_⟩
  unfold check at hu
  exact @of_decide_eq_true _ _ hu

end
section
private theorem contradiction_of_cost {m K H r R h M e «Z» «X» P W F : ℕ}
    (hm : M≤262144) (hr : R+r ≤ m*H) (hh : h≤H)
    (he : M*e ≤ 4*K*r + 5*m*P)
    (hc : H*K+«Z»+«X»+P ≤ W+M*F)
    (hp : 5*m*W + 262144*(5*m*F-e) < (4*R+m*h)*K+5*m*(«Z»+«X»)) : False := by
  have ht : M*(5*m*F) ≤ M*e + 262144*(5*m*F-e) := by
    calc
      _ ≤ M*(e+(5*m*F-e)) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by rw [mul_add]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hm) _
  have hs : (4*R+m*h)*K+4*K*r ≤ 5*m*(H*K) := by
    calc
      _ = (4*(R+r)+m*h)*K := by ring
      _ ≤ (4*(m*H)+m*H)*K := Nat.mul_le_mul_right _
        (Nat.add_le_add (Nat.mul_le_mul_left 4 hr) (Nat.mul_le_mul_left m hh))
      _ = _ := by ring
  have hpay : 5*m*(H*K) + 5*m*(«Z»+«X») + 5*m*P ≤ 5*m*W + M*(5*m*F) := by
    calc
      _ = 5*m*(H*K+«Z»+«X»+P) := by ring
      _ ≤ 5*m*(W+M*F) := Nat.mul_le_mul_left _ hc
      _ = _ := by ring
  omega

private theorem pays_exclude {κ : Type} {I : Finset κ} {μ : κ→ℕ} {H δ D B L n q u : ℕ}
    (hN : I.card≤262144) (hres : Residual I μ H δ)
    (hR : δ^2*132162+(∑i∈I,(μ i^2-μ i-1)) ≤ (2*δ-1)*H) (hH : δ*132162≤H)
    (hd : δ≤D) (hb : 1≤B) (hl : 1≤L) (hw : B-1≤D-δ) (hbd : B≤D)
    (hq : 0<q) (hq' : δ*q≤49500) (hy : D+B*δ≤δ*q) (ht : L+B≤q)
    (hp : Pays δ D B L n u) : False := by
  obtain ⟨hu,h₁,h₂,hcost⟩ := hp
  have hc := hres D B L n q hd hb hl hw hbd hq hq' hy ht
  apply contradiction_of_cost hN hR hH _ hc hcost
  have hmin := contact_min _ _ _ _ n u hw hu h₁ h₂
  have hi := Finset.sum_le_sum (s:=I) fun i _ => hmin (μ i)
  rw [sum_const,smul_eq_mul] at hi
  refine hi.trans_eq ?_
  simp only [contact,toll,sum_add_distrib,← Finset.mul_sum,mul_assoc]

theorem residual_exclude {κ : Type} {I : Finset κ} {μ : κ→ℕ} {H δ : ℕ}
    (hN : I.card≤262144) (hδ₁ : 14≤δ) (hδ₂ : δ≤172) (hres : Residual I μ H δ)
    (hR : δ^2*132162+(∑i∈I,(μ i^2-μ i-1)) ≤ (2*δ-1)*H) (hH : δ*132162≤H) : False := by
  obtain ⟨q,L,u,hd,hl,hw,hq,hq',hy,ht,hp⟩ := certificate hδ₁ hδ₂
  exact pays_exclude hN hres hR hH hd (by decide : 1≤237) hl hw (by decide) hq hq' hy ht hp

end
end Aster71.Plane.Cramer
end
noncomputable section
namespace Aster71.Plane.Cramer.Sieve
set_option linter.all false
open MvPolynomial Finset Module
open scoped Classical
variable {k ι κ : Type} [Field k] {D B L e : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
theorem sieve_pack (F:Poly k) (δ D B L:ℕ)
    (hd:δ≤D) (hb:e≤B) (hl:1≤L) (hf:F≠0)
    (hw:∀ u∈F.support,u 0+u 1≤δ ∧ u 1≤e ∧ u 2≤1 ∧ u 3≤1) :
    ∃ H : (Col (D-δ) (B-e) (L-1)→Polynomial k) →ₗ[Polynomial k] (Col D B L→Polynomial k),
         Function.Injective H ∧ ∀ f, pack (H f) = F * pack f := by
  let H (f : Col (D-δ) (B-e) (L-1)→Polynomial k) (e : Col D B L) :=
    (F * pack f).coeff (key e)
  have E (f : Col (D-δ) (B-e) (L-1)→Polynomial k) : pack (H f) = F * pack f := by
    apply unpack_eq
    intro u hu
    obtain ⟨a,ha,b,hb',rfl⟩ := Finset.mem_add.mp (support_mul _ _ hu)
    have h₁ := hw a ha
    have h₂ := pack_support f b hb'
    simp only [Finsupp.add_apply]
    omega
  let A : (Col (D-δ) (B-e) (L-1)→Polynomial k) →ₗ[Polynomial k] (Col D B L→Polynomial k) :=
    { toFun := H
      map_add' := by
        intro f g
        apply pack_inj
        rw [pack_add,E,E,E,pack_add,mul_add]
      map_smul' := by
        intro a f
        change H (a • f) = a • H f
        apply pack_inj
        rw [pack_smul,E,E,pack_smul,mul_left_comm] }
  refine ⟨A,?_,E⟩
  intro f g h
  apply pack_inj
  apply mul_left_cancel₀ hf
  change H f = H g at h
  rw [← E,← E,h]
private theorem minimal_pick {R ι I J : Type} [CommRing R] [IsDomain R] [Fintype I] [Fintype J]
    (Γ : Finset ι) (e : ι → (I → R) →ₗ[R] R)
    (M : (J → R) →ₗ[R] (I → R)) (hm : Function.Injective M)
    (hk : ∀ z∈Γ,∀ f,e z (M f)=0) :
    ∃ Δ⊆Γ, Δ.card + Fintype.card J ≤ Fintype.card I ∧
    ∀ f : I → R, (∀ z∈Δ,e z f=0) → ∀ z∈Γ,e z f=0 := by
  let ok (s : Finset ι) := ∀ f : I → R, (∀ z∈s,e z f=0) → ∀ z∈Γ,e z f=0
  let W := Γ.powerset.filter ok
  have hw : Γ∈W := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), fun _ h => h⟩
  obtain ⟨Δ,hΔ,hmin⟩ := exists_min_image W Finset.card ⟨_,hw⟩
  obtain ⟨hd,ha⟩ := mem_filter.mp hΔ
  have hs := mem_powerset.mp hd
  refine ⟨Δ,hs,?_,ha⟩
  have sep (i : Δ) : ∃ x : I → R, e i x ≠ 0 ∧ ∀ j : Δ, j≠i → e j x = 0 := by
    have he : ¬ok (Δ.erase i) := by
      intro h
      exact (card_erase_lt_of_mem i.property).not_ge
        (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hs), h⟩))
    unfold ok at he
    push Not at he
    obtain ⟨x,hx,z,hz,hn⟩ := he
    refine ⟨x,?_,fun j hj => hx j (mem_erase.mpr ⟨fun h => hj (Subtype.ext h),j.property⟩)⟩
    intro hi
    refine hn (ha x ?_ z hz)
    intro b hb
    by_cases h : b = i
    · exact h.symm ▸ hi
    exact hx b (mem_erase.mpr ⟨h,hb⟩)
  choose x hx he using sep
  let B := Pi.basisFun R J
  let v : (↥Δ ⊕ J) → I → R := Sum.elim x (fun j => M (B j))
  have hli : LinearIndependent R v := by
    apply Fintype.linearIndependent_iff.mpr
    intro d h
    rw [Fintype.sum_sum_type] at h
    change (∑ i : Δ, d (.inl i) • x i) + (∑ j : J, d (.inr j) • M (B j)) = 0 at h
    have hl (i : Δ) : d (.inl i) = 0 := by
      have ho := congrArg (e i) h
      simp only [map_add,map_zero,map_sum,map_smul,hk _ (hs i.property),smul_zero,
        sum_const_zero,add_zero] at ho
      rw [Fintype.sum_eq_single i] at ho
      · exact (mul_eq_zero.mp (show d (.inl i) * e i (x i) = 0 from ho)).resolve_right (hx i)
      intro j hj
      rw [he j i (Ne.symm hj),smul_zero]
    simp only [hl,zero_smul,sum_const_zero,zero_add,← map_smul,← map_sum] at h
    have hz : (∑ j : J,d (.inr j) • B j) = 0 := hm (h.trans (map_zero M).symm)
    have hr := Fintype.linearIndependent_iff.mp B.linearIndependent (fun j => d (.inr j)) hz
    exact Sum.rec hl hr
  simpa only [Fintype.card_sum,Fintype.card_coe,Module.finrank_pi] using hli.fintype_card_le_finrank

theorem sieve_pick {k ι : Type} [Field k] (Γ:Finset ι) (g:ι→Polynomial k) (S T:ι→k)
    (F:Poly k) (δ D B L:ℕ)
    (hpack : ∃ H : (Col (D-δ) (B-e) (L-1)→Polynomial k) →ₗ[Polynomial k]
        (Col D B L→Polynomial k), Function.Injective H ∧ ∀ f, pack (H f) = F * pack f)
    (hv:∀ z∈Γ,eval ![g z,(g z).derivative,Polynomial.C (S z),Polynomial.C (T z)] F=0) :
    ∃ Δ⊆Γ, Δ.card + Fintype.card (Col (D-δ) (B-e) (L-1)) ≤ Fintype.card (Col D B L) ∧
      ∀ f:Col D B L→Polynomial k,
      (∀ z∈Δ,eval ![g z,(g z).derivative,Polynomial.C (S z),Polynomial.C (T z)] (pack f)=0) →
      ∀ z∈Γ,eval ![g z,(g z).derivative,Polynomial.C (S z),Polynomial.C (T z)] (pack f)=0 := by
  obtain ⟨M,hm,hp⟩ := hpack
  let v (z : ι) := ![g z,(g z).derivative,Polynomial.C (S z),Polynomial.C (T z)]
  let e (z : ι) : (Col D B L → Polynomial k) →ₗ[Polynomial k] Polynomial k :=
    { toFun := fun f => eval (v z) (pack f)
      map_add' := by
        intro f h
        simp only [pack,Pi.add_apply,map_add,add_mul,sum_add_distrib]
      map_smul' := by
        intro r f
        simp only [pack,Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,← mul_sum,eval_C,
          RingHom.id_apply] }
  refine minimal_pick Γ e M hm ?_
  intro z hz f
  change eval (v z) (pack (M f))=0
  rw [hp,map_mul,show eval (v z) F=0 from hv z hz,zero_mul]
theorem sieve_divide {F G : Poly k} {δ : ℕ} (hf : F ≠ 0)
    (hδ : weightedTotalDegree total F=δ)
    (hV : degreeOf 1 F=e) (hS : degreeOf 2 F=1) (hT : degreeOf 3 F=1)
    (hp : ∀ u∈(F*G).support,u 0+u 1≤D ∧ u 1≤B ∧ u 2≤L ∧ u 3≤L) :
    ∀ u∈G.support,u 0+u 1≤D-δ ∧ u 1≤B-e ∧ u 2≤L-1 ∧ u 3≤L-1 := by
  by_cases hg : G = 0
  · simp [hg]
  rw [size_iff] at hp ⊢
  rw [weight_mul _ hf hg,degreeOf_mul_eq hf hg,degreeOf_mul_eq hf hg,
    degreeOf_mul_eq hf hg,hδ,hV,hS,hT] at hp
  omega
private theorem sieve_via {M M' V : Type} [AddCommGroup M] [AddCommGroup M']
    [AddCommGroup V] [Module k M] [Module k M'] [Module k V]
    {U : Submodule k M} {U' : Submodule k M'} [Module.Finite k U']
    (E : U →ₗ[k] V) (J : M' →ₗ[k] M)
    (h : ∀ f:U, E f = 0 → ∃ g∈U', J g = f.val) :
    finrank k (LinearMap.ker E) ≤ finrank k U' := by
  let W := J.comp U'.subtype
  let T := U.subtype.comp (LinearMap.ker E).subtype
  have hi : Function.Injective T := Subtype.val_injective.comp Subtype.val_injective
  have he : LinearMap.range T ≤ LinearMap.range W := by
    rintro _ ⟨f,rfl⟩
    obtain ⟨g,hg,e⟩ := h f.val (LinearMap.mem_ker.mp f.property)
    exact ⟨⟨g,hg⟩,e⟩
  exact (LinearMap.finrank_range_of_inj hi).symm.le.trans
    ((Submodule.finrank_mono he).trans (LinearMap.finrank_range_le W))

theorem sieve_kernel {V : Type} [AddCommGroup V] [Module k V]
    {I : Finset κ} {site value : κ→k} {μ : κ→ℕ}
    {δ N R : ℕ} {n : κ → ℕ} {F : Poly k}
    (hd:δ≤D) (hb:e≤B) (hl:1≤L) (hf:F≠0)
    (hδ : weightedTotalDegree total F=δ)
    (hV : degreeOf 1 F=e) (hS : degreeOf 2 F=1) (hT : degreeOf 3 F=1)
    (hμ : ∀ i∈I, ¬C (px-pc (site i))^(μ i+1) ∣ tube (site i) (value i) F)
    (hr : N*D+altitude N F ≤ R)
    {U : Submodule k (Col D B L→Polynomial k)}
    {U' : Submodule k (Col (D-δ) (B-e) (L-1)→Polynomial k)} [Module.Finite k U']
    (hu : ∀ f∈U, (∀ e, (f e).natDegree + N*(e.val.1.1+e.val.1.2) ≤ R) ∧
          ∀ i∈I,C (px-pc (site i))^(n i) ∣ tube (site i) (value i) (pack f))
    (hu' : ∀ f, f ∈ U' ↔ (∀ e,(f e).natDegree + N*(e.val.1.1+e.val.1.2) ≤ R-altitude N F) ∧
          ∀ i∈I,C (px-pc (site i))^(n i-μ i) ∣ tube (site i) (value i) (pack f))
    (E : U →ₗ[k] V) (hv : ∀ f:U, E f = 0 → F ∣ pack f.val) :
    finrank k (LinearMap.ker E) ≤ finrank k U' := by
  have hw := (size_iff F δ e 1).mpr ⟨hδ.le,hV.le,hS.le,hT.le⟩
  obtain ⟨H,_,hH⟩ := sieve_pack F δ D B L hd hb hl hf hw
  apply sieve_via E (H.restrictScalars k)
  intro f he
  obtain ⟨G,hg⟩ := hv f he
  have hs := pack_support f.val
  rw [hg] at hs
  have eq := unpack_eq G (sieve_divide hf hδ hV hS hT hs)
  refine ⟨fun e => G.coeff (key e),?_,?_⟩
  · have hh := hu f.val f.property
    apply (hu' _).mpr
    constructor
    · have hx := (altitude_pack f.val N R (by omega)).mpr hh.1
      rw [hg] at hx
      rw [← altitude_pack,eq]
      · exact divide_height _ _ hf hx
      · exact (Nat.mul_le_mul_left N (Nat.sub_le _ _)).trans (by omega)
    · intro i hi
      rw [eq]
      apply divide_tube _ _ _ _ (hμ i hi)
      rw [← hg]
      exact hh.2 i hi
  · apply pack_inj
    change pack (H _) = pack f.val
    rw [hH,eq,hg]

end Aster71.Plane.Cramer.Sieve
end
noncomputable section
namespace Aster71.Plane.Cramer
section
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Module
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
section
namespace Sieve
variable {k ι κ : Type} [Field k] {D B L e δ : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

variable {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
  {N R A n p r : ℕ}

def see (g : ι → Polynomial k) (S T : ι → k) (G : Poly k) (z : ι) :=
  eval ![g z,(g z).derivative,pc (S z),pc (T z)] G

def limited (D B L : ℕ) (G : Poly k) : Prop :=
  ∀ u∈G.support, u 0+u 1≤D ∧ u 1≤B ∧ u 2≤L ∧ u 3≤L

def Cuts (Γ : Finset ι) (g : ι → Polynomial k) (S T : ι → k)
    (F : Poly k) (D B L : ℕ) :=
  ∀ G : Poly k, limited D B L G → (∀ z∈Γ,see g S T G z=0) → F ∣ G

structure Data (Γ : Finset ι) (g : ι → Polynomial k) (S T : ι → k)
    (I : Finset κ) (site value : κ → k) (F : Poly k) (δ e N : ℕ) (μ : κ → ℕ) : Prop where
  ne : F≠0
  weight : weightedTotalDegree total F=δ
  velocity : degreeOf 1 F=e
  fst : degreeOf 2 F=1
  snd : degreeOf 3 F=1
  lower : ∀ i∈I, C (px-pc (site i))^(μ i) ∣ tube (site i) (value i) F
  upper : ∀ i∈I, ¬C (px-pc (site i))^(μ i+1) ∣ tube (site i) (value i) F
  inj : Set.InjOn site ↑I
  height : ∀ z∈Γ,(g z).natDegree≤N
  zero : ∀ z∈Γ,see g S T F z=0

theorem Data.size (h : Data Γ g S T I site value F δ e N μ) : limited δ e 1 F :=
  (size_iff F δ e 1).mpr ⟨h.weight.le,h.velocity.le,h.fst.le,h.snd.le⟩

structure Room (δ e D B L : ℕ) : Prop where
  d : δ≤D
  b : e≤B
  l : 1≤L
  inner : B-e≤D-δ
  outer : B≤D

theorem Room.up (h : Room δ e D B L) (p : ℕ) : Room δ e (D+p) B L :=
  ⟨h.d.trans (Nat.le_add_right ..),h.b,h.l,h.inner.trans
    (Nat.sub_le_sub_right (Nat.le_add_right ..) _),h.outer.trans (Nat.le_add_right ..)⟩

theorem Cuts.down (h : Cuts Γ g S T F (D+p) B L) : Cuts Γ g S T F D B L := by
  intro G hG
  exact h G (fun u hu => ⟨(hG u hu).1.trans (Nat.le_add_right ..),(hG u hu).2⟩)

def Fits (I : Finset κ) (site value : κ → k) (N R D B L n : ℕ) (G : Poly k) :=
  limited D B L G ∧ altitude N G≤R ∧
  ∀ i∈I,C (px-pc (site i))^n ∣ tube (site i) (value i) G

abbrev Space (Γ : Finset ι) (k : Type) [Field k] := Submodule k (↥Γ → Polynomial k)

def Represents (g : ι → Polynomial k) (S T : ι → k)
    (I : Finset κ) (site value : κ → k) (N R D B L n : ℕ) (U : Space Γ k) :=
  ∀ f, f∈U ↔ ∃ G : Poly k, Fits I site value N R D B L n G ∧
    ∀ z:↥Γ,f z=see g S T G z.val

def gap (δ e D B L : ℕ) := cells D B L - cells (D-δ) (B-e) (L-1)

theorem Data.picked (h : Data Γ g S T I site value F δ e N μ) (w : Room δ e D B L) :
    ∃ Δ ⊆ Γ, Δ.card ≤ gap δ e D B L ∧ cells (D-δ) (B-e) (L-1) ≤ cells D B L ∧
      ∀ G : Poly k, limited D B L G → (∀ z∈Δ,see g S T G z=0) → ∀ z∈Γ,see g S T G z=0 := by
  obtain ⟨Δ,hΔ,hc,hv⟩ := sieve_pick Γ g S T F δ D B L
    (sieve_pack F δ D B L w.d w.b w.l h.ne h.size) h.zero
  rw [card_formula D B L w.outer,card_formula _ _ (L-1) w.inner] at hc
  change Δ.card + cells (D-δ) (B-e) (L-1) ≤ cells D B L at hc
  refine ⟨Δ,hΔ,by unfold gap;omega,by omega,?_⟩
  intro G hG hg
  specialize hv (fun z => G.coeff (key z))
  rw [unpack_eq G hG] at hv
  exact hv hg

theorem altitude_product {G H : Poly k} (hg : altitude N G≤R) (hh : altitude N H≤r) :
    altitude N (G*H) ≤ R+r := by
  by_cases h₁ : G=0
  · simp [h₁,altitude]
  by_cases h₂ : H=0
  · simp [h₂,altitude]
  rw [altitude_mul h₁ h₂]
  exact Nat.add_le_add hg hh


end Sieve
end
section
namespace Sieve
variable {k ι κ : Type} [Field k] {D B L e δ : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

variable {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
  {N R A n p r : ℕ}

def pivot (f : Polynomial k) : Poly k := «X» 0 - C f

def mesh (I : Finset κ) (site : κ → k) (q : ℕ) :=
  ∏ i ∈ I, (px-pc (site i))^q

theorem mesh_degree (I : Finset κ) (site : κ → k) (q : ℕ) :
    (mesh I site q).natDegree = q*I.card := by
  unfold mesh
  rw [Polynomial.natDegree_prod _ _ (fun i _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))]
  simp [Polynomial.natDegree_pow,mul_comm]

theorem mesh_ne (I : Finset κ) (site : κ → k) (q : ℕ) : mesh I site q ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)

theorem mesh_div {i : κ} (hi : i ∈ I) (q : ℕ) :
    (px-pc (site i))^q ∣ mesh I site q :=
  Finset.dvd_prod_of_mem (fun i => (px-pc (site i))^q) hi

theorem pivot_size (f : Polynomial k) (p : ℕ) : limited p 0 0 (pivot f^p) := by
  show ∀ u∈_,_
  induction p with
  | zero =>
    intro u hu
    rw [pow_zero,support_one,Finset.mem_singleton] at hu
    simp [hu]
  | succ p ih =>
    intro u hu
    rw [pow_succ] at hu
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hu)
    have hz : b=Finsupp.single (0 : Fin 4) 1 ∨ b=0 := by
      have h := support_sub _ («X» 0 : Poly k) (C f) hb
      rcases Finset.mem_union.mp h with h | h
      · exact .inl (Finset.mem_singleton.mp (by simpa only [support_X] using h))
      · right
        by_contra hn
        exact (mem_support_iff.mp h) (by simp [coeff_C,Ne.symm hn])
    have := ih a ha
    rcases hz with rfl|rfl
    · simp [Finsupp.single_apply]
      omega
    · simp only [add_zero]
      omega

theorem Fits.raise {G : Poly k} {f : Polynomial k} (p : ℕ)
    (h : Fits I site value N R D B L n G) (hf : ∀ i∈I, f.eval (site i)=value i)
    (ht : R+altitude N (pivot f^p)≤r) :
    Fits I site value N r (D+p) B L (n+p) (G * pivot f^p) := by
  refine ⟨?_,(altitude_product h.2.1 le_rfl).trans ht,?_⟩
  · intro u hu
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hu)
    have h₁ := h.1 _ ha
    have h₂ := pivot_size f p _ hb
    simp only [Finsupp.add_apply]
    omega
  intro i hi
  have hv : C (px-pc (site i)) ∣ tube (site i) (value i) (pivot f) := by
    have he : px-pc (site i) ∣ pc (value i)-f := by
      rw [Polynomial.dvd_iff_isRoot,Polynomial.IsRoot.def,Polynomial.eval_sub,Polynomial.eval_C,
        hf i hi,sub_self]
    have hz : C (px-pc (site i)) ∣ (C (pc (value i)-f) : Poly k) := map_dvd _ he
    simp only [map_sub] at hz
    simp only [tube,pivot,map_sub,eval₂Hom_C,eval₂Hom_X',Matrix.cons_val_zero]
    rw [add_assoc,add_sub_right_comm]
    exact dvd_add hz (dvd_add (dvd_mul_right ..)
      (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2≠0)) _))
  rw [map_mul,map_pow,pow_add]
  exact mul_dvd_mul (h.2.2 i hi) (pow_dvd_pow_of_dvd hv p)

theorem Fits.shift {G : Poly k} (q : ℕ) (h : Fits I site value N R D B L n G)
    (hr : R+q*I.card≤r) (hR : N*D≤R) :
    Fits I site value N r D B L (n+q) (C (mesh I site q) * G) := by
  let a : Col D B L → Polynomial k := fun z => G.coeff (key z)
  have he : pack a=G := unpack_eq G h.1
  have hg : pack (mesh I site q • a) = C (mesh I site q) * G := by rw [pack_smul,he]
  refine ⟨hg ▸ pack_support _,?_,?_⟩
  · rw [← hg]
    refine (altitude_pack _ _ _ (by omega)).mpr ?_
    have hm := (altitude_pack a N R hR).mp (he.symm ▸ h.2.1)
    intro z
    rw [Pi.smul_apply,smul_eq_mul]
    have ht := @Polynomial.natDegree_mul_le _ _ (mesh I site q) (a z)
    rw [mesh_degree] at ht
    have := hm z
    omega
  intro i hi
  rw [map_mul,show tube (site i) (value i) (C (mesh I site q)) = C (mesh I site q) by
    simp [tube],add_comm n q,pow_add]
  exact mul_dvd_mul (by simpa only [map_pow] using
    (map_dvd (C (σ:=Fin 4)) (mesh_div (site:=site) hi q))) (h.2.2 i hi)


end Sieve
end
section
namespace Sieve
variable {k ι κ : Type} [Field k] {D B L e δ : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

variable {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
  {N R A n p r : ℕ}

theorem Fits.read_le {G : Poly k} (h : Fits I site value N R D B L n G)
    (hR : N*D≤R) (s t : k) (u : Polynomial k) (hu : u.natDegree≤N) :
    (eval ![u,u.derivative,pc s,pc t] G).natDegree≤R := by
  let a : Col D B L → Polynomial k := fun z => G.coeff (key z)
  have he : pack a=G := unpack_eq G h.1
  have hm := (altitude_pack a N R hR).mp (he.symm ▸ h.2.1)
  rw [←he]
  exact read_degree s t u a hu hm

theorem product_bound {q : κ → ℕ} {P : Polynomial k} (hs : Set.InjOn site ↑I)
    (hP : P ≠ 0) (h : ∀ i∈I, (px-pc (site i))^(q i) ∣ P) :
    (∑ i∈I, q i) ≤ P.natDegree := by
  have hv : (∏ i∈I, (px-pc (site i))^(q i)) ∣ P := by
    apply Finset.prod_dvd_of_coprime _ h
    intro i hi j hj hne
    have hu := Polynomial.pairwise_coprime_X_sub_C (Function.injective_id (α:=k))
      (show site i ≠ site j from fun e => hne (hs hi hj e))
    exact hu.pow
  have hh := Polynomial.natDegree_le_of_dvd hv hP
  rw [Polynomial.natDegree_prod _ _ (fun i _ =>
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))] at hh
  simpa [Polynomial.natDegree_pow] using hh

theorem Fits.read_ge {G : Poly k} {k₀ : ℕ} (h : Fits I site value N R D B L (n+k₀) G)
    (hs : Set.InjOn site ↑I) (s t : k) (u f : Polynomial k)
    (hf : ∀ i∈I, f.eval (site i)=value i)
    (hit : A ≤ (I.filter fun i => u.eval (site i)=value i).card)
    (p : ℕ) {P : Polynomial k}
    (hp : P=eval ![u,u.derivative,pc s,pc t] G)
    (he : mesh I site k₀ ∣ (u-f)^p * P) (hn : P≠0) :
    k₀*I.card+n*A ≤ P.natDegree := by
  let m := fun i => k₀ + (if u.eval (site i)=value i then n else 0)
  have hsum : k₀*I.card+n*A ≤ ∑ i∈I, m i := by
    unfold m
    rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
      smul_eq_mul,smul_eq_mul,mul_comm k₀,mul_comm n]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right n hit) _
  refine hsum.trans (product_bound hs hn ?_)
  intro i hi
  unfold m
  split
  · rename_i h₁
    rw [add_comm,hp]
    exact tube_eval s t h₁ (h.2.2 i hi)
  · rename_i h₁
    rw [add_zero]
    refine (Polynomial.prime_X_sub_C (site i)).pow_dvd_of_dvd_mul_left k₀ ?_ ((mesh_div (site:=site) hi k₀).trans he)
    intro h₂
    have hh := (Polynomial.prime_X_sub_C (site i)).dvd_of_dvd_pow h₂
    rw [Polynomial.dvd_iff_isRoot,Polynomial.IsRoot.def,Polynomial.eval_sub,hf i hi,
      sub_eq_zero] at hh
    exact h₁ hh


end Sieve
end
end
section
set_option linter.all false
open MvPolynomial Finset
open scoped Classical
variable {k : Type} [Field k] {F : Poly k}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
set_option maxHeartbeats 1100000
set_option maxRecDepth 14000
theorem tube_injective (α r : k) : Function.Injective (tube α r) := by
  let K := FractionRing (Polynomial k)
  let m : Polynomial k →+* K := algebraMap (Polynomial k) K
  have hm : Function.Injective m := IsFractionRing.injective (Polynomial k) K
  let d := m (px-pc α)
  have hd : d ≠ 0 := (map_ne_zero_iff m hm).mpr (Polynomial.X_sub_C_ne_zero α)
  let t : Poly k →+* MvPolynomial (Fin 4) K := eval₂Hom (C.comp m)
    ![C ((d^2)⁻¹)*(«X» 0 - C (m (pc r)) - C d * «X» 1),«X» 1,«X» 2,«X» 3]
  have he : t.comp (tube α r)=MvPolynomial.map m := by
    apply MvPolynomial.ringHom_ext
    · intro a; rw [RingHom.comp_apply,tube,eval₂Hom_C,map_C];simp [t]
    intro i
    rw [RingHom.comp_apply,tube,eval₂Hom_X',map_X]
    fin_cases i
    · change t (C (pc r)+C (px-pc α)*«X» 1+C (px-pc α)^2*«X» 0)=«X» 0
      simp only [map_add,map_mul,map_pow,t,eval₂Hom_C,eval₂Hom_X',RingHom.comp_apply]
      change C (m (pc r))+C d * «X» 1+C d^2*(C ((d^2)⁻¹)*(«X» 0-C (m (pc r))-C d*«X» 1))=«X» 0
      rw [←mul_assoc,←map_pow,←map_mul,mul_inv_cancel₀ (pow_ne_zero 2 hd),map_one]
      ring
    all_goals simp [t]
  intro f g h
  apply MvPolynomial.map_injective m hm
  rw [←he,RingHom.comp_apply,RingHom.comp_apply,h]

theorem tube_ne (α r : k) (hF : F≠0) : tube α r F≠0 :=
  (map_ne_zero_iff _ (tube_injective α r)).mpr hF

theorem tube_order (α r : k) (hF : F≠0) :
    ∃ n : ℕ,C ((px-pc α)^n) ∣ tube α r F ∧ ¬C ((px-pc α)^(n+1)) ∣ tube α r F := by
  have hh := tube_ne α r hF
  obtain ⟨u,hu⟩ : ∃ u,(tube α r F).coeff u ≠ 0 := by
    by_contra! hn
    apply hh
    ext u
    simp [hn]
  let P := fun n:ℕ => C ((px-pc α)^n) ∣ tube α r F
  let b := ((tube α r F).coeff u).natDegree
  have h (n : ℕ) (hp : P n) : n≤b := by
    have hd := (C_dvd_iff_dvd_coeff ..).mp hp u
    simpa [Polynomial.natDegree_pow,b] using Polynomial.natDegree_le_of_dvd hd hu
  have h₀ : P 0 := by simp [P]
  refine ⟨Nat.findGreatest P b,Nat.findGreatest_spec (Nat.zero_le _) h₀,fun h' => ?_⟩
  exact Nat.not_succ_le_self _ (Nat.le_findGreatest (h _ h') h')

theorem tube_orders {ι : Type*} (site value : ι → k) (hF : F≠0) :
    ∃ μ:ι→ℕ, ∀ i, C ((px-pc (site i))^(μ i)) ∣ tube (site i) (value i) F ∧
      ¬ C ((px-pc (site i))^(μ i+1)) ∣ tube (site i) (value i) F :=
  Classical.axiomOfChoice (fun i => tube_order (site i) (value i) hF)

theorem tube_powers {ι : Type*} (site value : ι → k) (hF : F≠0) :
    ∃ μ:ι→ℕ, ∀ i, C (px-pc (site i))^(μ i) ∣ tube (site i) (value i) F ∧
      ¬ C (px-pc (site i))^(μ i+1) ∣ tube (site i) (value i) F := by
  simpa only [map_pow] using tube_orders site value hF

end
end Aster71.Plane.Cramer
end
noncomputable section
namespace Aster71.Plane.FreezeTwo
set_option linter.all false
section
open MvPolynomial Finset QuadTaylor.Euler.Simple
open scoped Classical
variable {k ι : Type} [Field k]
set_option maxHeartbeats 850000
set_option maxRecDepth 7000
private def powers (i:Col) (n:ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![n,i.1.val,i.2.2.1.val,i.2.2.2.val]

private def piece (Q:Col→Polynomial k) (b:Fin 3) : Four k :=
  ∑ i:Col, if i.2.1=b then
    ∑ n∈(Q i).support, monomial (powers i n) ((Q i).coeff n)
    else 0

private theorem piece_degree (Q:Col→Polynomial k) (b:Fin 3) (j:Fin 4) (d:ℕ)
    (h:∀ i n, powers i n j ≤ d) : degreeOf j (piece Q b)≤d := by
  unfold piece
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun i hi => ?_)
  split
  · refine (degreeOf_sum_le ..).trans (Finset.sup_le fun n hn => ?_)
    rw [degreeOf_monomial_eq _ _ (Polynomial.mem_support_iff.mp hn)]
    exact h i n
  simp

private theorem piece_size (Q:Col→Polynomial k) (b:Fin 3) :
    narrow (piece Q b) ∧ degreeOf 1 (piece Q b)≤171 :=
  ⟨⟨piece_degree Q b 2 1 (fun i n => Nat.le_of_lt_succ i.2.2.1.isLt),
    piece_degree Q b 3 1 (fun i n => Nat.le_of_lt_succ i.2.2.2.isLt)⟩,
    piece_degree Q b 1 171 (fun i n => Nat.le_of_lt_succ i.1.isLt)⟩

private theorem powers_inj {i j:Col} {n m:ℕ} (hb:i.2.1=j.2.1) (he:powers i n=powers j m) :
    i=j ∧ n=m := by
  have h (a:Fin 4) : powers i n a=powers j m a := congrArg (fun u:Fin 4 →₀ ℕ => u a) he
  exact ⟨Prod.ext (Fin.ext (h 1)) (Prod.ext hb (Prod.ext (Fin.ext (h 2)) (Fin.ext (h 3)))),h 0⟩

private theorem piece_coeff (Q:Col→Polynomial k) (i:Col) (n:ℕ)
    (hn:n∈(Q i).support) :
    (piece Q i.2.1).coeff (powers i n) = (Q i).coeff n := by
  rw [piece,coeff_sum,Finset.sum_eq_single_of_mem i (mem_univ _)]
  · rw [if_pos rfl,coeff_sum,Finset.sum_eq_single_of_mem n hn,coeff_monomial,if_pos rfl]
    intro m hm hne
    rw [coeff_monomial,if_neg (fun h => hne (powers_inj rfl h).2)]
  intro j _ hj
  split
  · next hb =>
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [coeff_monomial,if_neg (fun h => hj (powers_inj hb h).1)]
  simp

private theorem piece_nonzero {Q : Col → Polynomial k} (hQ : Q≠0) :
    ∃ b, piece Q b≠0 := by
  by_contra! he
  apply hQ
  funext i
  apply Polynomial.ext
  intro n
  rw [Pi.zero_apply,Polynomial.coeff_zero]
  by_contra hn
  have hx := piece_coeff Q i n (Polynomial.mem_support_iff.mpr hn)
  simp [he] at hx
  exact hn hx.symm

private theorem piece_apply (Q:Col→Polynomial k) (g:Polynomial k) (s t:k) (b:Fin 3) :
    applyTo g s t (piece Q b) =
      ∑ i:Col, if i.2.1=b then
        Q i * g^i.1.val * Polynomial.C s ^ i.2.2.1.val * Polynomial.C t ^ i.2.2.2.val
        else 0 := by
  rw [piece,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · rw [map_sum]
    conv_rhs => rw [Polynomial.as_sum_support_C_mul_X_pow (Q i),
      Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [applyTo,eval₂Hom_monomial,Finsupp.prod_fintype]
    · simp [powers,Fin.prod_univ_succ]
      ring
    intro i
    exact pow_zero _
  exact map_zero _

theorem recover {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k}
    {Q : Col → Polynomial k} (hQ : Q≠0)
    (h : ∀ z∈Γ, ∑ i,Q i * mon (g z) (S z) (T z) i = 0) :
    ∃ F : Fin 3 → Four k, (∃ b,F b≠0) ∧ (∀ b,narrow (F b) ∧ degreeOf 1 (F b)≤171) ∧
      ∀ z∈Γ, ∑ b, applyTo (g z) (S z) (T z) (F b) * (g z).derivative^b.val = 0 := by
  refine ⟨piece Q,piece_nonzero hQ,piece_size Q,?_⟩
  intro z hz
  simp only [piece_apply, sum_mul]
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h z hz)
  simp only [ite_mul,zero_mul]
  rw [sum_eq_single i.2.1]
  · simp [mon]
    <;> ring
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

end
section
open Polynomial Finset Matrix
open scoped Classical
variable {k ι : Type} [Field k]
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
private theorem order_sum (P : k[X]) (I : Finset ι) (s : ι → k) (hs : Set.InjOn s (I : Set ι))
    (ξ : k) (hx : ∀ i ∈ I,s i ≠ ξ) :
    rootMultiplicity ξ P + ∑ i ∈ I, rootMultiplicity (s i) P ≤ P.natDegree := by
  have he : ξ ∉ I.image s := by
    intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact hx i hi rfl
  rw [← sum_image (f:=fun z => rootMultiplicity z P) hs, ← sum_insert (f:=fun z => rootMultiplicity z P) he]
  let W := insert ξ (I.image s)
  have hw : ∑ z ∈ W, rootMultiplicity z P = ∑ z ∈ W ∩ P.roots.toFinset, rootMultiplicity z P := by
    symm
    apply sum_subset inter_subset_left
    intro z hz h
    have hv : z ∉ P.roots := fun e => h (mem_inter.mpr ⟨hz,Multiset.mem_toFinset.mpr e⟩)
    rw [← count_roots, Multiset.count_eq_zero_of_notMem hv]
  rw [hw]
  refine (sum_le_sum_of_subset inter_subset_right).trans ?_
  simpa only [← count_roots,Multiset.toFinset_sum_count_eq] using
    (show ∑ z ∈ P.roots.toFinset, Multiset.count z P.roots ≤ P.natDegree by
      rw [Multiset.toFinset_sum_count_eq]; exact card_roots' _)

private theorem order_at (M : Matrix Col Col k[X]) (hn : M.det ≠ 0)
    (ξ : k) (P : Col → k[X]) (hp : ∃ i, (P i).eval ξ ≠ 0)
    (hm : ∀ i,(«X»-C ξ)^2130706433 ∣ ∑ j, P j * M i j) :
    2130706433 ≤ rootMultiplicity ξ M.det := by
  obtain ⟨i, hi⟩ := hp
  have hd : («X»-C ξ)^2130706433 ∣ (M.adjugate *ᵥ (M *ᵥ P)) i := by
    change («X»-C ξ)^2130706433 ∣ ∑ j, M.adjugate i j * (∑ l, M j l * P l)
    apply dvd_sum
    intro j _
    apply dvd_mul_of_dvd_right
    simpa only [mul_comm] using hm j
  rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,
    Pi.smul_apply,smul_eq_mul] at hd
  have hp₀ : P i ≠ 0 := fun he => hi (he ▸ eval_zero)
  rw [← le_rootMultiplicity_iff (mul_ne_zero hn hp₀),rootMultiplicity_mul (mul_ne_zero hn hp₀),
    rootMultiplicity_eq_zero (show ¬(P i).IsRoot ξ from hi),add_zero] at hd
  exact hd

private theorem erase_site (I : Finset ι) (s : ι → k) (hs : Set.InjOn s (I : Set ι))
    (ξ : k) (P : ι → Prop) :
    (I.filter P).card ≤ ((I.filter fun i => s i ≠ ξ).filter P).card + 1 := by
  let J := (I.filter P).filter fun i => s i = ξ
  have bound : J.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    obtain ⟨hj,hf⟩ := mem_filter.mp hj
    exact hs (mem_filter.mp hi).1 (mem_filter.mp hj).1 (he.trans hf.symm)
  rw [← card_filter_add_card_filter_not (s:=I.filter P) (fun i => s i = ξ)]
  rw [add_comm]
  apply Nat.add_le_add _ bound
  apply card_le_card
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  obtain ⟨hi,hp⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hi,he⟩, hp⟩

theorem singular (I : Finset ι) (g : Col → k[X]) (s t : Col → k)
    (site value : ι → k) (hN : I.card ≤ 262144)
    (hI : Set.InjOn site (I : Set ι))
    (hA : ∀ j,178305 ≤ (I.filter fun i => (g j).eval (site i)=value i).card)
    (hg : ∀ j,(g j).natDegree ≤ 132162) (ξ : k) (P : Col → k[X])
    (hp : ∃ i, (P i).eval ξ≠0)
    (hm : ∀ j,(«X»-C ξ)^2130706433 ∣ ∑ i, P i * mon (g j) (s j) (t j) i) :
    (block g s t).det = 0 := by
  by_contra hn
  let J := I.filter fun i => site i ≠ ξ
  have hJ : J ⊆ I := filter_subset _ _
  have hJ₁ : J.card ≤ 262144 := (card_le_card hJ).trans hN
  have hJ₂ (j : Col) : 178304 ≤ (J.filter fun i => (g j).eval (site i)=value i).card :=
    Nat.le_of_succ_le_succ ((hA j).trans
      (erase_site I site hI ξ (fun i => (g j).eval (site i)=value i)))
  have hs := order_sum (block g s t).det J site (hI.mono hJ) ξ (fun i hi => (mem_filter.mp hi).2)
  have hp₀ := order_at (block g s t) hn ξ P hp hm
  have lower : 2064 * (178304*117) ≤
      ∑ i ∈ J, ∑ j : Col, if (g j).eval (site i) = value i then 117 else 0 := by
    rw [sum_comm]
    rw [← col_count,← card_univ,← smul_eq_mul,← sum_const]
    refine sum_le_sum fun j _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (hJ₂ j)
  have hb := lower.trans (sum_le_sum (fun i _ => block_order g s t (site i) (value i) hn))
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hb
  have hx := block_bound g s t hg
  omega
end
section
open Polynomial Finset
open scoped Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000
/-- A nontrivial equation to order 2130706433 forces an exact polynomial equation. -/
theorem freeze {ι α k : Type} [Field k] (Λ : Finset α) (I : Finset ι)
    (g : α → k[X]) (s t : α → k) (site value : ι → k)
    (hN : I.card ≤ 262144) (hI : Set.InjOn site (I : Set ι))
    (hA : ∀ z∈Λ, 178305 ≤ (I.filter fun i => (g z).eval (site i)=value i).card)
    (hg : ∀ z∈Λ,(g z).natDegree ≤ 132162)
    (ξ : k) (P : Col → k[X]) (hp : ∃ i,(P i).eval ξ≠0)
    (hm : ∀ z∈Λ,(«X»-C ξ)^2130706433 ∣ ∑ i, P i * mon (g z) (s z) (t z) i) :
    ∃ Q : Col → k[X], Q≠0 ∧ ∀ z∈Λ, ∑ i,Q i*mon (g z) (s z) (t z) i = 0 := by
  apply Freeze.exists_kernel Λ (fun z => mon (g z) (s z) (t z))
  intro a ha
  exact singular I (g ∘ a) (s ∘ a) (t ∘ a) site value hN hI
    (fun j => hA (a j) (ha j)) (fun j => hg (a j) (ha j)) ξ P hp
    (fun j => hm (a j) (ha j))
end
end Aster71.Plane.FreezeTwo
end
noncomputable section
namespace Aster71.Plane.Cramer
set_option linter.all false
open Polynomial
open scoped nonZeroDivisors
variable {k : Type} [Field k]
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
private theorem relprime_local {R S : Type} [CommRing R] [CommRing S]
    [DecompositionMonoid R] [Algebra R S] (M : Submonoid R) [IsLocalization M S]
    (hi : Function.Injective (algebraMap R S)) {a b : R} (hp : IsRelPrime a b) :
    IsRelPrime (algebraMap R S a) (algebraMap R S b) := by
  intro f hfa hfb
  obtain ⟨⟨c,u⟩,hu⟩ := IsLocalization.surj M f
  change f * algebraMap R S u = algebraMap R S c at hu
  have clear (d : R) (h : f ∣ algebraMap R S d) :
      ∃ t : R, IsUnit (algebraMap R S t) ∧ c ∣ d * t := by
    obtain ⟨q,hq⟩ := h
    obtain ⟨⟨n,m⟩,hm⟩ := IsLocalization.surj M q
    change q * algebraMap R S m = algebraMap R S n at hm
    refine ⟨m.val * u.val, ?_, n, hi ?_⟩
    · rw [map_mul]
      exact (IsLocalization.map_units S m).mul (IsLocalization.map_units S u)
    · rw [map_mul, map_mul, map_mul, hq, ← hu, ← hm]
      ac_rfl
  obtain ⟨r,hr,ha⟩ := clear a hfa
  obtain ⟨s,hs,hb⟩ := clear b hfb
  obtain ⟨v,w,hv,hw,he⟩ := exists_dvd_and_dvd_of_dvd_mul ha
  have hvs : v ∣ s := (hp.of_dvd_left hv).dvd_of_dvd_mul_left
    (dvd_trans (show v ∣ c by rw [he]; exact dvd_mul_right _ _) hb)
  apply isUnit_of_dvd_unit (dvd_mul_right f (algebraMap R S u))
  rw [hu, he, map_mul]
  exact (isUnit_of_dvd_unit (_root_.map_dvd (algebraMap R S) hvs) hs).mul
    (isUnit_of_dvd_unit (_root_.map_dvd (algebraMap R S) hw) hr)

private def exchange (k : Type) [Field k] :
    MvPolynomial (Fin 4) k ≃+* (Salt k)[X][X] :=
  ((MvPolynomial.renameEquiv k (Equiv.swap (0 : Fin 4) 1)).toRingEquiv.trans
    (MvPolynomial.finSuccEquiv k 3).toRingEquiv).trans
    (Polynomial.mapEquiv (MvPolynomial.finSuccEquiv k 2).toRingEquiv)

private theorem exchange_apply (P : MvPolynomial (Fin 4) k) :
    exchange k P =
      (MvPolynomial.finSuccEquiv k 3
        (MvPolynomial.rename (Equiv.swap (0 : Fin 4) 1) P)).map
          (MvPolynomial.finSuccEquiv k 2).toRingHom := rfl

private theorem succ_const (a : k) (n : ℕ) :
    MvPolynomial.finSuccEquiv k n (MvPolynomial.C a) = C (MvPolynomial.C a) :=
  (MvPolynomial.finSuccEquiv k n).commutes a

private def extend (k : Type) [Field k] : (Salt k)[X][X] →+* (Frozen k)[X][X] :=
  mapRingHom (mapRingHom (algebraMap (Salt k) (Frozen k)))

private theorem extend_map (P : (Salt k)[X][X]) :
    extend k P =
      P.map (mapRingHom (algebraMap (Salt k) (Frozen k))) := by
  rfl

private theorem polar_eq (k : Type) [Field k] :
    polar k = (extend k).comp
      (exchange k).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro r
    change polar k (MvPolynomial.C r) = extend k (exchange k (MvPolynomial.C r))
    rw [polar, MvPolynomial.eval₂Hom_C, extend_map, exchange_apply,
      MvPolynomial.rename_C, succ_const, map_C, map_C]
    change C (C (incl k r)) =
      C ((MvPolynomial.finSuccEquiv k 2 (MvPolynomial.C r)).map _)
    rw [succ_const, map_C]
    rfl
  · intro i
    change polar k (MvPolynomial.X i) = extend k (exchange k (MvPolynomial.X i))
    rw [polar, MvPolynomial.eval₂Hom_X', extend_map, exchange_apply, MvPolynomial.rename_X]
    fin_cases i
    · change C «X» = ((MvPolynomial.finSuccEquiv k 3
        (MvPolynomial.X (Fin.succ (0 : Fin 3)))).map _).map _
      rw [MvPolynomial.finSuccEquiv_X_succ, map_C, map_C]
      change C «X» = C ((MvPolynomial.finSuccEquiv k 2 (MvPolynomial.X 0)).map _)
      rw [MvPolynomial.finSuccEquiv_X_zero, map_X]
    · change «X» = ((MvPolynomial.finSuccEquiv k 3 (MvPolynomial.X 0)).map _).map _
      rw [MvPolynomial.finSuccEquiv_X_zero, map_X, map_X]
    · change C (C _) = ((MvPolynomial.finSuccEquiv k 3
        (MvPolynomial.X (Fin.succ (Fin.succ (0 : Fin 2))))).map _).map _
      rw [MvPolynomial.finSuccEquiv_X_succ, map_C, map_C]
      change C (C _) = C ((MvPolynomial.finSuccEquiv k 2
        (MvPolynomial.X (Fin.succ (0 : Fin 2)))).map _)
      rw [MvPolynomial.finSuccEquiv_X_succ, map_C]
    · change C (C _) = ((MvPolynomial.finSuccEquiv k 3
        (MvPolynomial.X (Fin.succ (Fin.succ (1 : Fin 2))))).map _).map _
      rw [MvPolynomial.finSuccEquiv_X_succ, map_C, map_C]
      change C (C _) = C ((MvPolynomial.finSuccEquiv k 2
        (MvPolynomial.X (Fin.succ (1 : Fin 2)))).map _)
      rw [MvPolynomial.finSuccEquiv_X_succ, map_C]

private theorem extend_inj (k : Type) [Field k] :
    Function.Injective (extend k) := by
  intro p q h
  rw [extend_map,extend_map] at h
  exact Polynomial.map_injective _ (Polynomial.map_injective _
    (IsFractionRing.injective (Salt k) (Frozen k))) h

theorem polar_injective (k : Type) [Field k] : Function.Injective (polar k) := by
  rw [polar_eq]
  exact (extend_inj k).comp (exchange k).injective

theorem polar_natDegree (F : MvPolynomial (Fin 4) k) :
    (polar k F).natDegree = MvPolynomial.degreeOf 1 F := by
  rw [polar_eq, RingHom.comp_apply, extend_map]
  rw [natDegree_map_eq_of_injective (show Function.Injective
      (mapRingHom (algebraMap (Salt k) (Frozen k))) from
        Polynomial.map_injective _ (IsFractionRing.injective (Salt k) (Frozen k)))]
  change (exchange k F).natDegree = _
  rw [exchange_apply, natDegree_map_eq_of_injective (show Function.Injective
    (MvPolynomial.finSuccEquiv k 2).toRingHom from (MvPolynomial.finSuccEquiv k 2).injective),
    MvPolynomial.natDegree_finSuccEquiv]
  exact MvPolynomial.degreeOf_rename_of_injective (Equiv.swap (0 : Fin 4) 1).injective 1

private theorem ufd_decomp (R : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] :
    DecompositionMonoid R := inferInstance

theorem polar_prime {A B : MvPolynomial (Fin 4) k} (hp : IsRelPrime A B) :
    IsRelPrime (polar k A) (polar k B) := by
  classical
  let M := nonZeroDivisors (Salt k)
  letI : Algebra (Salt k)[X] (Frozen k)[X] := Polynomial.algebra _ _
  letI : Algebra (Salt k)[X][X] (Frozen k)[X][X] := Polynomial.algebra _ _
  letI hloca := Polynomial.isLocalization M (Frozen k)
  letI hlocb := Polynomial.isLocalization (M.map C) (Frozen k)[X]
  rw [polar_eq, RingHom.comp_apply, RingHom.comp_apply]
  let M₁ := M.map (C : Salt k →+* (Salt k)[X])
  let M₂ := M₁.map (C : (Salt k)[X] →+* (Salt k)[X][X])
  letI h₁ := ufd_decomp (Salt k)[X][X]
  apply relprime_local (R := (Salt k)[X][X]) (S := (Frozen k)[X][X]) M₂ (extend_inj k)
  change IsRelPrime (exchange k A) (exchange k B)
  apply IsRelPrime.of_map (exchange k).symm
  simpa using hp

theorem polar_resultant {A B : MvPolynomial (Fin 4) k} {δ : ℕ}
    (hp : IsRelPrime A B) (hb : B ≠ 0)
    (he : δ = max (MvPolynomial.degreeOf 1 A) (MvPolynomial.degreeOf 1 B + 1)) :
    resultant (polar k A) (polar k B) δ (δ - 1) ≠ 0 := by
  rw [← polar_natDegree, ← polar_natDegree B] at he
  by_cases ha : δ = (polar k A).natDegree
  · have hx : 0 < (polar k A).natDegree := by omega
    rw [ha]
    exact Koala29.Contact.resultant_ne_of_isRelPrime hx (by omega) (polar_prime hp)
  · have hx : δ - 1 = (polar k B).natDegree := by omega
    have hb' : polar k B ≠ 0 := by
      intro h
      exact hb (polar_injective k (h.trans (map_zero _).symm))
    rw [resultant_comm, hx]
    apply mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    exact Koala29.Contact.resultant_ne_of_relPrime hb' (polar_prime hp).symm (by omega)

end Aster71.Plane.Cramer
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial Finset Freeze
open MvPolynomial (degreeOf)
open scoped Classical
variable {k K : Type} [Field k] [Field K]
variable {A B A₀ B₀ : Form k} {ξ : k} {U V R W : k[X]}
open Euler.Simple (applyTo)
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
private theorem size_factor {D : Form k} (hd : D≠0) (h : First.Sized 170 1 1 (D*A)) :
    First.Sized 170 1 1 A := by
  by_cases hz : A=0
  · simp [First.Sized,hz]
  unfold First.Sized at h ⊢
  rw [MvPolynomial.degreeOf_mul_eq hd hz,MvPolynomial.degreeOf_mul_eq hd hz,
    MvPolynomial.degreeOf_mul_eq hd hz] at h
  omega

variable {Γ : Finset k} {g : k → k[X]} {S T : k → k}

theorem Thin.reduce (ht : Thin Γ g S T)
    (hl : 45180000000000000 ≤ Γ.card)
    (hn : A≠0 ∨ B≠0) (ha : First.Sized 170 1 1 A) (hb : First.Sized 170 1 1 B)
    (he : ∀ z∈Γ,applyTo (g z) (S z) (T z) A =
        applyTo (g z) (S z) (T z) B * (g z).derivative) :
    ∃ Δ ⊆ Γ, 45000000000000000 ≤ Δ.card ∧
    ∃ F G : Form k, G≠0 ∧ IsRelPrime F G ∧
      First.Sized 170 1 1 F ∧ First.Sized 170 1 1 G ∧
      (∀ z∈Δ,applyTo (g z) (S z) (T z) F =
        applyTo (g z) (S z) (T z) G * (g z).derivative) ∧
      (∀ z∈Δ,applyTo (g z) (S z) (T z) G ≠ 0) := by
  have hB : B ≠ 0 := by
    intro h
    have hc := ht Γ Subset.rfl A (hn.resolve_right (not_not.mpr h)) ha
      (fun z hz => by rw [he z hz,h,map_zero,zero_mul])
    omega
  let Δ := Γ.filter fun z => applyTo (g z) (S z) (T z) B ≠ 0
  have hm := ht (Γ.filter fun z => applyTo (g z) (S z) (T z) B = 0)
    (Finset.filter_subset ..) B hB hb (fun z hz => (Finset.mem_filter.mp hz).2)
  have hd : 45000000000000000 ≤ Δ.card := by
    have hc := Finset.card_filter_add_card_filter_not (s:=Γ)
      (p:=fun z => applyTo (g z) (S z) (T z) B = 0)
    change _ + Δ.card = Γ.card at hc
    omega
  obtain ⟨F,G,D,hcop,hF,hG⟩ := UniqueFactorizationMonoid.exists_reduced_factors' A B hB
  have hp : D*G ≠ 0 := hG.symm ▸ hB
  have hd' := left_ne_zero_of_mul hp
  have hs (z : k) (hz : z∈Δ) : applyTo (g z) (S z) (T z) D *
      applyTo (g z) (S z) (T z) G ≠ 0 := by
    rw [←map_mul,hG]
    exact (Finset.mem_filter.mp hz).2
  refine ⟨Δ, Finset.filter_subset .., hd, F,G,right_ne_zero_of_mul hp,hcop,
    size_factor hd' (hF.symm ▸ ha),size_factor hd' (hG.symm ▸ hb),?_,
    fun z hz => right_ne_zero_of_mul (hs z hz)⟩
  intro z hz
  apply mul_left_cancel₀ (left_ne_zero_of_mul (hs z hz))
  rw [←mul_assoc,←map_mul,←map_mul,hF,hG]
  exact he z (Finset.mem_filter.mp hz).1

structure Firm {α : Type} (Γ : Finset k) (g : k → k[X]) (S T : k → k)
    (I : Finset α) (site value : α → k) (A B : Form k) : Prop where
  large : 45000000000000000 ≤ Γ.card
  size : I.card≤262144
  hits : ∀ z∈Γ,178305 ≤ (I.filter fun i => (g z).eval (site i)=value i).card
  sites : Set.InjOn site ↑I
  inj : Set.InjOn g ↑Γ
  degrees : ∀ z∈Γ,(g z).natDegree≤132162
  live : B≠0
  reduced : IsRelPrime A B
  num : First.Sized 171 1 1 A
  den : First.Sized 171 1 1 B
  equation : ∀ z∈Γ,applyTo (g z) (S z) (T z) A =
        applyTo (g z) (S z) (T z) B * (g z).derivative
  reg : ∀ z∈Γ,applyTo (g z) (S z) (T z) B ≠ 0

def Closed (k : Type) [Field k] : Prop :=
  ∀ {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {A B : Form k},
    Firm Γ g S T I site value A B → False

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer
set_option linter.all false
section
open Polynomial Koala29.Contact.Syl
variable {K : Type} [Field K] {μ : ℕ}
set_option maxHeartbeats 900000
set_option maxRecDepth 9000
private theorem reduced_order {b : K[X][X]} (h : (C «X»)^μ ∣ C «X»*b) :
    (C «X»)^(μ-1) ∣ b := by
  cases μ with
  | zero => simp
  | succ n =>
    rw [pow_succ'] at h
    exact (mul_dvd_mul_iff_left (C_ne_zero.mpr X_ne_zero)).mp h

theorem contact_from_two {P Q : K[X][X]}
    (h : (C «X»)^μ ∣ Q.comp (C «X» * «X») * «X» - P.comp (C «X» * «X»))
    (h' : (C «X»)^μ ∣ Q.comp (C «X» * «X») * («X» - C «X») - P.comp (C «X» * «X»)) :
    Koala29.Contact.Syl.ordinary P (μ-1) ∧ Koala29.Contact.Syl.ordinary Q (μ-1) ∧
      (0 < μ → Koala29.Contact.Syl.ordinary (C «X» * P - «X» * Q) (μ-1+2)) := by
  have hb : (C «X»)^(μ-1) ∣ Q.comp (C «X» * «X») := by
    apply reduced_order (μ:=μ)
    convert dvd_sub h h' using 1
    ring
  have ha : (C «X»)^(μ-1) ∣ P.comp (C «X» * «X») := by
    have hw := dvd_trans (pow_dvd_pow _ (Nat.sub_le μ 1)) h
    convert dvd_sub (dvd_mul_of_dvd_left hb «X») hw using 1
    ring
  refine ⟨ordinary_of_dilate ha,ordinary_of_dilate hb,fun hm => ordinary_of_dilate ?_⟩
  rw [sub_comp,mul_comp,mul_comp,C_comp,X_comp,show μ-1+2=1+μ by omega,pow_add,pow_one]
  convert mul_dvd_mul_left (C «X») (dvd_neg.mpr h) using 1
  ring

end
section
open Polynomial Koala29.Contact.Syl QuadTaylor.Euler.Simple
variable {k : Type} [Field k] {μ : ℕ} {α r : k}
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
private def crossing (α : k) (w v : (Frozen k)[X][X]) : Poly k →+* (Frozen k)[X][X] :=
  MvPolynomial.eval₂Hom
    (Polynomial.eval₂RingHom (C.comp (C.comp (incl k))) (C («X» + C (incl k α))))
    ![w,v,C (C (algebraMap (Salt k) (Frozen k) (mx 0))),
      C (C (algebraMap (Salt k) (Frozen k) (mx 1)))]

private theorem crossing_dx (α : k) (w v : (Frozen k)[X][X]) :
    crossing α w v (mc («X»-C α)) = C «X» := by
  rw [map_sub,map_sub]
  simp [crossing]
  ring

private theorem crossing_embed (α r : k) (w v : (Frozen k)[X][X])
    (hv : C «X» * v + (C «X»)^2*w = C «X» * «X») (A : Four k) :
    crossing α w v (tube α r (embed k A)) =
      (moved (incl k α) (incl k r) (polar k A)).comp (C «X» * «X») := by
  have he : (crossing α w v).comp ((tube α r).comp (embed k)) =
      (compRingHom (C «X» * «X»)).comp ((moved (incl k α) (incl k r)).comp (polar k)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [crossing,tube,embed,polar,moved_cast]
    intro i
    fin_cases i
    · simp [crossing,tube,embed,polar,moved_cast]
    · have hx : moved (incl k α) (incl k r) «X» = «X» + C (C (incl k r)) := by
        rw [moved_def,map_X,taylor_X]
      simp [crossing,tube,embed,polar,hx,add_comp]
      have hd := crossing_dx α w v
      simp [crossing] at hd
      rw [hd,add_assoc,hv,add_comm]
    · simp [crossing,tube,embed,polar,moved_cast]
    · simp [crossing,tube,embed,polar,moved_cast]
  exact DFunLike.congr_fun he A

private theorem crossing_law {A B : Four k}
    (h : mc ((«X»-C α)^μ) ∣ tube α r (law A B))
    (w v : (Frozen k)[X][X]) (hv : C «X»*v + (C «X»)^2*w = C «X»*«X») :
    (C «X»)^μ ∣ (moved (incl k α) (incl k r) (polar k B)).comp (C «X» * «X») * v -
      (moved (incl k α) (incl k r) (polar k A)).comp (C «X» * «X») := by
  have he := map_dvd (crossing α w v) h
  have hvel : crossing α w v (tube α r (mx 1)) = v := by simp [crossing,tube]
  rw [map_pow,map_pow,crossing_dx,law_eq,map_sub,map_mul,map_sub,map_mul,
    crossing_embed α r w v hv,hvel,crossing_embed α r w v hv] at he
  exact he

theorem center_contact {A B : Four k}
    (h : mc ((«X»-C α)^μ) ∣ tube α r (law A B)) :
    Koala29.Contact.Syl.ordinary (moved (incl k α) (incl k r) (polar k A)) (μ-1) ∧
    Koala29.Contact.Syl.ordinary (moved (incl k α) (incl k r) (polar k B)) (μ-1) ∧
    (0 < μ → Koala29.Contact.Syl.ordinary (C «X» * moved (incl k α) (incl k r) (polar k A) -
      «X» * moved (incl k α) (incl k r) (polar k B)) (μ-1+2)) :=
  contact_from_two (crossing_law h 0 «X» (by ring)) (crossing_law h 1 («X»-C «X») (by ring))

theorem center_contact_pow {A B : Four k}
    (h : mc («X»-C α)^μ ∣ tube α r (law A B)) :
    Koala29.Contact.Syl.ordinary (moved (incl k α) (incl k r) (polar k A)) (μ-1) ∧
    Koala29.Contact.Syl.ordinary (moved (incl k α) (incl k r) (polar k B)) (μ-1) ∧
    (0 < μ → Koala29.Contact.Syl.ordinary (C «X» * moved (incl k α) (incl k r) (polar k A) -
      «X» * moved (incl k α) (incl k r) (polar k B)) (μ-1+2)) :=
  center_contact (by rw [map_pow]; exact h)

end
end Aster71.Plane.Cramer
end
namespace Aster71.Plane.Cramer
open Polynomial
variable {S : Type*} [CommRing S]
/-- Replace the first `n` columns of the right Sylvester block using the transformed polynomial. -/
noncomputable def partialSylvester (R P : S[X]) (x : S) (e q n : ℕ) :
    Matrix (Fin (e+q)) (Fin (e+q)) S :=
  Matrix.of fun i j => j.addCases
    (fun a => sylvester R P e q i (a.castAdd q))
    (fun b => if b.val < n then sylvester (C x*R-«X»*P) P e q i (b.natAdd e)
      else sylvester R P e q i (b.natAdd e))

@[simp] theorem partialSylvester_left (R P : S[X]) (x : S) (e q n : ℕ)
    (i : Fin (e+q)) (j : Fin e) :
    partialSylvester R P x e q n i (j.castAdd q) = sylvester R P e q i (j.castAdd q) := by
  simp [partialSylvester]

@[simp] theorem partialSylvester_right (R P : S[X]) (x : S) (e q n : ℕ)
    (i : Fin (e+q)) (j : Fin q) :
    partialSylvester R P x e q n i (j.natAdd e) =
      if j.val < n then sylvester (C x*R-«X»*P) P e q i (j.natAdd e)
      else sylvester R P e q i (j.natAdd e) := by
  simp [partialSylvester]

private theorem shifted_column (R P : S[X]) (x : S) {e q : ℕ} (he : q+1 ≤ e) (hp : q+1=e ∨ P.natDegree≤q)
    (i : Fin (e+q)) (j : Fin q) :
    sylvester (C x*R-«X»*P) P e q i (j.natAdd e) =
      x*sylvester R P e q i (j.natAdd e) -
        sylvester R P e q i ((⟨j.val+1,by omega⟩ : Fin e).castAdd q) := by
  simp only [sylvester,Matrix.of_apply,Fin.addCases_right,Fin.addCases_left,
    Set.mem_Icc,coeff_sub,coeff_C_mul]
  split_ifs with h₁ h₂ h₂
  · rw [show i.val-j.val = (i.val-(j.val+1))+1 by omega,coeff_X_mul]
  · by_cases hij : i.val=j.val
    · rw [show i.val-j.val = 0 by omega,coeff_X_mul_zero,sub_zero]
    rw [show i.val-j.val = (i.val-(j.val+1))+1 by omega,coeff_X_mul,
      coeff_eq_zero_of_natDegree_lt (show P.natDegree < i.val-(j.val+1) by omega),sub_zero]
  · omega
  · simp

/-- Scaling each replaced right column contributes one factor of `x`.
Subtracting the corresponding left column keeps the determinant unchanged. -/
theorem det_partialSylvester_of_le (R P : S[X]) (x : S) {e q n : ℕ}
    (he : q+1 ≤ e) (hp : q+1=e ∨ P.natDegree≤q) (hn : n ≤ q) :
    (partialSylvester R P x e q n).det = x^n * resultant R P e q := by
  induction n with
  | zero =>
    have h₀ : partialSylvester R P x e q 0 = sylvester R P e q := by
      ext i j
      induction j using Fin.addCases <;> simp
    simp [h₀,resultant]
  | succ n ih =>
    let j : Fin q := ⟨n,by omega⟩
    let l : Fin e := ⟨n+1,by omega⟩
    let r := j.natAdd e
    let s := l.castAdd q
    have hne : r ≠ s := by
      intro h
      have h' := congrArg Fin.val h
      simp only [r,s,Fin.val_natAdd,Fin.val_castAdd] at h'
      omega
    let M := partialSylvester R P x e q n
    let N := M.updateCol r (x • fun i => M i r)
    have hstep : partialSylvester R P x e q (n+1) =
        N.updateCol r (fun i => N i r + (-1 : S) • N i s) := by
      ext i k
      induction k using Fin.addCases with
      | left k =>
        have hk : k.castAdd q ≠ r := by
          intro h
          have h' := congrArg Fin.val h
          simp only [r,Fin.val_castAdd,Fin.val_natAdd] at h'
          omega
        simp [N,M,hk]
      | right k =>
        by_cases hk : k = j
        · subst k
          have hj₁ : j.val < n+1 := by simp [j]
          have hj₀ : ¬ j.val < n := by simp [j]
          rw [partialSylvester_right,ite_eq_left hj₁,show j.natAdd e = r from rfl,
            Matrix.updateCol_self]
          dsimp only [N]
          rw [Matrix.updateCol_self,Matrix.updateCol_ne hne.symm]
          simp only [Pi.smul_apply,smul_eq_mul,neg_one_mul,← sub_eq_add_neg,
            M,r,s,partialSylvester_right,partialSylvester_left,ite_eq_right hj₀]
          exact shifted_column R P x he hp i j
        · have hk' : k.natAdd e ≠ r := by
            simpa [r,Fin.ext_iff] using hk
          have hkn : k.val ≠ n := fun h => hk (Fin.ext h)
          have heq : (k.val < n+1) ↔ (k.val < n) := by omega
          simp [N,M,hk',heq]
    calc
      _ = N.det := by rw [hstep,Matrix.det_updateCol_add_smul_self N hne]
      _ = x*M.det := by
        dsimp only [N]
        rw [Matrix.det_updateCol_smul,Matrix.updateCol_eq_self]
      _ = _ := by
        change x*(partialSylvester R P x e q n).det = _
        rw [ih (by omega),pow_succ',mul_assoc]


end Aster71.Plane.Cramer
noncomputable section
namespace Aster71.Plane.Cramer
set_option linter.all false
section
open Polynomial Finset Koala29.Contact.Syl
variable {K:Type*} [Field K] {A B:K[X][X]} {e q d:ℕ}
set_option maxHeartbeats 1100000
set_option maxRecDepth 10000
private def bonus (e q d:ℕ) (j:Fin (e+q)) : ℕ :=
  j.addCases (fun _ => 0) (fun b => if b.val < d-1 then 2 else 0)

private theorem bonus_sum (hd:d-1≤q) :
    ∑ j:Fin (e+q), bonus e q d j = 2*(d-1) := by
  rw [Fin.sum_univ_add]
  simp only [bonus,Fin.addCases_left,Fin.addCases_right,Finset.sum_const_zero,zero_add]
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hd
  subst q
  rw [Fin.sum_univ_add]
  simp [Fin.val_castAdd,Fin.val_natAdd,Nat.mul_comm]

private theorem bonus_le (i:Fin (e+q)) : bonus e q d i ≤ credit e q d d i := by
  induction i using Fin.addCases with
  | left j => simp [credit,bonus]
  | right j =>
    simp only [credit,bonus,Fin.addCases_right]
    split <;> omega

private theorem boosted_order {M:Matrix (Fin (e+q)) (Fin (e+q)) K[X]}
    (hd:d≤e) (hdq:d-1≤q)
    (hA:Koala29.Contact.Syl.ordinary A d) (hB:Koala29.Contact.Syl.ordinary B d) (hC:Koala29.Contact.Syl.ordinary (C «X»*A-«X»*B) (d+2))
    (hl:∀ (i:Fin (e+q)) (j:Fin e), M i (j.castAdd q)=sylvester A B e q i (j.castAdd q))
    (hr:∀ (i:Fin (e+q)) (j:Fin q), M i (Fin.natAdd e j)=
      if j.val<d-1 then sylvester (C «X»*A-«X»*B) B e q i (Fin.natAdd e j)
      else sylvester A B e q i (Fin.natAdd e j)) :
    («X»:K[X])^(d*d+2*(d-1)) ∣ M.det := by
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  let a (i:Fin (e+q)) := d+d+bonus e q d i-(σ i).val-credit e q d d i
  have h : cone (e+q) (d+d) + (∑ i:Fin (e+q), bonus e q d i) ≤
      (∑ i:Fin (e+q), a i) + (cone e d + cone q d) := by
    rw [←credit_sum,←Finset.sum_add_distrib]
    unfold cone
    rw [←Equiv.sum_comp σ,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hb := bonus_le (d:=d) i
    dsimp only [a]
    omega
  have ha : d*d+2*(d-1)≤∑ i:Fin (e+q), a i := by
    rw [bonus_sum hdq] at h
    have hh := cone_le (q:=q) (d:=d) hd
    omega
  refine dvd_trans (pow_dvd_pow _ ha) ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_dvd_prod_of_dvd
  intro i hi
  induction i using Fin.addCases with
  | left j =>
    rw [hl]
    simpa only [a,bonus,Fin.addCases_left,Nat.add_zero] using
      entry hA hB (σ (j.castAdd q)) (j.castAdd q)
  | right j =>
    rw [hr]
    split
    · next hj =>
      simpa only [a,bonus,Fin.addCases_right,if_pos hj,credit,show d+2+d=d+d+2 by omega] using
        entry hC hB (σ (Fin.natAdd e j)) (Fin.natAdd e j)
    · next hj =>
      simpa only [a,bonus,Fin.addCases_right,if_neg hj,Nat.add_zero] using
        entry hA hB (σ (Fin.natAdd e j)) (Fin.natAdd e j)

private theorem remove_factor {M:Matrix (Fin (e+q)) (Fin (e+q)) K[X]}
    (h : («X»:K[X])^(d*d+2*(d-1)) ∣ M.det)
    (hm : M.det=(«X»:K[X])^(d-1)*resultant A B e q) :
    («X»:K[X])^(d*d+(d-1)) ∣ resultant A B e q := by
  rw [hm, show d*d+2*(d-1)=(d-1)+(d*d+(d-1)) by omega, pow_add,
    mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at h
  exact h

theorem order_boost_of_le (hq:q+1≤e) (hd:d≤q+1)
    (ha:A.natDegree≤e) (hb:B.natDegree≤q)
    (hA:Koala29.Contact.Syl.ordinary A d) (hB:Koala29.Contact.Syl.ordinary B d) (hC:Koala29.Contact.Syl.ordinary (C «X»*A-«X»*B) (d+2)) :
    («X»:K[X])^(d*d+(d-1)) ∣ resultant A B e q := by
  have hdq : d-1≤q := by omega
  refine remove_factor (M:=partialSylvester A B «X» e q (d-1)) ?_
    (det_partialSylvester_of_le A B «X» hq (Or.inr hb) hdq)
  refine boosted_order (hd.trans hq) hdq hA hB hC ?_ ?_
  · intro i j
    rw [partialSylvester_left]
  intro i j
  rw [partialSylvester_right]

theorem order_boost (he:1≤e) (hq:q+1=e) (hd:d≤e)
    (ha:A.natDegree≤e) (hb:B.natDegree≤q)
    (hA:Koala29.Contact.Syl.ordinary A d) (hB:Koala29.Contact.Syl.ordinary B d) (hC:Koala29.Contact.Syl.ordinary (C «X»*A-«X»*B) (d+2)) :
    («X»:K[X])^(d*d+(d-1)) ∣ resultant A B e q :=
  order_boost_of_le hq.le (by omega) ha hb hA hB hC

end
section
open Polynomial Koala29.Contact.Syl Finset
variable {K : Type} [Field K] {P Q : K[X][X]} {a b : K} {μ δ d : ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
private theorem unmove (a b : K) (P : K[X][X]) :
    moved (-a) (-b) (moved a b P) = P := by
  have h : (moved (-a) (-b)).comp (moved a b) = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro u
      simp only [RingHom.comp_apply,moved_cast,taylor_taylor,neg_add_cancel,taylor_zero,
        RingHom.id_apply]
    simp only [RingHom.comp_apply,moved_def,map_X,taylor_X,RingHom.id_apply]
    simp [map_C,taylor_C]
  exact DFunLike.congr_fun h P

private theorem vertical_factor (ho : Koala29.Contact.Syl.ordinary (moved a b P) d)
    (hd : P.natDegree < d) : C («X»-C a) ∣ P := by
  have hv : C «X» ∣ moved a b P := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    by_cases hi : i ≤ P.natDegree
    · exact dvd_trans (dvd_pow_self _ (show d-i ≠ 0 by omega)) (ho i)
    rw [coeff_eq_zero_of_natDegree_lt (by rw [moved_natDegree]; omega)]
    exact dvd_zero _
  have hz := map_dvd (moved (-a) (-b)) hv
  rw [unmove,moved_cast,taylor_X,map_neg,← sub_eq_add_neg] at hz
  exact hz

private theorem shifted_resultant (a b : K)
    (he : δ=max P.natDegree (Q.natDegree+1)) :
    resultant (moved a b P) (moved a b Q) δ (δ-1) =
      taylor a (resultant P Q δ (δ-1)) := by
  by_cases hp : δ=P.natDegree
  · rw [hp,moved_resultant a b (by omega : Q.natDegree ≤ P.natDegree-1)]
  have hq : δ-1=Q.natDegree := by omega
  rw [hq,resultant_comm,resultant_comm P Q,moved_resultant a b (by omega : P.natDegree ≤ δ),
    taylor_mul,taylor_pow,map_neg,taylor_one,map_one]

private theorem boost_power (μ : ℕ) :
    μ ^ 2 - μ - 1 ≤ (μ-1)*(μ-1)+(μ-1-1) := by
  cases μ with
  | zero => decide
  | succ μ =>
    simp only [Nat.succ_sub_one,pow_two,Nat.succ_eq_add_one,add_mul,mul_add,mul_one,one_mul]
    omega

theorem charge_center (hp : IsRelPrime P Q) (he : δ=max P.natDegree (Q.natDegree+1))
    (hA : Koala29.Contact.Syl.ordinary (moved a b P) (μ-1)) (hB : Koala29.Contact.Syl.ordinary (moved a b Q) (μ-1))
    (hC : 0<μ → Koala29.Contact.Syl.ordinary (C «X»*moved a b P-«X»*moved a b Q) (μ-1+2)) :
    («X»-C a)^(μ^2-μ-1) ∣ resultant P Q δ (δ-1) ∧ μ≤δ+1 := by
  have hd : μ-1≤δ := by
    by_contra! hn
    have hu := hp (vertical_factor hA (by omega)) (vertical_factor hB (by omega))
    exact (prime_X_sub_C a).not_unit (isUnit_C.mp hu)
  refine ⟨?_,by omega⟩
  by_cases hμ : 0<μ
  · rw [← xd_taylor _ _ _,← shifted_resultant a b he]
    exact dvd_trans (pow_dvd_pow _ (boost_power μ)) (order_boost (by omega) (by omega) hd
      (by rw [moved_natDegree]; omega) (by rw [moved_natDegree]; omega) hA hB (hC hμ))
  simp [show μ=0 by omega]

theorem charge_length {ι : Type*} {I : Finset ι} {site : ι → K} {p : K[X]} {m : ι → ℕ}
    (hp : p≠0) (hi : Set.InjOn site ↑I) (hd : ∀ i∈I,(«X»-C (site i))^(m i) ∣ p) :
    ∑ i∈I,m i ≤ p.natDegree := by
  have hprod : (∏ i∈I,(«X»-C (site i))^(m i)) ∣ p := by
    refine Finset.prod_dvd_of_coprime (fun i hi' j hj' hn => ?_) hd
    exact (isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero_of_ne (fun e => hn (hi hi' hj' e))).isUnit).pow
  have hd' := natDegree_le_of_dvd hprod hp
  rw [natDegree_prod_of_monic _ _ (fun i _ => (monic_X_sub_C (site i)).pow _)] at hd'
  simpa only [natDegree_pow,natDegree_X_sub_C,mul_one] using hd'

end
end Aster71.Plane.Cramer
end
set_option linter.all false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
noncomputable section
namespace Aster71.Plane.Cramer
open Polynomial Finset QuadTaylor.Euler.Simple
open MvPolynomial (degreeOf)
variable {k : Type} [Field k] {ι : Type*} {I : Finset ι} {site value : ι → k}
    {A B : Four k} {δ : ℕ} {μ : ι → ℕ}
theorem contact_budget_of_polar (hp : IsRelPrime (polar k A) (polar k B))
    (hn : resultant (polar k A) (polar k B) δ (δ-1) ≠ 0)
    (he : δ = max (polar k A).natDegree ((polar k B).natDegree + 1))
    (hi : Set.InjOn site ↑I)
    (ht : ∀ i∈I, MvPolynomial.C («X» - C (site i))^(μ i) ∣
      tube (site i) (value i) (law A B)) :
    (∑ i∈I, (μ i ^ 2 - μ i - 1)) ≤ (resultant (polar k A) (polar k B) δ (δ-1)).natDegree ∧
    ∀ i∈I, μ i ≤ δ+1 := by
  have localOrder (i : ι) (h : i∈I) :
      («X»-C (incl k (site i)))^(μ i^2-μ i-1) ∣ resultant (polar k A) (polar k B) δ (δ-1) ∧
      μ i ≤ δ+1 := by
    obtain ⟨hA,hB,hC⟩ := center_contact_pow (ht i h)
    exact charge_center hp he hA hB hC
  have inj : Set.InjOn (fun i => incl k (site i)) ↑I :=
    fun _ hu _ hv e => hi hu hv ((incl k).injective e)
  exact ⟨charge_length hn inj (fun i h => (localOrder i h).1),fun i h => (localOrder i h).2⟩

theorem contact_budget (hp : IsRelPrime A B) (hb : B ≠ 0)
    (he : δ = max (degreeOf 1 A) (degreeOf 1 B + 1)) (hi : Set.InjOn site ↑I)
    (ht : ∀ i∈I, MvPolynomial.C («X» - C (site i))^(μ i) ∣
      tube (site i) (value i) (law A B)) :
    (∑ i∈I, (μ i ^ 2 - μ i - 1)) ≤ (resultant (polar k A) (polar k B) δ (δ-1)).natDegree ∧
    ∀ i∈I, μ i ≤ δ+1 := by
  refine contact_budget_of_polar (polar_prime hp) (polar_resultant hp hb he) ?_ hi ht
  rw [polar_natDegree,polar_natDegree]
  exact he

end Aster71.Plane.Cramer
end
