import ProximityPrize.SubmissionLower.RankIncome7066
import ProximityPrize.SubmissionLower.BookShellProjection7065
import ProximityPrize.SubmissionLower.BookRectMetricRouteLattice7054

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Layer.Two
noncomputable section

open Finset Module
open scoped Classical BigOperators
open K1 (K)
open Koala7000.IsolatedJet22J (Poly4 BaseField)
open Koala7014.Bezout4Cap
open Koala7044.Five Koala7044.Seed
open Koala7049.Lift
open Rect Rect.Ladder Rect.Ladder.LocalCount Rect.Ladder.Route Motion
open Persistent.Shell (finite_plane)

variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K} {F : P1.FamilyAt 178798 M Γ}
variable {D w A B ss tt n d j a b : ℕ}

def box (D w A B : ℕ) : System where
  carrier := {f | Size f (cutBox D w A) B}
  zero_mem' := ⟨by simp,fun _ => by simpa using hasCap4_zero (cutBox D w A)⟩
  add_mem' := by intro f g hf hg; exact sum_size hf hg
  smul_mem' := by intro c f hf; exact smul_size hf c

lemma sub_box (hd : d ≤ D) (hj : j ≤ w) (ha : a ≤ A) (hb : b ≤ B) :
    box d j a b ≤ box D w A B := by
  intro f hf
  have h : Size f (cutBox d j a) b := hf
  exact h.mono (show leClass4 (cutBox d j a) (cutBox D w A) from
    ⟨⟨hd,hj,Nat.div_le_div_right hj,hj⟩,ha⟩) hb

def coeffs (D w A B : ℕ) :
    box D w A B →ₗ[BaseField] (Fin (B+1) → plane (Slim.box D w) A) where
  toFun f i := ⟨f.val.coeff i, (show Size f.val (cutBox D w A) B from f.property).cap i⟩
  map_add' := by
    intro f g
    funext i
    apply Subtype.ext
    exact Polynomial.coeff_add _ _ _
  map_smul' := by
    intro c f
    funext i
    apply Subtype.ext
    exact Polynomial.coeff_smul _ _ _

lemma coeffs_injective : Function.Injective (coeffs D w A B) := by
  intro f g h
  apply Subtype.ext
  apply Polynomial.ext
  intro j
  by_cases hj : j < B+1
  · exact congrArg Subtype.val (congrFun h ⟨j,hj⟩)
  have hf : Size f.val (cutBox D w A) B := f.property
  have hg : Size g.val (cutBox D w A) B := g.property
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hf.deg.trans_lt (by omega : B < j)),
    Polynomial.coeff_eq_zero_of_natDegree_lt (hg.deg.trans_lt (by omega : B < j))]

lemma coeffs_surjective : Function.Surjective (coeffs D w A B) := by
  intro y
  let p : Poly5 := ∑ j : Fin (B+1), Polynomial.monomial j.val (y j).val
  have hc (j : Fin (B+1)) : p.coeff j = (y j).val := by
    unfold p
    rw [Polynomial.finsetSum_coeff]
    rw [sum_eq_single j]
    · simp [Polynomial.coeff_monomial]
    · intro i _ hij
      have : i.val ≠ j.val := fun he => hij (Fin.ext he)
      simp [Polynomial.coeff_monomial,this,Ne.symm this]
    · simp
  have hd : p.natDegree ≤ B := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ j.isLt)
  have hs : Size p (cutBox D w A) B := by
    refine ⟨hd,?_⟩
    intro i
    by_cases hi : i < B+1
    · have hh : p.coeff i = (y ⟨i,hi⟩).val := hc ⟨i,hi⟩
      rw [hh]
      exact (y ⟨i,hi⟩).property
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hd.trans_lt (show B < i by omega))]
    exact hasCap4_zero _
  exact ⟨⟨p,hs⟩,funext fun j => Subtype.ext (hc j)⟩

private lemma pi_rank_data {𝕂 P Q : Type} [Field 𝕂] [AddCommGroup P] [AddCommGroup Q]
    [Module 𝕂 P] [Module 𝕂 Q] (U : Submodule 𝕂 P) (V : Submodule 𝕂 Q)
    (n : ℕ) (e : U ≃ₗ[𝕂] (Fin n → V)) (hV : Module.Finite 𝕂 V) :
    Module.Finite 𝕂 U ∧ finrank 𝕂 U = n * finrank 𝕂 V := by
  haveI : Module.Finite 𝕂 V := hV
  refine ⟨Module.Finite.of_injective e.toLinearMap e.injective,?_⟩
  rw [e.finrank_eq]
  simp [Module.finrank_pi_fintype]

private lemma box_data (D w A B : ℕ) :
    Module.Finite BaseField (box D w A B) ∧ finrank BaseField (box D w A B) =
      (B+1)*finrank BaseField (plane (Slim.box D w) A) :=
  pi_rank_data (𝕂:=BaseField) (P:=Poly5) (Q:=Poly4) (box D w A B) (plane (Slim.box D w) A) (B+1)
    (LinearEquiv.ofBijective (coeffs D w A B) ⟨coeffs_injective,coeffs_surjective⟩)
    (finite_plane (Slim.box D w) A)

lemma finite_box : Module.Finite BaseField (box D w A B) := (box_data D w A B).1

lemma box_rank (hw : w ≤ D) :
    2*finrank BaseField (box D w A B) = (A+1)*(B+1)*points D w := by
  rw [(box_data D w A B).2,plane_rank (Slim.chamber_box hw),←twice_count hw]
  ring

private lemma finite_inside {𝕂 V : Type} [Field 𝕂] [AddCommGroup V] [Module 𝕂 V]
    (lower upper : Submodule 𝕂 V) (h : lower ≤ upper) (hf : Module.Finite 𝕂 upper) :
    Module.Finite 𝕂 lower := by
  haveI : Module.Finite 𝕂 upper := hf
  exact Submodule.finiteDimensional_of_le h

lemma dense_sub : denseRows M F D w A B ss tt n ≤ box D w A B :=
  fun _ hf => hf.1

lemma finite_dense : Module.Finite BaseField (denseRows M F D w A B ss tt n) := by
  haveI : Module.Finite BaseField (box D w A B) := finite_box
  exact finite_inside (𝕂:=BaseField) (V:=Poly5) (denseRows M F D w A B ss tt n)
    (box D w A B) dense_sub finite_box

lemma dense_rank (hw : w ≤ D) :
    2*finrank BaseField (denseRows M F D w A B ss tt n) ≤ (A+1)*(B+1)*points D w := by
  haveI : Module.Finite BaseField (box D w A B) := finite_box
  rw [←box_rank hw]
  exact Nat.mul_le_mul_left _ (Submodule.finrank_mono dense_sub)

private lemma map_subrank {𝕂 P : Type} [Field 𝕂] [AddCommGroup P] [Module 𝕂 P]
    (U V inner : Submodule 𝕂 P) (hU : Module.Finite 𝕂 U) (hV : Module.Finite 𝕂 V)
    (hI : Module.Finite 𝕂 inner) (L : P →ₗ[𝕂] P) (hi : Function.Injective L) (hz : inner ≤ V)
    (hall : ∀ f ∈ U, ∃ g ∈ V, f = L g)
    (hmiss : ∀ g ∈ inner, L g ∈ U → L g = 0) :
    finrank 𝕂 U + finrank 𝕂 inner ≤ finrank 𝕂 V := by
  haveI : Module.Finite 𝕂 (inner.map L) := Module.Finite.map _ _
  haveI : Module.Finite 𝕂 (V.map L) := Module.Finite.map _ _
  have hu : U ≤ V.map L := by
    intro f hf
    obtain ⟨g,hg,he⟩ := hall f hf
    exact ⟨g,hg,he.symm⟩
  have hh : U ⊓ inner.map L = ⊥ := by
    apply le_bot_iff.mp
    rintro _ ⟨hf,g,hg,rfl⟩
    exact (Submodule.mem_bot _).mpr (hmiss g hg hf)
  have hd := Submodule.finrank_sup_add_finrank_inf_eq U (inner.map L)
  rw [hh,finrank_bot,add_zero] at hd
  rw [(Submodule.equivMapOfInjective L hi inner).finrank_eq,←hd,
    (Submodule.equivMapOfInjective L hi V).finrank_eq]
  exact Submodule.finrank_mono (sup_le hu (Submodule.map_mono hz))

private lemma rank_of_shift {𝕂 P Q : Type} [Field 𝕂] [AddCommGroup P] [Module 𝕂 P]
    (U V inner : Submodule 𝕂 P) (hU : Module.Finite 𝕂 U) (hV : Module.Finite 𝕂 V)
    (hI : Module.Finite 𝕂 inner) (E : P → Q) (inj : Function.Injective E)
    (shift : Q → Q) (hshift : Function.Injective shift)
    (lift : P → P) (hadd : ∀ f g, lift (f+g) = lift f + lift g)
    (hscale : ∀ (a : 𝕂) f, lift (a • f) = a • lift f)
    (hmove : ∀ f, E (lift f) = shift (E f)) (hz : inner ≤ V)
    (hall : ∀ f ∈ U, ∃ g ∈ V, E f = shift (E g))
    (hmiss : ∀ f ∈ U, ∀ g ∈ inner, E f = shift (E g) → f = 0) :
    finrank 𝕂 U + finrank 𝕂 inner ≤ finrank 𝕂 V := by
  let L : P →ₗ[𝕂] P := { toFun := lift, map_add' := hadd, map_smul' := hscale }
  have hi : Function.Injective L := by
    intro f g h
    change lift f = lift g at h
    exact inj (hshift ((hmove f).symm.trans ((congrArg E h).trans (hmove g))))
  refine map_subrank U V inner hU hV hI L hi hz ?_ ?_
  · intro f hf
    obtain ⟨g,hg,heq⟩ := hall f hf
    exact ⟨g,hg,inj (heq.trans (hmove g).symm)⟩
  intro g hg hf
  exact hmiss (L g) hf g hg (hmove g)

private abbrev Outer (𝕂 : Type) [Field 𝕂] := Polynomial (MvPolynomial (Fin 4) 𝕂)

private lemma poly_subrank {𝕂 : Type} [Field 𝕂] (U V inner : Submodule 𝕂 (Outer 𝕂))
    (hU : Module.Finite 𝕂 U) (hV : Module.Finite 𝕂 V) (hI : Module.Finite 𝕂 inner)
    (y : MvPolynomial (Fin 5) 𝕂) (hy : y ≠ 0) (hz : inner ≤ V)
    (hall : ∀ f ∈ U, ∃ g ∈ V, pack 𝕂 f = y*pack 𝕂 g)
    (hmiss : ∀ f ∈ U, ∀ g ∈ inner, pack 𝕂 f = y*pack 𝕂 g → f = 0) :
    finrank 𝕂 U + finrank 𝕂 inner ≤ finrank 𝕂 V := by
  let L := LinearMap.mulLeft 𝕂 ((pack 𝕂).symm y)
  have he (g : Outer 𝕂) : pack 𝕂 (L g) = y*pack 𝕂 g := by
    change pack 𝕂 ((pack 𝕂).symm y*g) = _
    rw [map_mul,AlgEquiv.apply_symm_apply]
  exact rank_of_shift (𝕂:=𝕂) (P:=Outer 𝕂) (Q:=MvPolynomial (Fin 5) 𝕂) U V inner hU hV hI
    (fun f => pack 𝕂 f) (pack 𝕂).injective (fun q => y*q)
    (fun _ _ h => mul_left_cancel₀ hy h) (fun g => L g) (map_add L)
    (fun c g => map_smul L c g) he hz hall hmiss

lemma mul_bound {x : Jets5} {i : ℕ} {U V inner : System}
    [hU : Module.Finite BaseField U] [hV : Module.Finite BaseField V] [hI : Module.Finite BaseField inner]
    (hx : x ≠ 0) (hz : inner ≤ V)
    (hall : ∀ f ∈ U, ∃ g ∈ V, pack BaseField f = x^i*pack BaseField g)
    (hmiss : ∀ f ∈ U, ∀ g ∈ inner, pack BaseField f = x^i*pack BaseField g → f = 0) :
    finrank BaseField U + finrank BaseField inner ≤ finrank BaseField V :=
  poly_subrank (𝕂:=BaseField) U V inner hU hV hI (x^i) (pow_ne_zero i hx) hz hall hmiss

end
end Koala7054.Layer.Two
