import ProximityPrize.SubmissionLower.Retain6990
import ProximityPrize.SubmissionLower.Far6978Banks
import ProximityPrize.SubmissionLower.Basis91

/-!
Price opening cuts after adding the auxiliary order-one rows. The tracing
and proper-pair accounting are adapted from gunjoh001's Apache-2.0
submission 8991a39f-a753-47cb-aeb3-6ecbe7f1583e.
-/
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.Trace6990
noncomputable section

open Finset Polynomial
open K1 (I K)
open K1_14 (L Jet Shape Seeds Equation jetAt)
open K1_14_1 (PoleData CRTLift nodeL MarkResidues)
open K1_14_2 (Ambient toJet OnJet)
open K1_14_2_2 (RowCaps Fits)
open P1_7_4_1 (IntroFactors SectionGeometry factorTariff own_caps
  own_J_le_B residual_tariff irreducible_cut)
open _root_.Band78A1.Early80 (System trace_collect traced_cover)
open Lower6960.HelperSource (WidthGuard width_at_height)
open Lower6960.Far6978RescueGeometry (Model Family word contact_at_mark zero_of_contact)
open scoped Classical Polynomial

/-- A cutter is any admitted row that the factor fails to divide. -/
def Breaks (tests : Jet → Prop) (f : Jet) : Prop :=
  ∃ Q, tests Q ∧ ¬ f ∣ Q

def Through (D : Finset Jet) (tests : Jet → Prop) (J : Ideal Ambient) : Prop :=
  ∃ f ∈ D, toJet f ∈ J ∧ Breaks tests f

/-- Use the whole finite-dimensional test family in the retention predicate.
Each discarded factor contributes at most one proper intersection. -/
theorem discard {P : Jet} {D : Finset Jet} (facts : IntroFactors P D)
    {s : Shape} (js : s.J ≤ s.B) (tests : Jet → Prop)
    (caps : ∀ Q, tests Q → RowCaps Q s) :
    let T := D.filter (fun f => ¬ Breaks tests f)
    ∃ S : Finset (Ideal Ambient), SectionGeometry S ∧
      Fits S (fun k => ∑ f ∈ D \ T, factorTariff s k f) ∧
      (∀ J ∈ S, Through D tests J) ∧
      (∀ J ∈ S, ∃ f Q, f ∈ D \ T ∧ tests Q ∧ ¬ f ∣ Q ∧ toJet f ∈ J ∧ toJet Q ∈ J) ∧
      ∀ z R, (∀ Q, tests Q → jetAt Q z R = 0) →
        (∃ f ∈ D, jetAt f z R = 0) →
        (∃ J ∈ S, OnJet J z R) ∨ ∃ f ∈ T, jetAt f z R = 0 := by
  classical
  dsimp only
  let T := D.filter (fun f => ¬ Breaks tests f)
  obtain ⟨S,geom,fit,trace,cover⟩ := trace_collect
    (fun J => ∃ f Q, f ∈ D \ T ∧ tests Q ∧ ¬ f ∣ Q ∧ toJet f ∈ J ∧ toJet Q ∈ J)
    (D \ T) (fun f k => factorTariff s k f)
    (fun f z R => jetAt f z R = 0 ∧ ∀ Q, tests Q → jetAt Q z R = 0) (by
      intro f df
      obtain ⟨inD,out⟩ := mem_sdiff.mp df
      have breaks : Breaks tests f := by
        by_contra no
        exact out (mem_filter.mpr ⟨inD,no⟩)
      obtain ⟨Q,test,avoid⟩ := breaks
      have ir := (facts.factors f inD).1
      obtain ⟨S,geom,trace,fit,cover⟩ := traced_cover (irreducible_cut ir avoid)
        (own_J_le_B ir.ne_zero) js (own_caps f) (caps Q test)
      refine ⟨S,geom,?_,?_,?_⟩
      · intro k
        exact (fit k).trans_eq (residual_tariff f s js k)
      · intro J hJ
        exact ⟨f,Q,df,test,avoid,(trace J hJ).1,(trace J hJ).2⟩
      · intro z R hr
        exact cover z R hr.1 (hr.2 Q test))
  refine ⟨S,geom,fit,?_,trace,?_⟩
  · intro J hJ
    obtain ⟨f,Q,df,test,avoid,onF,_⟩ := trace J hJ
    exact ⟨f,(mem_sdiff.mp df).1,onF,Q,test,avoid⟩
  · rintro z R zeros ⟨f,inD,hf⟩
    by_cases mem : f ∈ T
    · exact Or.inr ⟨f,mem,hf⟩
    · exact Or.inl (cover f (mem_sdiff.mpr ⟨inD,mem⟩) z R ⟨hf,zeros⟩)

/-- The early rank exits may use a cutter chosen for the factor, provided
every candidate cutter is available on the whole batch. -/
theorem system {P : Jet} (nz : P ≠ 0) {D : Finset Jet} (facts : IntroFactors P D)
    {s : Shape} (main : RowCaps P s) (tests : Jet → Prop)
    (caps : ∀ Q, tests Q → RowCaps Q s) {S : Finset (Ideal Ambient)}
    (hit : ∀ J ∈ S, Through D tests J)
    (on : ∀ J ∈ S, ∀ Q, tests Q → toJet Q ∈ J) :
    System S s := by
  let : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let : UniqueFactorizationMonoid Equation := Polynomial.uniqueFactorizationMonoid (D := Seeds)
  let : UniqueFactorizationMonoid Jet := Polynomial.uniqueFactorizationMonoid (D := Equation)
  let T := D.filter (Breaks tests)
  let product := ∏ f ∈ T, f
  have sub : T ⊆ D := filter_subset _ _
  have div : product ∣ P := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro f hf g hg ne
      exact facts.pairwise (sub hf) (sub hg) ne
    · intro f hf
      exact (facts.factors f (sub hf)).2.1
  have cap := K1_14_2_2_2_1.divisor_caps nz main div
  have mem : ∀ J ∈ S, toJet product ∈ J := by
    intro J hJ
    obtain ⟨f,hf,has,breaks⟩ := hit J hJ
    exact J.mem_of_dvd (map_dvd toJet (dvd_prod_of_mem (fun f : Jet => f)
      (show f ∈ T from mem_filter.mpr ⟨hf,breaks⟩))) has
  refine ⟨?_,product,cap,mem,ne_zero_of_dvd_ne_zero nz div⟩
  intro G ir
  by_cases d : G ∣ product
  · obtain ⟨f,hf,dvd⟩ := (Prime.dvd_finsetProd_iff ir.prime (fun f : Jet => f)).mp d
    obtain ⟨Q,test,avoid⟩ := (mem_filter.mp hf).2
    have assoc := ir.associated_of_dvd (facts.factors f (sub hf)).1 dvd
    exact ⟨Q,caps Q test,fun J m => on J m Q test,fun h => avoid (assoc.dvd'.trans h)⟩
  · exact ⟨product,cap,mem,d⟩

theorem auxiliary_caps {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {i : Fin 5} {Q : Jet} (row : Retain6990.Rows Crt word i Q) :
    RowCaps Q (Retain6990.bank i).shape :=
  K1_14_1.evaluated_shape Crt word (KoalaRect.rectEvaluated_le Crt word _ _ _ row)

theorem auxiliary_at_mark {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    (lo : 2390 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2619)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z))
    {i : Fin 5} {Q : Jet} (row : Retain6990.Rows Crt (word M) i Q)
    (z : K) (hz : z ∈ Γ) : jetAt Q (M.label z) (F.scalar z) = 0 := by
  let b := Retain6990.bank i
  have width : WidthGuard b 179526 2390 0 := by
    fin_cases i <;> unfold b WidthGuard <;> decide +kernel
  have fit := width_at_height b 179526 2390 M.overhead.toNat 0 lo (by omega) (by simp) width
  have cap := Lower6960.FreeSource.buffered_fit b 179526 M.overhead.toNat 0 fit
  exact zero_of_contact (contact_at_mark F Crt noPole residues
    (KoalaRect.rectEvaluated_le Crt (word M) _ _ _ row) cap z hz)

#print axioms discard
#print axioms system
#print axioms auxiliary_at_mark

end
end Koala6978.Band78A1.Trace6990
