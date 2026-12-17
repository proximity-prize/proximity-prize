import ProximityPrize.SubmissionLower.PolarT90
import ProximityPrize.SubmissionLower.Fast068

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Band78A1.Chart90
open Finset Polynomial Module
open scoped Classical
open K1_14 (FX Jet)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (SectionField sliceParameter)
open K1_14_2_2_2_4
open MvPolynomial
variable {I : Ideal Ambient}
open K1_14 (Shape)
open K1_14_2_2 (Active sectionDegree RowCaps)
open K1_14_3_2 (ProperPair)
private lemma rank_of_iso {F V W:Type} [Field F] [CommRing V] [CommRing W]
    [Algebra F V] [Algebra F W] (e:V≃ₐ[F]W) (h:Module.Finite F V) :
    Module.Finite F W ∧ finrank F V=finrank F W :=
  ⟨Module.Finite.of_surjective e.toLinearEquiv.toLinearMap e.surjective,e.toLinearEquiv.finrank_eq⟩
lemma polar_bound {P Q:Jet} {s t:Shape} {n:ℕ} (a : Active I)
    (pair:ProperPair P Q) (pc:RowCaps P s) (qc:RowCaps Q t)
    (p:toJet P∈I) (ord:∀w:List Bool,w.length<n → rho (toJet P) w (toJet Q) ∈ I)
    (small:n<K1.p) {X0:Ambient} (e0:pderiv 0 X0=0) (e1:pderiv 1 X0=0)
    (hx:X0∈I) (h3:pderiv 3 X0∉I) (h:pderiv 0 (toJet P)∉I∨pderiv 1 (toJet P)∉I) :
    n*sectionDegree I 1 ≤ s.U*t.J+t.U*s.J := by
  let J := subplane I
  have g : Module.Finite SectionField (PZ I) ∧ sectionDegree I 1=finrank SectionField (PZ I) :=
    rank_of_iso (F:=SectionField) (ordinateEquiv I) a.ordinate_finite
  have eq := g.2
  by_cases zero : sectionDegree I 1 = 0
  · simp [zero]
  have hJ : J ≠ ⊤ := by
    intro ht
    letI : Subsingleton (PZ I) := Ideal.Quotient.subsingleton_iff.mpr ht
    exact zero (eq.trans (Module.finrank_zero_of_subsingleton ..))
  have Jp : J.IsPrime := ((K1_14_2_2_2_4_1.proof.1 I a.prime).resolve_left hJ).1
  letI : Module.Finite SectionField (PZ I) := g.1
  let L : PP := pm (toJet P)
  let R : PP := pm (toJet Q)
  have vs : PlaneProper L R := rowMap_proper .ordinate K1_14_2_2_2_4_1.proof.1 _ _ pair
  have ua : L.degreeOf 0 ≤ s.U ∧ L.degreeOf 1 ≤ s.J := rowMap_caps .ordinate _ _ pc
  have ub : R.degreeOf 0 ≤ t.U ∧ R.degreeOf 1 ≤ t.J := rowMap_caps .ordinate _ _ qc
  obtain ⟨fin,cap⟩:= K1_14_2_2_2_4_3.proof SectionField L R s.U s.J t.U t.J vs
    ua.1 ua.2 ub.1 ub.2
  letI : Module.Finite SectionField (PP ⧸ Ideal.span ({L,R}:Set PP)) := fin
  have hn : ∀j:ℕ,j≤n → j≠0 → (j:PP)∉J := by
    intro j hj ne mem
    letI : J.IsPrime := Jp
    have e := Ideal.Quotient.eq_zero_iff_mem.mpr mem
    rw [map_natCast,← map_natCast (algebraMap SectionField (PP ⧸ J)),
      ← map_zero (algebraMap SectionField (PP ⧸ J))] at e
    have h0 := (algebraMap SectionField (PP ⧸ J)).injective e
    have cc : CharP SectionField K1.p := inferInstance
    have dvd := (CharP.cast_eq_zero_iff SectionField K1.p j).mp h0
    exact (Nat.not_le_of_lt (lt_of_le_of_lt hj small)) (Nat.le_of_dvd (by omega) dvd)
  have hz : gone (tD (toJet P)) J n L := by
    intro i hi
    cases i with
    | zero => exact Ideal.mem_map_of_mem pm p
    | succ i =>
      have e : (tD (toJet P) : PP→PP)^[i+1] L=0:=by
        clear hi
        induction i with
        | zero => exact bracket_self _ _ _
        | succ i ih => rw [Function.iterate_succ_apply',ih,map_zero]
      exact e.symm ▸ J.zero_mem
  have hr : gone (tD (toJet P)) J n R :=
    fun i hi => tD_kill (fun w e => ord w (by omega))
  rw [eq]
  exact (length_lower (bracket_leib _ _ _) SectionField Jp hn
    (Ideal.mem_map_of_mem pm hx) (tD_zero e0 e1 a.prime Jp h3 h) hz hr).trans cap

end Band78A1.Chart90
end

