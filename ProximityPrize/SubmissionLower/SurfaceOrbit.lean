import ProximityPrize.SubmissionLower.SurfaceWindow
set_option Elab.async false
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
set_option maxRecDepth 13500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P J : Ideal (MvPolynomial Coord E)}
  {R F G A Z₀ : MvPolynomial Coord E} {i a : Coord}
  {d : Derivation ℤ E E} {n k : ℕ}

theorem orbit_lower (hP : P.IsPrime) (hsep : pderiv 3 R ∉ P)
    (ht : Tangent ((scalarMotion d R).differential d) P)
    (h : active F 2) (hm : F ∈ P) : dr d 1 (after 3) F ∈ P := by
  have he : (scalarMotion d R).differential d F =
      pderiv 3 R * (Implicit.delta d (after 3) R 3 F) := by
    unfold scalarMotion Motion.differential Implicit.delta
    rw [dr_apply,dr_apply]
    simp only [Implicit.motion,mul_add,mul_sum,mul_assoc]
  have hu := ht F hm
  rw [he,Implicit.delta_formula,h.silent (by decide : (2:Coord) < 3),mul_zero,sub_zero] at hu
  exact (hP.mem_or_mem ((hP.mem_or_mem hu).resolve_left hsep)).resolve_left hsep

theorem advance {w : ℕ} (hP : P.IsPrime) (hsep : pderiv 3 R ∉ P)
    (ht : Tangent ((scalarMotion d R).differential d) P)
    (h : Law F i n w) (hm : F ∈ P) (hi : pderiv i F ∉ P) (hle : i ≤ 2) :
    ∃ g u, g ∈ P ∧ Law g 2 n u ∧ u-2 ≤ w-i.val ∧ pderiv 2 g ∉ P := by
  generalize he : 2-i.val = k
  induction k using Nat.strong_induction_on generalizing i F w with
  | ind k ih =>
    by_cases hi' : i = 2
    · subst i;exact ⟨F,w,hm,h,by omega,hi⟩
    let a : Coord := ⟨i.val+1,by omega⟩
    have ha : i.val+1 = a.val := rfl
    have hh := orbit_lower hP hsep ht (h.upper.weaken hle) hm
    have heq : dr d 1 (after 3) F = dr d 1 (after a) F := by
      rw [dr_apply,dr_apply]
      congr 1
      refine sum_congr rfl fun m _ => ?_
      by_cases hm' : m ≤ i
      · simp only [after,dif_pos (show m < 3 by omega),dif_pos (show m < a by omega)]
      rw [h.upper.silent (by omega : i < m),mul_zero,mul_zero]
    rw [heq] at hh
    obtain ⟨g,u,hg,hl,he',hg'⟩ := ih (2-a.val) (by omega)
      (h.next (d:=d) (follows ha)) hh (by rwa [prolong_pd d h.upper ha]) (by omega) rfl
    exact ⟨g,u,hg,hl,by omega,hg'⟩

theorem parameter [CharP E 2130706433] (hp : P.IsPrime) (hs : pderiv 3 R ∉ P)
    (ht : Tangent ((scalarMotion d R).differential d) P)
    (hm : F ∈ P) (hne : F ≠ 0) (hv : F.degreeOf 3 = 0)
    (hd : F.totalDegree < 2130706433) :
    ∃ g ∈ P, active g 2 ∧ pderiv 2 g ∉ P ∧ (pderiv 2 g).totalDegree ≤ F.totalDegree ∧
      weightedTotalDegree Fin.val (pderiv 2 g) ≤ weightedTotalDegree Fin.val F := by
  have hn := has_variable hp.ne_top hm hne
  let i := F.vars.max' hn
  have hi : i ∈ F.vars := max'_mem _ _
  have hl : i ≤ 2 := by
    by_contra h
    exact mem_vars_iff_degreeOf_ne_zero.mp hi (by rw [show i = 3 by omega,hv])
  have hq : Law F i F.totalDegree (weightedTotalDegree Fin.val F) :=
    ⟨le_rfl,Finset.sup_le_iff.mp le_rfl,fun _ h => le_max' _ _ h⟩
  obtain ⟨f,k,b,hf,hk,hw,hfp,hk'⟩ := hq.descend hi hd hp.ne_top hm
  obtain ⟨g,u,hg,hu,hl',hs'⟩ := advance hp hs ht hf hfp hk' (hk.trans hl)
  refine ⟨g,hg,hu.upper,hs',(ordinary_partial ..).trans ((Nat.sub_le _ _).trans hu.ordinary),?_⟩
  exact (Finset.sup_le_iff.mpr (hu.index.pd 2)).trans (hl'.trans (hw.trans (Nat.sub_le _ _)))

theorem clear_top (ha : active A 2) (hz : active Z₀ 2) (G : MvPolynomial Coord E) :
    ∃ n q, active q 2 ∧ ∀ P : Ideal (MvPolynomial Coord E),
      Z₀ + MvPolynomial.X 3 * A ∈ P → Ideal.Quotient.mk P q =
        Ideal.Quotient.mk P (G * A^n) := by
  induction G using MvPolynomial.induction_on with
  | C x => exact ⟨0,C x,by simp [active],fun _ _ => by simp⟩
  | add f g hf hg =>
    obtain ⟨i,a,ha',he⟩ := hf
    obtain ⟨j,b,hb',he'⟩ := hg
    refine ⟨i+j,a*A^j + b*A^i,?_,fun P h => ?_⟩
    · have hh := kept_iff.mpr ha
      exact kept_iff.mp (by simpa using
        ((kept_iff.mpr ha').mul (hh.pow j)).add ((kept_iff.mpr hb').mul (hh.pow i)))
    rw [map_add,map_mul,map_mul _ b,he P h,he' P h]
    simp only [map_add,map_mul,map_pow,pow_add];ring
  | mul_X f i hf =>
    obtain ⟨n,q,hq,he⟩ := hf
    by_cases hi : i = 3
    · subst i
      refine ⟨n+1,q*(-Z₀),kept_iff.mp ((kept_iff.mpr hq).mul (kept_iff.mpr hz).neg),fun P h => ?_⟩
      have hh := Ideal.Quotient.eq_zero_iff_mem.mpr h
      rw [map_add,map_mul,add_comm,←eq_neg_iff_add_eq_zero] at hh
      rw [map_mul,he P h,map_neg,←hh]
      simp only [pow_succ,map_mul];ring
    have hu : active (MvPolynomial.X i : MvPolynomial Coord E) 2 := by
      intro j hj
      simp only [vars_X,mem_singleton] at hj
      omega
    refine ⟨n,q*MvPolynomial.X i,kept_iff.mp ((kept_iff.mpr hq).mul (kept_iff.mpr hu)),fun P h => ?_⟩
    rw [map_mul,he P h,←map_mul,mul_right_comm]

theorem transfer (hp : P.IsPrime) (hj : J.IsPrime)
    (hs : pderiv 3 R ∉ P) (hs' : pderiv 3 R ∉ J)
    (ht : Tangent ((scalarMotion d R).differential d) P)
    (ht' : Tangent ((scalarMotion d R).differential d) J)
    (he : Projection.base P = Projection.base J) (hf : F ∈ P)
    (hu : active F 2) (hv : pderiv 2 F ∉ P) : J ≤ P := by
  have iff₀ (G : MvPolynomial Coord E) (hg : active G 2) : G ∈ P ↔ G ∈ J := by
    conv_lhs => rw [←Projection.back hg]
    change Projection.sectionAt 0 G ∈ Projection.base P ↔ _
    rw [he]
    change Projection.lower E (Projection.sectionAt 0 G) ∈ J ↔ _
    rw [Projection.back hg]
  have h := orbit_lower hp hs ht hu hf
  have h' := orbit_lower hj hs' ht' hu ((iff₀ F hu).mp hf)
  rw [prolong d F (by rfl : (2:Coord).val+1=(3:Coord).val)] at h h'
  intro g hg
  obtain ⟨n,q,hq,he⟩ := clear_top (active_pd (j:=2) hu) (active.shifted (d:=d) hu) g
  have hjq : q ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp ((he J h').trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ hg)))
  have hpq := (iff₀ q hq).mpr hjq
  have hh := Ideal.Quotient.eq_zero_iff_mem.mp ((he P h).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr hpq))
  exact (hp.mem_or_mem hh).resolve_right fun e => hv (hp.mem_of_pow_mem _ e)
end Aster71.Trace
end
