import ProximityPrize.SubmissionLower.Link14Rows
import ProximityPrize.SubmissionLower.Critical01
import ProximityPrize.SubmissionLower.Critical02

/-! Proper sections for the five-jet chart. Every subset has its own
set of common hits. Singleton sections use strictness on the actual
curve or surface, deduced from its affine dimension. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

variable [regime87 : ContactRegime87]

namespace Koala6979.Link14
noncomputable section

open Finset
open K1_13 (Geom Row atJet extend embed)
open K1_13_6 (GenericField separant)
open P1 (K I node)
open Part19 (Messages6979 commonHits)
open Join03 (Word Messages)
open Crit02 (at5 hits miss Shift Equation Equations DoubleSite DoubleSites)
open Koala6978.Jet4 (jetPoint5 evalGeneric5 polyToGeneric)
open Part23 (Caps five)
open MvPolynomial (affineHilbertPolynomial principalCut_natDegree_affineHilbertPolynomial_add_one)
open scoped BigOperators Classical

variable {w:Word} {s:Messages} {A:Finset K} {F:Row 4} {v:Caps 3}
  {Q:Ideal Five} {a:K} {m:ℕ}

def Regular (s:Messages) (A:Finset K) (F:Row 4):=
  ∀ a ∈ A,atJet F (extend (s a)) = 0 ∧ atJet (separant F) (extend (s a)) ≠ 0

theorem Regular.mono (h:Regular s A F) {B:Finset K} (sub:B ⊆ A) :
    Regular s B F:=fun a ha => h a (sub ha)

abbrev slices5 {v:Caps 3} (hv: ∀ i,0 < v i):=five.along GenericField v hv

theorem shift {x:Five} (hv: ∀ i,0 < v i) (hx:x ∈ room v m) :
    Shift (slices5 hv) x m:=five.shift_box hx m le_rfl

theorem dim_point (s:Messages) (a:K) :
    (affineHilbertPolynomial (at5 s a)).natDegree = 0:=by
  let T:=extend (s a)
  let p:Five →ₐ[GenericField] Part23.Jets GenericField 0:=
    MvPolynomial.aeval (fun i => MvPolynomial.C (jetPoint5 T i))
  have he:p.toRingHom = MvPolynomial.C.comp (evalGeneric5 T):=by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [p,evalGeneric5]
    · intro i
      simp [p,evalGeneric5]
  have hs:Function.Surjective p:=by
    intro z
    obtain ⟨c,rfl⟩:= (MvPolynomial.isEmptyAlgEquiv GenericField (Fin 0)).symm.surjective z
    exact ⟨MvPolynomial.C c,by simp [p]⟩
  have eq:at5 s a = RingHom.ker p:=by
    ext x
    change evalGeneric5 T x = 0 ↔ p.toRingHom x = 0
    rw [he,RingHom.comp_apply,map_eq_zero_iff _ (MvPolynomial.C_injective _ _)]
  rw [eq,MvPolynomial.natDegree_affineHilbertPolynomial_ker_of_surjective p hs,Nat.card_fin]

theorem coord_section (hv: ∀ i,0 < v i) (h:Q < at5 s a) :
    ∃ x ∉ Q,x ∈ room v 4 ∧ x ∈ at5 s a:=by
  let t:=jetPoint5 (extend (s a))
  have exh: ∃ i,MvPolynomial.X i - MvPolynomial.C (t i) ∉ Q:=by
    by_contra! all
    let π:=Ideal.Quotient.mk Q
    have e:π = π.comp (MvPolynomial.C.comp (MvPolynomial.eval t)):=by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp
      · intro i
        rw [RingHom.comp_apply,RingHom.comp_apply,MvPolynomial.eval_X]
        apply sub_eq_zero.mp
        rw [← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (all i)
    apply h.not_ge
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π x = 0
    rw [e,RingHom.comp_apply,RingHom.comp_apply,
      show MvPolynomial.eval t x = 0 from hx,map_zero,map_zero]
  obtain ⟨i,hi⟩:=exh
  refine ⟨_,hi,Submodule.sub_mem _ (coord_mem hv (show i.val ≤ 4 from Nat.le_of_lt_succ i.isLt)
    (by decide)) (room_C _),?_⟩
  change MvPolynomial.eval t _ = 0
  simp

private theorem site_poly_aux (fit:Fits F v) (reg:Regular s A F) (i:I)
    (m:ℕ) (hm:0 < m) (hl:m ≤ 133500) (c:GenericField) (b:Fin m → GenericField)
    (hb: ∀ a ∈ A,c + ∑ t,b t * Crit01.physical (Polynomial.hasseDeriv t.val (extend (s a))) =
      Crit01.constant (embed ((s a).eval (node i))) - Crit01.constant (embed (w i))) :
    ∃ y ∈ room v m,∀ a ∈ A,y ∈ at5 s a ↔ (s a).eval (node i) = w i:=by
  obtain ⟨D,hD,N,hN,read⟩:=fit.read (m:=m) hm hl
  let y:=c • D + ∑ t,b t • N t
  refine ⟨y,Submodule.add_mem _ (Submodule.smul_mem _ c hD)
    (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ (b t) (hN t)),?_⟩
  intro a ha
  let T:=extend (s a)
  let e:=evalGeneric5 T
  obtain ⟨nz,re⟩:=read T (reg a ha).1 (reg a ha).2
  have ev:e y = e D *
      (Crit01.constant (embed ((s a).eval (node i))) - Crit01.constant (embed (w i))):=by
    rw [← hb a ha]
    have co (z:GenericField):e (MvPolynomial.C z) = z:=MvPolynomial.eval_C _
    simp only [y,MvPolynomial.smul_eq_C_mul,map_add,map_mul,map_sum,co,mul_add,mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact mul_comm _ _
    · refine sum_congr rfl fun t _ => ?_
      change b t * evalGeneric5 T (N t) = e D * (b t * polyToGeneric (Polynomial.hasseDeriv t.val T))
      rw [re]
      exact mul_left_comm _ _ _
  change e y = 0 ↔ _
  rw [ev,mul_eq_zero,or_iff_right nz,sub_eq_zero]
  exact ⟨fun h => embed.injective (Crit01.constant.injective h),fun h => by rw [h]⟩

/-- The common evaluations leave exactly the indicated Taylor prefix.
The chart reader accepts all lengths up to 133500. -/
theorem site_polynomial (hm:Messages6979 w A s) (many:1 < A.card)
    (fit:Fits F v) (reg:Regular s A F) (i:I) :
    ∃ y ∈ room v (133483 - (commonHits w A s).card),
      ∀ a ∈ A,y ∈ at5 s a ↔ (s a).eval (node i) = w i:=by
  let m:=133483 - (commonHits w A s).card
  have pos:0 < m:=Nat.sub_pos_of_lt (Nat.lt_succ_of_le ((hm.common_le many).trans (by decide : 133474 ≤ 133482)))
  have small:m ≤ 133483:=Nat.sub_le _ _
  obtain ⟨c,b,hb⟩:=Crit01.functional hm i
  exact site_poly_aux (w:=w) fit reg i m pos (small.trans (by decide)) c b hb

theorem equations (hm:Messages6979 w A s) (fit:Fits F v) (reg:Regular s A F)
    (ne:A.Nonempty) (inc: ∀ a ∈ A,Q ≤ at5 s a)
    (dim:0 < (affineHilbertPolynomial Q).natDegree) :
    Equations (slices5 fit.pos) (at5 s) Q w s A 1:=by
  constructor
  · intro single
    obtain ⟨a,ha⟩:=ne
    have lt:Q < at5 s a:=lt_of_le_of_ne (inc _ ha) fun he => by
      rw [he,dim_point] at dim
      exact (Nat.lt_irrefl 0) dim
    obtain ⟨x,hx,bx,h⟩:=coord_section fit.pos lt
    exact ⟨x,hx,shift fit.pos bx,fun b hb => by rw [card_le_one.mp single b hb a ha]; exact h⟩
  · intro i hi
    rw [mul_one]
    by_cases many:1 < A.card
    · obtain ⟨y,hy,eq⟩:=site_polynomial hm many fit reg i
      obtain ⟨a,ha,out⟩:=hi
      refine ⟨y,fun h => out ((eq a ha).mp (inc a ha h)),shift fit.pos hy,?_⟩
      intro b hb
      obtain ⟨hb,hit⟩:=mem_filter.mp hb
      exact (eq _ hb).mpr hit
    obtain ⟨a,ha,out⟩:=hi
    refine ⟨MvPolynomial.C 1,?_,shift fit.pos (room_C _),?_⟩
    · intro h
      have he:=inc _ ha h
      change evalGeneric5 _ (MvPolynomial.C 1) = 0 at he
      exact one_ne_zero ((MvPolynomial.eval_C _).symm.trans he)
    · intro b hb
      obtain ⟨hb,hit⟩:=mem_filter.mp hb
      rw [card_le_one.mp (le_of_not_gt many) b hb a ha] at hit
      exact (out hit).elim

theorem double_sites (hm:Messages6979 w A s) (fit:Fits F v) (reg:Regular s A F)
    (ne:A.Nonempty) (inc: ∀ a ∈ A,Q ≤ at5 s a)
    (hp:Q.IsPrime) (dim: (affineHilbertPolynomial Q).natDegree = 2) :
    DoubleSites (slices5 fit.pos) (at5 s) w s Q A:=by
  have build {L:Finset K} (sub:L ⊆ A) {n:ℕ}
      (h:Equation (slices5 fit.pos) (at5 s) Q L n) :
      DoubleSite (slices5 fit.pos) (at5 s) w s Q L n:=by
    obtain ⟨y,hy,cost,hit⟩:=h
    refine ⟨y,hy,cost,hit,?_⟩
    intro C hC N hn npos onC
    letI:=hp
    have drop:=principalCut_natDegree_affineHilbertPolynomial_add_one hy hC
    exact equations (hm.mono (hn.trans sub)) fit (reg.mono (hn.trans sub)) npos onC (by omega)
  have eqs:=equations hm fit reg ne inc (by omega)
  refine ⟨fun h => build (Subset.refl _) (eqs.1 h),?_⟩
  intro i hi
  have h:=eqs.2 i hi
  rw [mul_one] at h
  exact build (filter_subset _ _) h

end
end Koala6979.Link14
