import ProximityPrize.SubmissionLower.Tail95Grid
import ProximityPrize.SubmissionLower.Proof08Core

/-! Projection is injective on the quotient because a top-degree term
    of the original product must have a legal summand in the quotient. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
namespace Koala6979.Tail95
noncomputable section
open Finset MvPolynomial Part27
open K1_13 (Shape InBox)
open Koala6978.Jet4.Row4Bank24000
open Koala6978.Jet4.Subcase2bCore (shape4)
open K1_13_2_2 (gradeWeight)
open scoped Classical Pointwise

variable {F:Type} [Field F] {f g:Jets F} {a:ℕ}

def exp4 (a b c d:ℕ):Exp4:=
  Finsupp.equivFunOnFinite.symm ![a,b,c,d]

theorem exp4_eta (m:Exp4):exp4 (m 0) (m 1) (m 2) (m 3) = m:=by
  ext i
  fin_cases i <;> simp [exp4]

private theorem energy (m:Exp4) : m.weight gradeWeight =
    m 0 + m 1 + m 2 + m 3:=by
  simp [Finsupp.weight_eq_sum,Fin.sum_univ_four,gradeWeight]

private theorem witness (hf:f≠0) (hg:g≠0) (ha:a≤f.totalDegree)
    (box:(f*g).support⊆jetColumns24000) :
    ∃ m∈g.support, legal a ⟨m 3,m 2,m 1,m 0⟩:=by
  obtain ⟨m,hm,hmax⟩:=
    exists_mem_eq_sup _ (support_nonempty.mpr (mul_ne_zero hf hg)) (fun s:Exp4=>s.sum fun _ k=>k)
  change (f*g).totalDegree = _ at hmax
  rw [totalDegree_mul_of_isDomain hf hg] at hmax
  have cap: m 1 + m 2 + m 3 ≤ cap24000 (m.weight gradeWeight):=
    (jetExponents24000_finite.mem_toFinset.mp (box hm)).2.2.2
  obtain ⟨x,_,y,hy,rfl⟩:=Finset.mem_add.mp (support_mul f g hm)
  refine ⟨y,hy,?_⟩
  have yy:=le_totalDegree hy
  rw [Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_four] at hmax yy
  simp only [energy,Finsupp.add_apply] at hmax yy cap
  change y 1 + y 2 + y 3 ≤ cap24000 (a+y 0+y 1+y 2+y 3)
  refine le_trans ?_ (cap.trans (cap24000_antitone ?_)) <;> omega

def project (V:Submodule F (Jets F)) (a y z:ℕ) :
    V →ₗ[F] (↥(kept a y z) → F) where
  toFun Q t:=Q.val.coeff (exp4 t.val.2.2.2 t.val.2.2.1 t.val.2.1 t.val.1)
  map_add' :=by intro Q R; ext t; simp
  map_smul' :=by intro a Q; ext t; simp

theorem project_rank (V:Submodule F (Jets F)) (a y z:ℕ)
    (hf:f≠0) (ha:a≤f.totalDegree)
    (box:∀ q∈V,Fits (32160-a) y z q)
    (incl:∀ q∈V,(f*q).support⊆jetColumns24000)
    (low:a+y≤28800) (hy:y≤13920) (hz:y≤2*z+8000) :
    Module.finrank F V ≤ Proof07.Prefix.rectFast (32160-a) y z - gone y:=by
  have inj:Function.Injective (project V a y z):=by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro Q hz'
    apply Subtype.ext
    change Q.val = 0
    by_contra hn
    obtain ⟨m,hm,hr⟩:=witness hf hn ha (incl _ Q.property)
    have ht: (⟨m 3,m 2,m 1,m 0⟩:Quad) ∈ kept a y z:=by
      refine mem_filter.mpr ⟨(rectangle_mem ..).mpr ?_,hr⟩
      obtain ⟨hx,hj,ht⟩:=box _ Q.property m hm
      exact ⟨hx.trans (le_max_left _ _),hj,ht⟩
    have hc:=congrFun hz' ⟨_,ht⟩
    change Q.val.coeff (exp4 (m 0) (m 1) (m 2) (m 3)) = 0 at hc
    rw [exp4_eta] at hc
    exact (MvPolynomial.mem_support_iff.mp hm) hc
  have hn:=LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi,Fintype.card_coe] at hn
  exact hn.trans (kept_card a y z low hy hz)

end
end Koala6979.Tail95

