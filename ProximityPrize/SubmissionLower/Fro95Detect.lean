import ProximityPrize.SubmissionLower.Fro95Local

/-! Detect a Frobenius-ideal failure from a homogeneous slice of
two directional derivatives. All ordinary derivatives in the two
directions suffice, even when the differentiation order exceeds p. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
namespace Fro95
open Koala6977.HigherDetect
open Koala6978.Jet4.AlgGeo
open MvPolynomial
noncomputable section
variable {K:Type*} [Field K] {n p:ℕ}
local notation "R" => MvPolynomial (Fin n) K
variable {P:Ideal (MvPolynomial (Fin n) K)} {a b:Fin n → K} {f:MvPolynomial (Fin n) K}

def Covered (P:Ideal R) (a b:Fin n → K) (f:R):Prop:=
  ∀ i j:ℕ,(dir a)^[i] ((dir b)^[j] f) ∈ P

theorem Covered.partial (hf:Covered P a b f) (hd:DetectFirst P a b) (v:Fin n):
    Covered P a b (pderiv v f):=by
  intro i j
  have ha:Function.Commute (dir a) (pderiv v:R → R):=fun _=>dir_pderiv a v
  have hb:Function.Commute (dir b) (pderiv v:R → R):=fun _=>dir_pderiv b v
  rw [hb.iterate_left j f,ha.iterate_left i]
  apply hd _ (hf i j)
  · simpa only [Function.iterate_succ_apply'] using hf (i+1) j
  · have hc:Function.Commute (dir b) (dir a):=dir_comm b a
    rw [hc.iterate_right i]
    simpa only [Function.iterate_succ_apply'] using hf i (j+1)

variable [P.IsPrime] [CharP K p]
private theorem H_mem_of_prev (α : Fin n →₀ ℕ) (i : Fin n)
    (hk : α i + 1 < p) (hh : H α (pderiv i f) ∈ P) :
    H (α + Finsupp.single i 1) f ∈ P := by
  have hn : ((α i : K) + 1) ≠ 0 := by
    rw [← Nat.cast_succ, Ne, CharP.cast_eq_zero_iff K p]
    exact fun hd => (not_le_of_gt hk) (Nat.le_of_dvd (Nat.succ_pos _) hd)
  have hunit : IsUnit (C (σ := Fin n) ((α i : K) + 1)) :=
    (isUnit_iff_ne_zero.mpr hn).map C
  rw [H_pderiv] at hh
  exact ((inferInstance : P.IsPrime).mem_or_mem hh).resolve_right
    (fun h => (inferInstance : P.IsPrime).ne_top (Ideal.eq_top_of_isUnit_mem P h hunit))

theorem Covered.hasse (hf:Covered P a b f) (hd:DetectFirst P a b)
    (α:Fin n →₀ ℕ) (hα:∀i,α i<p) : H α f ∈ P:=by
  suffices ∀ d:ℕ, ∀ β:Fin n →₀ ℕ,(∑ i,β i) ≤ d → (∀i,β i<p) →
      ∀ g:R,Covered P a b g → H β g ∈ P from this _ α le_rfl hα f hf
  intro d
  induction d with
  | zero =>
    intro β sum _ g hg
    have hz:β=0:=by
      ext i
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f:=β)
        (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)).trans sum)
    rw [hz,H_zero]
    exact hg 0 0
  | succ d ih =>
    intro β sum lim g hg
    by_cases hz:β=0
    · rw [hz,H_zero]
      exact hg 0 0
    obtain ⟨i,hi⟩:∃i,β i≠0:=by
      by_contra! h
      exact hz (Finsupp.ext h)
    let e:=β-Finsupp.single i 1
    have eq:e+Finsupp.single i 1=β:=tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
    have less: ∑ j,e j ≤ d:=by
      rw [←eq] at sum
      simp only [Finsupp.add_apply,Finsupp.single_apply,Finset.sum_add_distrib,
        Finset.sum_ite_eq,Finset.mem_univ,ite_true] at sum
      omega
    rw [←eq]
    apply H_mem_of_prev (p:=p)
    · have h:=lim i
      rw [←eq,Finsupp.add_apply,Finsupp.single_eq_same] at h
      exact h
    exact ih e less (fun j=>(tsub_le_self: e ≤ β) j |>.trans_lt (lim j)) _ (hg.partial hd i)
end
end Fro95
