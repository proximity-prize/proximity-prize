import ProximityPrize.SubmissionLower.LiftHasse7049
import ProximityPrize.SubmissionLower.Curve7034

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Koala7049.Lift

open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open Koala7000.Bezout3Cap (DimLE4 pointKer4)
open Koala7014.Bezout4Cap
open Koala7044.Five
open Koala7044.Seed
open scoped Classical BigOperators ENat

noncomputable section

local instance ringLiftPlane7049 : CommRing Poly5 := inferInstance

open Koala7034
open Koala7014.IsolatedJet22J (selectedJet)
open K1 (K)
open Koala7000.StaticDiff (pderivX support_pderivX_subset dX dX_eval dX_C dX_algebraMap dX_pow dX_zero)
variable {f : Poly4} {d a : ℕ}
lemma flat4 {i : Fin 4} {q : Poly4} (hq : q.degreeOf i < p7000) (h : pderiv i q = 0) : q.degreeOf i = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [degreeOf_eq_sup]
  apply Finset.sup_le
  intro m hm
  by_contra! hpos
  let n := m - Finsupp.single i 1
  have hn : n + Finsupp.single (i : Fin 4) 1 = m := by
    ext j
    by_cases hj : j = i
    · subst hj; simp only [n,Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_eq_same]; omega
    · simp [n,Finsupp.single_apply,Ne.symm hj]
  have hlo : m i ≤ q.degreeOf i := by
    rw [degreeOf_eq_sup]
    exact Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u i) hm
  have hh : n i + 1 = m i := by simp only [n,Finsupp.tsub_apply,Finsupp.single_eq_same];omega
  have hne : (pderiv i q).coeff n ≠ 0 := by
    rw [coeff_pderiv,hn,← Nat.cast_succ,Nat.succ_eq_add_one,hh]
    exact mul_ne_zero (mem_support_iff.mp hm)
      (Koala7000.StaticDiff.natCast_ne_zero_baseField hpos (hlo.trans_lt hq))
  exact hne (by simp [h])



def tangent (f : Poly4) : Poly4 := pderivX f + MvPolynomial.X 1 * pderiv 0 f

lemma tangent_cap (hf : HasCap4 f ((d,0,0,0),a)) : HasCap4 (tangent f) ((d,1,0,1),a) := by
  intro m hm
  rcases mem_union.mp (support_add hm) with h | h
  · obtain ⟨h1,h2,h3,h4,h5⟩ := hf m (support_pderivX_subset f h)
    exact ⟨h1,h2,h3.trans (by simp),h4.trans (by simp),h5⟩
  obtain ⟨p,hp,q,hq,rfl⟩ := Finset.mem_add.mp (support_mul _ _ h)
  rw [support_X,mem_singleton] at hp
  subst hp
  rw [mem_support_iff,coeff_pderiv] at hq
  have hc := hf _ (mem_support_iff.mpr (left_ne_zero_of_mul hq))
  simp [Support4Cap] at hc ⊢
  omega

lemma tang_proper (h0 : 0 < f.degreeOf 0) (h1 : f.degreeOf 1 = 0)
    (hl : f.degreeOf 0 < p7000) : ¬ f ∣ tangent f := by
  have hne : pderiv 0 f ≠ 0 := fun h => (ne_of_gt h0) (flat4 hl h)
  have hp := pderiv_eq_zero_of_degreeOf_eq_zero h1
  have hpx : pderiv 1 (pderivX f) = 0 := by
    apply pderiv_eq_zero_of_degreeOf_eq_zero
    rw [degreeOf_eq_sup] at h1 ⊢
    exact Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm =>
      (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 1) (support_pderivX_subset f hm)).trans h1.le)
  have hh : pderiv 1 (pderiv 0 f) = 0 := by rw [pderiv_comm,hp,map_zero]
  rintro ⟨q,hq⟩
  have hc := congrArg (fun z : Poly4 => pderiv 1 z) hq
  simp only [tangent,map_add,hpx,pderiv_mul,pderiv_X_self,hh,hp,map_zero,
    one_mul,mul_zero,zero_mul,zero_add,add_zero] at hc
  have hle := degree_le_div 0 hne (show f ∣ pderiv 0 f from ⟨_,hc⟩)
  have hlt := degreeOf_pderiv_le_sub_one (0 : Fin 4) f
  omega

lemma tang_on {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) (γ : K) (h1 : f.degreeOf 1 = 0) (h2 : f.degreeOf 2 = 0)
    (hv : eval (jetPoint M F γ) f = 0) : eval (jetPoint M F γ) (tangent f) = 0 := by
  have h0 : dX (jetPoint M F γ 0) = jetPoint M F γ 1 := dX_algebraMap _
  have hz : dX (jetPoint M F γ 3) = 0 := dX_C _
  generalize jetPoint M F γ = v at *
  have he := dX_eval v f
  rw [hv,dX_zero,Fin.sum_univ_four,h0,pderiv_eq_zero_of_degreeOf_eq_zero h1,
    pderiv_eq_zero_of_degreeOf_eq_zero h2,hz] at he
  simpa [tangent,mul_comm] using he.symm

lemma selected_eval {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) (γ : K) (hp : onPlane f = f) :
    eval (selectedJet false M F γ) f = eval (jetPoint M F γ) f := by
  have he : (aeval (jetPoint M F γ)).comp onPlane = aeval (selectedJet false M F γ) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [onPlane] <;> rfl
  rw [← MvPolynomial.aeval_eq_eval,← MvPolynomial.aeval_eq_eval,←he,AlgHom.comp_apply,hp]

lemma tang_price (d a : ℕ) :
    charge ((d,0,0,0),a) ((d,1,0,1),a) (planeCap (2*d) 0) =
      (198 * d * a + 10 * d : ℤ) := by
  simp [charge,planeCap,I4,M4,M4Z,cap4Z,J0Class4,UClass4]
  ring



lemma tang_bound {u del} (M : P1.ModelAt 35579 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178818 M Γ) (hlo : 216 ≤ M.overhead) (hhi : M.overhead ≤ 4527)
    (hf : Irreducible f) (h1 : f.degreeOf 1 = 0) (h2 : f.degreeOf 2 = 0)
    (hpos : 0 < f.degreeOf 0) (hd : f.degreeOf 0 ≤ 140)
    (hc : HasCap4 f ((f.degreeOf 0,0,0,0),f.degreeOf 3))
    {Δ : Finset K} (hs : Δ ⊆ Γ) (hv : ∀ γ ∈ Δ, eval (jetPoint M F γ) f = 0) :
    10 * (Δ.card : ℤ) ≤ 198 * (f.degreeOf 0 : ℤ) * f.degreeOf 3 + 10 * f.degreeOf 0 := by
  let d := f.degreeOf 0
  have hl : d < p7000 := hd.trans_lt (by decide)
  have hp := onPlane_fixed h2
  have hg : onPlane (tangent f) = tangent f := by
    apply onPlane_fixed
    rw [degreeOf_eq_sup]
    exact Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => (tangent_cap hc _ hm).2.1)
  have hfx : Chamber4 (d,0,0,0) := by simp [Chamber4]
  have hgy : Chamber4 (d,1,0,1) := by simp [Chamber4,d];omega
  have hu : I4 ((d,0,0,0),f.degreeOf 3) ((d,1,0,1),f.degreeOf 3) J0Class4 UClass4 < (p7000 : ℤ) := by
    simp [I4,M4,M4Z,cap4Z,J0Class4,UClass4]
    omega
  rw [←tang_price]
  exact curve_count M F hlo (hhi.trans (by decide)) hf hp hg (tang_proper hpos h1 hl) hfx hgy hc
    (tangent_cap hc) (Nat.zero_le _) (show 2*d ≤ 280 by unfold d;omega) (by decide)
    (by unfold d;omega) (by simp;omega) (by simp) (by simp) (by simp) hu hs
    (fun γ hγ => (selected_eval M F γ hp).trans (hv γ hγ))
    (fun γ hγ => (selected_eval M F γ hg).trans (tang_on M F γ h1 h2 (hv γ hγ)))


end
end Koala7049.Lift
