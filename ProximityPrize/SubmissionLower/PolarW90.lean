import ProximityPrize.SubmissionLower.Fast071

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
open K1_14_2 (Ambient toJet)
open K1_14 (Shape)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_4_1 (ambientToJet toJet_equiv)
private abbrev Variables := Option (Option (Fin 2))
private abbrev Flat := MvPolynomial Variables FX
private def unflatten : Flat ≃+* Jet :=
  (MvPolynomial.optionEquivLeft FX (Option (Fin 2))).toRingEquiv.trans
    (Polynomial.mapEquiv (MvPolynomial.optionEquivLeft FX (Fin 2)).toRingEquiv)
private theorem unflatten_apply (q : Flat) :
    unflatten q =
      (MvPolynomial.optionEquivLeft FX (Option (Fin 2)) q).map
        (MvPolynomial.optionEquivLeft FX (Fin 2)).toRingHom := rfl
private theorem flatten_coeff (P : Jet) (j i : ℕ) (d : Fin 2 →₀ ℕ) :
    (unflatten.symm P).coeff ((d.optionElim i).optionElim j) =
      ((P.coeff j).coeff i).coeff d := by
  have h := congrArg (fun Q : Jet => ((Q.coeff j).coeff i).coeff d)
    (unflatten.apply_symm_apply P)
  rw [unflatten_apply, coeff_map] at h
  change (((MvPolynomial.optionEquivLeft FX (Fin 2)
    ((MvPolynomial.optionEquivLeft FX (Option (Fin 2)) (unflatten.symm P)).coeff j)).coeff i).coeff d)
    = _ at h
  rw [MvPolynomial.optionEquivLeft_coeff_coeff, MvPolynomial.optionEquivLeft_coeff_coeff] at h
  exact h
private def ambientIndex : Fin 4 ≃ Variables :=
  finSuccEquivLast.trans (Equiv.optionCongr finSuccEquivLast)
private def rowDegree (weight : Variables → ℕ) (P : Jet) : ℕ :=
  (unflatten.symm P).weightedTotalDegree weight
private theorem rowDegree_le_iff (weight : Variables → ℕ) (P : Jet) (n : ℕ) :
    rowDegree weight P ≤ n ↔
      ∀ j i (d : Fin 2 →₀ ℕ), ((P.coeff j).coeff i).coeff d ≠ 0 →
        ((d.optionElim i).optionElim j).weight weight ≤ n := by
  rw [rowDegree, MvPolynomial.weightedTotalDegree, Finset.sup_le_iff]
  constructor
  · intro h j i d hd
    apply h
    exact MvPolynomial.mem_support_iff.mpr (by rwa [flatten_coeff])
  · intro h e he
    have heq : (e.some.some.optionElim (e.some none)).optionElim (e none) = e := by
      rw [Finsupp.optionElim_some, Finsupp.optionElim_some]
    rw [← heq]
    exact h _ _ _ (by rw [← flatten_coeff, heq]; exact MvPolynomial.mem_support_iff.mp he)

def wage (b j u:ℕ) : Fin 4 → ℕ := ![u,u,b,b+j]
def W (b j u:ℕ) (P:Ambient) := MvPolynomial.weightedTotalDegree (wage b j u) P
def amount (b j u:ℕ) (s:Shape) := b*s.B+j*s.J+u*s.U

private def alt (b j u:ℕ) : Variables→ℕ := fun o=>o.elim (b+j) (fun a=>a.elim b fun _=>u)
private lemma alt_eq (b j u:ℕ) : wage b j u ∘ ambientIndex.symm = alt b j u := by
  ext i
  rcases i with (_|_|i)
  · rfl
  · rfl
  · fin_cases i <;>rfl
private lemma wt (b j u l k:ℕ) (d : Fin 2 →₀ ℕ) :
    ((d.optionElim k).optionElim l).weight (alt b j u) = b*(k+l)+j*l+u*d.degree:=by
  unfold alt
  rw [Finsupp.weight_optionElim,Finsupp.weight_optionElim]
  have hw : Finsupp.weight (fun _ : Fin 2 => u) d = u*d.degree:=by
    simp only [Finsupp.weight_apply,Finsupp.degree_apply,Finsupp.sum,smul_eq_mul,
      Finset.mul_sum,Nat.mul_comm]
  rw [hw]
  ring

lemma w_jet (P:Jet) (b j u D:ℕ) :
    W b j u (toJet P) ≤ D ↔ ∀ l k (d:Fin 2 →₀ ℕ),
      ((P.coeff l).coeff k).coeff d≠0 → b*(k+l)+j*l+u*d.degree ≤ D := by
  have t : W b j u (toJet P)=rowDegree (alt b j u) P := by
    rw [toJet_equiv]
    change MvPolynomial.weightedTotalDegree (wage b j u)
      (MvPolynomial.rename ambientIndex.symm (unflatten.symm P))=_
    rw [MvPolynomial.weightedTotalDegree_rename_of_injective ambientIndex.symm.injective,alt_eq]
    rfl
  simp only [t,rowDegree_le_iff,wt]

lemma w_caps (P:Jet) (s:Shape) :
    RowCaps P s ↔ ∀ b j u : ℕ, W b j u (toJet P) ≤ amount b j u s := by
  simp only [w_jet,amount]
  constructor
  · intro h b j u l k d hd
    have hc:=h l k (fun e=>hd (by simp [e]))
    have h' := (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hd)).trans hc.2.2
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left b hc.1)
      (Nat.mul_le_mul_left j hc.2.1)) (Nat.mul_le_mul_left u h')
  · intro h l k hn
    obtain ⟨d,hd⟩:=Finset.nonempty_iff_ne_empty.mpr
      (fun he=>hn (MvPolynomial.support_eq_empty.mp he))
    have hm:=MvPolynomial.mem_support_iff.mp hd
    refine ⟨by simpa using h 1 0 0 l k d hm, by simpa using h 0 1 0 l k d hm, ?_⟩
    apply Finset.sup_le
    intro x hx
    simpa [Finsupp.degree_apply,Finsupp.sum] using h 0 0 1 l k x (MvPolynomial.mem_support_iff.mp hx)

open MvPolynomial
variable {b j u x y:ℕ} {P Q:Ambient}
lemma w_sum (hp:W b j u P ≤ x) (hq:W b j u Q ≤ x) : W b j u (P+Q) ≤ x :=
  mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp <| Submodule.add_mem _
    (mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr hp)
    (mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr hq)

lemma w_sub (hp:W b j u P ≤ x) (hq:W b j u Q ≤ x) : W b j u (P-Q) ≤ x :=
  mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp <| Submodule.sub_mem _
    (mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr hp)
    (mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr hq)
lemma w_mul (hp:W b j u P ≤ x) (hq:W b j u Q ≤ y) : W b j u (P*Q) ≤ x+y :=
  (weightedTotalDegree_mul_le _ _ _).trans (Nat.add_le_add hp hq)
lemma w_pow (hp:W b j u P ≤ x) (n:ℕ) : W b j u (P^n) ≤ n*x :=
  (weightedTotalDegree_pow_le _ _ _).trans (Nat.mul_le_mul_left _ hp)
lemma w_pd (i:Fin 4) (hp:W b j u P ≤ x) : W b j u (pderiv i P) ≤ x :=
  (weightedTotalDegree_pderiv_le_sub _ _ _).trans ((Nat.sub_le ..).trans hp)

end Band78A1.Chart90
end

