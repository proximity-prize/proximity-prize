import ProximityPrize.SubmissionLower.DiagPole
set_option linter.all false

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 180000
set_option maxSynthPendingDepth 16
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Crop.Diag
noncomputable section
open K1_14 (L)
open Koala6971.Order2 (Source2 coeffAt2 coeffAt2_add coeffAt2_smul grade2 jetOrder2)
open Koala7000.TriNodeRank Koala7000.Plucker
open scoped Classical

private def factors (A B : ℕ) : ℤ := ((A : ℤ) + 1) * (B + 1)
private def cost (A B w t k W q : ℕ) : ℤ :=
  factors A B * ((w : ℤ) - t + 1) * ((W : ℤ) + w - q * (k : ℤ))

/-- Delete the slice of grade q and derivative degree t. Only coordinates
at or above the degree floor have to be recorded. -/
private theorem remove_grade (D A B w P t k W q c : ℕ)
    (hq : q ≤ D) (ht : t ≤ w) (hP : w-P ≤ t) (hW : D*k ≤ W+w)
    (U : Submodule L Source2) [Module.Finite L U]
    (hU : U ≤ TriWeightedAmbient D w w (w/2) A B (k+c) (W+c*(D+w)))
    (hmin : floorTop (D+w) c U) :
    ∃ V : Submodule L Source2, V ≤ U ∧
    (Module.finrank L U : ℤ) ≤ Module.finrank L V + cost A B w t k W q ∧
    ∀ F ∈ V, ∀ e ∈ F.support, top F e → e 1 + e 2 = t → grade2 e ≠ q := by
  let shift := c*(D+w-q)
  let card := W + w - q*k
  let J := Fin (A+1) × Fin (B+1) × Fin (w-t+1) × Fin card
  let exp (r : ℕ) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![q-t,t-r,r]
  let seed (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![i,j]
  let Φ : U →ₗ[L] (J → L) :=
    { toFun := fun F x => coeffAt2 F.1 (exp x.2.2.1) (shift+x.2.2.2) (seed x.1 x.2.1)
      map_add' := fun F G => by
        funext x
        exact coeffAt2_add _ _ _ _ _
      map_smul' := fun c F => by
        funext x
        exact coeffAt2_smul _ _ _ _ _ }
  let embed : LinearMap.ker Φ →ₗ[L] Source2 := U.subtype.comp (LinearMap.ker Φ).subtype
  have hinj : Function.Injective embed := by
    intro x y h
    exact Subtype.ext (Subtype.ext h)
  refine ⟨LinearMap.range embed, ?_, ?_, ?_⟩
  · rintro F ⟨x,rfl⟩
    exact x.1.2
  · have hnull := Φ.finrank_range_add_finrank_ker
    have hrange := (LinearMap.range Φ).finrank_le
    have heq : (Module.finrank L (J → L) : ℤ) = cost A B w t k W q := by
      have hcard : (card : ℤ) = (W : ℤ) + w - q*(k : ℤ) := by
        have hqk := Nat.mul_le_mul_right k hq
        unfold card
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Module.finrank_self, mul_one, J, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, Nat.cast_sub ht, hcard, cost, factors]
      ring
    rw [LinearMap.finrank_range_of_inj hinj, ← heq]
    omega
  · rintro F ⟨x,rfl⟩ e he hm ht' hq'
    let F := x.1.1
    have hF : F ∈ U := x.1.2
    change e ∈ F.support at he
    let a := (F.coeff e).natDegree
    have ha : shift ≤ a := by
      have h := hmin F hF e he hm
      rw [hq'] at h
      exact h
    have hlead : (F.coeff e).coeff a ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp he)
    obtain ⟨s,hs⟩ := MvPolynomial.support_nonempty.mpr hlead
    have hne : coeffAt2 F e a s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    have hel : triWeightedEligible D w w (w/2) A B (k+c) (W+c*(D+w)) e a s := by
      by_contra hn
      exact hne (hU hF e a s hn)
    obtain ⟨⟨_,_,_,hww⟩,⟨h0,h1⟩,hdeg⟩ := hel
    rw [hq'] at hdeg
    unfold jetOrder2 at hdeg
    rw [Nat.mul_add] at hdeg
    have hf : shift + q*c = c*(D+w) := by
      unfold shift
      rw [mul_comm q c,← Nat.mul_add,Nat.sub_add_cancel (by omega)]
    let j : J := (⟨s 0,by omega⟩,⟨s 1,by omega⟩,⟨e 2,by omega⟩,⟨a-shift,by unfold card; omega⟩)
    have h0' := congrFun (LinearMap.mem_ker.mp x.2) j
    change coeffAt2 F (exp (e 2)) (shift+(a-shift)) (seed (s 0) (s 1)) = 0 at h0'
    have heq : exp (e 2) = e := by
      unfold grade2 at hq'
      ext i
      fin_cases i <;> simp [exp] <;> omega
    have heq' : seed (s 0) (s 1) = s := by
      ext i
      fin_cases i <;> simp [seed]
    rw [heq,heq',Nat.add_sub_of_le ha] at h0'
    exact hne h0'

private theorem remove_strip (D A B w P t k W d m c : ℕ)
    (hd : d + m ≤ D) (ht : t ≤ w) (hP : w-P ≤ t) (hW : D*k ≤ W+w)
    (U : Submodule L Source2) [Module.Finite L U]
    (hU : U ≤ TriWeightedAmbient D w w (w/2) A B (k+c) (W+c*(D+w)))
    (hmin : floorTop (D+w) c U) :
    ∃ V : Submodule L Source2, V ≤ U ∧
    2 * (Module.finrank L U : ℤ) ≤ 2 * Module.finrank L V +
      factors A B * ((w : ℤ) - t + 1) * m * (2 * ((W : ℤ) + w) - k*(2*(d:ℤ)+m+1)) ∧
    ∀ F ∈ V, ∀ e ∈ F.support, top F e → e 1 + e 2 = t → grade2 e ≤ d+m → grade2 e ≤ d := by
  induction m with
  | zero => exact ⟨U,le_rfl,by simp,fun _ _ _ _ _ _ h => h⟩
  | succ m ih =>
    obtain ⟨V,hV,hstep,hkeep⟩ := ih (by omega)
    have : Module.Finite L V := Module.Finite.of_injective (Submodule.inclusion hV)
      (Submodule.inclusion_injective hV)
    obtain ⟨V',hV',hstep',hkeep'⟩ := remove_grade D A B w P t k W (d+m+1) c
      (by omega) ht hP hW V (hV.trans hU) (fun F hF => hmin F (hV hF))
    refine ⟨V',hV'.trans hV,?_,?_⟩
    · unfold cost at hstep'
      push_cast at hstep' ⊢
      linarith only [hstep,hstep']
    · intro F hF e he hm htop hdeg
      have hne := hkeep' F hF e he hm htop
      exact hkeep F (hV' hF) e he hm htop (by omega)

theorem remove_corner (D A B w P k W n c : ℕ)
    (hd : 2*P ≤ D) (hw : P ≤ w) (hn : n ≤ P) (hW : D*k ≤ W+w)
    (U : Submodule L Source2) [Module.Finite L U]
    (hU : U ≤ TriWeightedAmbient D w w (w/2) A B (k+c) (W+c*(D+w)))
    (hmin : floorTop (D+w) c U) :
    ∃ V : Submodule L Source2, V ≤ U ∧
    2 * (Module.finrank L U : ℤ) ≤ 2 * Module.finrank L V +
      ((A : ℤ) + 1) * (B+1) * fee P (ambBase D w k W 0) (2*k) n ∧
    ∀ F ∈ V, ∀ e ∈ F.support, top F e → keep D w P n e := by
  induction n with
  | zero => exact ⟨U,le_rfl,by simp [fee],fun _ _ _ _ _ _ _ _ => by omega⟩
  | succ n ih =>
    obtain ⟨V,hV,hstep,hkeep⟩ := ih (by omega)
    have : Module.Finite L V := Module.Finite.of_injective (Submodule.inclusion hV)
      (Submodule.inclusion_injective hV)
    let t := w-P+n+1
    let d := D-2*(n+1)
    obtain ⟨V',hV',hstep',hkeep'⟩ := remove_strip D A B w P t k W d (2*(n+1)) c
      (by unfold d; omega) (by unfold t; omega) (by unfold t; omega) hW V (hV.trans hU)
      (fun F hF => hmin F (hV hF))
    refine ⟨V',hV'.trans hV,?_,?_⟩
    · have ht : (t : ℤ) = w - (P : ℤ) + n + 1 := by unfold t; omega
      have hdeg : (d : ℤ) = D - 2 * (n + (1 : ℤ)) := by unfold d; omega
      rw [ht,hdeg] at hstep'
      unfold factors at hstep'
      rw [fee]
      unfold ambBase at hstep ⊢
      simp only [Nat.cast_zero,sub_zero] at hstep ⊢
      push_cast at hstep'
      linarith only [hstep,hstep']
    · intro F hF e he hm j hj hjn ht
      by_cases h : j ≤ n
      · exact hkeep F (hV' hF) e he hm j hj h ht
      have hj' : j = n+1 := by omega
      subst j
      have hdeg : grade2 e ≤ D := by
        have hlead := Polynomial.leadingCoeff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp he)
        obtain ⟨s,hs⟩ := MvPolynomial.support_nonempty.mpr hlead
        have hel : triWeightedEligible D w w (w/2) A B (k+c) (W+c*(D+w)) e (F.coeff e).natDegree s := by
          by_contra hnot
          exact MvPolynomial.mem_support_iff.mp hs (hU (hV (hV' hF)) e _ s hnot)
        exact hel.1.1
      exact hkeep' F hF e he hm ht (by unfold d; omega)

open Atlas71.Crop.Pole (wt)

theorem keep_all {D w P : ℕ} (hw : P ≤ w) (F : Source2)
    (hu : ∀ e ∈ F.support, e 1 + e 2 ≤ w)
    (hk : ∀ e ∈ F.support, top F e → keep D w P P e) :
    ∀ e ∈ F.support, keep D w P P e := by
  intro e he
  let V := F.support.filter (fun d => above d e)
  have he' : e ∈ V := Finset.mem_filter.mpr ⟨he,le_rfl,le_rfl⟩
  obtain ⟨d,hd,hm⟩ := Finset.exists_max_image V wt ⟨e,he'⟩
  obtain ⟨hd',ha,hb⟩ := Finset.mem_filter.mp hd
  have ht : top F d := by
    intro f hf hz
    apply hm
    exact Finset.mem_filter.mpr ⟨hf,ha.trans hz.1,hb.trans hz.2⟩
  intro j hj hjp hje
  have hv := hu d hd'
  let u := d 1 + d 2 - (w-P)
  have hv' := hk d hd' ht u (by unfold u;omega) (by unfold u;omega) (by unfold u;omega)
  unfold grade2 at ha
  unfold u at hv'
  omega

end
end Atlas71.Crop.Diag
