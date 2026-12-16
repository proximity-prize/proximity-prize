import ProximityPrize.SubmissionLower.R6960HelperPrefix
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aux88
open MvPolynomial
open K1_14 (Jet Shape FX Seeds)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (orderOn dual Active)
open K1_14_2_2_3 (seedPresentation shiftedWord)
open scoped Classical

variable {I : Ideal Ambient}
private abbrev Poly (I:Ideal Ambient) := MvPolynomial (Fin 2) (Ambient ⧸ I)
private abbrev Series (I:Ideal Ambient) := MvPowerSeries (Fin 2) (Ambient ⧸ I)
private def q (I:Ideal Ambient) : MvPolynomial (Fin 2) Seeds →+* (Ambient ⧸ I) :=
  (Ideal.Quotient.mk I).comp seedPresentation.symm.toRingHom
private def tr (I:Ideal Ambient) : MvPolynomial (Fin 2) Seeds →+* Poly I :=
  eval₂Hom (C.comp ((q I).comp C)) (fun i=>MvPolynomial.X i + C (q I (MvPolynomial.X i)))
private def lift (I:Ideal Ambient) : Ambient →+* Poly I :=
  (tr I).comp seedPresentation.toRingHom
private def form (I:Ideal Ambient) : Ambient →+* Series I :=
  MvPolynomial.coeToMvPowerSeries.ringHom.comp (lift I)

private theorem low_eq (I:Ideal Ambient) (x:Ambient) :
    MvPowerSeries.constantCoeff (form I x) = Ideal.Quotient.mk I x := by
  have h : (constantCoeff.comp (tr I)) = q I := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [tr]
    · intro i; simp [tr]
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff]
  change MvPowerSeries.coeff 0 (↑(lift I x):Series I) = _
  change constantCoeff (lift I x) = _
  change (constantCoeff.comp (tr I)) (seedPresentation x) = _
  rw [h];simp [q]

private theorem atOne (I:Ideal Ambient) (x:Ambient) :
    1 ≤ (form I x).order ↔ x∈I := by
  rw [MvPowerSeries.one_le_order_iff_constCoeff_eq_zero,low_eq,Ideal.Quotient.eq_zero_iff_mem]

variable [I.IsPrime]
private theorem raise {n:ℕ} {x:Ambient} (hx:x ∈ I^n) :
    (n:ℕ∞) ≤ (form I x).order := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [map_mul,MvPowerSeries.order_mul,Nat.cast_succ]
      exact add_le_add (ih ha) ((atOne I _).mpr hb)
    · intro a b ha hb
      rw [map_add]
      exact (le_min ha hb).trans MvPowerSeries.min_order_le_add

private theorem linked (I:Ideal Ambient) (i:Fin 2) (f:MvPolynomial (Fin 2) Seeds) :
    tr I (pderiv i f) = pderiv i (tr I f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [tr]
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f j hf =>
    have ex : tr I (MvPolynomial.X j) = MvPolynomial.X j + C (q I (MvPolynomial.X j)) := by simp [tr]
    rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, hf, ex, pderiv_mul]
    by_cases h:j=i
    · subst j; simp
    · simp [pderiv_X_of_ne h]

private theorem lift_step (I:Ideal Ambient) (i:Fin 2) (P:Jet) :
    lift I (toJet (K1_14.seedHasse i 1 P)) = pderiv i (lift I (toJet P)) := by
  have hh:=K1_14_2_2_3.specialize_seedHasse_one (RingHom.id Seeds) i P
  simp only [K1_14_2_2_3.specializeJets,RingHom.comp_apply,
    RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,MvPolynomial.map_id] at hh
  change tr I (seedPresentation _) = pderiv i (tr I (seedPresentation _))
  rw [hh,linked]

private theorem diff_order (P:Jet) (i:Fin 2) (n:ℕ)
    (hi:((n+1:ℕ):ℕ∞) ≤ (form I (toJet P)).order) :
    (n:ℕ∞) ≤ (form I (toJet (K1_14.seedHasse i 1 P))).order := by
  apply MvPowerSeries.nat_le_order
  intro d hd
  change MvPowerSeries.coeff d (↑(lift I _):Series I)=0
  erw [MvPolynomial.coeff_coe]
  rw [lift_step,MvPolynomial.coeff_pderiv]
  have ht:Finsupp.degree (d+Finsupp.single i 1)<n+1:=by
    rw [map_add,Finsupp.degree_single]; omega
  have t:=MvPowerSeries.coeff_of_lt_order (d:=d+Finsupp.single i 1) ((Nat.cast_lt.mpr ht).trans_le hi)
  change MvPowerSeries.coeff (d+Finsupp.single i 1) (↑(lift I (toJet P)):Series I)=0 at t
  erw [MvPolynomial.coeff_coe] at t
  rw [t,zero_mul]


private theorem forward (du:dual I) (P:Jet) (n:ℕ) (h:orderOn I P n) :
    (n:ℕ∞) ≤ (form I (toJet P)).order := by
  simp only [orderOn,if_pos du,sup_bot_eq] at h
  obtain ⟨a,ha,hs⟩:=h
  have hh:=raise hs
  rw [map_mul,MvPowerSeries.order_mul] at hh
  have eq:(form I a).order ≤ ((0:ℕ):ℕ∞):=by
    apply ENat.lt_coe_add_one_iff.mp
    simpa using lt_of_not_ge (mt (atOne I a).mp ha)
  simp at eq
  rwa [eq,zero_add] at hh

private theorem converse (act:Active I) (du:dual I) (P:Jet) (n:ℕ) (hn:n<K1.p)
    (h:(n:ℕ∞) ≤ (form I (toJet P)).order) : orderOn I P n := by
  cases n with
  | zero =>
    simp only [orderOn,if_pos du,sup_bot_eq]
    exact ⟨1,Ideal.one_notMem _, by simp⟩
  | succ n =>
    have wt : ∀ t:List (Fin 2), ∀ k:ℕ, k+t.length≤n+1 →
        (k:ℕ∞) ≤ (form I (toJet (shiftedWord P t))).order := by
      intro t
      induction t with
      | nil =>
        intro k hk
        exact (Nat.cast_le.mpr (by simpa using hk : k≤n+1)).trans h
      | cons i t ih =>
        intro k hk
        simp only [List.length_cons] at hk
        exact diff_order _ i k (ih (k+1) (by omega))
    apply Lower6960.HelperPrefix.dual_order_of_tests act du P n (by omega)
    intro t ht
    apply (atOne I _).mp
    simpa using wt t 1 (by omega)


private theorem allocation {u v:ℕ∞} (n:ℕ) (h:(n:ℕ∞) ≤ u+v) :
    ∃ a b:ℕ, a+b=n ∧ (a:ℕ∞)≤u ∧ (b:ℕ∞)≤v := by
  by_cases hu:(n:ℕ∞)≤u
  · exact ⟨n,0,by simp,hu,by simp⟩
  have hn:u≠⊤:=fun e=>hu (by simp [e])
  lift u to ℕ using hn
  norm_cast at hu
  refine ⟨u,n-u,by omega,le_rfl,?_⟩
  by_cases hv:v=⊤
  · simp [hv]
  lift v to ℕ using hv
  norm_cast at h ⊢
  omega


theorem shift88 (du:dual I) (P:Jet) (n:ℕ) (h:orderOn I P n) (hn:2≤n) (i:Fin 2) :
    toJet (K1_14.seedHasse i 1 P) ∈ I := by
  apply (atOne I _).mp
  have two : (((1+1:ℕ):ℕ∞)) ≤ (form I (toJet P)).order :=
    (Nat.cast_le.mpr hn).trans (forward du _ _ h)
  simpa using diff_order P i 1 two

theorem distribute (act:Active I) (du:dual I) (P Q:Jet) (n:ℕ) (hn:n<K1.p)
    (h:orderOn I (P*Q) n) :
    ∃ a b:ℕ, a+b=n ∧ orderOn I P a ∧ orderOn I Q b := by
  have hh:=forward du _ _ h
  rw [map_mul,map_mul,MvPowerSeries.order_mul] at hh
  obtain ⟨a,b,e,ea,eb⟩:=allocation _ hh
  exact ⟨a,b,e,converse act du P a (by omega) ea,converse act du Q b (by omega) eb⟩

end Aux88
end
