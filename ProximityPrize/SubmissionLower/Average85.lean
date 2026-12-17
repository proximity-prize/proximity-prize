import ProximityPrize.SubmissionLower.Layer85

section MergedRanks85
-- Layer6971PoleIndexDebit
set_option autoImplicit false
section
set_option Elab.async false
namespace Koala6971.PoleRanks
open Koala6971.PolePower
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_3
open scoped Polynomial BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Koala6985.Raw
open K1_13_4_2_3_1 (weight)
def Good (a : Shape) (u z : ℕ) (tests : ∀ q : Fin (a.b+1), Type) (disc:∀ q, tests q → ℕ) : Prop :=
  ∀ α : Geom, ∃ w : ∀ q : Fin (a.b+1), tests q → JetCoeff a q.val → Geom,
    (∀ q i d,w q i d ≠ 0 → Koala6986.Promote.Entitled a (a.b+a.j-u) q.val z (disc q i) d) ∧
    ∀ G : RawRow, (∀ e ∈ G.support, admissible a e) →
      (∀ (q : Fin (a.b+1)) (s : Slot a q.val) (i : ℕ)
          (_ : i < K1_13_4_2_3_1.weight (exponent a q.val s) - thresh a q.val z)
          (hi' : i < a.b+a.j),
        localCoeff a α q.val (⟨i,hi'⟩,s) G = 0) →
      (∀ (q : Fin (a.b+1)) (s : Slot a q.val) (i : ℕ)
          (_ : i < Koala6984.Shift.count a (a.b+a.j-u) q.val)
          (hi' : weight (exponent a q.val s)+i < a.b+a.j),
        localCoeff a α q.val (⟨weight (exponent a q.val s)+i,hi'⟩,s) G = 0) →
      (∀ (q : Fin (a.b+1)) (i : tests q), dot a α q.val (w q i) G = 0) →
      (MvPolynomial.C (localPole α) : RawRow)^(a.b+a.j-u) ∣ canonical (localPole α) G
def testDebit (a : Shape) (u C z : ℕ) (tests : ∀ q : Fin (a.b+1), Type)
    [∀ q, Fintype (tests q)] (disc:∀ q, tests q → ℕ) : ℕ := ∑ q, (Fintype.card (Σ x:tests q, Fin (C+1+(a.b-q.val)-disc q x)) + Fintype.card (Free a q.val z) * (C+1) + (Fintype.card (Koala6984.Shift.Stored a (a.b+a.j-u) q.val C) + Fintype.card (Koala6986.Promote.More a (a.b+a.j-u) q.val z)))
private theorem coeff_test_zero_iff27 {a : Shape} {q C : ℕ} {α : Geom}
    {F : PhysicalRow} {G : RawRow} {D : (Polynomial Geom)} (hD : D ≠ 0)
    (w : JetCoeff a q → Geom) (p : PhysicalRow →ₗ[Geom] (JetCoeff a q → (Polynomial Geom)))
    (hp : ∀ c, (p F c).natDegree ≤ C + (a.b - q) ∧
      algebraMap (Polynomial Geom) GenericSeed (p F c) =
        (algebraMap (Polynomial Geom) GenericSeed D) ^ (a.b - q) * localCoeff a α q c G) :
    (∀ k : Fin (C+1+(a.b-q)), (clearedTest w p F).coeff k.val = 0) ↔ dot a α q w G = 0 := by
  have hdeg : (clearedTest w p F).natDegree ≤ C + (a.b - q) := by
    rw [clearedTest_apply]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun c _ =>
      (Polynomial.natDegree_smul_le _ _).trans (hp c).1
  have hz : (∀ k : Fin (C+1+(a.b-q)), (clearedTest w p F).coeff k.val = 0) ↔
      clearedTest w p F = 0 := by
    refine ⟨fun h => Polynomial.ext fun n => ?_, by intro h k; rw [h, Polynomial.coeff_zero]⟩
    rw [Polynomial.coeff_zero]
    by_cases hn : n < (C+1) + (a.b - q)
    · exact h ⟨n, hn⟩
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hmap : algebraMap (Polynomial Geom) GenericSeed (clearedTest w p F) =
      (algebraMap (Polynomial Geom) GenericSeed D) ^ (a.b - q) * dot a α q w G := by
    rw [clearedTest_apply, dot, Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [Algebra.smul_def, map_mul, (hp c).2, IsScalarTower.algebraMap_apply Geom (Polynomial Geom) GenericSeed]
    ring
  rw [hz, ← (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericSeed)), hmap]
  have hne : algebraMap (Polynomial Geom) GenericSeed D ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericSeed)).2 hD
  simp [pow_ne_zero _ hne]
private theorem residual_test {a : Shape} {α : Geom} {N D : Polynomial Geom} {T C z l : ℕ}
    (ht : T ≤ a.b+a.j) {F : PhysicalRow}
    (hN : Polynomial.X ∣ N) (hnz : N ≠ 0) (hD : D.eval 0 ≠ 0)
    (hN1 : N.natDegree ≤ 1) (hD1 : D.natDegree ≤ 1)
    (hF : Caps a F) (hs : seedDegree F ≤ C)
    (hf : ∀ q : Fin (a.b+1), ∀ x : Koala6984.Shift.Stored a T q.val C,
      Koala6984.Shift.test a α N D T ht q C x F = 0)
    (q : Fin (a.b+1))
    (hfree : ∀ q:Fin (a.b+1), ∀ x:JetCoeff a q.val, x.1.val < weight (exponent a q.val x.2) - z →
      localCoeff a α q.val x (centered (algebraMap (Polynomial Geom) GenericSeed N /
        algebraMap (Polynomial Geom) GenericSeed D) F) = 0)
    (w : JetCoeff a q.val → Geom)
    (he : ∀ x,w x ≠ 0 → Koala6986.Promote.Entitled a T q.val z l x)
    (p : PhysicalRow →ₗ[Geom] (JetCoeff a q.val → Polynomial Geom))
    (hp : ∀ x, algebraMap (Polynomial Geom) GenericSeed (p F x) =
        (algebraMap (Polynomial Geom) GenericSeed D)^(a.b-q.val) *
          localCoeff a α q.val x (centered (algebraMap (Polynomial Geom) GenericSeed N /
            algebraMap (Polynomial Geom) GenericSeed D) F))
    {e:ℕ → Polynomial Geom →ₗ[Geom] Geom} (heq:Koala6986.Promote.Rule D (C+a.b) e)
    (hxt:∀ q:Fin (a.b+1), ∀ y:Koala6986.Promote.More a T q.val z,
      e (Koala6986.Promote.initial a T q.val y.1 + y.2.val) (N^q.val * K1_13_4_2_3_2.cleared a α N D q F y.1) = 0)
    (hzero : ∀ k : Fin (C+1+(a.b-q.val)-l), (clearedTest w p F).coeff k.val = 0) :
    clearedTest w p F = 0 := by
  by_cases hw : ∀ x,w x = 0
  · simp [clearedTest_apply,hw]
  obtain ⟨x,hx⟩:= not_forall.mp hw
  have hl := (he x hx).1
  have hq := q.isLt
  have hb : Koala6984.Fractional.Bundle D l (C+a.b-l) (N^q.val * clearedTest w p F):=by
    rw [clearedTest_apply,Finset.mul_sum]
    apply Koala6984.Fractional.Bundle.sum
    intro x _
    by_cases hw : w x = 0
    · simp only [hw,zero_smul,mul_zero]
      exact Koala6984.Fractional.Bundle.zero ..
    have hd : K1_13_4_2_3_2.seedMap D ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericSeed)).2
      (by intro h; simp [h] at hD)
    have hp' : p F x = K1_13_4_2_3_2.cleared a α N D q F x:=
      IsFractionRing.injective (Polynomial Geom) GenericSeed
        ((hp x).trans (K1_13_4_2_3_2.map_cleared hd hF q x).symm)
    have hv := Koala6986.Promote.residual ht hN hnz hD hN1 hD1 hF hs hf hfree heq
      (fun q x k => hxt q ⟨x,k⟩) q x (he x hw)
    rw [hp',Polynomial.smul_eq_C_mul,mul_left_comm]
    exact hv.scalar _ (Polynomial.natDegree_C _)
  exact hb.finish (t:=C+1+(a.b-q.val)-l) hN hnz hD (by omega) (fun k hk => hzero ⟨k,hk⟩)

private theorem simple_bound {Γ s} (P : PoleData Γ s) (L : ResidueChart P) (a : Shape)
    (u C z : ℕ) (V : Submodule Geom PhysicalRow) [Module.Finite Geom V]
    (tests : ∀ q : Fin (a.b+1), Type) [∀ q, Fintype (tests q)] (disc:∀ q, tests q → ℕ)
    (test : Good a u z tests disc) (box : ∀ F ∈ V, Caps a F ∧ seedDegree F ≤ C)
    (clear : Clearing a C V) (α : Geom) (hr : P.H.IsRoot α)
    (hs : P.H.derivative.eval α ≠ 0) :
    codimIn V (poleCondition P L (shorter a u) (localPole α)) ≤ testDebit a u C z tests disc := by
  classical
  obtain ⟨N,D,hD,hn,hd,hx,hnz,h0,hnorm⟩ := Koala6984.Normalize.normalization P L α hr hs
  obtain ⟨w,hdisc,hw⟩ := test α
  obtain ⟨p,hp⟩ := clear α N D hD hn hd
  let W := poleCondition P L (shorter a u) (localPole α)
  obtain ⟨eqs,heqs⟩ := Koala6986.Lift.equations D hD hd (C+a.b)
  let E := ∀ q : Fin (a.b+1), (((Σ x:tests q, Fin (C+1+(a.b-q.val)-disc q x)) ⊕ (Free a q.val z × Fin (C+1))) ⊕ (Koala6984.Shift.Stored a (a.b+a.j-u) q.val C ⊕ Koala6986.Promote.More a (a.b+a.j-u) q.val z)) → Geom
  let f : V →ₗ[Geom] E := LinearMap.pi fun q => LinearMap.pi fun ix =>
    match ix with
    | .inl (.inl y) => (Polynomial.lcoeff Geom y.2.val).comp ((clearedTest (w q y.1) (p q)).comp V.subtype)
    | .inl (.inr y) => (rawTest a α q.val z C y.1 y.2).comp V.subtype
    | .inr (.inr y) =>
      (eqs (Koala6986.Promote.initial a (a.b+a.j-u) q.val y.1 + y.2.val)).comp
        ((LinearMap.mulLeft Geom (N^q.val)).comp
          ((LinearMap.proj y.1).comp ((p q).comp V.subtype)))
    | .inr (.inl y) => (Koala6984.Shift.test a α N D (a.b+a.j-u) (Nat.sub_le ..) q C y).comp V.subtype
  have hker : LinearMap.ker f ≤ W.comap V.subtype := by
    intro F hf
    obtain ⟨hc, hrow⟩ := hp F.val F.property
    change F.val ∈ poleCondition P L (shorter a u) (localPole α)
    apply (hnorm _ _).2
    change (MvPolynomial.C (localPole α) : RawRow)^(a.b+a.j-u) ∣ _
    obtain ⟨hb,hs'⟩ := box F.val F.property
    have hr := Koala6985.Raw.transport (t:=z) (α:=α) (N:=N) hD hb hs'
      (fun q x v => congrFun (congrFun (LinearMap.mem_ker.mp hf) q) (.inl (.inr (x,v))))
    apply hw _ hc
    · exact hr
    · obtain ⟨hb,hs⟩ := box F.val F.property
      apply Koala6984.Shift.transport (Nat.sub_le ..) hx hnz h0 hn hd hb hs
      intro q x
      exact congrFun (congrFun (LinearMap.mem_ker.mp hf) q) (.inr (.inl x))
    intro q ix
    apply (coeff_test_zero_iff27 hD (w q ix) (p q) (hrow q)).mp
    have hr' := residual_test (T:=a.b+a.j-u) (C:=C) (α:=α)
      (Nat.sub_le ..) hx hnz h0 hn hd hb hs'
      (fun i y => congrFun (congrFun (LinearMap.mem_ker.mp hf) i) (.inr (.inl y)))
      q (fun q x he => hr q x.2 x.1.val he x.1.isLt) (w q ix) (hdisc q ix) (p q)
      (fun c => (hrow q c).2) heqs
      (fun j y => by
        have hp' : p j F.val y.1 = K1_13_4_2_3_2.cleared a α N D j F.val y.1:=
          IsFractionRing.injective (Polynomial Geom) GenericSeed
            ((hrow j y.1).2.trans (K1_13_4_2_3_2.map_cleared
              ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericSeed)).2 hD)
              hb j y.1).symm)
        rw [←hp']
        exact congrFun (congrFun (LinearMap.mem_ker.mp hf) j) (.inr (.inr y)))
      (fun k => congrFun (congrFun (LinearMap.mem_ker.mp hf) q) (.inl (.inl ⟨ix,k⟩)))
    intro k
    rw [hr',Polynomial.coeff_zero]
  have he := (V.equivSubtypeMap (W.comap V.subtype)).finrank_eq
  rw [Submodule.map_comap_subtype] at he
  have ht : Module.finrank Geom (LinearMap.ker f) ≤ Module.finrank Geom (W.comap V.subtype) :=
    Cardinal.toNat_le_toNat (Submodule.rank_mono hker)
      ((Submodule.rank_le (W.comap V.subtype)).trans_lt (Module.rank_lt_aleph0 Geom ↥V))
  have h := LinearMap.finrank_range_add_finrank_ker (K := Geom) (V := ↥V) (V₂ := E) f
  have hrange := Submodule.finrank_le (LinearMap.range f)
  have hdim : Module.finrank Geom E = testDebit a u C z tests disc := by
    unfold E testDebit
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_pi, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  change codimIn V W ≤ _
  unfold codimIn
  omega
theorem separable_bound {Γ s} (P : PoleData Γ s) (L : ResidueChart P) (a : Shape)
    (u C z : ℕ) (V : Submodule Geom PhysicalRow) [hV : Module.Finite Geom V]
    (tests : ∀ q : Fin (a.b+1), Type) [∀ q, Fintype (tests q)] (disc:∀ q, tests q → ℕ)
    (test : Good a u z tests disc) (box : ∀ F ∈ V, Caps a F ∧ seedDegree F ≤ C)
    (clear : Clearing a C V) (hsep : P.H.Separable) :
    codimIn V (poleCondition P L (shorter a u) (liftX P.H)) ≤ P.H.natDegree * testDebit a u C z tests disc := by
  classical
  let T : Finset Geom := ⟨P.H.roots, Polynomial.nodup_roots hsep⟩
  have hcard : T.card = P.H.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hroot (α : Geom) (hα : α ∈ T) : P.H.IsRoot α :=
    (Polynomial.mem_roots P.monic.ne_zero).mp hα
  have hprod : (∏ α ∈ T, localPole α) = liftX P.H := by
    have he : (∏ α ∈ T, (Polynomial.X - Polynomial.C α)) = P.H :=
      ((IsAlgClosed.splits P.H).eq_prod_roots_of_monic P.monic).symm
    change _ = Polynomial.mapRingHom (algebraMap Geom GenericSeed) P.H
    rw [← he, map_prod]
    simp [localPole]
  let W : Geom → Submodule Geom PhysicalRow := fun α => poleCondition P L (shorter a u) (localPole α)
  have hlocal (α : Geom) (hα : α ∈ T) : codimIn V (W α) ≤ testDebit a u C z tests disc := by
    apply simple_bound P L a u C z V tests disc test box clear α (hroot α hα)
    exact hsep.eval₂_derivative_ne_zero (RingHom.id Geom) (hroot α hα)
  have hsub : T.inf W ≤ poleCondition P L (shorter a u) (liftX P.H) := by
    intro F hF
    have hd (α : Geom) (hα : α ∈ T) :
        (MvPolynomial.C (localPole α) : RawRow) ^ (((shorter a u).b + (shorter a u).j)) ∣ restore P L F := by
      have hle : T.inf W ≤ W α := Finset.inf_le hα
      exact (mem_poleCondition P L (shorter a u) _ _).mp (hle hF)
    have hcop (α β : Geom) (hne : α ≠ β) :
        IsCoprime ((MvPolynomial.C (localPole α) : RawRow) ^ (((shorter a u).b + (shorter a u).j)))
          ((MvPolynomial.C (localPole β) : RawRow) ^ (((shorter a u).b + (shorter a u).j))) := by
      apply IsCoprime.pow
      apply IsCoprime.map (f := MvPolynomial.C)
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero.mpr ((FaithfulSMul.algebraMap_injective Geom GenericSeed).ne hne)).isUnit
    have h := Finset.prod_dvd_of_coprime (t := T) (fun α _ β _ hne => hcop α β hne) hd
    rw [Finset.prod_pow, ← map_prod (MvPolynomial.C : Polynomial GenericSeed →+* RawRow), hprod] at h
    exact (mem_poleCondition P L (shorter a u) _ _).mpr h
  have hdim := codim_finset_inf_le V T W (testDebit a u C z tests disc) hlocal
  rw [hcard] at hdim
  exact (codim_antitone V hsub).trans hdim
end
end Koala6971.PoleRanks
end
-- Layer6971PoleSource
section
set_option Elab.async false
namespace Koala6971.PoleSource
noncomputable section
open K1 K1_13 K1_13_4
open scoped Polynomial BigOperators
def timesPole (H : Polynomial Geom) (u : ℕ) : PhysicalRow →ₗ[Geom] PhysicalRow :=
  LinearMap.mulLeft Geom (MvPolynomial.C (H^u))
theorem timesPole_apply (H : Polynomial Geom) (u : ℕ) (F : PhysicalRow) :
    timesPole H u F = MvPolynomial.C (H^u)*F := rfl
private theorem support_eq {H : Polynomial Geom} (hH : H ≠ 0) (u : ℕ) (F : PhysicalRow) :
    (timesPole H u F).support = F.support := by
  ext e
  simp only [MvPolynomial.mem_support_iff,timesPole_apply,MvPolynomial.coeff_C_mul]
  simp [pow_ne_zero _ hH]
theorem independent {ι : Type*} {H : Polynomial Geom} (hH : H ≠ 0) (u : ℕ)
    {f : ι → PhysicalRow} (hf : LinearIndependent Geom f) :
    LinearIndependent Geom (fun i => timesPole H u (f i)) := by
  apply hf.map_injOn (timesPole H u)
  apply Function.Injective.injOn
  intro x y h
  apply mul_left_cancel₀ (a := MvPolynomial.C (H^u))
    (MvPolynomial.C_ne_zero.mpr (pow_ne_zero _ hH))
  exact h
theorem seed_eq {H : Polynomial Geom} (hH : H ≠ 0) (u : ℕ) (F : PhysicalRow) :
    seedDegree (timesPole H u F) = seedDegree F := by
  simp only [seedDegree,MvPolynomial.degreeOf_eq_sup,support_eq hH]
theorem caps {a : Shape} {H : Polynomial Geom} (hH : H ≠ 0) (u : ℕ) {F : PhysicalRow}
    (hF : Caps a F) : Caps a (timesPole H u F) := by
  simpa only [Caps,jetTotal,jetIndex,seedDegree,MvPolynomial.weightedTotalDegree,
    MvPolynomial.degreeOf_eq_sup,support_eq hH] using hF
theorem trueCut {H : Polynomial Geom} (hH : H ≠ 0) (u h t : ℕ) {F : PhysicalRow}
    (hf : TrueCut h t F) : TrueCut h (t+u*H.natDegree) (timesPole H u F) := by
  intro e he
  rw [support_eq hH] at he
  have h₁ := hf e he
  rw [timesPole_apply,MvPolynomial.coeff_C_mul]
  have h₂ := Polynomial.natDegree_mul_le (p := H^u) (q := F.coeff e)
  have h₃ : (H^u).natDegree ≤ u*H.natDegree := Polynomial.natDegree_pow_le
  omega
theorem contact (H : Polynomial Geom) (u : ℕ) {w : I → K} {F : PhysicalRow}
    (hf : PhysicalContact w F) : PhysicalContact w (timesPole H u F) := by
  intro i e
  simpa only [timesPole_apply,backwardShift,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_C,
    MvPolynomial.coeff_C_mul] using dvd_mul_of_dvd_right (hf i e) (H^u)
theorem restore_mul {Γ s} (P : PoleData Γ s) (L : ResidueChart P) (u : ℕ) (F : PhysicalRow) :
    restore P L (timesPole P.H u F) = (MvPolynomial.C (K1_13_4.liftX P.H))^u * restore P L F := by
  simp only [timesPole_apply,restore,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_pow,MvPolynomial.eval₂_C,
    RingHom.comp_apply,map_pow,K1_13_4.liftX,Polynomial.coe_mapRingHom]
theorem source {Γ s} (P : PoleData Γ s) (L : ResidueChart P) {a : Shape} {u t : ℕ}
    (hu : u ≤ a.b+a.j) {w : I → K} {F : PhysicalRow}
    (hc : Caps a F)
    (ht : TrueCut P.H.natDegree (t+(a.b+a.j-u)*P.H.natDegree) F)
    (hn : PhysicalContact w F)
    (hd : (MvPolynomial.C (K1_13_4.liftX P.H))^(a.b+a.j-u) ∣ restore P L F) :
    Source w P L a t (timesPole P.H u F) := by
  have hsum : u+(a.b+a.j-u)=a.b+a.j := by omega
  refine ⟨caps P.monic.ne_zero u hc,?_,contact P.H u hn,?_⟩
  · have h := trueCut P.monic.ne_zero u P.H.natDegree _ ht
    have he : t+(a.b+a.j-u)*P.H.natDegree+u*P.H.natDegree = t+(a.b+a.j)*P.H.natDegree := by
      rw [Nat.add_assoc, ← Nat.add_mul, show a.b+a.j-u+u=a.b+a.j by omega]
    simpa only [he] using h
  · rw [restore_mul, ← hsum, pow_add]
    exact mul_dvd_mul_left _ hd
end
end Koala6971.PoleSource
end
-- Layer6971PoleBankRank
section
set_option Elab.async false
namespace Koala6971.PoleRanks
open K1 K1_13 K1_13_4 K1_13_4_2
open Koala6971.PolePower (shorter Clearing)
open scoped Polynomial BigOperators
noncomputable section
theorem all_poles {Γ s} (P : PoleData Γ s) (L : ResidueChart P) (a : Shape)
    (u C z : ℕ) (V : Submodule Geom PhysicalRow) [hV : Module.Finite Geom V]
    (tests : ∀ q : Fin (a.b+1), Type) [∀ q, Fintype (tests q)] (disc:∀ q, tests q → ℕ)
    (test : Good a u z tests disc) (box : ∀ F ∈ V, Caps a F ∧ seedDegree F ≤ C)
    (clear : Clearing a C V) :
    codimIn V (poleCondition P L (shorter a u) (liftX P.H)) ≤ P.H.natDegree * testDebit a u C z tests disc := by
  have deform : K1_13_4_2.c4 :=
    K1_13_4_2_4.of_children K1_13_4_2_4_1.proof K1_13_4_2_4_2.proof
  apply deform Γ s P L (shorter a u) V _ hV
  intro P' L' _ hdeg hsep
  rw [← hdeg]
  exact separable_bound P' L' a u C z V tests disc test box clear hsep
theorem rank {Γ s} (P : PoleData Γ s) (L : ResidueChart P) (a : Shape)
    (w : I → K) (u C z t n nodeDebit : ℕ) (hu : u ≤ a.b+a.j)
    (V : Submodule Geom PhysicalRow) [Module.Finite Geom V]
    (tests : ∀ q : Fin (a.b+1), Type) [∀ q, Fintype (tests q)] (disc:∀ q, tests q → ℕ)
    (test : Good a u z tests disc) (clear : Clearing a C V)
    (fit : ∀ F ∈ V, Caps a F ∧ seedDegree F ≤ C ∧
      TrueCut P.H.natDegree (t+(a.b+a.j-u)*P.H.natDegree) F)
    (each : ∀ i : I, codimIn V (contactAt (embed (node i)) (embed (w i))) ≤ nodeDebit)
    (enough : n + 262144*nodeDebit + P.H.natDegree*testDebit a u C z tests disc ≤ Module.finrank Geom V) :
    ∃ f : Fin n → PhysicalRow, LinearIndependent Geom f ∧
      ∀ i, Source w P L a t (f i) ∧ seedDegree (f i) ≤ C := by
  classical
  let A : I → Submodule Geom PhysicalRow := fun i => contactAt (embed (node i)) (embed (w i))
  let U : Submodule Geom PhysicalRow := ⨅ i, A i
  let W := poleCondition P L (shorter a u) (liftX P.H)
  have hU : codimIn V U ≤ 262144*nodeDebit := by
    have h := codim_finset_inf_le V (Finset.univ : Finset I) A nodeDebit (fun i _ => each i)
    have hc : (Finset.univ : Finset I).card = 262144 := Fintype.card_fin (2^18)
    rwa [hc, Finset.inf_univ_eq_iInf] at h
  have hW := all_poles P L a u C z V tests disc test (fun F m => ⟨(fit F m).1,(fit F m).2.1⟩) clear
  let S : Submodule Geom PhysicalRow := V ⊓ (U ⊓ W)
  have hd : n ≤ Module.finrank Geom S :=
    dimension_of_debits enough ((codim_inf_le V U W).trans (Nat.add_le_add hU hW))
  obtain ⟨b, hb⟩ := exists_linearIndependent_of_le_finrank (R := Geom) (M := ↥S) hd
  let g : Fin n → PhysicalRow := fun i => (b i).val
  have hg : LinearIndependent Geom g := hb.map_injOn S.subtype Subtype.val_injective.injOn
  refine ⟨fun i => PoleSource.timesPole P.H u (g i), PoleSource.independent P.monic.ne_zero u hg, ?_⟩
  intro i
  have hm := Submodule.mem_inf.mp (b i).property
  have hw' : g i ∈ U ⊓ W := hm.2
  obtain ⟨hc, hs, ht⟩ := fit (g i) hm.1
  refine ⟨PoleSource.source P L hu hc ht ?_ ((mem_poleCondition P L (shorter a u) _ _).mp
    (Submodule.mem_inf.mp hw').2), (PoleSource.seed_eq P.monic.ne_zero u _).le.trans hs⟩
  intro j
  exact (mem_contactAt _ _ _).mp ((Submodule.mem_iInf A).mp (Submodule.mem_inf.mp hw').1 j)
end
end Koala6971.PoleRanks
end

end MergedRanks85

section MergedAverage85

/-! Exact summation of a linear denominator credit. We bound the index
two spacing by pairing adjacent slices, then subtract the part beyond the
total degree. The only sums used in the certificates are closed polynomials. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Koala6985.Mean
open Finset
noncomputable section

def ramp (a m:ℕ) := ∑ s ∈ range m, (a-s)
def line (a m:ℕ) := ∑ i ∈ range m, ramp a (m-i)
def cube (a m:ℕ) := ∑ i ∈ range m, line a (m-i)
def fast (a m:ℕ) :=
  let d:=m-a
  ((4*a+1)*m*(m+1)*(m+2) + d*d*(d+1)*(d+2) -
    (m*m*(m+1)*(m+2) + d*(d+1)*(d+2)))/24

private theorem eq1 (a m:ℕ):
    2*ramp a m+m*m+(m-a)=(2*a+1)*m+(m-a)*(m-a):=by
  induction m with
  | zero=>simp [ramp]
  | succ m ih=>
    rw [ramp,sum_range_succ,←ramp]
    rcases le_or_gt a m with h|h
    · obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le h
      rw [show a+d-a=d by omega] at ih
      rw [show a+d+1-a=d+1 by omega,show a-(a+d)=0 by omega]
      nlinarith only [ih]
    · rw [show m-a=0 by omega] at ih
      rw [show m+1-a=0 by omega]
      nlinarith only [ih,show a-m+m=a by omega]

private theorem eq2 (a m:ℕ):
    6*line a m+m*m*(m+1)+(m-a)*(m-a+1)=
      (3*a+1)*m*(m+1)+(m-a)*(m-a)*(m-a+1):=by
  induction m with
  | zero=>simp [line]
  | succ m ih=>
    have h₁:=eq1 a (m+1)
    have h₂:line a (m+1)=line a m+ramp a (m+1):=by
      unfold line
      rw [sum_range_succ'];simp
    rw [h₂]
    rcases le_or_gt a m with h|h
    · obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le h
      rw [show a+d-a=d by omega] at ih
      rw [show a+d+1-a=d+1 by omega] at h₁ ⊢
      nlinarith only [ih,h₁]
    · rw [show m-a=0 by omega] at ih
      rw [show m+1-a=0 by omega] at h₁ ⊢
      nlinarith only [ih,h₁]

private theorem eq3 (a m:ℕ):
    24*cube a m+m*m*(m+1)*(m+2)+(m-a)*(m-a+1)*(m-a+2)=
      (4*a+1)*m*(m+1)*(m+2)+(m-a)*(m-a)*(m-a+1)*(m-a+2):=by
  induction m with
  | zero=>simp [cube]
  | succ m ih=>
    have h₁:=eq2 a (m+1)
    have h₂:cube a (m+1)=cube a m+line a (m+1):=by
      unfold cube
      rw [sum_range_succ'];simp
    rw [h₂]
    rcases le_or_gt a m with h|h
    · obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le h
      rw [show a+d-a=d by omega] at ih
      rw [show a+d+1-a=d+1 by omega] at h₁ ⊢
      nlinarith only [ih,h₁]
    · rw [show m-a=0 by omega] at ih
      rw [show m+1-a=0 by omega] at h₁ ⊢
      nlinarith only [ih,h₁]

theorem fast_eq (a m:ℕ):fast a m=cube a m:=by
  have:=eq3 a m
  unfold fast
  dsimp only
  omega

private theorem ramp_mono {a m n:ℕ} (h:m≤n): ramp a m≤ramp a n:=
  sum_le_sum_of_subset (range_mono h)

private theorem line_mono {a m n:ℕ} (h:m≤n): line a m≤line a n:=
  (sum_le_sum (s:=range m) (fun i _=>ramp_mono (a:=a) (show m-i≤n-i by omega))).trans
    (sum_le_sum_of_subset (range_mono h))

private theorem double (a v n:ℕ) :
    (∑ i∈range (2*n),line a (v-i)) ≤ 2*∑ i∈range n,line a (v-2*i):=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [Nat.mul_succ,show 2*n+2=2*n+1+1 by omega,sum_range_succ,sum_range_succ,sum_range_succ]
    have:=line_mono (a:=a) (show v-(2*n+1)≤v-2*n by omega)
    omega

def excess (v q J _m _j s:ℕ) := Koala6986.Promote.gain v q J s
def vol (v q J:ℕ):=q+v-J-Koala6986.Promote.offset90 q
def slice (v q J m:ℕ):=
  ∑ j ∈ range (min (q-m+1) (v-2*m)),∑ s ∈ range (v-2*m-j),excess v q J m j s
def floorSaving (v q J:ℕ) :=
  (fast (vol v q J) v-2*fast (vol v q J) (v-q-1))/2

private theorem split (v q J m n:ℕ) (h:q<n ∨ v≤2*n):
    line (vol v q J) (v-2*m) ≤
      (if m<n then slice v q J m else 0)+line (vol v q J) (v-q-1-m):=by
  by_cases hm:m<n
  swap
  · rw [if_neg hm,zero_add]
    exact line_mono (by omega)
  rw [if_pos hm]
  let r:=min (q-m+1) (v-2*m)
  let a:=vol v q J
  have h₁:slice v q J m=∑ i∈range r,ramp a (v-2*m-i):=by
    unfold slice
    refine sum_congr rfl fun i _=>sum_congr rfl fun s _=>?_
    unfold excess Koala6986.Promote.gain Koala6986.Promote.credit a vol
    omega
  rw [h₁]
  have h₂:line a (v-2*m)=(∑ i∈range r,ramp a (v-2*m-i))+line a (v-2*m-r):=by
    let d:=v-2*m-r
    unfold line
    conv_lhs=>arg 1;rw [show v-2*m=r+d by unfold d r;omega]
    rw [sum_range_add]
    congr 1
    refine sum_congr rfl fun i _=>?_
    rw [Nat.sub_add_eq]
  exact h₂.trans_le (Nat.add_le_add_left (line_mono (by unfold r;omega)) _)

theorem saving (v q J n:ℕ) (h:q<n ∨ v≤2*n):
    floorSaving v q J ≤ ∑ m ∈ range n,slice v q J m:=by
  let a:=vol v q J
  have hr:cube a v ≤ 2*∑ i∈range v,line a (v-2*i):=
    le_trans (sum_le_sum_of_subset (range_mono (show v≤2*v by omega))) (double a v v)
  have f:=sum_le_sum (s:=range v) (fun i _=>split v q J i n h)
  rw [sum_add_distrib] at f
  have hp:(∑ i∈range v,if i<n then slice v q J i else 0)≤∑ i∈range n,slice v q J i:=by
    rw [←sum_filter]
    refine sum_le_sum_of_subset ?_
    intro i hi
    exact mem_range.mpr (mem_filter.mp hi).2
  have hw:(∑ i∈range v,line a (v-q-1-i))=cube a (v-q-1):=by
    unfold cube
    symm
    refine sum_subset (range_mono (by omega)) ?_
    intro i hi hn
    simp only [mem_range] at hn
    rw [show v-q-1-i=0 by omega]
    simp [line]
  unfold floorSaving
  rw [fast_eq,fast_eq]
  change ((cube a v-2*cube a (v-q-1))/2) ≤ _
  dsimp only [a] at *
  omega

end
end Koala6985.Mean

end MergedAverage85
