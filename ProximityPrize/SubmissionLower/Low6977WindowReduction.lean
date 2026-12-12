import ProximityPrize.SubmissionLower.Jet4_LayerHull2387
import ProximityPrize.SubmissionLower.Jet4_Step3Descent
import ProximityPrize.SubmissionLower.MasterBridge6977

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

namespace Koala6977.LowWindow
noncomputable section

open Polynomial Finset
open P1 (I K node)
open K1_13 (Geom embed extend)
open Koala6978.Jet4.Descent (Messages6977 agreement6977 bankDegree6977)
open scoped Polynomial

/-- A common shift by a multiple of the pole preserves all labeled residues. -/
private theorem exists_shifted_77 {cap u del Γ A n} (M : P1.ModelAt cap u del)
    (F : P1.FamilyAt A M Γ)
    (T : Polynomial K) (multiple : M.E ∣ T) (positive : 1 ≤ n) (small : n ≤ 2600)
    (available : n ≤ M.E.natDegree) (degree : ∀ γ ∈ Γ, (F.scalar γ - T).natDegree ≤ 131071 + n) :
    ∃ P : K1_13.PoleData Γ (fun γ => F.scalar γ - T), P.H.natDegree = n := by
  have hmax : n ≤ (extend M.E).natDegree := by simpa only [extend, natDegree_map] using available
  obtain ⟨H, hm, hd, hdiv⟩ := K1_13.trim_divisor _ (M.E_monic.map embed) _ hmax
  let z := fun γ => embed (M.label γ)
  have unit {P : Polynomial K} (hp : IsCoprime P M.E) : IsCoprime (extend P) H :=
    (hp.map (Polynomial.mapRingHom embed)).of_isCoprime_of_dvd_right hdiv
  have amp (γ : K) : extend (M.amplitude γ) = extend M.A₀ + C (z γ) * extend M.A₁ := by
    simp [P1.ModelAt.amplitude, z]
  refine ⟨⟨H, hm, ?_, ?_, ?_, z, ?_, extend M.factor, extend M.Q, extend M.A₀,
    extend M.A₁, unit M.coprime_factor.symm, unit M.offset_reduced,
    unit M.first_amplitude_unit, ?_, ?_⟩, ?_⟩
  · rw [hd]
    exact ⟨positive, small⟩
  · intro i hz
    obtain ⟨U, hU⟩ := hdiv
    have he : (extend M.E).eval (embed (node i)) ≠ 0 := by
      rw [Polynomial.eval_map_apply]
      exact (map_ne_zero embed).mpr (M.E_nodes i)
    apply he
    change (M.E.map embed).eval _ = 0
    rw [hU, Polynomial.eval_mul, hz, zero_mul]
  · intro γ hγ
    rw [hd]
    exact degree γ hγ
  · intro a b hab
    exact sub_left_inj.mp (embed.injective hab)
  · intro γ hγ
    rw [← amp]
    exact unit (F.mark γ hγ).pole_unit
  · intro γ hγ
    have eqn := (F.mark γ hγ).identity
    have orig : M.factor * M.amplitude γ * F.scalar γ + C (M.label γ) * M.Q =
        M.E * M.decoder (F.mark γ hγ).bad := by rw [← eqn]; ring
    have mapped := congrArg (Polynomial.map embed) orig
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at mapped
    rw [← amp]
    have residue := mapped ▸ hdiv.trans (dvd_mul_right (extend M.E) (extend (M.decoder (F.mark γ hγ).bad)))
    have shift := hdiv.trans (Polynomial.map_dvd embed multiple)
    have sub := dvd_sub residue (shift.mul_left (extend M.factor * extend (M.amplitude γ)))
    simpa only [extend, Polynomial.map_sub, mul_sub, sub_add_eq_add_sub] using sub
  · exact hd

/-- Trim the pole to `M.overhead.toNat` without changing any marked residue. -/
private theorem exists_pole_77 {cap u del Γ A} (M : P1.ModelAt cap u del) (F : P1.FamilyAt A M Γ)
    (lo : 1 ≤ M.overhead) (hi : M.overhead ≤ 2370) :
    ∃ P : K1_13.PoleData Γ F.scalar, P.H.natDegree = M.overhead.toNat := by
  have hmax : M.overhead.toNat ≤ (extend M.E).natDegree := by
    rw [Polynomial.natDegree_map]
    change M.overhead.toNat ≤ M.E.natDegree
    unfold P1.ModelAt.overhead
    omega
  have degree : ∀ γ ∈ Γ, (F.scalar γ - 0).natDegree ≤ 131071 + M.overhead.toNat := by
    intro γ hg
    rw [sub_zero]
    rcases (F.mark γ hg).scalar_degree with zero | h
    · simp [zero]
    · change ((F.scalar γ).natDegree : ℤ) ≤ 131071 + M.overhead at h
      omega
  let HasPole (s : K → Polynomial K) : Prop :=
    ∃ P : K1_13.PoleData Γ s, P.H.natDegree = M.overhead.toNat
  have eq : (fun γ => F.scalar γ - 0) = F.scalar := funext fun γ => sub_zero _
  apply (congrArg HasPole eq).mp
  exact exists_shifted_77 M F 0 (dvd_zero _) (by omega : 1 ≤ M.overhead.toNat)
    (by omega) (by simpa only [extend, natDegree_map] using hmax) degree

/-- The low-window pole book spends another 59,600 marks after descent. -/
def DescentClaim : Prop :=
  ∀ {w : I → K} {Γ : Finset K} {s : K → Polynomial K},
    Messages6977 w Γ s →
    (∀ γ ∈ Γ, ∃ H : Finset I, agreement6977 ≤ H.card ∧ ∀ j ∈ H, (s γ).eval (node j) = w j) →
    (∀ γ ∈ Γ, (s γ).natDegree ≤ bankDegree6977) →
    ∀ E : Low6969Fat.FatEquations,
    (∀ γ ∈ Γ, K1_13.atJet E.common (extend (s γ)) = 0 ∨ K1_13.OrderAt E.residual (extend (s γ)) 18873) →
    Γ.card ≤ 274797725000000000

theorem below_of_descent (descent : DescentClaim) {cap u del} (M : P1.ModelAt cap u del) (Γ : Finset P3.K)
    (F : P1.FamilyAt 179662 M Γ) (lo : 1 ≤ M.overhead) (hi : M.overhead ≤ 2370) :
    Γ.card ≤ Koala6977.Closing.lowBudget77 := by
  classical
  have hdeg2370 : ∀ γ ∈ Γ, (F.scalar γ).natDegree ≤ bankDegree6977 := by
    intro γ hγ
    rcases (F.mark γ hγ).scalar_degree with h0 | hdeg
    · simp [h0]
    · change ((F.scalar γ).natDegree : ℤ) ≤ 131071 + M.overhead at hdeg
      change (F.scalar γ).natDegree ≤ 133441
      omega
  have hhits : ∀ γ ∈ Γ, ∃ H : Finset I,
      agreement6977 ≤ H.card ∧
      ∀ j ∈ H, (F.scalar γ).eval (node j) = M.word j := fun γ hγ =>
    ⟨(F.mark γ hγ).bad.support, (F.mark γ hγ).bad.agreement, (F.mark γ hγ).scalar_hits⟩
  have hm : Messages6977 M.word Γ F.scalar := {
    distinct := F.distinct
    degree := fun γ hγ => hdeg2370 γ hγ
    hits := fun γ hγ =>
      ⟨(F.mark γ hγ).bad.support, (F.mark γ hγ).bad.agreement,
        (F.mark γ hγ).scalar_hits⟩
  }
  obtain ⟨P, hPdeg⟩ := exists_pole_77 M F lo hi
  have hP2387 : P.H.natDegree ≤ 2387 := by omega
  obtain ⟨book, E, hbook, hE⟩ :=
    Koala6978.Jet4.Case2C.layer_equations_2387 hm.to6978 P hP2387
  let Γ' := Γ \ book
  have hsub : Γ' ⊆ Γ := Finset.sdiff_subset
  have hcov : Γ ⊆ Γ' ∪ book := by
    intro γ hγ
    by_cases hb : γ ∈ book
    · exact Finset.mem_union_right _ hb
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hγ, hb⟩)
  have hmain := descent (hm.mono hsub)
    (fun γ hγ => hhits γ (hsub hγ))
    (fun γ hγ => hdeg2370 γ (hsub hγ))
    E (fun γ hγ => hE γ (Finset.mem_sdiff.mp hγ).1 (Finset.mem_sdiff.mp hγ).2)
  have hcard : Γ.card ≤ Γ'.card + book.card :=
    (Finset.card_le_card hcov).trans (Finset.card_union_le Γ' book)
  change Γ.card ≤ 274798147300660833
  omega

theorem lowWindow2370_of_descent (descent : DescentClaim) : Koala6977.Closing.LowWindow2370 :=
  fun _ _ M Γ F hlo hhi => below_of_descent descent M Γ F hlo hhi

end
end Koala6977.LowWindow
