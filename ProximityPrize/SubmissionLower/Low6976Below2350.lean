import ProximityPrize.SubmissionLower.MasterBridge6975
import ProximityPrize.SubmissionLower.Jet4_LayerHull2387
import ProximityPrize.SubmissionLower.Jet4_Subcase2bMain

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

/-!
# Low-Height Window `1 ≤ M.overhead ≤ 2350` for Operation Mog-6976 (`Low6976Below2350`)

Assembles the complete low-height window (`1 ≤ M.overhead ≤ 2350`, `A = 179,672`, `D = 133,421`,
budget `lowBudget76 = 274,798,147,300,660,833`) from:
1. Self-contained exact pole-trimming helper `exists_pole_76` (`1 ≤ M.overhead ≤ 2350`),
2. `Koala6978.Jet4.Case2C.layer_equations_2387` (`P.H.natDegree ≤ 2350 ≤ 2387 → Equations P 18873`),
3. `Koala6978.Jet4.Subcase2bMain.jet4_descent_bound_2350` (`Γ.card ≤ 274,798,000,000,000,000`).

Exports:
- `Koala6975.LowBelow2350.below_2350` (polymorphic in `{cap}`),
- `Koala6975.LowBelow2350.lowWindow2350 : Koala6975.Closing.LowWindow2350`.
-/

namespace Koala6975.LowBelow2350

noncomputable section

open Polynomial Finset
open P1 (I K node)
open K1_13 (Geom embed extend)
open Koala6978.Jet4.Descent (Messages6977)
open Koala6978.Jet4.Subcase2bMain (jet4_descent_bound_2350)
open scoped Polynomial

/-- A common shift by a multiple of the pole preserves all labeled residues. -/
private theorem exists_shifted_76 {cap u del Γ A n} (M : P1.ModelAt cap u del)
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
private theorem exists_pole_76 {cap u del Γ A} (M : P1.ModelAt cap u del) (F : P1.FamilyAt A M Γ)
    (lo : 1 ≤ M.overhead) (hi : M.overhead ≤ 2350) :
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
  exact exists_shifted_76 M F 0 (dvd_zero _) (by omega : 1 ≤ M.overhead.toNat)
    (by omega) (by simpa only [extend, natDegree_map] using hmax) degree

/-- Low-height window bound `1 ≤ M.overhead ≤ 2350` (polymorphic in `{cap}`). -/
theorem below_2350 {cap u del} (M : P1.ModelAt cap u del) (Γ : Finset P3.K)
    (F : P1.FamilyAt 179681 M Γ) (lo : 1 ≤ M.overhead) (hi : M.overhead ≤ 2350) :
    Γ.card ≤ Koala6975.Closing.lowBudget76 := by
  classical
  have hdeg2350 : ∀ γ ∈ Γ, (F.scalar γ).natDegree ≤ Koala6978.Jet4.Row4Bank24000_6976.bankDegree6976_2350 := by
    intro γ hγ
    rcases (F.mark γ hγ).scalar_degree with h0 | hdeg
    · simp [h0]
    · change ((F.scalar γ).natDegree : ℤ) ≤ 131071 + M.overhead at hdeg
      change (F.scalar γ).natDegree ≤ 133421
      omega
  have hhits76 : ∀ γ ∈ Γ, ∃ H : Finset I,
      Koala6978.Jet4.Row4Bank24000_6976.agreement6976 ≤ H.card ∧
      ∀ j ∈ H, (F.scalar γ).eval (node j) = M.word j := fun γ hγ =>
    ⟨(F.mark γ hγ).bad.support, (F.mark γ hγ).bad.agreement, (F.mark γ hγ).scalar_hits⟩
  have hm : Messages6977 M.word Γ F.scalar := {
    distinct := F.distinct
    degree := fun γ hγ => (hdeg2350 γ hγ).trans (by decide : 133421 ≤ 133441)
    hits := fun γ hγ =>
      ⟨(F.mark γ hγ).bad.support, (by decide : 179662 ≤ 179681).trans (F.mark γ hγ).bad.agreement,
        (F.mark γ hγ).scalar_hits⟩
  }
  obtain ⟨P, hPdeg⟩ := exists_pole_76 M F lo hi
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
  have hmain := jet4_descent_bound_2350 (hm.mono hsub)
    (fun γ hγ => hhits76 γ (hsub hγ))
    (fun γ hγ => hdeg2350 γ (hsub hγ))
    E (fun γ hγ => hE γ (Finset.mem_sdiff.mp hγ).1 (Finset.mem_sdiff.mp hγ).2)
  have hcard : Γ.card ≤ Γ'.card + book.card :=
    (Finset.card_le_card hcov).trans (Finset.card_union_le Γ' book)
  change Γ.card ≤ 274798147300660833
  omega

/-- Direct `Koala6975.Closing.LowWindow2350` witness for `MasterBridge6975`. -/
theorem lowWindow2350 : Koala6975.Closing.LowWindow2350 :=
  fun _ _ M Γ F hlo hhi => below_2350 M Γ F hlo hhi

end
end Koala6975.LowBelow2350
