import ProximityPrize.SubmissionLower.ListProofA
import ProximityPrize.SubmissionLower.Pack_K1_14_3_2_7Proof

set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

/-! Minimal standalone CRT pole chart for 69.79 (`A = 179,643`, `H = 33,929`)
and any `(h, A)` anchored model/family. Imports only `ListProofA` and
`Pack_K1_14_3_2_7Proof`, avoiding legacy Far/Middle packs. -/

namespace Lower6960.Far6978PoleChart
noncomputable section
open Polynomial
open P1 (K I node twist p)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open scoped Polynomial

abbrev Model (u : P1.Words) (deleted : Finset I) := P1.ModelAt 34027 u deleted
abbrev Family {u deleted} (M : Model u deleted) (Γ : Finset K) := P1.FamilyAt 179594 M Γ

private def AdjacentChart {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ} (F : P1.FamilyAt A M Γ)
    (d : ℕ) (H : Polynomial L) : Prop :=
  let σ := frobenius L p
  let H' := H.map σ
  H.Monic ∧ H.natDegree = d ∧ H ∣ liftPoly M.E ∧
  H'.Monic ∧ H'.natDegree = d ∧ H' ∣ liftPoly (M.E.map twist) ∧
  IsCoprime H H' ∧
  (∀ i, H.eval (algebraMap K L (node i)) ≠ 0 ∧ H'.eval (algebraMap K L (node i)) ≠ 0) ∧
  IsCoprime (liftPoly (M.Q * M.factor * M.A₀)) H ∧
  IsCoprime ((liftPoly (M.Q * M.factor * M.A₀)).map σ) H' ∧
  ∀ γ ∈ Γ,
    let z := algebraMap K L (M.label γ)
    let D := liftPoly (M.factor * M.amplitude γ)
    let S := liftPoly (F.scalar γ)
    IsCoprime D H ∧ IsCoprime (D.map σ) H' ∧
    H ∣ D * S + C z * liftPoly M.Q ∧
    H' ∣ D.map σ * S + C (z ^ p) * (liftPoly M.Q).map σ

private theorem adjacent_chart {h A : ℕ} {u del} (M : P1.ModelAt h u del)
    {Γ} (F : P1.FamilyAt A M Γ) (d : ℕ) (hdle : d ≤ M.E.natDegree) :
    ∃ H, AdjacentChart M F d H := by
  let φ := algebraMap K L
  let σ := frobenius L p
  have hsmall : d ≤ (liftPoly M.E).natDegree := by
    rw [liftPoly, natDegree_map]
    exact hdle
  obtain ⟨H, hm, hdeg, hd⟩ := K1_14.trim _ _ hsmall
  have hd' : H.map σ ∣ liftPoly (M.E.map twist) := by
    change H.map σ ∣ liftPoly (M.E.map K1.twist)
    rw [K1_14.twist_lift]
    exact Polynomial.map_dvd σ hd
  have hcop : IsCoprime H (H.map σ) := by
    have ha := M.adjacent_coprime.map (Polynomial.mapRingHom φ)
    exact (ha.of_isCoprime_of_dvd_left hd).of_isCoprime_of_dvd_right hd'
  have hunit : IsCoprime (liftPoly (M.Q * M.factor * M.A₀)) H :=
    (((M.offset_reduced.mul_left M.coprime_factor.symm).mul_left M.first_amplitude_unit).map
      (Polynomial.mapRingHom φ)).of_isCoprime_of_dvd_right hd
  refine ⟨H, hm, hdeg, hd, hm.map σ, (natDegree_map σ).trans hdeg, hd', hcop, ?_,
    hunit, hunit.map (Polynomial.mapRingHom σ), ?_⟩
  · intro i
    have h₀ : H.eval (φ (node i)) ≠ 0 := by
      intro hz
      have hb : (liftPoly M.E).eval (φ (node i)) = 0 := by
        obtain ⟨J, hj⟩ := hd
        simp [hj, eval_mul, hz]
      exact M.E_nodes i (φ.injective (by simpa [liftPoly, φ] using hb))
    have hx : σ (φ (node i)) = φ (node i) := by
      change φ (node i) ^ p = _
      rw [← map_pow, FrobeniusLocator.Native.native_domain_fixed]
    refine ⟨h₀, ?_⟩
    rw [← hx, eval_map_apply]
    exact (map_ne_zero σ).mpr h₀
  · intro γ hγ
    let z := M.label γ
    let B := F.mark γ hγ
    have ha : IsCoprime (liftPoly (M.factor * M.amplitude γ)) H :=
      ((M.coprime_factor.symm.mul_left B.pole_unit).map
        (Polynomial.mapRingHom φ)).of_isCoprime_of_dvd_right hd
    have hid : M.E ∣ (M.factor * M.amplitude γ) * F.scalar γ + C z * M.Q :=
      ⟨M.decoder B.bad, by rw [← B.identity]; ring⟩
    have hres : H ∣ liftPoly (M.factor * M.amplitude γ) * liftPoly (F.scalar γ) +
        C (φ z) * liftPoly M.Q := by
      simpa only [liftPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
        using hd.trans (Polynomial.map_dvd φ hid)
    have hfix : (liftPoly (F.scalar γ)).map σ = liftPoly (F.scalar γ) := by
      rw [← K1_14.twist_lift]
      exact congrArg liftPoly B.scalar_fixed
    refine ⟨ha, ha.map (Polynomial.mapRingHom σ), hres, ?_⟩
    simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hfix,
      σ, frobenius_def] using (Polynomial.map_dvd σ hres)

private theorem chart_poles {h A : ℕ} {u del} (M : P1.ModelAt h u del)
    {Γ} (F : P1.FamilyAt A M Γ) {d : ℕ} (H : Polynomial L) (hH : AdjacentChart M F d H) :
    ∃ D : PoleData d,
      K1_14_1.poleProduct D = H * H.map (frobenius L p) ∧
      (∀ i k, (D.block i).eval (nodeL k) ≠ 0) ∧
      ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ) := by
  let σ := frobenius L p
  rcases hH with ⟨hm, hd, _, hm', hd', _, hcop, hnode, hdet, hdet', hmarks⟩
  let A₀ := liftPoly (M.factor * M.A₀)
  let B₀ := liftPoly (M.factor * M.A₁)
  let Q := liftPoly M.Q
  have hdet0 : IsCoprime (Q * A₀) H := by
    simpa [Q, A₀, liftPoly, mul_assoc] using hdet
  have hdet1 : IsCoprime (Q.map σ * A₀.map σ) (H.map σ) := by
    simpa [Q, A₀, liftPoly, mul_assoc, σ, Polynomial.map_mul] using hdet'
  let D : PoleData d :=
    ⟨![H, H.map σ], ![Q, Q.map σ], ![A₀, A₀.map σ], ![B₀, B₀.map σ],
      Fin.forall_fin_two.mpr ⟨hm, hm'⟩,
      Fin.forall_fin_two.mpr ⟨hd, hd'⟩,
      hcop, Fin.forall_fin_two.mpr ⟨hdet0, hdet1⟩⟩
  refine ⟨D, rfl, ?_, ?_⟩
  · intro i k
    fin_cases i
    · exact (hnode k).1
    · exact (hnode k).2
  · intro γ hγ i
    let z := algebraMap K L (M.label γ)
    have hz : liftPoly (M.factor * M.amplitude γ) = A₀ + (@Polynomial.C L _) z * B₀ := by
      simp [A₀, B₀, z, P1.ModelAt.amplitude, liftPoly, mul_add, mul_left_comm]
    obtain ⟨h₀, h₁, hr₀, hr₁⟩ := hmarks γ hγ
    fin_cases i
    · change IsCoprime (A₀ + (@Polynomial.C L _) z * B₀) H ∧
        H ∣ (A₀ + (@Polynomial.C L _) z * B₀) * liftPoly (F.scalar γ) + (@Polynomial.C L _) z * Q
      rw [← hz]
      exact ⟨h₀, hr₀⟩
    · have hσ : (liftPoly (M.factor * M.amplitude γ)).map σ =
          A₀.map σ + (@Polynomial.C L _) (z^p) * B₀.map σ := by
        rw [hz, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
        rfl
      change IsCoprime (A₀.map σ + (@Polynomial.C L _) (z^p) * B₀.map σ) (H.map σ) ∧
        H.map σ ∣ (A₀.map σ + (@Polynomial.C L _) (z^p) * B₀.map σ) * liftPoly (F.scalar γ) +
          (@Polynomial.C L _) (z^p) * Q.map σ
      rw [← hσ]
      exact ⟨h₁, hr₁⟩

/-- The two coprime pole blocks may use any common degree up to the full
denominator degree. The scalar degree bound is a separate hypothesis when
using this chart in interpolation. -/
theorem of_family_at {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ} (F : P1.FamilyAt A M Γ)
    (d : ℕ) (hd : d ≤ M.E.natDegree) :
    ∃ D : PoleData d, Nonempty (CRTLift D) ∧
      (∀ j i, (D.block j).eval (nodeL i) ≠ 0) ∧
      ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ) := by
  obtain ⟨H, chart⟩ := adjacent_chart M F d hd
  obtain ⟨D, _, regular, residues⟩ := chart_poles M F H chart
  exact ⟨D, P0_10_1.crt_lift D, regular, residues⟩

/-- Any anchored model/family supplies coprime pole blocks and all residues
for the CRT lift used by the transition and far interpolation banks. -/
theorem of_family {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ} (F : P1.FamilyAt A M Γ) :
    ∃ D : PoleData M.overhead.toNat, Nonempty (CRTLift D) ∧
      (∀ j i, (D.block j).eval (nodeL i) ≠ 0) ∧
      ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ) := by
  have hd : M.overhead.toNat ≤ M.E.natDegree := by
    unfold P1.ModelAt.overhead
    omega
  exact of_family_at M F M.overhead.toNat hd

theorem of_full_denominator {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ}
    (F : P1.FamilyAt A M Γ) :
    ∃ D : PoleData M.E.natDegree, Nonempty (CRTLift D) ∧
      (∀ j i, (D.block j).eval (nodeL i) ≠ 0) ∧
      ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ) :=
  of_family_at M F _ le_rfl

#print axioms of_family

end
end Lower6960.Far6978PoleChart
