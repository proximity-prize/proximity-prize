import ProximityPrize.SubmissionLower.LegacyPart155
import ProximityPrize.SubmissionLower.Paired7101
set_option linter.all false

/- Adapted from eylonyogev’s 71.00 proof for the 178460 agreement threshold. -/
set_option linter.unusedSectionVars false
set_option Elab.async false
/- RangeChart71 -/
section
/- Adapted from the earlier KoalaBear short-range proof. Use all of E for both pole blocks. -/
set_option autoImplicit true
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Lower6960.SummitPoleChart
noncomputable section
open Polynomial
open P1 (K I node twist p)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open scoped Polynomial
private def AdjacentChart {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ} (F : P1.FamilyAt A M Γ)
    (H : Polynomial L) : Prop :=
  let σ := frobenius L p
  let H' := H.map σ
  H.Monic ∧ H.natDegree = M.E.natDegree ∧ H ∣ liftPoly M.E ∧
  H'.Monic ∧ H'.natDegree = M.E.natDegree ∧ H' ∣ liftPoly (M.E.map twist) ∧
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
    {Γ} (F : P1.FamilyAt A M Γ) : ∃ H, AdjacentChart M F H := by
  let φ := algebraMap K L
  let σ := frobenius L p
  have hsmall : M.E.natDegree ≤ (liftPoly M.E).natDegree := by
    rw [liftPoly, natDegree_map]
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
    {Γ} (F : P1.FamilyAt A M Γ) (H : Polynomial L) (hH : AdjacentChart M F H) :
    ∃ D : PoleData M.E.natDegree,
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
  let D : PoleData M.E.natDegree :=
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
theorem of_family {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ} (F : P1.FamilyAt A M Γ) :
    ∃ D : PoleData M.E.natDegree, Nonempty (CRTLift D) ∧
      (∀ j i, (D.block j).eval (nodeL i) ≠ 0) ∧
      ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ) := by
  obtain ⟨H, chart⟩ := adjacent_chart M F
  obtain ⟨D, _, regular, residues⟩ := chart_poles M F H chart
  exact ⟨D, P0_10_1.crt_lift D, regular, residues⟩
end
end Lower6960.SummitPoleChart
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Paired7101
open Polynomial Koala73.Protocol K1_14 K1_14_1
open Soft.Twist (p σ)
open scoped Classical
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
def twistAt (i : Fin 2) : Polynomial K →+* Polynomial K :=
  if i=0 then RingHom.id _ else turn
def extAt (i : Fin 2) : Polynomial K →+* Polynomial L :=
  (mapRingHom (algebraMap K L)).comp (twistAt i)
theorem extC (i : Fin 2) (z : K) : extAt i (C z) = C (seedPair z i) := by
  fin_cases i
  · exact map_C _
  · change ((C z).map σ).map (algebraMap K L) = C ((algebraMap K L z)^p)
    rw [map_C,map_C]
    change C (algebraMap K L (z^p)) = _
    rw [map_pow]
theorem extdeg (i : Fin 2) (Q : Polynomial K) : (extAt i Q).natDegree = Q.natDegree := by
  change ((twistAt i Q).map (algebraMap K L)).natDegree = _
  rw [natDegree_map_eq_of_injective (algebraMap K L).injective]
  unfold twistAt
  split
  · rfl
  exact turn_degree Q
variable (h : Chord r g t B V F a w)
include h in
theorem extfixed (i : Fin 2) {z : K} (hz : z ∈ t) : extAt i (g z) = liftPoly (g z) := by
  change (twistAt i (g z)).map _ = _
  have e : twistAt i (g z) = g z := by
    unfold twistAt
    split
    · rfl
    exact h.fixed z hz
  rw [e]
  rfl
def poles (h : Chord r g t B V F a w) : PoleData B.natDegree where
  block i := normalize (extAt i B)
  offset i := extAt i V
  constant i := extAt i (F w)
  slope i := extAt i (F 1 - F 0)
  monic i := monic_normalize (fun he => by
    have hx := extdeg i B
    have hy := h.width
    rw [he,natDegree_zero] at hx
    omega)
  degree i := natDegree_normalize.trans (extdeg i B)
  coprime := by
    have hc : IsCoprime (extAt 0 B) (extAt 1 B) :=
      h.sep.map (mapRingHom (algebraMap K L))
    exact (hc.of_isCoprime_of_dvd_left (normalize_dvd_iff.mpr (dvd_refl _))).of_isCoprime_of_dvd_right
      (normalize_dvd_iff.mpr (dvd_refl _))
  determinant i := by
    have he := (h.slope.symm.mul_left (h.clean w h.anchor).symm).map (extAt i)
    rw [map_mul] at he
    exact he.of_isCoprime_of_dvd_right (normalize_dvd_iff.mpr (dvd_refl _))
theorem lifted (i : Fin 2) (z : K) :
    residueAt (poles h) i (seedPair (z-w) i) = extAt i (F z) := by
  have he : F z = F w + C (z-w) * (F 1 - F 0) := by
    rw [h.affine z,h.affine w,map_sub]
    ring
  rw [he,map_add,map_mul,extC]
  rfl
theorem pair {z : K} (hz : z ∈ t) : MarkResidues (poles h) (z-w) (g z) := by
  intro i
  rw [lifted]
  refine ⟨((h.clean z hz).symm.map (extAt i)).of_isCoprime_of_dvd_right
    (normalize_dvd_iff.mpr (dvd_refl _)),?_⟩
  have he := map_dvd (extAt i) (h.residue z hz)
  rw [map_add,map_mul,extC,map_mul,extfixed h i hz,add_comm] at he
  exact normalize_dvd_iff.mpr he
end Koala73.Slices.Orbit.Paired7101
end
end

/- DualChart71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Paired7101
open Polynomial Koala73.Protocol K1_14 K1_14_1
open Soft.Twist (p σ)
open scoped Classical
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K} {a b c : ℕ} {w : K}
def Chart (b : ℕ) (w : K) (g : Decoders) (t : Finset K) : Prop :=
  ∃ D : PoleData b, Nonempty (CRTLift D) ∧ (∀ j i, (D.block j).eval (nodeL i) ≠ 0) ∧
    ∀ z ∈ t, MarkResidues D (z-w) (g z)
theorem restrict (D : PoleData b) (hc : c ≤ b)
    (hs : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (hr : ∀ z ∈ t, MarkResidues D (z-w) (g z)) : Chart c w g t := by
  choose T hm hd hv using fun i => K1_14.trim (D.block i) c (hc.trans_eq (D.degree i).symm)
  let Q : PoleData c := {
    block := T, offset := D.offset, constant := D.constant, slope := D.slope
    monic := hm, degree := hd
    coprime := (D.coprime.of_isCoprime_of_dvd_left (hv 0)).of_isCoprime_of_dvd_right (hv 1)
    determinant := fun i => (D.determinant i).of_isCoprime_of_dvd_right (hv i) }
  refine ⟨Q,P0_10_1.crt_lift Q,?_,?_⟩
  · exact fun j i h => hs j i (eval_eq_zero_of_dvd_of_eval_eq_zero (hv j) h)
  intro z hz j
  obtain ⟨ha,hb⟩ := hr z hz j
  exact ⟨ha.of_isCoprime_of_dvd_right (hv j),(hv j).trans hb⟩
variable (h : Chord r g t B V F a w)
include h
theorem nodes (j : Fin 2) (i : I) : ((poles h).block j).eval (nodeL i) ≠ 0 := by
  have hn : (twistAt j B).eval (P1.node i) ≠ 0 := by
    unfold twistAt
    split
    · exact h.sites i
    rw [eval_turn]
    exact (map_ne_zero_iff _ σ.injective).mpr (h.sites i)
  have he : (extAt j B).eval (nodeL i) ≠ 0 := by
    change eval (algebraMap K L (P1.node i)) ((twistAt j B).map (algebraMap K L)) ≠ 0
    rw [eval_map_apply]
    exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr hn
  exact fun h0 => he (eval_eq_zero_of_dvd_of_eval_eq_zero
    (show (poles h).block j ∣ extAt j B from normalize_dvd_iff.mpr (dvd_refl _)) h0)
theorem charts (hc : c ≤ B.natDegree) : Chart c w g t :=
  restrict (poles h) hc (nodes h) (fun _ hz => pair h hz)
end Koala73.Slices.Orbit.Paired7101
end
end
