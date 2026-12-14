import ProximityPrize.SubmissionBinaryLower.JetAdapter39
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
open Polynomial B6407NativePlace Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]

local notation "φ" => algebraMap F[X] E
theorem Trial.native_certificate (J e : F[X]) (hJ : J ≠ 0) (he : e ≠ 0)
    (ha : (J*e).derivative ≠ 0)
    (cop : ∀ x : F, (J.rootMultiplicity x : ℤ)=1 → (e.rootMultiplicity x : ℤ)=0)
    (f : E) (fn : f ≠ 0) (f1 : f+1 ≠ 0)
    (H Z Y : ℤ) (hh : 0 < H) (hz : Z=H*(e.natDegree:ℤ)) (hy : 0 ≤ Y)
    (cap : ∀ i : ℕ, 4*H*((e*hasseDeriv i J + J*hasseDeriv i e).natDegree:ℤ) ≤ 8*Z+Y)
    (deg : e.natDegree ≤ J.natDegree) :
    ∃ (d : Trial) (w : E), w ≠ 0 ∧
      2*H*spatialDegree w ≤ d.price2 Z Y
        (H*(spatialDegree f - 4*((J.natDegree:ℤ)-(e.natDegree:ℤ)))) ∧
      ∀ x : F, Trial.Local d (J.rootMultiplicity x : ℤ) (ord x f) (ord x (f+1)) (ord x w) ∧
        (d=.psi → (J.rootMultiplicity x : ℤ)=0 → 0<(e.rootMultiplicity x:ℤ) → min 0 (ord x f) ≤ ord x w) := by
  obtain ⟨d,N⟩ := native_exists F
  have hx : ∀ P : F[X], P ≠ 0 → φ P ≠ 0 := fun P hp =>
    (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr hp
  have ip (a : F[X]) : (infinity F).ord (φ a) = -(a.natDegree:ℤ) :=
    congrArg Neg.neg (spatialDegree_algebraMap a)
  have ep (x : F) (a : F[X]) : (finite x).ord (φ a) = (a.rootMultiplicity x : ℤ) :=
    ord_algebraMap x a
  let u := φ J / φ e
  let A := φ ((J*e).derivative)
  have hn : A ≠ 0 := hx _ ha
  have un : u ≠ 0 := div_ne_zero (hx J hJ) (hx e he)
  obtain ⟨du,ns⟩ := N.ratio_nonzero J e (hx e he) ha
  obtain ⟨s,hs⟩ := eighth_coordinates (move_coordinate rational_square_parity ns) (u/f)
  have hg : g s u ≠ 0 := by rw [← hs]; exact div_ne_zero un fn
  let P := (8*Z+Y)/(4*H)
  have hp : 2*(e.natDegree:ℤ) ≤ P := by
    apply (Int.le_ediv_iff_mul_le (by omega : 0<4*H)).mpr
    rw [hz]
    linarith
  have cap' (i : ℕ) : ((e*hasseDeriv i J + J*hasseDeriv i e).natDegree:ℤ) ≤ P := by
    apply (Int.le_ediv_iff_mul_le (by omega : 0<4*H)).mpr
    rw [mul_comm]
    exact cap i
  have cost : P*(4*H) ≤ 8*Z+Y :=
    (Int.le_ediv_iff_mul_le (by omega : 0<4*H)).mp (le_refl P)
  obtain ⟨q1,q2⟩ := N.global_jet39 (infinity F) rational_square_parity ip s J e
    (hx J hJ) (hx e he) hg P hp deg cap'
  have localcap (x : F) := N.finite_jet39 (finite x) rational_square_parity x (ep x)
    s J e (hx J hJ) (hx e he) hn du ns hg (fun t => by rw [ep]; rw [ep] at t; exact cop x t)
    f fn f1 hs.symm
  by_cases z : raw s u=0
  · by_cases az : alt s u=0
    · refine ⟨.skip,1,one_ne_zero,?_,?_⟩
      · change 2*H*spatialDegree (1:E) ≤ 0
        have h1 : -spatialDegree (1:E)=0 := one_zero (infinity F)
        simp only [show spatialDegree (1:E)=0 by omega,mul_zero,le_refl]
      · intro x
        rw [← ep x J]
        exact ⟨⟨one_zero (finite x),(localcap x).2.2 az⟩,fun h => by cases h⟩
    · have wn : auxV s u A ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero 6 hn) az)
        (mul_ne_zero (pow_ne_zero 2 un) (pow_ne_zero 2 hg))
      refine ⟨.aux,auxV s u A,wn,?_,?_⟩
      · have high : -6*P ≤ -spatialDegree (auxV s u A) := q2.resolve_left wn
        change 2*H*spatialDegree (auxV s u A) ≤ 24*Z+3*Y
        linarith only [mul_le_mul_of_nonneg_left high hh.le,cost]
      · intro x
        rw [← ep x J]
        exact ⟨(localcap x).2.1 z wn,fun h => by cases h⟩
  · have wn : psiV s u A ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero 10 hn) z)
      (mul_ne_zero (pow_ne_zero 4 un) (pow_ne_zero 2 hg))
    have den := pow_ne_zero 6 (hx e he)
    refine ⟨.psi,psiV s u A / (φ e)^6,div_ne_zero wn den,?_,?_⟩
    · have high : -10*P+min 0 ((infinity F).ord (u/g s u)-4*(infinity F).ord u)
          ≤ -spatialDegree (psiV s u A) := q1.resolve_left wn
      have uf : u/g s u=f := by rw [←hs]; exact div_div_cancel₀ un
      have us : (infinity F).ord u = -(J.natDegree:ℤ)+(e.natDegree:ℤ) := by
        unfold u
        rw [(infinity F).div (hx J hJ) (hx e he),ip,ip]; omega
      rw [uf,us] at high
      change -10*P+min 0 (-spatialDegree f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ)))
        ≤ -spatialDegree (psiV s u A) at high
      have sub : -spatialDegree (psiV s u A/(φ e)^6)= -spatialDegree (psiV s u A)+6*(e.natDegree:ℤ) := by
        change (infinity F).ord (psiV s u A/(φ e)^6)= (infinity F).ord (psiV s u A)+6*(e.natDegree:ℤ)
        rw [(infinity F).div wn den,(infinity F).pow (hx e he),ip]
        norm_num
        <;> ring
      simp only [Trial.price2]
      rcases le_total (0:ℤ) (-spatialDegree f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ))) with v|v
      · rw [min_eq_left v] at high
        linarith only [mul_le_mul_of_nonneg_left high hh.le,congrArg (H*·) sub,hz,cost,
          le_max_left (0:ℤ) (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
      · rw [min_eq_right v] at high
        linarith only [mul_le_mul_of_nonneg_left high hh.le,congrArg (H*·) sub,hz,cost,
          le_max_right (0:ℤ) (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
    · intro x
      rw [←ep x J]
      rw [←ep x e]
      change Trial.Local .psi _ _ _ ((finite x).ord _) ∧ (_ → _ → _ → _ ≤ (finite x).ord _)
      rw [(finite x).div wn den,(finite x).pow (hx e he)]
      norm_num only [Nat.cast_ofNat]
      exact ⟨((localcap x).1 wn).1,fun _ => ((localcap x).1 wn).2⟩

end ProximityPrize.SubmissionBinaryLower.FifthJet
