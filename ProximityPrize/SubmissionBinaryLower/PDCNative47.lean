import ProximityPrize.SubmissionBinaryLower.PDCAdapter47
import ProximityPrize.SubmissionBinaryLower.GroupOfJPNative45
import ProximityPrize.SubmissionBinaryLower.GroupOfJINative45
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
open Polynomial B6407NativePlace Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]

local notation "φ" => algebraMap F[X] E

def Trial.ExtraC47 (J e : F[X]) (f : E) (H Z Y δ : ℤ) : Prop :=
  ∃ v : E, v≠0 ∧ 4*H*spatialDegree v ≤ 24*(8*Z+Y)+8*max 0 δ ∧
    ∀ x : F, TableC47 (J.rootMultiplicity x : ℤ) (e.rootMultiplicity x : ℤ)
      (ord x f) (ord x (f+1)) (ord x v)

theorem Trial.native_certificateC47 (J e : F[X]) (hJ : J ≠ 0) (he : e ≠ 0)
    (ha : (J*e).derivative ≠ 0)
    (cop : ∀ x : F, (J.rootMultiplicity x : ℤ)=1 → (e.rootMultiplicity x : ℤ)=0)
    (f : E) (fn : f ≠ 0) (f1 : f+1 ≠ 0)
    (H Z Y : ℤ) (hh : 0 < H) (hz : Z=H*(e.natDegree:ℤ)) (hy : 0 ≤ Y)
    (cap : ∀ i : ℕ, 4*H*((e*hasseDeriv i J + J*hasseDeriv i e).natDegree:ℤ) ≤ 8*Z+Y)
    (deg : e.natDegree ≤ J.natDegree) (gate : Zero45 J e f) (res : ¬ZeroE45 J e f) :
    ExtraC47 J e f H Z Y (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ)))) := by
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
  obtain ⟨s,hs',gzero⟩ := gate
  have hs : u/f=g s u := hs'.symm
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
  by_cases z : jetP45 s u A=0
  · exact False.elim (res ⟨s,hs.symm,gzero,z⟩)
  have tzero : tri45 s u = 0 := by
    change jet45 s u A=0 at gzero
    unfold jet45 at gzero
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp gzero).resolve_right (pow_ne_zero 3 hg))).resolve_left (pow_ne_zero 21 hn)
  have raw : rawP45 s u≠0 := by
    intro x
    apply z
    unfold jetP45
    rw [x,mul_zero,zero_div]
  have cn := jetC47_nonzero s u A un hg hn ns tzero raw
  refine ⟨jetC47 s u A,cn,?_,?_⟩
  · have q1 := N.global_jetC47 (infinity F) rational_square_parity ip s J e
      (hx J hJ) (hx e he) hg ns tzero hn P hp deg cap'
    have high : -24*P+2*min 0 ((infinity F).ord (u/g s u)-4*(infinity F).ord u)
        ≤ -spatialDegree (jetC47 s u A) := q1.resolve_left cn
    have uf : u/g s u=f := by rw [←hs]; exact div_div_cancel₀ un
    have us : (infinity F).ord u = -(J.natDegree:ℤ)+(e.natDegree:ℤ) := by
      unfold u
      rw [(infinity F).div (hx J hJ) (hx e he),ip,ip]; omega
    rw [uf,us] at high
    change -24*P+2*min 0 (-spatialDegree f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ)))
      ≤ -spatialDegree (jetC47 s u A) at high
    rcases le_total (0:ℤ) (-spatialDegree f-4*(-(J.natDegree:ℤ)+(e.natDegree:ℤ))) with v|v
    · rw [min_eq_left v] at high
      linarith only [mul_le_mul_of_nonneg_left high hh.le,cost,
        le_max_left (0:ℤ) (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
    · rw [min_eq_right v] at high
      linarith only [mul_le_mul_of_nonneg_left high hh.le,cost,
        le_max_right (0:ℤ) (H*(spatialDegree f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ))))]
  · intro x
    rw [←ep x J,←ep x e]
    exact N.finite_jetC47 (finite x) rational_square_parity x (ep x)
      s J e (hx J hJ) (hx e he) hn du ns hg (fun t => by rw [ep]; rw [ep] at t; exact cop x t)
      f fn f1 hs.symm tzero cn

end ProximityPrize.SubmissionBinaryLower.FifthJet
