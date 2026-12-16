import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceNonzeroSquareContacts6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaNormal6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data
open B6407ExteriorNative B6407TerminalResultant B6407Table4NonK
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X

private theorem nz (a : K[X]) (an : a≠0) : planeMap a≠0 :=
  fun e => an ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using e))

private theorem loc_ne : Ndom≠0 := fun e => by
  have h := locator_degree
  rw [e,natDegree_zero] at h
  omega

theorem native_square_middle_q_degree {D : KerD45Data} {q : K[X]}
    (bn : D.gj 1≠0) (qn : q≠0)
    (qSquare : C (Ndom.coeff 1)*(D.gj 2*D.gj 1)=Ndom*q^2) :
    2*(q.natDegree:ℤ)=((D.gj 2).natDegree:ℤ)+(D.gj 1).natDegree-2097152 := by
  have e := congrArg natDegree qSquare
  rw [natDegree_C_mul locator_structure.2.1,
    natDegree_mul D.g2_ne_zero bn,natDegree_mul loc_ne (pow_ne_zero _ qn),
    natDegree_pow,locator_degree] at e
  omega



theorem three_term_degree {a b c : E} {da db dc : ℤ}
    (ha : a=0 ∨ spatialDegree a≤ da) (hb : b=0 ∨ spatialDegree b≤ db)
    (hc : c=0 ∨ spatialDegree c≤ dc) (hn : a+b+c≠0) :
    spatialDegree (a+b+c)≤ max (max da db) dc := by
  have pair {u v : E} {du dv : ℤ} (hu : u=0 ∨ spatialDegree u≤ du)
      (hv : v=0 ∨ spatialDegree v≤ dv) (h : u+v≠0) :
      spatialDegree (u+v)≤ max du dv := by
    rcases hu with uz | ub
    · rw [uz,zero_add] at h ⊢
      exact (hv.resolve_left h).trans (le_max_right _ _)
    rcases hv with vz | vb
    · rw [vz,add_zero] at h ⊢
      exact ub.trans (le_max_left _ _)
    exact (spatialDegree_add_le h).trans (max_le_max ub vb)
  by_cases z : a+b=0
  · exact pair (Or.inl z) hc hn
  exact pair (Or.inr (pair ha hb z)) hc hn



end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
