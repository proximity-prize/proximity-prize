import ProximityPrize.SubmissionBinaryLower.FourthRoofWr48
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407ExteriorNative
open B6407TerminalResultant B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6400

local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

private theorem mn : planeMap Ndom≠0 := nz _ (fun e => by
  have d := locator_degree
  rw [e,natDegree_zero] at d
  omega)


open Fourth47 Fourth47.Family47 Fourth47.Family47.LinearJet.Pencil.Reduced.Roof47
theorem native_wronskian_sum_cap48 {D : KerD45Data} (S : KerD45Syzygy D) {ix:ℕ} (H:JetRoof48 D ix)
    {p q r : K[X]} (det_ne : p^2+q*r≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative) :
    ((p^2+q*r).natDegree:ℤ)+max (2*(ix:ℤ)) (max 0 (spatialDegree (planeValue S)-wY))≤
      2*(D.W_F:ℤ)+1-6*wY-3*ix := by
  let ε := max (2*(ix:ℤ)) (max 0 (spatialDegree (planeValue S)-wY))
  change ((p^2+q*r).natDegree:ℤ)+ε≤_
  have eps (u : K[X]) (i j : Fin 3) (un : u≠0) (sq : u^2=(D.gj i*D.gj j).derivative) :=
    native_wronskian_mx49 S H i j u un sq
  have pBound : p=0 ∨ (2*(p.natDegree:ℤ)+ε≤2*(D.W_F:ℤ)+1-6*wY-3*ix) := by
    by_cases z : p=0
    · exact Or.inl z
    right
    have h := eps p 2 0 z p2
    change 2*(p.natDegree:ℤ)+2*(2:ℤ)*ix+2*(0:ℤ)*ix+ε≤2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(0:ℤ)*wY-2*wY+ix at h
    linarith only [h]
  have qrBound : q*r=0 ∨ (((q.natDegree:ℤ)+r.natDegree)+ε≤2*(D.W_F:ℤ)+1-6*wY-3*ix) := by
    by_cases z : q*r=0
    · exact Or.inl z
    right
    have hq := eps q 2 1 (left_ne_zero_of_mul z) q2
    have hr := eps r 1 0 (right_ne_zero_of_mul z) r2
    change 2*(q.natDegree:ℤ)+2*(2:ℤ)*ix+2*(1:ℤ)*ix+ε≤2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY+ix at hq
    change 2*(r.natDegree:ℤ)+2*(1:ℤ)*ix+2*(0:ℤ)*ix+ε≤2*(D.W_F:ℤ)+1-2*(1:ℤ)*wY-2*(0:ℤ)*wY-2*wY+ix at hr
    linarith only [hq,hr]
  have sumBound : ((p^2+q*r).natDegree:ℤ)+ε≤2*(D.W_F:ℤ)+1-6*wY-3*ix := by
    rcases pBound with z|h <;> rcases qrBound with e|k
    · exact False.elim (det_ne (by rw [z,e,zero_pow (by decide : (2:ℕ)≠0),zero_add]))
    · rw [z,zero_pow (by decide : (2:ℕ)≠0),zero_add]
      have b : ((q*r).natDegree:ℤ)≤(q.natDegree:ℤ)+r.natDegree := by exact_mod_cast natDegree_mul_le
      linarith only [b,k]
    · rw [e,add_zero,natDegree_pow]
      push_cast
      linarith only [h]
    · have l : ((p^2+q*r).natDegree:ℤ)≤ max (2*(p.natDegree:ℤ)) ((q.natDegree:ℤ)+r.natDegree) := by
        exact_mod_cast (natDegree_add_le _ _).trans (max_le_max (by rw [natDegree_pow]) natDegree_mul_le)
      have le : ((p^2+q*r).natDegree:ℤ)+ε≤
          max (2*(p.natDegree:ℤ)) ((q.natDegree:ℤ)+r.natDegree)+ε :=
        add_le_add l le_rfl
      rw [←max_add_add_right] at le
      exact le.trans (max_le h k)
  exact sumBound

theorem native_wronskian_quotient_cap48 {D : KerD45Data} (S : KerD45Syzygy D) {ix:ℕ} (H:JetRoof48 D ix)
    {p q r : K[X]} (nonzero : ((planeMap p)^2+planeMap q*planeMap r)/(planeMap Ndom)^2≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative) :
    spatialDegree (((planeMap p)^2+planeMap q*planeMap r)/(planeMap Ndom)^2)+
      max (2*(ix:ℤ)) (max 0 (spatialDegree (planeValue S)-wY))+3*ix+5≤2*((D.W_F:ℤ)+1-5*wY) := by
  have eq : ((planeMap p)^2+planeMap q*planeMap r)/(planeMap Ndom)^2=
      planeMap (p^2+q*r)/(planeMap Ndom)^2 := by simp only [map_add,map_mul,map_pow]
  have det_ne : p^2+q*r≠0 := fun h => nonzero (by rw [eq,h,map_zero,zero_div])
  have cap := native_wronskian_sum_cap48 S H det_ne p2 q2 r2
  rw [eq,spatialDegree_div (nz _ det_ne) (pow_ne_zero _ mn),spatialDegree_pow mn,
    spatialDegree_algebraMap,spatialDegree_algebraMap,locator_degree]
  have w : (2:ℤ)*wY+2=2097152 := by decide
  push_cast
  linarith only [cap,w]


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
