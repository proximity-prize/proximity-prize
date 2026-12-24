-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart189

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {F : Type*} [Field F]
local notation "η" => algebraMap (Polynomial F) (FractionRing (Polynomial F))
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
local notation "π₁" => (mapRingHom η)
open Koala73.Square
variable {r H e g : ℕ} {P : Polynomial (Polynomial (Polynomial F))} {R S : Polynomial (Polynomial F)}
variable {m p d n E : ℕ} {q b : Polynomial (Polynomial (Polynomial F))} {s S : Finset F}
local notation "L₀" => FractionRing (Polynomial F)
local notation "τ" => algebraMap (Polynomial L₀) (FractionRing (Polynomial L₀))
variable {U : F[X]} {z : F}
theorem read_board :
    specialize (board m S U q) z = bare m (nodes S) U (specialize q z) := by
  simp only [board,specialize,seed_map,fixed_desc,seed_eq]
theorem read_motion :
    specialize (motion m S U q) z =
      probe m m (nodes S) U (specialize q z) (derivative (specialize q z))
        (byCoeff (speed F) (specialize q z)) (specialize (fleck q) z) := by
  have hd (p : Polynomial (Polynomial F)) :
      speed F (mapRingHom (evalRingHom z) p) = mapRingHom (evalRingHom z) (speed F[X] p) := by
    rw [speed_eq,speed_eq,coe_mapRingHom,derivative_map]
  simp only [specialize,motion,extra,probe_map,coe_mapRingHom,fixed_desc,derivative_map,
    byCoeff_commute hd,fleck]
theorem due [Fintype F] [CharP F p] {f : F[X]} {T : Finset F}
    (hf : m < p) (he : q.natDegree = m) (hm : 0 < m)
    (hy : resultant q (derivative q) m m ≠ 0)
    (hd : P.content.natDegree < p)
    (hp : P = board m S U q) (hc : (cert q m).map (evalRingHom z) ≠ 0)
    (ht : T ⊆ S) (hu : ∀ x ∈ T, f.eval x = U.eval x)
    (hz : (specialize q z).eval f = 0)
    (hi : ((specialize (fleck q) z).eval f).natDegree ≤
        ((derivative (specialize q z)).eval f).natDegree + d) :
    specialize P.primPart z ≠ 0 ∧ T.card ≤ (specialize P.primPart z).content.natDegree + d := by
  obtain ⟨h₁,h₂,h₃⟩ := spec_deg he hm hc
  have hk : specialize P z ≠ 0 := by
    rw [hp,read_board,← seed_eq]
    exact seed_ne h₁ hm (nodes_ne S) h₂
  have hn : P ≠ 0 := fun h => hk (by rw [h,specialize,Polynomial.map_zero])
  have ht' := split_at P z
  rw [ht'] at hk
  obtain ⟨hG,hP⟩ := mul_ne_zero_iff.mp hk
  have hg := C_ne_zero.mp hG
  have hft := has_type (F:=F)
  refine ⟨hP, charge_one (r:=specialize (fleck q) z) h₁ hm h₂ ht hu hz
    (natDegree_map_le.trans ((byCoeff_le _ _).trans_eq he)) (h₃ f hz) hi hg hP ?_ ?_⟩
  · rw [← ht',hp,read_board]
  intro i
  rw [← read_motion,specialize,coeff_map]
  exact split_dvd _ _ _ hg (flow hf he hm hy hn hd hp i)
end Koala73.Polar
end
end
