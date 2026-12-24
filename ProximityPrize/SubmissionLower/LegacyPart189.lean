-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart188

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 230000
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
variable [Fintype F] [CharP F p] {U : F[X]}
def board (m : ℕ) (S : Finset F) (U : F[X]) (q : Aj) :=
  seed m ((nodes S).map C) (U.map C) q
def motion (m : ℕ) (S : Finset F) (U : F[X]) (q : Aj) :=
  extra m ((nodes S).map C) (U.map C) q (speed F)
theorem seed_eq {K : Type*} [Field K] (l u : K[X]) (q : Polynomial (Polynomial K)) :
    seed m l u q = bare m l u q := rfl
theorem extra_eq {K : Type*} [Field K] (l u : K[X]) (q : Polynomial (Polynomial K))
    (D : Derivation ℤ K K) : extra m l u q D = response m l u q D := rfl
omit [Fintype F] [CharP F p] in
theorem carried {K : Type*} [Field K] [CharP K p] [Algebra.EssFiniteType ℤ K[X]]
    (φ : F[X] →+* K) (hi : Function.Injective φ)
    (D : Derivation ℤ K K) (hD : ∀ x, D (φ x) = φ (speed F x))
    (hf : m < p) (he : q.natDegree = m) (hm : 0 < m)
    (hy : resultant q (derivative q) m m ≠ 0)
    (hn : P ≠ 0) (hd : P.content.natDegree < p)
    (hp : P = board m S U q) (i : ℕ) :
    P.content.map φ ∣ ((motion m S U q).coeff i).map φ := by
  let ι := φ.comp (C : F →+* Polynomial F)
  have hm₁ : Function.Injective (mapRingHom φ) := Polynomial.map_injective φ hi
  have htn : P.content.map φ ≠ 0 := fun h => hn
    (content_eq_zero_iff.mp (hm₁ (h.trans (Polynomial.map_zero φ).symm)))
  have hs : ((q.map (mapRingHom φ)).map (algebraMap K[X] (FractionRing K[X]))).Separable := by
    apply (sep_test _ (IsFractionRing.injective _ _)
      ((natDegree_map_eq_of_injective hm₁ q).trans he) hm).mp
    rw [derivative_map,resultant_map_map,ne_eq,map_eq_zero_iff _ hm₁]
    exact hy
  have hz : ∀ x, D (ι x) = 0 := by
    intro x
    change D (φ (C x)) = 0
    rw [hD,speed_eq,derivative_C,map_zero]
  have hr (j : ℕ) : P.content.map φ ∣
      (bare m (nodes (S.image ι)) (U.map ι) (q.map (mapRingHom φ))).coeff j := by
    have ht := _root_.map_dvd (mapRingHom φ) (content_dvd_coeff (p:=P) j)
    change P.content.map φ ∣ (P.coeff j).map φ at ht
    have hk : (P.map (mapRingHom φ)).coeff j = (P.coeff j).map φ := coeff_map _ _
    rw [← hk] at ht
    have hw : P.map (mapRingHom φ) = bare m (nodes (S.image ι)) (U.map ι) (q.map (mapRingHom φ)) := by
      rw [hp,board,seed_map,Polynomial.map_map,Polynomial.map_map,nodes_map,seed_eq]
    rw [hw] at ht
    exact ht
  have hu := universal hf hs
    ((natDegree_map_eq_of_injective hm₁ q).trans he) hm (fixed_lift hz) htn
      (natDegree_map_le.trans_lt hd) hr i
  have hw : (motion m S U q).map (mapRingHom φ) =
      response m (nodes (S.image ι)) (U.map ι) (q.map (mapRingHom φ)) D := by
    rw [motion,extra_map φ hD,Polynomial.map_map,Polynomial.map_map,nodes_map,extra_eq]
  rw [← hw,coeff_map] at hu
  exact hu
theorem shift_alg {R : Type*} [CommRing R] {a b : Algebra ℤ R}
    (h : @Algebra.EssFiniteType ℤ R _ _ a) : @Algebra.EssFiniteType ℤ R _ _ b := by
  rw [Subsingleton.elim b a]
  exact h
theorem flow (hf : m < p) (he : q.natDegree = m) (hm : 0 < m)
    (hy : resultant q (derivative q) m m ≠ 0)
    (hn : P ≠ 0) (hd : P.content.natDegree < p)
    (hp : P = board m S U q) (i : ℕ) :
    P.content.map η ∣ ((motion m S U q).coeff i).map η := by
  have hsm : Algebra.FormallySmooth F[X] L₀ :=
    .of_isLocalization (nonZeroDivisors F[X])
  obtain ⟨D,hD⟩ := prolong L₀ (speed F)
  have hft : Algebra.EssFiniteType ℤ (Polynomial L₀) := has_type_generic (F:=F)
  exact @carried F _ P m p q S U L₀ _ inferInstance (shift_alg hft) η (IsFractionRing.injective _ _) D hD hf he hm hy hn hd hp i
end Koala73.Polar
end
end
