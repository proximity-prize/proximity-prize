-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart184

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 220000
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
local notation "atX" => fun z : F => (mapRingHom (evalRingHom z))
theorem single_mix (hx : ∀ i, (P.coeff i).natDegree ≤ r)
    (hz : ∀ i, narrow (P.coeff i) H) (c : F) :
    (P.eval (C (C c))).natDegree ≤ r ∧ narrow (P.eval (C (C c))) H := by
  rw [eval_eq_sum]
  constructor
  · apply natDegree_sum_le_of_forall_le
    intro i _
    dsimp only
    rw [← map_pow]
    exact (natDegree_mul_C_le ..).trans (hx i)
  intro j
  rw [coeff_sum]
  apply natDegree_sum_le_of_forall_le
  intro i _
  dsimp only
  rw [← map_pow,← map_pow,coeff_mul_C]
  exact (natDegree_mul_C_le ..).trans (hz i j)
theorem short_free {A L : Type*} [CommRing A] [IsDomain A] [Field L] {R S : A[X]}
    (f : A →+* L) (hi : Function.Injective f) (hc : IsCoprime (R.map f) (S.map f)) (hr : R ≠ 0)
    (U V : A[X]) (_hu : U.natDegree < R.natDegree) (hv : V.natDegree < R.natDegree)
    (he : U*R+V*S=0) : U=0 ∧ V=0 := by
  have hh : R ∣ V*S := by
    rw [eq_neg_of_add_eq_zero_right he]
    exact dvd_neg.mpr (dvd_mul_left R U)
  have hd : R.map f ∣ V.map f := by
    apply hc.dvd_of_dvd_mul_right
    rw [← Polynomial.map_mul]
    obtain ⟨z,hZ⟩ := hh
    rw [hZ,Polynomial.map_mul]
    exact dvd_mul_right _ _
  have hz : V = 0 := by
    by_contra hn
    have hn' : V.map f ≠ 0 := fun h => hn
      (Polynomial.map_injective _ hi (h.trans (Polynomial.map_zero _).symm))
    have ht := natDegree_le_of_dvd hd hn'
    rw [natDegree_map_eq_of_injective hi,natDegree_map_eq_of_injective hi] at ht
    exact not_le_of_gt hv ht
  rw [hz,zero_mul,add_zero] at he
  exact ⟨(mul_eq_zero.mp he).resolve_right hr,hz⟩
theorem peel {t p : F[X]} (ht : g ≤ t.natDegree) (hp : p.natDegree ≤ r)
    (hd : t ∣ p) : ∃ q : F[X], q.natDegree ≤ r-g ∧ p=q*t := by
  by_cases h : p=0
  · exact ⟨0,by simp,by rw [h,zero_mul]⟩
  obtain ⟨q,rfl⟩ := hd
  refine ⟨q,?_,mul_comm _ _⟩
  rw [natDegree_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)] at hp
  omega
theorem price_pair {s : Finset F} (hr : R ≠ 0) (hc : IsCoprime (R.map η) (S.map η))
    (hrz : narrow R H) (hsz : narrow S H) (hs : S.natDegree ≤ R.natDegree)
    (t : F → F[X]) (h : ∀ z ∈ s, g ≤ (t z).natDegree ∧ (t z).natDegree ≤ R.natDegree ∧
      t z ∣ R.map (evalRingHom z) ∧ t z ∣ S.map (evalRingHom z)) :
    s.card*g ≤ 2*R.natDegree*H := by
  by_cases hn : s.Nonempty
  · by_cases hg : g = 0
    · simp [hg]
    obtain ⟨z,hz⟩ := hn
    have hgr := (h z hz).1.trans (h z hz).2.1
    have hp := fun z hz => peel (h z hz).1 (natDegree_map_le (p:=R)) (h z hz).2.2.1
    have hq := fun z hz => peel (h z hz).1 (natDegree_map_le.trans hs) (h z hz).2.2.2
    choose! p hp₁ hp₂ using hp
    choose! q hq₁ hq₂ using hq
    have hm := Koala73.Square.price (s:=s) hrz hsz (short_free η (IsFractionRing.injective _ _) hc hr) (by omega) p q t hp₁ hq₁ hp₂ hq₂
    rwa [Nat.sub_sub_self hgr] at hm
  simp [not_nonempty_iff_eq_empty.mp hn]
end Koala73.Polar
end
end
