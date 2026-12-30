import ProximityPrize.SubmissionLower.LegacyPart135
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.GroupTheory.GroupAction.Basic

set_option linter.all false
set_option Elab.async false

section UnitLegacyPart214
section GroupLegacyPart185
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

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
end GroupLegacyPart185

section GroupLegacyPart186
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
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
theorem total [Fintype F] {s : Finset F}
    (hp : P.IsPrimitive)
    (hx : ∀ i, (P.coeff i).natDegree ≤ e)
    (hz : ∀ i, narrow (P.coeff i) H)
    (hc : e*P.natDegree < Fintype.card F)
    (hv : ∀ z ∈ s, specialize P z ≠ 0 ∧ g ≤ (specialize P z).content.natDegree) :
    s.card*g ≤ 2*e*H := by
  obtain ⟨j,hj,hm⟩ := pick_max hp.ne_zero
  obtain ⟨c,hf⟩ := pick_good hp hj ((Nat.mul_le_mul_right _ (hx j)).trans_lt hc)
  obtain ⟨hn,hw⟩ := single_mix hm hz c
  refine le_trans (price_pair hj hf (hz j) hw hn (fun z => (specialize P z).content) ?_)
    (Nat.mul_le_mul_right H (Nat.mul_le_mul_left 2 (hx j)))
  intro z hzs
  refine ⟨(hv z hzs).2,?_,?_,picked_dvd P z c⟩
  · obtain ⟨i,hi⟩ := support_nonempty.mpr (hv z hzs).1
    have ht := natDegree_le_of_dvd (content_dvd_coeff (p:=specialize P z) i) (Polynomial.mem_support_iff.mp hi)
    rw [specialize,coeff_map] at ht
    exact ht.trans ((natDegree_map_le (f:=evalRingHom z) (p:=P.coeff i)).trans (hm i))
  · have ht := content_dvd_coeff (p:=specialize P z) j
    rw [specialize,coeff_map] at ht
    exact ht
end Koala73.Polar
end
end
end GroupLegacyPart186

section GroupLegacyPart187
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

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
theorem split_at (P : Aj) (z : F) :
    specialize P z = C (P.content.map (evalRingHom z)) * specialize P.primPart z := by
  have h := congrArg (fun q : Aj => specialize q z) (eq_C_content_mul_primPart P)
  dsimp only [specialize] at h
  rw [Polynomial.map_mul,map_C] at h
  exact h
theorem split_dvd (G R : Bi) (z : F)
    (hn : G.map (evalRingHom z) ≠ 0)
    (hd : G.map η ∣ R.map η) :
    G.map (evalRingHom z) ∣ R.map (evalRingHom z) := by
  have hq : G.primPart ∣ R := by
    apply (isPrimitive_primPart _).dvd_of_fraction_map_dvd_fraction_map (K:=FractionRing F[X])
    refine dvd_trans ?_ hd
    obtain ⟨x,hx⟩ := primPart_dvd G
    have hv := congrArg (Polynomial.map η) hx
    rw [Polynomial.map_mul] at hv
    exact ⟨_,hv⟩
  have ht := congrArg (Polynomial.map (evalRingHom z)) (eq_C_content_mul_primPart G)
  rw [Polynomial.map_mul,Polynomial.map_C] at ht
  rw [ht] at hn ⊢
  have hu := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (C_ne_zero.mp (left_ne_zero_of_mul hn)))
  rw [mul_comm]
  apply (associated_mul_unit_left (G.primPart.map (evalRingHom z)) _ hu).dvd_iff_dvd_left.mpr
  obtain ⟨x,rfl⟩ := hq
  rw [Polynomial.map_mul]
  exact dvd_mul_right _ _
theorem split_bounds (hp : P ≠ 0)
    (hx : ∀ i, (P.coeff i).natDegree ≤ e)
    (hz : ∀ i, narrow (P.coeff i) H) :
    P.content.natDegree ≤ e ∧ (∀ i, (P.primPart.coeff i).natDegree ≤ e)
      ∧ ∀ i, narrow (P.primPart.coeff i) H := by
  obtain ⟨j,hj⟩ := support_nonempty.mpr hp
  refine ⟨(natDegree_le_of_dvd (content_dvd_coeff j) (Polynomial.mem_support_iff.mp hj)).trans
    (hx j),?_⟩
  have hk (i : ℕ) : P.coeff i = P.content * P.primPart.coeff i := by
    have h := congrArg (fun q : Aj => q.coeff i) (eq_C_content_mul_primPart P)
    rw [coeff_C_mul] at h
    exact h
  have hh (i : ℕ) : (P.primPart.coeff i).natDegree ≤ e ∧ narrow (P.primPart.coeff i) H := by
    by_cases hi : P.primPart.coeff i = 0
    · rw [hi]
      exact ⟨by simp,fun j => by simp⟩
    have hn : P.coeff i ≠ 0 := (hk i).symm ▸ mul_ne_zero (mt content_eq_zero_iff.mp hp) hi
    have hd : P.primPart.coeff i ∣ P.coeff i := ⟨P.content,(hk i).trans (mul_comm ..)⟩
    exact ⟨(natDegree_le_of_dvd hd hn).trans (hx i),(hz i).factor hn hd⟩
  exact ⟨fun i => (hh i).1,fun i => (hh i).2⟩
end Koala73.Polar
end
end
end GroupLegacyPart187

section GroupLegacyPart188
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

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
def fleck (q : Aj) := byCoeff (byCoeff (speed F)) q
def cert (q : Aj) (m : ℕ) :=
  q.coeff m * resultant q (derivative q) m m * resultant q (fleck q) m m
theorem cert_narrow (hq : ∀ i, narrow (q.coeff i) H) :
    narrow (cert q m) ((4*m+1)*H) := by
  let v := (Size.deg F).lift
  have hc : v.lift.ok q H := hq
  have hb : v.lift.ok (fleck q) H := by
    intro i j
    rw [fleck,byCoeff_at,byCoeff_at,speed_eq]
    exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (hq i j))
  have hk := v.mul (v.mul (hc m) (v.res m m hc (v.der_ok hc))) (v.res m m hc hb)
  rw [show (4*m+1)*H = H+(m*H+m*H)+(m*H+m*H) by ring]
  exact hk
theorem cert_ne (he : q.natDegree = m) (hm : 0 < m)
    (hy : resultant q (derivative q) m m ≠ 0) (hb : resultant q (fleck q) m m ≠ 0) :
    cert q m ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero ?_ hy) hb
  rw [← he,coeff_natDegree]
  apply leadingCoeff_ne_zero.mpr
  intro h
  rw [h,natDegree_zero] at he
  omega
theorem spec_deg {z : F} (he : q.natDegree = m) (hpos : 0 < m) (hc : (cert q m).map (evalRingHom z) ≠ 0) :
    (specialize q z).natDegree = m ∧
    ((specialize q z).map η).Separable ∧
    ∀ f : F[X], (specialize q z).eval f = 0 → (specialize (fleck q) z).eval f ≠ 0 := by
  rw [cert,Polynomial.map_mul,Polynomial.map_mul] at hc
  obtain ⟨h,hb⟩ := mul_ne_zero_iff.mp hc
  obtain ⟨hm,hy⟩ := mul_ne_zero_iff.mp h
  have he' : (specialize q z).natDegree = m := by
    apply le_antisymm (natDegree_map_le.trans_eq he)
    apply le_natDegree_of_ne_zero
    rw [coeff_map]
    exact hm
  have hp : 0 < m := by
    exact hpos
  have hi := IsFractionRing.injective F[X] L₀
  refine ⟨he',(sep_test η hi he' hp).mp ?_,fun f hf =>
    eval_ne_test η hi he' hp (natDegree_map_le.trans ((byCoeff_le _ _).trans_eq he)) ?_ hf⟩
  · rw [specialize,derivative_map,resultant_map_map]
    exact hy
  simp only [specialize,resultant_map_map]
  exact hb
end Koala73.Polar
end
end
end GroupLegacyPart188

section GroupLegacyPart189
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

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
end GroupLegacyPart189

section GroupLegacyPart190
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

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
end GroupLegacyPart190

section GroupLegacyPart191
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 225000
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
variable {U : F[X]} {M A : ℕ} {f : F → F[X]}
def priceTag (M e g : ℕ) := 2*e*(2*M)+(4*M+1)*g
structure Instance (S : Finset F) (U : F[X]) (f : F → F[X])
    (s : Finset F) (A d : ℕ) : Prop where
  diff : Set.InjOn f ↑s
  deg : ∀ z ∈ s, (f z).natDegree ≤ d
  rich : ∀ z ∈ s, ∃ T ⊆ S, A ≤ T.card ∧ ∀ x ∈ T, (f z).eval x = U.eval x
structure Cap (F : Type*) [Field F] [Fintype F] (p M n E e : ℕ) : Prop where
  fac : M < p
  expr : M*(n+E)+M*E ≤ e
  characteristic : e < p
  large : e*(2*M) < Fintype.card F
def Rooted (q : Aj) (s : Finset F) (f : F → F[X]) :=
  ∀ z ∈ s, (specialize q z).eval (f z) = 0
def Top (q : Aj) (s : Finset F) (f : F → F[X]) (d : ℕ) :=
  ∀ z ∈ s, (cert q q.natDegree).map (evalRingHom z) ≠ 0 →
    ((specialize (fleck q) z).eval (f z)).natDegree ≤
    ((derivative (specialize q z)).eval (f z)).natDegree + d
variable [Fintype F] [CharP F p]
theorem bill (hc : Cap F p M n E e) (hn : S.card ≤ n) (hu : U.natDegree ≤ n)
    (ht : Instance S U f s A d) (hr : Rooted q s f)
    (he : q.natDegree = m) (hm : 0 < m) (hM : m ≤ M)
    (hx : ∀ i, (q.coeff i).natDegree ≤ E) (hz : ∀ i, narrow (q.coeff i) H)
    (hy : resultant q (derivative q) m m ≠ 0) (hb : resultant q (fleck q) m m ≠ 0)
    (hi : Top q s f d) : s.card*(A-d) ≤ priceTag M e (A-d)*H := by
  let P := board m S U q
  let v := fun z : F => (cert q m).map (evalRingHom z) = 0
  let a := s.filter v
  let b := s.filter fun z => ¬v z
  have ha : a.card ≤ (4*M+1)*H :=
    ((cert_narrow hz).few (cert_ne he hm hy hb) s).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hM) _))
  have hp : b.card*(A-d) ≤ 2*e*(2*M*H) := by
    by_cases hv : b.Nonempty
    · obtain ⟨z,hz'⟩ := hv
      have hz₀ : (cert q m).map (evalRingHom z) ≠ 0 := (mem_filter.mp hz').2
      obtain ⟨hdeg,hsep,_⟩ := spec_deg he hm hz₀
      have hP : P ≠ 0 := by
        have hw : specialize P z ≠ 0 := by
          rw [show P = board m S U q from rfl,read_board,← seed_eq]
          exact seed_ne (U:=U) hdeg hm (nodes_ne S) hsep
        exact fun h => hw (by rw [h,specialize,Polynomial.map_zero])
      have hPx (i : ℕ) : (P.coeff i).natDegree ≤ e :=
        (seed_deg (m:=m) (q:=q) (n:=n) (e:=E) (A:=Polynomial F) (l:=(nodes S).map C) (U:=U.map C)
          (natDegree_map_le.trans ((nodes_deg S).le.trans hn))
          (natDegree_map_le.trans hu) hx i).trans
           ((Nat.add_le_add (Nat.mul_le_mul_right (n+E) hM) (Nat.mul_le_mul_right E hM)).trans hc.expr)
      have hPz (i : ℕ) : narrow (P.coeff i) (2*M*H) :=
        ((Size.deg F).lift.lift.up
          (seed_height (m:=m) (H:=H) (q:=q) (Size.deg F) (constant_height (nodes S)) (constant_height U) hz)
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hM))) i
      obtain ⟨hd,hx',hz''⟩ := split_bounds hP hPx hPz
      have hww : P.primPart.natDegree ≤ 2*M := by
        rw [natDegree_primPart]
        exact (seed_width (m:=m) (q:=q) (l:=(nodes S).map C) (U:=U.map C)).trans (Nat.mul_le_mul_left 2 hM)
      apply total (isPrimitive_primPart P) hx' hz''
        ((Nat.mul_le_mul_left e hww).trans_lt hc.large)
      intro w hw
      obtain ⟨hw',hc'⟩ := mem_filter.mp hw
      obtain ⟨T,hT,hA,ht'⟩ := ht.rich w hw'
      obtain ⟨h₁,h₂⟩ := due (hM.trans_lt hc.fac) he hm hy
        (hd.trans_lt hc.characteristic) (show P = board m S U q from rfl) (z:=w) hc'
        hT ht' (hr w hw') (hi w hw' (by rwa [he]))
      exact ⟨h₁,Nat.sub_le_iff_le_add.mpr (hA.trans h₂)⟩
    simp [not_nonempty_iff_eq_empty.mp hv]
  have hcard : a.card+b.card = s.card := card_filter_add_card_filter_not ..
  rw [← hcard,add_mul,add_comm,priceTag,add_mul]
  exact Nat.add_le_add (by rwa [mul_assoc (2*e)]) (by
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ ha)
end Koala73.Polar
end
end
end GroupLegacyPart191

section GroupLegacyPart192
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 260000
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
variable {M A : ℕ} {U : F[X]} {f : F → F[X]} {c z : F}
theorem Instance.move (h : Instance S U f s A d) (hc : c ∉ S) :
    ∃ S' : Finset F, ∃ U' : F[X], S'.card = S.card ∧ U'.natDegree ≤ S.card ∧
      Instance S' U' (fun z => warp d c (f z)) s A d := by
  let x := fun t : F => (t-c)⁻¹
  have hi : Function.Injective x := by
    intro u v huv
    exact sub_left_inj.mp (inv_injective huv)
  let w := fun t => (U.eval t) / ((t-c)^d)
  let u := Lagrange.interpolate S x w
  refine ⟨S.image x,u,card_image_of_injective _ hi,?_,?_,fun z hz =>
    warp_deg (h.deg z hz),?_⟩
  · by_cases he : u = 0
    · simp [he]
    exact ((natDegree_lt_iff_degree_lt he).mpr (Lagrange.degree_interpolate_lt w hi.injOn)).le
  · intro z hz y hy he
    exact h.diff hz hy (warp_inj _ _ he)
  intro z hz
  obtain ⟨T,hT,ht,ha⟩ := h.rich z hz
  refine ⟨T.image x,image_mono x hT,by rwa [card_image_of_injective _ hi],?_⟩
  intro a ha'
  obtain ⟨t,h₁,rfl⟩ := mem_image.mp ha'
  have htc : t ≠ c := by intro he; exact hc (he ▸ hT h₁)
  rw [show u = Lagrange.interpolate S x w from rfl,Lagrange.eval_interpolate_at_node w hi.injOn (hT h₁)]
  apply (eq_div_iff (pow_ne_zero d (sub_ne_zero.mpr htc))).mpr
  exact (warp_at (h.deg z hz) htc).trans (ha t h₁)
theorem Fit.fleck_ok (h : Fit q E d) : Fit (fleck q) E d := by
  intro i hi
  rw [fleck,byCoeff_at] at hi ⊢
  exact (Nat.add_le_add_right (byCoeff_le _ _) _).trans
    (h i (fun hz => hi (by rw [hz,map_zero])))
theorem spec_shift :
    specialize (shift E d (C c) q) z = shift E d c (specialize q z) := by
  rw [specialize,shift_map,coe_evalRingHom,eval_C]
  rfl
theorem Rooted.move (h : Rooted q s f) (hw : Fit q E d)
    (hd : ∀ z ∈ s, (f z).natDegree ≤ d) (c : F) :
    Rooted (shift E d (C c) q) s (fun z => warp d c (f z)) := by
  intro z hz
  have hk : Fit (specialize q z) E d := hw.mapping (evalRingHom z)
  rw [spec_shift,hk.eval_shift (hd z hz),h z hz,warp_zero]
theorem dy_not_zero {v : Bi} {a : F[X]} (hs : (v.map η).Separable)
    (ha : v.eval a = 0) : (derivative v).eval a ≠ 0 := by
  have hv : (v.map η).eval (η a) = 0 := by rw [eval_map,eval₂_at_apply,ha,map_zero]
  have h := eval_ne_in (show IsCoprime (v.map η) (derivative (v.map η)) from hs) hv
  rwa [derivative_map,eval_map,eval₂_at_apply,ne_eq,map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h
end Koala73.Polar
end
end
end GroupLegacyPart192

section GroupLegacyPart193
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 310000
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
variable {M A : ℕ} {U : F[X]} {f : F → F[X]} {c z : F}
def slope (q : Aj) (f : F → F[X]) (z : F) := (derivative (specialize q z)).eval (f z)
theorem make_top (h : Fit q E d) (hm : 0 < q.natDegree)
    (ht : Rooted q s f) (hd : ∀ z ∈ s, (f z).natDegree ≤ d)
    (hc : ∀ z ∈ s, slope q f z ≠ 0 → (slope q f z).eval c ≠ 0) :
    Top (shift E d (C c) q) s (fun z => warp d c (f z)) d := by
  intro z hz he
  have hh : Fit (specialize q z) E d := h.mapping (evalRingHom z)
  have h' := h.shifting (C c)
  have hf : Fit (specialize (fleck (shift E d (C c) q)) z) E d :=
    h'.fleck_ok.mapping (evalRingHom z)
  refine (hf.eval_le (warp_deg (hd z hz))).trans ?_
  have hnd := (shift_deg (q:=q) (c:=C c) (E:=E) (d:=d)).symm
  obtain ⟨_,hs,_⟩ := spec_deg rfl (hm.trans_eq hnd) he
  have hn := dy_not_zero hs ((ht.move h hd c) z hz)
  rw [spec_shift,hh.eval_dy (hd z hz)] at hn
  rw [spec_shift]
  exact hh.top_deg (hd z hz) (hc z hz (fun hx => hn (by rw [← slope,hx,warp_zero])))
variable [Fintype F] [CharP F p]
theorem flat_bill (hc : Cap F p M n E e) (hn : S.card ≤ n)
    (ht : Instance S U f s A d) (hr : Rooted q s f)
    (he : q.natDegree = m) (hm : 0 < m) (hM : m ≤ M)
    (hx : Fit q E d) (hz : ∀ i, narrow (q.coeff i) H)
    (hy : resultant q (derivative q) m m ≠ 0) (hb : resultant q (fleck q) m m ≠ 0)
    (hcard : n + 4*M*E + s.card*E < Fintype.card F) :
    s.card*(A-d) ≤ priceTag M e (A-d)*H := by
  let t := resultant q (derivative q) m m * resultant q (fleck q) m m
  have ht' : t.natDegree ≤ 4*M*E := by
    let v := Size.deg F[X]
    have hq : v.lift.ok q E := hx.limit
    have h₁ := v.res m m hq (v.der_ok hq)
    have h₂ := v.res m m hq (show v.lift.ok (fleck q) E from hx.fleck_ok.limit)
    apply le_trans (v.mul h₁ h₂)
    rw [show m*E+m*E+(m*E+m*E) = 4*m*E by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM)
  have hw (z : F) (hz : z ∈ s) : (slope q f z).natDegree ≤ E := by
    have hk : Fit (specialize q z) E d := hx.mapping (evalRingHom z)
    exact (hk.dy.eval_le (ht.deg z hz)).trans (Nat.sub_le _ _)
  obtain ⟨c,hcs,hc₁,hc₂⟩ := choose_point t (s:=s) (slope q f) (mul_ne_zero hy hb)
    ht' hw (S:=S) (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn _) _) hcard)
  obtain ⟨S',U',hS',hU',htm⟩ := ht.move hcs
  have hp : (speed F) (C c) = 0 := by rw [speed_eq,derivative_C]
  have hv := (hx.shifting (C c)).limit
  have hz' : ∀ i, narrow ((shift E d (C c) q).coeff i) H :=
    (Size.deg F).shift_ok (q:=q) (E:=E) (d:=d) (c:=C c) (natDegree_C _).le hz
  dsimp only [t] at hc₁
  rw [eval_mul] at hc₁
  refine bill hc (hS'.le.trans hn) (hU'.trans hn) htm (hr.move hx ht.deg c)
    (shift_deg.trans he) hm hM hv hz' ?_ ?_
    (make_top hx (hm.trans_eq he.symm) hr ht.deg hc₂)
  · intro h
    apply (left_ne_zero_of_mul hc₁)
    rw [← shift_sep (c:=C c) hx,h,eval_zero]
  intro h
  apply (right_ne_zero_of_mul hc₁)
  rw [fleck,← shift_check hx hp]
  rw [fleck] at h
  rw [h,eval_zero]
end Koala73.Polar
end
end
end GroupLegacyPart193

section GroupLegacyPart194
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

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
variable {M A : ℕ} {U : F[X]} {f : F → F[X]} {c z : F}
theorem constant_label (hn : q ≠ 0) (hm : q.natDegree = 0)
    (hr : Rooted q s f) : s.card ≤ highZ q := by
  let g := q.coeff 0
  have hg : g ≠ 0 := by
    intro h
    exact hn ((eq_C_of_natDegree_eq_zero hm).trans ((congrArg C h).trans (map_zero C)))
  by_contra! h
  apply hg
  apply (highZ_le.mp (le_refl (highZ q)) 0).zero h
  intro z hz
  have ht := hr z hz
  rw [eq_C_of_natDegree_eq_zero hm,specialize,Polynomial.map_C,eval_C] at ht
  exact ht
theorem fixed_coeff (h : highZ q = 0) (i j : ℕ) :
    (q.coeff i).coeff j = C (((q.coeff i).coeff j).coeff 0) :=
  eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (highZ_le.mp h.le i j))
theorem eq_at (h : highZ q = 0) (z : F) : specialize q z = specialize q 0 := by
  ext i j : 4
  simp only [specialize,coeff_map,coe_mapRingHom,coe_evalRingHom]
  rw [fixed_coeff h,eval_C,eval_C]
theorem fixed_label (hn : q ≠ 0) (hm : highZ q = 0)
    (ht : Instance S U f s A d) (hr : Rooted q s f) : s.card ≤ q.natDegree := by
  have hk : specialize q 0 ≠ 0 := by
    intro h
    apply hn
    ext i j : 4
    have hv := congrArg (fun v : Bi => (v.coeff i).coeff j) h
    simp only [specialize,coeff_map,coe_mapRingHom,coe_evalRingHom,coeff_zero] at hv
    rw [coeff_zero,coeff_zero,fixed_coeff hm]
    rw [fixed_coeff hm,eval_C] at hv
    rw [hv,map_zero]
  have hd : s.card ≤ (specialize q 0).roots.toFinset.card := by
    apply card_le_card_of_injOn f _ ht.diff
    intro z hz
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hk).mpr
    rw [← eq_at hm z]
    exact hr z hz
  exact hd.trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le))
theorem Instance.subset {t : Finset F} (ht : Instance S U f s A d) (hs : t ⊆ s) :
    Instance S U f t A d where
  diff := ht.diff.mono hs
  deg := fun z hz => ht.deg z (hs hz)
  rich := fun z hz => ht.rich z (hs hz)
theorem Instance.relabel (ht : Instance S U f s A d) (u : F → F) (hi : Function.Injective u) :
    Instance S U (f ∘ Function.invFun u) (s.image u) A d where
  diff := by
    intro x hx y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    simp only [Function.comp_apply,Function.leftInverse_invFun hi _]
    exact fun he => congrArg u (ht.diff hz hw he)
  deg := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    rw [Function.comp_apply,Function.leftInverse_invFun hi]
    exact ht.deg z hz
  rich := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    simp only [Function.comp_apply,Function.leftInverse_invFun hi _]
    exact ht.rich z hz
end Koala73.Polar
end
end
end GroupLegacyPart194

section GroupLegacyPart195
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 190000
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
variable {M A : ℕ} {U : F[X]} {f : F → F[X]} {c z : F}
variable [CharP F p]
local notation "ι" => (AlgHom.toRingHom (expand F p))
theorem pull_back (h : fleck q = 0) (hp : p ≠ 0) :
    ∃ b : Aj, b.map (mapRingHom ι) = q := by
  rw [← mem_lifts,lifts_iff_coeff_lifts]
  intro i
  change ∃ a : Bi, a.map ι = q.coeff i
  rw [← mem_lifts,lifts_iff_coeff_lifts]
  intro j
  have ht := congrArg (fun v : Aj => (v.coeff i).coeff j) h
  change ((fleck q).coeff i).coeff j = ((0 : Aj).coeff i).coeff j at ht
  rw [fleck,byCoeff_at,byCoeff_at,speed_eq,coeff_zero,coeff_zero] at ht
  exact ⟨contract p _,expand_contract p ht hp⟩
omit [CharP F p] in
theorem pull_eval (hb : b.map (mapRingHom ι) = q) (z : F) :
    specialize b (z^p) = specialize q z := by
  ext i j : 4
  simp only [← hb,specialize,coeff_map,coe_mapRingHom,coe_evalRingHom]
  exact (expand_eval p _ _).symm
omit [CharP F p] in
theorem pull_cost (hb : b.map (mapRingHom ι) = q) (hp : 1 < p)
    (h : 0 < highZ q) : highZ b < highZ q := by
  have hl : highZ b ≤ highZ q / p := by
    apply highZ_le.mpr
    intro i j
    apply (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr
    have he := highZ_le.mp (le_refl (highZ q)) i j
    conv at he => lhs; rw [← hb,coeff_map,coe_mapRingHom,coeff_map]
    exact (natDegree_expand p ((b.coeff i).coeff j)).ge.trans he
  exact hl.trans_lt (Nat.div_lt_self h hp)
omit [CharP F p] in
theorem pull_fit (hb : b.map (mapRingHom ι) = q) (hp : 0 < p)
    (h : Fit q E d) : Fit b E d ∧ b.natDegree = q.natDegree := by
  have hi : Function.Injective ι := expand_injective hp
  have hi' : Function.Injective (mapRingHom ι) := Polynomial.map_injective _ hi
  rw [← hb] at h ⊢
  refine ⟨?_,(natDegree_map_eq_of_injective hi' _).symm⟩
  intro i ht
  have hv : (b.map (mapRingHom ι)).coeff i ≠ 0 := by
    rw [coeff_map,coe_mapRingHom]
    exact (Polynomial.map_ne_zero_iff hi).mpr ht
  have hu := h i hv
  rwa [coeff_map,coe_mapRingHom,natDegree_map_eq_of_injective hi] at hu
end Koala73.Polar
end
end
end GroupLegacyPart195

section GroupLegacyPart196
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 210000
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
variable {M A : ℕ} {U : F[X]} {f : F → F[X]} {c z : F}
theorem test_irred {D : Type*} [CommRing D] [IsDomain D] [IsGCDMonoid D]
    {v w : D[X]} (hv : Irreducible v) (hm : 0 < v.natDegree)
    (hw : w.natDegree ≤ v.natDegree) (h : ¬v ∣ w) :
    resultant v w v.natDegree v.natDegree ≠ 0 := by
  let L := FractionRing D
  let ρ := algebraMap D L
  have hp := hv.isPrimitive hm.ne'
  have hi := (hp.irreducible_iff_irreducible_map_fraction_map (K:=L)).mp hv
  apply (via_map ρ (IsFractionRing.injective D L) rfl hm hw).mpr
  exact hi.coprime_iff_not_dvd.mpr (fun ht =>
    h (hp.dvd_of_fraction_map_dvd_fraction_map (K:=L) ht))
theorem test_y [CharP F p] (hq : Irreducible q) (hm : 0 < q.natDegree)
    (hp : q.natDegree < p) : resultant q (derivative q) q.natDegree q.natDegree ≠ 0 := by
  have hlt := natDegree_derivative_lt hm.ne'
  apply test_irred hq hm hlt.le
  intro hd
  have hz : derivative q ≠ 0 := by
    intro h
    have ht := coeff_derivative q (q.natDegree-1)
    rw [h,coeff_zero,Nat.sub_add_cancel hm,coeff_natDegree,← Nat.cast_add_one,
      Nat.sub_add_cancel hm] at ht
    exact Nat.not_dvd_of_pos_of_lt hm hp ((CharP.cast_eq_zero_iff (Polynomial (Polynomial F)) p _).mp
      ((mul_eq_zero.mp ht.symm).resolve_left (leadingCoeff_ne_zero.mpr hq.ne_zero)))
  exact not_le.mpr hlt (natDegree_le_of_dvd hd hz)
theorem fleck_lt (h : fleck q ≠ 0) : highZ (fleck q) < highZ q := by
  have hk := highZ_le.mp (le_refl (highZ q))
  have hm : 0 < highZ q := by
    by_contra! he
    apply h
    ext i j : 4
    rw [fleck,byCoeff_at,byCoeff_at,speed_eq,coeff_zero,coeff_zero]
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero ((hk i j).trans he)),derivative_C]
  suffices highZ (fleck q) ≤ highZ q - 1 by omega
  apply highZ_le.mpr
  intro i j
  rw [fleck,byCoeff_at,byCoeff_at,speed_eq]
  exact (natDegree_derivative_le _).trans (Nat.sub_le_sub_right (hk i j) 1)
theorem test_z (hq : Irreducible q) (hm : 0 < q.natDegree) (hz : fleck q ≠ 0) :
    resultant q (fleck q) q.natDegree q.natDegree ≠ 0 := by
  apply test_irred hq hm (byCoeff_le _ _)
  rintro ⟨a,ha⟩
  have h : a ≠ 0 := by intro hn; rw [hn,mul_zero] at ha;exact hz ha
  have ht := fleck_lt hz
  rw [fleck,ha,highZ_mul hq.ne_zero h] at ht
  omega
end Koala73.Polar
end
end
end GroupLegacyPart196

section GroupLegacyPart197
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 330000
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
variable {M A : ℕ} {U : F[X]} {f : F → F[X]} {c z : F}
variable [Fintype F]
def Pays (M n E e A d : ℕ) (S : Finset F) (U : F[X]) (q : Aj) : Prop :=
  q ≠ 0 → q.natDegree ≤ M → Fit q E d →
    ∀ {s : Finset F} {f : F → F[X]}, Instance S U f s A d → Rooted q s f →
      n + 4*M*E + s.card*E < Fintype.card F →
      s.card*(A-d) ≤ priceTag M e (A-d)*highZ q + q.natDegree*(A-d)
theorem pay_const (hm : q.natDegree = 0) : Pays M n E e A d S U q := by
  intro hn _ _ s f _ hr _
  have hv := constant_label hn hm hr
  apply le_trans (Nat.mul_le_mul_right _ hv)
  rw [mul_comm]
  apply le_trans _ (Nat.le_add_right _ _)
  apply Nat.mul_le_mul_right
  rw [priceTag]
  exact le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (Nat.le_add_left _ _)
theorem pay_fixed (hm : highZ q = 0) : Pays M n E e A d S U q := by
  intro hn _ _ s f ht hr _
  exact (Nat.mul_le_mul_right _ (fixed_label hn hm ht hr)).trans (Nat.le_add_left _ _)
theorem pay_mul (hb : Pays M n E e A d S U b) (hq : Pays M n E e A d S U q) :
    Pays M n E e A d S U (b*q) := by
  intro hn hM hw s f ht hr hcard
  obtain ⟨hb',hq'⟩ := mul_ne_zero_iff.mp hn
  rw [natDegree_mul hb' hq'] at hM ⊢
  let P₁ := fun z => (specialize b z).eval (f z) = 0
  let a := s.filter P₁
  let v := s.filter fun z => ¬P₁ z
  have ha : a ⊆ s := filter_subset _ _
  have hv : v ⊆ s := filter_subset _ _
  have h₁ : Rooted b a f := fun z hz => (mem_filter.mp hz).2
  have h₂ : Rooted q v f := by
    intro z hz
    have h := hr z (hv hz)
    rw [specialize,Polynomial.map_mul,eval_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (mem_filter.mp hz).2
  have hc {t : Finset F} (hs : t ⊆ s) : n + 4*M*E + t.card*E < Fintype.card F :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right E (card_le_card hs)) _).trans_lt hcard
  have h₁' := hb hb' (by omega) (hw.factor hn (dvd_mul_right _ _))
      (ht.subset ha) h₁ (hc ha)
  have h₂' := hq hq' (by omega) (hw.factor hn (dvd_mul_left _ _))
      (ht.subset hv) h₂ (hc hv)
  have hs : a.card + v.card = s.card := card_filter_add_card_filter_not ..
  rw [← hs,add_mul,highZ_mul hb' hq',mul_add,add_mul]
  omega
theorem pay_all {H : ℕ}
    (h : ∀ r : Aj, Irreducible r → highZ r ≤ H → Pays M n E e A d S U r)
    (hle : highZ q ≤ H) : Pays M n E e A d S U q := by
  induction q using WfDvdMonoid.induction_on_irreducible with
  | zero => exact pay_const natDegree_zero
  | unit u hu =>
    apply pay_const
    obtain ⟨x,_,rfl⟩ := Polynomial.isUnit_iff.mp hu
    exact natDegree_C _
  | mul a i ha hi ih =>
    rw [highZ_mul hi.ne_zero ha] at hle
    exact pay_mul (h i hi (by omega)) (ih (by omega))
end Koala73.Polar
end
end
end GroupLegacyPart197

section GroupLegacyPart198
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 370000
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
variable {M A : ℕ} {U : F[X]} {f : F → F[X]} {c z : F}
variable [Fintype F] [CharP F p] [Fact p.Prime]
theorem recursive_cost (hc : Cap F p M n E e) (hn : S.card ≤ n)
    (hle : highZ q ≤ H) : Pays M n E e A d S U q := by
  induction H using Nat.strong_induction_on generalizing q with
  | ind H ih =>
    apply pay_all _ hle
    intro r hir hH
    by_cases hy : r.natDegree = 0
    · exact pay_const hy
    by_cases hz : highZ r = 0
    · exact pay_fixed hz
    intro hne hM hw t g ht hr hcard
    by_cases hflat : fleck r = 0
    · have hp : p.Prime := Fact.out
      obtain ⟨b,hb⟩ := pull_back hflat hp.ne_zero
      have hh := pull_cost hb hp.one_lt (Nat.pos_of_ne_zero hz)
      obtain ⟨hwb,hdb⟩ := pull_fit hb hp.pos hw
      have hnb : b ≠ 0 := by
        intro h
        rw [h,Polynomial.map_zero] at hb
        exact hne hb.symm
      let u := frobenius F p
      have hi : Function.Injective u := frobenius_inj F p
      have htu := ht.relabel u hi
      have hrt : Rooted b (t.image u) (g ∘ Function.invFun u) := by
        intro z hzt
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hzt
        rw [Function.comp_apply,Function.leftInverse_invFun hi]
        change eval (g x) (specialize b (x^p)) = 0
        rw [pull_eval hb]
        exact hr x hx
      have hu := ih (highZ b) (hh.trans_le hH) (q:=b) le_rfl hnb
        (hdb.le.trans hM) hwb htu hrt (by rwa [card_image_of_injective _ hi])
      rw [card_image_of_injective _ hi,hdb] at hu
      exact hu.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hh.le) _)
    have hm := Nat.pos_of_ne_zero hy
    have hmp : r.natDegree < p :=
      hM.trans_lt hc.fac
    exact (flat_bill hc hn ht hr rfl hm hM hw (highZ_le.mp le_rfl)
      (test_y hir hm hmp) (test_z hir hm hflat) hcard).trans (Nat.le_add_right _ _)
theorem surface_bound (hc : Cap F p M n E e) (hn : S.card ≤ n)
    (ht : Instance S U f s A d) (hr : Rooted q s f)
    (hq : q ≠ 0) (hM : q.natDegree ≤ M) (hx : Fit q E d)
    (hz : ∀ i, narrow (q.coeff i) H)
    (hcard : n + 4*M*E + s.card*E < Fintype.card F) :
    s.card*(A-d) ≤ priceTag M e (A-d)*H + M*(A-d) := by
  have h := highZ_le.mpr hz
  have ht' := recursive_cost hc hn h hq hM hx ht hr hcard
  exact ht'.trans (Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_right _ hM))
end Koala73.Polar
end
end
end GroupLegacyPart198

section GroupLegacyPart199
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open Koala73.Square
variable {F : Type*} [Field F] {m n E M b s d H k w : ℕ}
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
abbrev Source (F : Type*) (M E d H : ℕ) :=
  ∀ i : Fin (M+1), Grid F (E - i.val*d) (H+1)
def supply (M E d H : ℕ) := ∑ i : Fin (M+1), (E-i.val*d)*(H+1)
def relation (v : Source F M E d H) : Aj :=
  ofFn (M+1) fun i => poly (v i)
def bend (v : Source F M E d H) (α : Bi) : Aj :=
  ofFn (M+1) fun i => poly (v i) * α^(M-i.val)
theorem source_dim : finrank F (Source F M E d H) = supply M E d H := by
  simp only [supply,Source,Grid,finrank_pi_fintype,finrank_self,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
variable {v : Source F M E d H}
theorem relation_ne (hv : v ≠ 0) : relation v ≠ 0 := by
  intro h
  apply hv
  funext i
  apply poly_zero
  have he := congrArg (fun r : Aj => r.coeff i.val) h
  change (relation v).coeff i.val = (0 : Aj).coeff i.val at he
  rwa [relation,ofFn_coeff_eq_val_of_lt _ i.isLt,coeff_zero] at he
theorem relation_small :
    (relation v).natDegree ≤ M ∧ Fit (relation v) (E-1) d ∧
      ∀ j, narrow ((relation v).coeff j) H := by
  refine ⟨Nat.lt_succ_iff.mp (ofFn_natDegree_lt (Nat.succ_pos M) _),?_,?_⟩
  · intro j hj
    by_cases h : j < M+1
    · rw [relation,ofFn_coeff_eq_val_of_lt _ h] at hj ⊢
      have hu : 1 ≤ E-j*d := by
        by_contra! hz
        have he : E-j*d = 0 := by omega
        have hv : (poly (v ⟨j,h⟩)).degree < ↑(E-j*d) := ofFn_degree_lt _
        rw [degree_eq_natDegree hj] at hv
        have ht := (Nat.cast_lt (α:=WithBot ℕ)).mp hv
        omega
      have hlt : (poly (v ⟨j,h⟩)).natDegree < E-j*d := ofFn_natDegree_lt hu _
      omega
    rw [relation,ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt h)] at hj
    exact False.elim (hj rfl)
  intro j
  by_cases h : j < M+1
  · rw [relation,ofFn_coeff_eq_val_of_lt _ h]
    exact poly_narrow (Nat.succ_pos _) _
  rw [relation,ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt h)]
  exact fun _ => by simp
theorem poly_plus {a h : ℕ} (v w : Grid F a h) :
    poly (v+w) = poly v + poly w := by
  unfold poly
  rw [← map_add]
  congr 1
  funext i
  exact map_add _ _ _
theorem poly_times {a h : ℕ} (v : Grid F a h) (x : F) :
    poly (x • v) = x • poly v := by
  ext i : 2
  rw [poly,poly,AddMonoidAlgebra.coeff_smul_apply]
  by_cases hi : i < a
  · rw [ofFn_coeff_eq_val_of_lt _ hi,ofFn_coeff_eq_val_of_lt _ hi]
    exact map_smul (ofFn h) _ _
  rw [ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hi),
      ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hi),smul_zero]
end Koala73.Polar
end
end
end GroupLegacyPart199

section GroupLegacyPart200
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 290000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open Koala73.Square
variable {F : Type*} [Field F] {m n E M b s d H k w : ℕ}
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable {α β : Polynomial (Polynomial F)}
def mark (v : Source F M E d H) (α β : Bi) (k : ℕ) :=
  (taylor β (bend v α)).coeff k
theorem mark_sum (v : Source F M E d H) :
    mark v α β k = ∑ i : Fin (M+1),
      (i.val.choose k : Bi) * (poly (v i) * α^(M-i.val)) * β^(i.val-k) := by
  rw [mark,taylor_coeff]
  simp only [bend,ofFn_eq_sum_monomial,map_sum,
    hasseDeriv_monomial,eval_finsetSum,eval_monomial]
theorem mark_add (v u : Source F M E d H) :
    mark (v+u) α β k = mark v α β k + mark u α β k := by
  simp only [mark_sum,Pi.add_apply,poly_plus,add_mul,mul_add,sum_add_distrib]
theorem mark_smul (v : Source F M E d H) (c : F) :
    mark (c • v) α β k = c • mark v α β k := by
  simp only [mark_sum,Pi.smul_apply,poly_times,smul_mul_assoc,mul_smul_comm,Finset.smul_sum]
theorem mark_small (v : Source F M E d H)
    (ha : narrow α w) (hb : narrow β w) : narrow (mark v α β k) (H+(M-k)*w) := by
  rw [mark_sum]
  let δ := (Size.deg F).lift
  apply δ.sum_ok
  intro i _
  by_cases hi : i.val < k
  · simp only [Nat.choose_eq_zero_of_lt hi,Nat.cast_zero,zero_mul]
    exact δ.zero _
  have hh : narrow (poly (v i)) H := poly_narrow (Nat.succ_pos _) _
  have hk := δ.mul (δ.mul (δ.cast_ok (i.val.choose k))
    (δ.mul hh (ha.pow (M-i.val)))) (hb.pow (i.val-k))
  have he : 0+(H+(M-i.val)*w)+(i.val-k)*w=H+(M-k)*w := by
    rw [zero_add,add_assoc,← add_mul,show M-i.val+(i.val-k) = M-k by omega]
  rw [he] at hk
  exact hk
theorem bend_eval (v : Source F M E d H) (z : F) (f : F[X]) :
    (specialize (bend v α) z).eval (α.map (evalRingHom z) * f) =
      α.map (evalRingHom z)^M * (specialize (relation v) z).eval f := by
  simp only [specialize,relation,bend,ofFn_eq_sum_monomial,Polynomial.map_sum,
    map_monomial,eval_finsetSum,eval_monomial,Finset.mul_sum,coe_mapRingHom,
    Polynomial.map_mul,Polynomial.map_pow,mul_pow]
  apply Finset.sum_congr rfl
  intro i _
  let a := α.map (evalRingHom z)
  have ht : a^(M-i.val)*a^i.val = a^M := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
  change _ * a^(M-i.val) * (a^i.val * _) = a^M * _
  rw [← mul_assoc, mul_assoc _ (a^_) (a^_),ht]
  ring
end Koala73.Polar
end
end
end GroupLegacyPart200

section GroupLegacyPart201
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open Koala73.Square
variable {F : Type*} [Field F] {m n E M b s d H k w : ℕ}
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable {D : F[X]} {α β : Polynomial (Polynomial F)}
abbrev Target (F : Type*) (M H b s w : ℕ) :=
  ∀ i : Fin s, Grid F (H+(M-i.val)*w+1) ((s-i.val)*b)
def toll (M H b s w : ℕ) :=
  ∑ i : Fin s, (H+(M-i.val)*w+1)*((s-i.val)*b)
theorem target_dim : finrank F (Target F M H b s w) = toll M H b s w := by
  simp only [toll,Target,Grid,finrank_pi_fintype,finrank_self,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
def block (M E d H s w : ℕ) (D : F[X]) (α β : Bi) :
    Source F M E d H →ₗ[F] Target F M H D.natDegree s w where
  toFun v k j i :=
    (modByMonicHom (normalize (D^(s-k.val)))
      ((Bivariate.swap (mark v α β k.val)).coeff j.val)).coeff i.val
  map_add' := by
    intro v u
    funext k j i
    rw [mark_add,map_add,coeff_add,map_add,coeff_add]
    rfl
  map_smul' := by
    intro x v
    funext k j i
    rw [mark_smul,map_smul,AddMonoidAlgebra.coeff_smul_apply,map_smul,
        AddMonoidAlgebra.coeff_smul_apply]
    rfl
theorem full_mod {u h : F[X]} (hh : h ≠ 0)
    (hc : ∀ i < h.natDegree, ((modByMonicHom (normalize h)) u).coeff i = 0) : h ∣ u := by
  have hmon := monic_normalize hh
  have he : u %ₘ normalize h = 0 := by
    by_contra hn
    have ht := degree_modByMonic_lt u hmon
    rw [degree_eq_natDegree hn,degree_eq_natDegree hmon.ne_zero,natDegree_normalize] at ht
    have hk := hc _ ((Nat.cast_lt (α:=WithBot ℕ)).mp ht)
    rw [modByMonicHom_apply,coeff_natDegree] at hk
    exact (leadingCoeff_ne_zero.mpr hn) hk
  exact (normalize_dvd_iff.mp ((modByMonic_eq_zero_iff_dvd hmon).mp he))
variable {v : Source F M E d H}
theorem read_block (hn : D ≠ 0) (ha : narrow α w) (hb : narrow β w)
    (h : block M E d H s w D α β v = 0) (hk : k < s) :
    (D^(s-k)).map C ∣ mark v α β k := by
  have hd : C (D^(s-k)) ∣ Bivariate.swap (mark v α β k) := by
    rw [C_dvd_iff_dvd_coeff]
    intro j
    by_cases hj : j ≤ H+(M-k)*w
    · apply full_mod (pow_ne_zero _ hn)
      intro i hi
      rw [natDegree_pow] at hi
      exact congrFun (congrFun (congrFun h ⟨k,hk⟩) ⟨j,Nat.lt_succ_of_le hj⟩) ⟨i,hi⟩
    have hl := narrow_iff.mp (mark_small (k:=k) v ha hb)
    rw [coeff_eq_zero_of_natDegree_lt (hl.trans_lt (not_le.mp hj))]
    exact dvd_zero _
  have hh := _root_.map_dvd Bivariate.swap hd
  rw [Bivariate.swap_C] at hh
  exact (Bivariate.swap.symm_apply_apply (mark v α β k)) ▸ hh
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable {R : Type*} [CommRing R] {M i k : ℕ}
theorem flip_expand (hi : i ≤ M) :
    (Polynomial.X+1 : R[X])^(M-i) =
    ∑ j ∈ range (i+1), C ((-1:R)^j * (i.choose j:R)) *
      (Polynomial.X^j*(Polynomial.X+1)^(M-j)) := by
  calc
    _ = ((-Polynomial.X : R[X]) + (Polynomial.X+1))^i * (Polynomial.X+1)^(M-i) := by
      rw [show (-Polynomial.X : R[X]) + (Polynomial.X+1) = 1 by ring,one_pow,one_mul]
    _ = _ := by
      rw [add_pow,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      rw [neg_pow, map_mul,map_pow,map_neg,map_one,map_natCast,
        show M-j=i-j+(M-i) by omega, pow_add]
      ring
theorem flip_choose (hi : i ≤ M) :
    ((M-i).choose k : R) = ∑ j ∈ range (k+1),
      ((-1:R)^j * ((M-j).choose (k-j):R)) * (i.choose j:R) := by
  rw [← coeff_X_add_one_pow,flip_expand hi,finsetSum_coeff]
  let c := fun j : ℕ => ((-1:R)^j * ((M-j).choose (k-j):R)) * (i.choose j:R)
  trans ∑ j ∈ range (max i k+1), if j ≤ k then c j else 0
  · symm
    rw [← Finset.sum_range_add_sum_Ico _ (show i+1 ≤ max i k+1 by omega)]
    rw [show ∑ j ∈ Ico (i+1) (max i k+1), (if j ≤ k then c j else 0) = 0 from
      Finset.sum_eq_zero (fun j hj => by
        have : i < j := (Finset.mem_Ico.mp hj).1
        simp only [c,Nat.choose_eq_zero_of_lt this,Nat.cast_zero,mul_zero,ite_self]),add_zero]
    apply Finset.sum_congr rfl
    intro j _
    rw [coeff_C_mul,coeff_X_pow_mul']
    split
    · rw [coeff_X_add_one_pow]
      dsimp [c]
      ring
    · rw [mul_zero]
  rw [← Finset.sum_range_add_sum_Ico _ (show k+1 ≤ max i k+1 by omega)]
  rw [show ∑ j ∈ Ico (k+1) (max i k+1), (if j ≤ k then c j else 0) = 0 from
      Finset.sum_eq_zero (fun j hj => by
        have : k < j := (Finset.mem_Ico.mp hj).1
        exact if_neg this.not_ge),add_zero]
  exact Finset.sum_congr rfl fun j hj => if_pos (Nat.le_of_lt_succ (mem_range.mp hj))
end Koala73.Polar
end
end
end GroupLegacyPart201

section GroupLegacyPart202
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open Koala73.Square
variable {F : Type*} [Field F] {m n E M b s d H k w : ℕ}
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable {w' A a p e : ℕ} {S t : Finset F} {U : F[X]} {g : F → F[X]}
variable {D : F[X]} {α β : Polynomial (Polynomial F)} {v : Source F M E d H}
def rim (v : Source F M E d H) (α β : Bi) (k : ℕ) :=
  ∑ i : Fin (M+1),
    ((M-i.val).choose k : Bi) * (poly (v i) * β^i.val) * α^(M-i.val-k)
theorem rim_add (v u : Source F M E d H) :
    rim (v+u) α β k = rim v α β k + rim u α β k := by
  simp only [rim,Pi.add_apply,poly_plus,add_mul,mul_add,sum_add_distrib]
theorem rim_smul (v : Source F M E d H) (c : F) :
    rim (c • v) α β k = c • rim v α β k := by
  simp only [rim,Pi.smul_apply,poly_times,smul_mul_assoc,mul_smul_comm,Finset.smul_sum]
theorem rim_small (v : Source F M E d H)
    (ha : narrow α w) (hb : narrow β w) : narrow (rim v α β k) (H+(M-k)*w) := by
  rw [rim]
  let δ := (Size.deg F).lift
  apply δ.sum_ok
  intro i _
  by_cases hi : M-i.val < k
  · simp only [Nat.choose_eq_zero_of_lt hi,Nat.cast_zero,zero_mul]
    exact δ.zero _
  have hh : narrow (poly (v i)) H := poly_narrow (Nat.succ_pos _) _
  have hk := δ.mul (δ.mul (δ.cast_ok ((M-i.val).choose k))
    (δ.mul hh (hb.pow i.val))) (ha.pow (M-i.val-k))
  have he : 0+(H+i.val*w)+(M-i.val-k)*w=H+(M-k)*w := by
    rw [zero_add,add_assoc,← add_mul,show i.val+(M-i.val-k) = M-k by omega]
  rw [he] at hk
  exact hk
theorem mix_mark (v : Source F M E d H) (k : ℕ) :
    α^k * rim v α β k = ∑ j ∈ range (k+1),
      ((-1:Bi)^j * ((M-j).choose (k-j):Bi)) * (β^j * mark v α β j) := by
  simp only [rim,mark_sum,Finset.mul_sum]
  rw [Finset.sum_comm (s:=range (k+1))]
  apply Finset.sum_congr rfl
  intro i _
  trans ((M-i.val).choose k : Bi) * (poly (v i) * β^i.val * α^(M-i.val))
  · by_cases hi : M-i.val < k
    · simp only [Nat.choose_eq_zero_of_lt hi,Nat.cast_zero,zero_mul,mul_zero]
    conv => rhs; arg 2; arg 2; rw [show M-i.val=k+(M-i.val-k) by omega,pow_add]
    ring
  rw [flip_choose (show i.val ≤ M by omega),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : i.val < j
  · simp only [Nat.choose_eq_zero_of_lt hi,Nat.cast_zero,mul_zero,zero_mul]
  have he : β^i.val = β^j * β^(i.val-j) := by
    rw [← pow_add, Nat.add_sub_of_le (not_lt.mp hi)]
  rw [he]
  ring
theorem mix_zero {R : Type*} [CommRing R] (φ : Bi →+* R)
    (h : ∀ j < k, φ (mark v α β j) = 0) :
    φ α^k * φ (rim v α β k) = (-1:R)^k * (φ β^k * φ (mark v α β k)) := by
  have he := congrArg φ (mix_mark (α:=α) (β:=β) v k)
  rw [map_mul,map_pow,sum_range_succ,map_add,map_sum,Finset.sum_eq_zero (fun j hj => by
    rw [map_mul,map_mul,map_mul,h _ (mem_range.mp hj),mul_zero,mul_zero]),zero_add,
    Nat.sub_self,Nat.choose_zero_right,Nat.cast_one,mul_one,map_mul,map_mul,map_pow,map_pow,
    map_neg,map_one] at he
  exact he
end Koala73.Polar
end
end
end GroupLegacyPart202

section GroupLegacyPart203
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open Koala73.Square
variable {F : Type*} [Field F] {m n E M b s d H k w : ℕ}
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable {w' A a p e : ℕ} {S t : Finset F} {U : F[X]} {g : F → F[X]}
variable {D : F[X]} {α β : Polynomial (Polynomial F)} {v : Source F M E d H}
theorem gate_drop {R : Type*} [CommRing R] {A B v r U P : R[X]}
    (hb : B = U * P) (hu : IsUnit U) (hp : P.Monic) (hd : P.natDegree = w)
    (ha : IsCoprime P A) (hc : ∀ j, k*w ≤ j → v.coeff j = 0)
    (h : A^k*v = (-1:R[X])^k * (B^k*r)) : r = 0 := by
  rw [hb,mul_pow,mul_assoc (U^k)] at h
  have hi : P^k ∣ v := by
    apply (show IsCoprime (P^k) (A^k) from ha.pow).dvd_of_dvd_mul_left
    rw [h]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _
  have he : v = 0 := by
    by_contra hn
    obtain ⟨q,hq⟩ := hi
    have hnq : q ≠ 0 := by rintro rfl; simp [hq] at hn
    apply leadingCoeff_ne_zero.mpr hn
    rw [← coeff_natDegree]
    apply hc
    rw [hq,(hp.pow _).natDegree_mul' hnq,hp.natDegree_pow,hd]
    omega
  rw [he,mul_zero] at h
  have hh : P^k * r = 0 :=
    (hu.pow _).mul_right_eq_zero.mp (((isUnit_one.neg).pow _).mul_right_eq_zero.mp h.symm)
  by_contra hr
  exact (hp.pow _).mul_left_ne_zero hr (by rw [mul_comm];exact hh)
theorem gate_zero {R : Type*} [CommRing R] (φ : Bi →+* R[X]) {U P : R[X]}
    (hb : φ β = U * P) (hu : IsUnit U) (hp : P.Monic) (hd : P.natDegree = w)
    (ha : IsCoprime P (φ α))
    (hc : ∀ j, k*w ≤ j → (φ (rim v α β k)).coeff j = 0)
    (h : ∀ j < k, φ (mark v α β j) = 0) : φ (mark v α β k) = 0 :=
  gate_drop hb hu hp hd ha hc (mix_zero φ h)
end Koala73.Polar
end
end
end GroupLegacyPart203

section GroupLegacyPart204
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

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
open Koala73.Square
variable {F : Type*} [Field F] {m n E M b s d H k w : ℕ}
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable {D : F[X]} {α β : Polynomial (Polynomial F)}
theorem contact {A : Type*} [CommRing A] {D y x : A} {P : A[X]}
    (hd : D ∣ y-x)
    (hv : ∀ i < s, D^(s-i) ∣ (taylor x P).coeff i) :
    D^s ∣ P.eval y := by
  have he : P.eval y = (taylor x P).eval (y-x) := by
    rw [taylor_eval,sub_add_cancel]
  rw [he,eval_eq_sum,Polynomial.sum]
  apply Finset.dvd_sum
  intro i _
  by_cases hi : i < s
  · have h := mul_dvd_mul (hv i hi) (pow_dvd_pow_of_dvd hd i)
    rwa [← pow_add,Nat.sub_add_cancel hi.le] at h
  exact dvd_mul_of_dvd_right ((pow_dvd_pow D (le_of_not_gt hi)).trans
    (pow_dvd_pow_of_dvd hd i)) _
variable {v : Source F M E d H} {L f : F[X]} {z : F}
theorem block_contact (hn : D ≠ 0) (ha : narrow α w) (hb : narrow β w)
    (h : block M E d H s w D α β v = 0)
    (hl : L ∣ D)
    (hc : IsCoprime L (α.map (evalRingHom z)))
    (ht : L ∣ α.map (evalRingHom z)*f - β.map (evalRingHom z)) :
    L^s ∣ (specialize (relation v) z).eval f := by
  apply (show IsCoprime (L^s) (α.map (evalRingHom z)^M) from hc.pow).dvd_of_dvd_mul_left
  rw [← bend_eval]
  apply contact ht
  intro i hi
  have hv := read_block hn ha hb h hi
  have hu := _root_.map_dvd (mapRingHom (evalRingHom z)) hv
  rw [coe_mapRingHom,fixed_desc,mark] at hu
  rw [specialize,← coe_mapRingHom,← map_taylor,coeff_map]
  exact (pow_dvd_pow_of_dvd hl _).trans hu
def slots (S : Finset F) (U : F[X]) (M E d H m : ℕ) :=
  block M E d H m 0 (nodes S) 1 (U.map C)
theorem all_hits {S T : Finset F} {U : F[X]} (hs : T ⊆ S)
    (hu : ∀ x ∈ T, f.eval x = U.eval x)
    (hv : slots S U M E d H m v = 0) (z : F) :
    (nodes T)^m ∣ (specialize (relation v) z).eval f := by
  have hl : nodes T ∣ nodes S := prod_dvd_prod_of_subset _ _ _ hs
  have ha : narrow (1 : Bi) 0 := (Size.deg F).lift.one
  refine block_contact (nodes_ne S) ha (constant_height U) hv hl ?_ ?_
  · rw [Polynomial.map_one]
    exact isCoprime_one_right
  rw [Polynomial.map_one,one_mul,fixed_desc]
  exact vanishes (fun x hx => by rw [eval_sub,hu x hx,sub_self])
end Koala73.Polar
end
end
end GroupLegacyPart204

section GroupLegacyPart205
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open Koala73.Square
variable {F : Type*} [Field F] {m n E M b s d H k w : ℕ}
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable {w' A a p e : ℕ} {S t : Finset F} {U : F[X]} {g : F → F[X]}
structure Post (F : Type*) [Field F] where
  D : F[X]
  α : Polynomial (Polynomial F)
  β : Polynomial (Polynomial F)
structure Works (P : Post F) (w : ℕ) (S t : Finset F) (g : F → F[X]) : Prop where
  nonzero : P.D ≠ 0
  free : IsCoprime P.D (nodes S)
  first : narrow P.α w
  second : narrow P.β w
  clean : ∀ z ∈ t, IsCoprime P.D (P.α.map (evalRingHom z))
  residue : ∀ z ∈ t, P.D ∣ P.α.map (evalRingHom z)*g z - P.β.map (evalRingHom z)
variable {P Q : Post F}
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
def fieldSize73 := (2130706433 : ℕ)^6
end Koala73.Polar
end
end
end GroupLegacyPart205

section GroupLegacyPart206
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open Koala73.Square
variable {F : Type*} [Field F] {m n E M b s d H k w : ℕ}
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable {w' A a p e : ℕ} {S t : Finset F} {U : F[X]} {g : F → F[X]}
def wire (k : ℕ) (A B : F[X]) : Bi :=
  A.map C + C ((Polynomial.X : F[X])^k)*B.map C
theorem wire_at (A B : F[X]) (z : F) :
    (wire k A B).map (evalRingHom z) = A+C (z^k)*B := by
  rw [wire,Polynomial.map_add,Polynomial.map_mul,fixed_desc,fixed_desc,map_C,
    coe_evalRingHom,eval_pow,eval_X]
theorem wire_size (A B : F[X]) : narrow (wire k A B) k := by
  have hA : narrow (A.map C) 0 := constant_height _
  have hB : narrow (B.map C) 0 := constant_height _
  have hp := narrow.const (H:=k) ((Polynomial.X : F[X])^k) (natDegree_X_pow k).le
  exact (hA.mono (Nat.zero_le _)).add (hp.mul hB)
theorem outside {D : F[X]} (h : ∀ x ∈ S, D.eval x ≠ 0) : IsCoprime D (nodes S) := by
  apply IsCoprime.prod_right
  intro x hx
  exact ((irreducible_X_sub_C x).coprime_iff_not_dvd.mpr
    (fun hd => h x hx (dvd_iff_isRoot.mp hd))).symm
def post (k : ℕ) (D V A B : F[X]) (w : F) : Post F :=
  ⟨D,wire k A B,wire k (C w*V) (-V)⟩
theorem post_works {D V A B : F[X]} {w : F} {W : F → F[X]}
    (hn : D ≠ 0) (hs : ∀ x ∈ S, D.eval x ≠ 0)
    (he : ∀ z, W z = A + C (z^k)*B)
    (hc : ∀ z ∈ t, IsCoprime D (W z))
    (hr : ∀ z ∈ t, D ∣ C (z^k-w)*V+W z*g z) :
    Works (post k D V A B w) k S t g := by
  refine ⟨hn,outside hs,wire_size A B,wire_size (C w*V) (-V),?_,?_⟩
  · intro z hz
    dsimp only [post]
    rw [wire_at,← he]
    exact hc z hz
  intro z hz
  dsimp only [post]
  rw [wire_at,wire_at,← he]
  apply (hr z hz).trans
  exact dvd_of_eq (by rw [map_sub];ring)
end Koala73.Polar
end
end
end GroupLegacyPart206

section GroupLegacyPart207
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open Koala73.Square
variable {F : Type*} [Field F] {m n E M b s d H k w : ℕ}
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable {w' A a p e : ℕ} {S t : Finset F} {U : F[X]} {g : F → F[X]}
variable {D : F[X]} {α β : Polynomial (Polynomial F)} {v : Source F M E d H}
abbrev SliceRing (D : F[X]) := F[X] ⧸ Ideal.span {D}
def trimBy (D : F[X]) : Bi →+* (SliceRing D)[X] :=
  (Polynomial.mapRingHom (Ideal.Quotient.mk (Ideal.span {D}))).comp Bivariate.swap.toRingEquiv.toRingHom
theorem trimBy_at {i : ℕ} :
    (trimBy D α).coeff i = 0 ↔ D ∣ (Bivariate.swap α).coeff i := by
  change ((Bivariate.swap α).map _).coeff i = 0 ↔ _
  rw [coeff_map,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
theorem trimBy_iff :
    trimBy D α = 0 ↔ D.map C ∣ α := by
  constructor
  · intro h
    have hh : C D ∣ Bivariate.swap α := by
      rw [C_dvd_iff_dvd_coeff]
      intro j
      apply trimBy_at.mp
      rw [h,coeff_zero]
    have hu := _root_.map_dvd Bivariate.swap hh
    rw [Bivariate.swap_C] at hu
    exact (Bivariate.swap.symm_apply_apply α) ▸ hu
  intro h
  rw [← Bivariate.swap_C] at h
  have hd := _root_.map_dvd Bivariate.swap.symm h
  rw [AlgEquiv.symm_apply_apply] at hd
  apply Polynomial.ext_iff.mpr
  intro j
  rw [coeff_zero,trimBy_at]
  rw [C_dvd_iff_dvd_coeff] at hd
  exact hd j
theorem trimBy_wire (h A B : F[X]) (w : ℕ) :
    trimBy h (wire w A B) =
      C (Ideal.Quotient.mk (Ideal.span {h}) A) + Polynomial.X^w*C (Ideal.Quotient.mk (Ideal.span {h}) B) := by
  change (Bivariate.swap (wire w A B)).map _ = _
  rw [wire,← Bivariate.swap_C,← Bivariate.swap_C,map_add,map_mul,
    Bivariate.swap_C (Polynomial.X^w)]
  simp only [Polynomial.map_pow, Polynomial.map_add,Polynomial.map_mul,map_X,map_C,
    show ∀ q : Bi, Bivariate.swap (Bivariate.swap q) = q from fun q =>
      Bivariate.swap.symm_apply_apply q]
theorem trimBy_unit {V : F[X]} (h : IsCoprime D V) (r : ℕ) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {D^r}) V) := by
  have hi := (show IsCoprime (D^r) V from h.pow_left).map (Ideal.Quotient.mk (Ideal.span {D^r}))
  rwa [Ideal.Quotient.mk_singleton_self,isCoprime_zero_left] at hi
end Koala73.Polar
end
end
end GroupLegacyPart207

section GroupLegacyPart208
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open Koala73.Square
variable {F : Type*} [Field F] {m n E M b s d H k w : ℕ}
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable {w' A a p e : ℕ} {S t : Finset F} {U : F[X]} {g : F → F[X]}
variable {D : F[X]} {α β : Polynomial (Polynomial F)} {v : Source F M E d H}
def Fast (D : F[X]) (α β : Bi) (w : ℕ) : Prop :=
  ∀ r : ℕ, Nontrivial (SliceRing (D^r)) →
    ∃ U P : (SliceRing (D^r))[X], trimBy (D^r) β = U*P ∧ IsUnit U ∧
      P.Monic ∧ P.natDegree = w ∧ IsCoprime P (trimBy (D^r) α)
theorem fast_wire {V A B : F[X]} {a : F} (hw : 0 < w)
    (hv : IsCoprime D V) (ha : IsCoprime D (A + C a*B)) :
    Fast D (wire w A B) (wire w (C a*V) (-V)) w := by
  intro r hn
  let φ := Ideal.Quotient.mk (Ideal.span {D^r})
  let P := Polynomial.X^w - C (φ (C a))
  refine ⟨C (φ (-V)),P,?_,?_,monic_X_pow_sub_C _ hw.ne',natDegree_X_pow_sub_C _,?_⟩
  · rw [trimBy_wire]
    change C (φ (C a*V)) + Polynomial.X^w*C (φ (-V)) = _
    rw [map_mul,map_mul,map_neg,map_neg]
    dsimp [P]
    ring
  · rw [map_neg]
    exact ((trimBy_unit hv r).neg).map C
  have hc : IsCoprime (C (φ (A + C a*B))) P :=
    by
      obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp ((trimBy_unit ha r).map C)
      refine ⟨u,0,?_⟩
      rw [zero_mul,add_zero,mul_comm u]
      exact hu
  have hu := hc.add_mul_left_left (C (φ B))
  rw [trimBy_wire]
  apply IsCoprime.symm
  convert hu using 1
  change C (φ A) + Polynomial.X^w*C (φ B) = _
  rw [map_add,map_mul,map_add,map_mul]
  dsimp [P]
  ring
theorem fast_drop (hf : Fast D α β w)
    (hc : ∀ j, k*w ≤ j → D^(s-k) ∣ (Bivariate.swap (rim v α β k)).coeff j)
    (hi : ∀ j < k, (D^(s-j)).map C ∣ mark v α β j) :
    (D^(s-k)).map C ∣ mark v α β k := by
  rw [← trimBy_iff]
  rcases subsingleton_or_nontrivial (SliceRing (D^(s-k))) with h|h
  · exact Subsingleton.elim _ _
  obtain ⟨U,P,hb,hu,hp,hd,ha⟩ := hf (s-k) h
  apply gate_zero _ hb hu hp hd ha
  · exact fun j hj => trimBy_at.mpr (hc j hj)
  intro j hj
  rw [trimBy_iff]
  exact (_root_.map_dvd (mapRingHom C) (pow_dvd_pow D (show s-k ≤ s-j by omega))).trans
    (hi j hj)
end Koala73.Polar
end
end
end GroupLegacyPart208

section GroupLegacyPart209
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open Koala73.Square
variable {F : Type*} [Field F] {m n E M b s d H k w : ℕ}
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable {w' A a p e : ℕ} {S t : Finset F} {U : F[X]} {g : F → F[X]}
variable {D : F[X]} {α β : Polynomial (Polynomial F)} {v : Source F M E d H}
abbrev Pocket (F : Type*) (M H b s w : ℕ) :=
  ∀ i : Fin s, Grid F (H+(M-i.val)*w+1-i.val*w) ((s-i.val)*b)
def feeFast (M H b s w : ℕ) :=
  ∑ i : Fin s, (H+(M-i.val)*w+1-i.val*w)*((s-i.val)*b)
theorem pocket_dim : finrank F (Pocket F M H b s w) = feeFast M H b s w := by
  simp only [feeFast,Pocket,Grid,finrank_pi_fintype,finrank_self,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
def latch (M E d H s w : ℕ) (D : F[X]) (α β : Bi) :
    Source F M E d H →ₗ[F] Pocket F M H D.natDegree s w where
  toFun v k j i :=
    (modByMonicHom (normalize (D^(s-k.val)))
      ((Bivariate.swap (rim v α β k.val)).coeff (j.val+k.val*w))).coeff i.val
  map_add' := by
    intro v u
    funext k j i
    rw [rim_add,map_add Bivariate.swap,coeff_add,map_add (modByMonicHom _),coeff_add]
    rfl
  map_smul' := by
    intro x v
    funext k j i
    rw [rim_smul,map_smul,AddMonoidAlgebra.coeff_smul_apply,map_smul,
        AddMonoidAlgebra.coeff_smul_apply]
    rfl
theorem read_latch (hn : D ≠ 0) (ha : narrow α w) (hb : narrow β w)
    (hf : Fast D α β w)
    (h : latch M E d H s w D α β v = 0) (hk : k < s) :
    (D^(s-k)).map C ∣ mark v α β k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    refine fast_drop hf ?_ (fun j hj => ih j hj (hj.trans hk))
    intro j hj
    by_cases hu : j ≤ H+(M-k)*w
    · apply full_mod (pow_ne_zero _ hn)
      intro i hi
      rw [natDegree_pow] at hi
      have hm : j-k*w < H+(M-k)*w+1-k*w := by omega
      have he := congrFun (congrFun (congrFun h ⟨k,hk⟩) ⟨j-k*w,hm⟩) ⟨i,hi⟩
      change ((modByMonicHom (normalize (D^(s-k))) _).coeff i = 0) at he
      simp only [Nat.sub_add_cancel hj] at he
      exact he
    have hl := narrow_iff.mp (rim_small (k:=k) v ha hb)
    rw [coeff_eq_zero_of_natDegree_lt (hl.trans_lt (not_le.mp hu))]
    exact dvd_zero _
variable {L f : F[X]} {z : F}
theorem latch_contact (hn : D ≠ 0) (ha : narrow α w) (hb : narrow β w)
    (hf : Fast D α β w) (h : latch M E d H s w D α β v = 0)
    (hl : L ∣ D)
    (hc : IsCoprime L (α.map (evalRingHom z)))
    (ht : L ∣ α.map (evalRingHom z)*f - β.map (evalRingHom z)) :
    L^s ∣ (specialize (relation v) z).eval f := by
  apply (show IsCoprime (L^s) (α.map (evalRingHom z)^M) from hc.pow).dvd_of_dvd_mul_left
  rw [← bend_eval]
  apply contact ht
  intro i hi
  have hv := read_latch hn ha hb hf h hi
  have hu := _root_.map_dvd (mapRingHom (evalRingHom z)) hv
  rw [coe_mapRingHom,fixed_desc,mark] at hu
  rw [specialize,← coe_mapRingHom,← map_taylor,coeff_map]
  exact (pow_dvd_pow_of_dvd hl _).trans hu
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
theorem toll_formula (M b H s p : ℕ) :
    toll M H b s p =
    (∑ i : Fin s, (s-i.val))*b*(H+1)+(∑ i : Fin s,(s-i.val)*(M-i.val))*b*p := by
  rw [toll,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring
theorem supply_floor {M c : ℕ} (hf : (∑ i : Fin (M+1), i.val) = c) (E d H : ℕ) :
    (M+1)*E*(H+1) ≤ supply M E d H+c*d*(H+1) := by
  have he (i : ℕ) : E ≤ E-i*d+i*d := by omega
  have hq : (M+1)*E ≤ ∑ i : Fin (M+1), (E-i.val*d+i.val*d) := by
    rw [← smul_eq_mul]
    simpa only [sum_const,card_univ,Fintype.card_fin] using
      (Finset.sum_le_sum (s:=univ) (f:=fun _ : Fin (M+1) => E)
        (g:=fun i : Fin (M+1) => E-i.val*d+i.val*d) (fun i _ => he i))
  rw [sum_add_distrib,← Finset.sum_mul,hf] at hq
  rw [supply,← Finset.sum_mul,← add_mul]
  exact Nat.mul_le_mul_right _ hq
end Koala73.Polar
end
end
end GroupLegacyPart209

section GroupLegacyPart210
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open Koala73.Square
variable {F : Type*} [Field F] {m n E M b s d H k w : ℕ}
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable {w' A a p e : ℕ} {S t : Finset F} {U : F[X]} {g : F → F[X]}
variable {D : F[X]} {α β : Polynomial (Polynomial F)} {v : Source F M E d H}
def fastSpace (M E d H n m b s w a w' : ℕ) := toll M H n m 0 +
  (feeFast M H b s w + feeFast M H a s w') < supply M E d H
variable {P Q : Post F}
def Post.exam (P : Post F) (M E d H s w : ℕ) :=
  latch M E d H s w P.D P.α P.β
theorem kernel_fast (h : fastSpace M E d H S.card m P.D.natDegree s w Q.D.natDegree w') (U : F[X]) :
    ∃ v : Source F M E d H, v ≠ 0 ∧ slots S U M E d H m v = 0 ∧
      P.exam M E d H s w v = 0 ∧ Q.exam M E d H s w' v = 0 := by
  let φ := (slots S U M E d H m).prod
    ((P.exam M E d H s w).prod (Q.exam M E d H s w'))
  have hlt := LinearMap.ker_ne_bot_of_finrank_lt (f:=φ) (by
    rw [finrank_prod,finrank_prod,source_dim,target_dim,pocket_dim,pocket_dim,nodes_deg]
    exact h)
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hlt
  refine ⟨v,hne,?_⟩
  change (slots S U M E d H m v,(P.exam M E d H s w v,Q.exam M E d H s w' v)) = 0 at hv
  rwa [Prod.mk_eq_zero,Prod.mk_eq_zero] at hv
theorem Works.prove_fast {v : Source F M E d H} {z : F}
    (hp : Works P w S t g) (hf : Fast P.D P.α P.β w) (h : P.exam M E d H s w v = 0) (hz : z ∈ t) :
    P.D^s ∣ (specialize (relation v) z).eval (g z) :=
  latch_contact hp.nonzero hp.first hp.second hf h dvd_rfl (hp.clean z hz) (hp.residue z hz)
theorem forces_fast {v : Source F M E d H} {z : F} {T : Finset F}
    (hp : Works P w S t g) (hq : Works Q w' S t g) (hc : IsCoprime P.D Q.D)
    (hf : Fast P.D P.α P.β w) (hfa : Fast Q.D Q.α Q.β w')
    (hz : z ∈ t) (hT : T ⊆ S) (hu : ∀ x ∈ T, (g z).eval x = U.eval x)
    (h₁ : slots S U M E d H m v = 0)
    (h₂ : P.exam M E d H s w v = 0) (h₃ : Q.exam M E d H s w' v = 0) :
    (nodes T)^m*(P.D^s*Q.D^s) ∣ (specialize (relation v) z).eval (g z) := by
  have hd : nodes T ∣ nodes S := prod_dvd_prod_of_subset _ _ _ hT
  have hb : IsCoprime (nodes T) P.D := hp.free.symm.of_isCoprime_of_dvd_left hd
  have ha : IsCoprime (nodes T) Q.D := hq.free.symm.of_isCoprime_of_dvd_left hd
  exact (hb.pow.mul_right ha.pow).mul_dvd (all_hits hT hu h₁ z)
    (hc.pow.mul_dvd (hp.prove_fast hf h₂ hz) (hq.prove_fast hfa h₃ hz))
theorem generate_fast (ht : Instance S U g t A d) (hp : Works P w S t g)
    (hq : Works Q w' S t g) (hc : IsCoprime P.D Q.D)
    (hF : Fast P.D P.α P.β w) (hG : Fast Q.D Q.α Q.β w')
    (h : fastSpace M E d H S.card m P.D.natDegree s w Q.D.natDegree w')
    (he : E ≤ m*A+(s*P.D.natDegree+s*Q.D.natDegree)) (he' : 0 < E) :
    ∃ q : Aj, q ≠ 0 ∧ q.natDegree ≤ M ∧ Fit q E d ∧
      (∀ i, narrow (q.coeff i) H) ∧ Rooted q t g := by
  obtain ⟨v,hv,h₁,h₂,h₃⟩ := kernel_fast h U
  obtain ⟨hM,hf,hh⟩ := relation_small (v:=v)
  refine ⟨relation v,relation_ne hv,hM,fun i hi =>
    (hf i hi).trans (Nat.sub_le _ _),hh,?_⟩
  intro z hz
  obtain ⟨T,hs,hA,hu⟩ := ht.rich z hz
  have hd := forces_fast hp hq hc hF hG hz hs hu h₁ h₂ h₃
  have hw : Fit (specialize (relation v) z) (E-1) d := hf.mapping (evalRingHom z)
  have hj := hw.eval_le (ht.deg z hz)
  by_contra hn
  have hk := (natDegree_le_of_dvd hd hn).trans hj
  rw [natDegree_mul (pow_ne_zero _ (nodes_ne T))
      (mul_ne_zero (pow_ne_zero _ hp.nonzero) (pow_ne_zero _ hq.nonzero)),
    natDegree_mul (pow_ne_zero _ hp.nonzero) (pow_ne_zero _ hq.nonzero),
    natDegree_pow,nodes_deg,natDegree_pow,natDegree_pow] at hk
  have := Nat.mul_le_mul_left m hA
  omega
structure FastProfile (p N L n b A d m s M E H e : ℕ) : Prop where
  available : fastSpace M E d H n m b s 1 b p
  adequate : E ≤ m*A+(s*b+s*b)
  live : 0 < E
  degree : M < p
  expression : M*(n+E)+M*E ≤ e
  char : e < p
  field : e*(2*M) < N
  sites : n + 4*M*E + L*E < N
  tight : priceTag M e (A-d)*H + M*(A-d) < L*(A-d)
theorem fast_impossible [Fintype F] [CharP F p] [Fact p.Prime]
    (ht : Instance S U g t A d) (hp : Works P 1 S t g)
    (hq : Works Q p S t g) (hc : IsCoprime P.D Q.D)
    (hF : Fast P.D P.α P.β 1) (hG : Fast Q.D Q.α Q.β p)
    (hh : Q.D.natDegree = P.D.natDegree)
    (h : FastProfile p (Fintype.card F) t.card S.card P.D.natDegree A d m s M E H e) : False := by
  have hcap : Cap F p M S.card E e :=
    ⟨h.degree,h.expression,h.char,h.field⟩
  obtain ⟨q,hn,hm,hf,hz,hr⟩ := generate_fast (m:=m) (s:=s) (M:=M) (E:=E) (H:=H) ht hp hq hc hF hG
    (by rw [hh]; exact h.available) (by rw [hh]; exact h.adequate) h.live
  exact h.tight.not_ge (surface_bound hcap le_rfl ht hr hn hm hf hz h.sites)
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
theorem fast_formula {M b H w : ℕ} (h : M*w ≤ H) :
    feeFast M H b M w+(∑ i : Fin M, (M-i.val)*i.val)*b*w=toll M H b M w := by
  rw [feeFast,toll,Finset.sum_mul,Finset.sum_mul,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have h₁ := (Nat.mul_le_mul_right w i.isLt.le).trans h
  have he : i.val*w*((M-i.val)*b)=(M-i.val)*i.val*b*w := by ring
  rw [← he,← add_mul,Nat.sub_add_cancel (by omega)]
theorem fast_exact {M b H w c r t : ℕ} (h : M*w ≤ H)
    (hc : (∑ i : Fin M, (M-i.val)) = c)
    (hr : (∑ i : Fin M, (M-i.val)*(M-i.val)) = r + t)
    (ht : (∑ i : Fin M, (M-i.val)*i.val) = t) :
    feeFast M H b M w = c*b*(H+1)+r*b*w := by
  have he := fast_formula (b:=b) h
  rw [ht,toll_formula,hc,hr,add_mul,add_mul,← add_assoc] at he
  exact add_right_cancel he
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
namespace Pocket19
def fieldSize73 := (2130706433 : ℕ)^6
def listSize73 := 132973481616967378
def limitX (b : ℕ) := 13*176547+38*b
def limitR (b : ℕ) := 19*(262144+limitX b)+19*limitX b
theorem toll_c (n H : ℕ) : toll 19 H n 13 0 = 91*n*(H+1) := by
  rw [toll_formula,mul_zero,add_zero,show (∑ i : Fin 13, (13-i.val)) = 91 by decide +kernel]
theorem toll_p (b H p : ℕ) (h : 19*p ≤ H) : feeFast 19 H b 19 p = 190*b*(H+1)+1330*b*p := by
  exact fast_exact (t:=1140) h (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem supply_lower (E d H : ℕ) :
    20*E*(H+1) ≤ supply 19 E d H+190*d*(H+1) :=
  supply_floor (M:=19) (by decide +kernel) E d H
theorem room_enough (b a H : ℕ)
    (hh : 19*2130706433 ≤ H)
    (hc : 91*262144*(H+1)+(190*b*(H+1)+1330*b*1+
       (190*b*(H+1)+1330*b*2130706433))+190*(131071+b-a)*(H+1)<20*limitX b*(H+1)) :
    fastSpace 19 (limitX b) (131071+b-a) H 262144 13 b 19 1 b 2130706433 := by
  rw [fastSpace,toll_c,toll_p b H 1 (by omega),toll_p b H _ hh]
  exact Nat.add_lt_add_iff_right.mp (hc.trans_le (supply_lower ..))
def Covers (b a H : ℕ) :=
    FastProfile 2130706433 fieldSize73 listSize73 262144 b 176547
      (131071+b-a) 13 19 19 (limitX b) H (limitR b)
theorem range_checks {b a : ℕ} (hl : 15542 ≤ b+a) (hu : b ≤ 21100) (ha : a ≤ b+3464) :
    ∃ H, Covers b a H := by
  by_cases h15581 : b ≤ 15581
  · refine ⟨455908891769,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,le_rfl,?_,?_,?_,?_⟩ <;>
      simp only [fieldSize73,listSize73,limitX,limitR,priceTag] <;> omega
  by_cases h17144 : b ≤ 17144
  · refine ⟨423746118079,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,le_rfl,?_,?_,?_,?_⟩ <;>
      simp only [fieldSize73,listSize73,limitX,limitR,priceTag] <;> omega
  refine ⟨121109386425,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,le_rfl,?_,?_,?_,?_⟩ <;>
    simp only [fieldSize73,listSize73,limitX,limitR,priceTag] <;> omega
end Pocket19
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {w y c : K} {B V : Polynomial K} {r : I → K} {F : Decoders}
namespace Chord
variable (h : Chord r g t B V F a w)
open Koala73.Polar
def arena := Finset.univ.image (P1.node : I → K)
theorem size_arena : arena.card = 262144 := by
  rw [arena,card_image_of_injective _ P1.node.injective,card_univ]
  exact IRSProfile.card_index
theorem clear_arena (hi : NoSites B) : ∀ x ∈ arena, B.eval x ≠ 0 := by
  intro x hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  exact hi j
def primary (B V : Polynomial K) (F : Decoders) (w : K) :=
  post 1 B V (F 0) (F 1 - F 0) w
def secondary (B V : Polynomial K) (F : Decoders) (w : K) :=
  post p (turn B) (turn V) (turn (F 0)) (turn (F 1 - F 0)) (σ w)
theorem turnC (x : K) : turn (Polynomial.C x) = Polynomial.C (σ x) :=
  Polynomial.map_C σ
include h
theorem packets (hs : s ⊆ t) : ∃ u : Polynomial K,
    Instance arena u g s 176547 (131071+B.natDegree) := by
  let u := Lagrange.interpolate univ (P1.node : I → K) r
  refine ⟨u,h.inj.mono hs,fun z hz => (h.degree z (hs hz)).trans (Nat.sub_le _ _),?_⟩
  intro z hz
  let T := marks r (g z)
  refine ⟨T.image (P1.node : I → K),image_mono _ (subset_univ T),?_,?_⟩
  · rw [card_image_of_injective _ P1.node.injective]
    exact h.mass z (hs hz)
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact (mem_filter.mp hj).2.trans
    (Lagrange.eval_interpolate_at_node r P1.node.injective.injOn (mem_univ _)).symm
theorem primary_works (hs : s ⊆ t) : Works (primary B V F w) 1 arena s g := by
  apply post_works (W:=F) h.nonzero (clear_arena h.sites)
  · intro z
    rw [pow_one]
    exact h.affine z
  · exact fun z hz => h.clean z (hs hz)
  intro z hz
  rw [pow_one]
  exact h.residue z (hs hz)
theorem secondary_works (hs : s ⊆ t) : Works (secondary B V F w) p arena s g := by
  have hn : turn B ≠ 0 := (Polynomial.map_ne_zero_iff σ.injective).mpr h.nonzero
  have hi : NoSites (turn B) := by
    intro j
    rw [eval_turn]
    exact (map_ne_zero_iff _ σ.injective).mpr (h.sites j)
  apply post_works (W:=fun z => turn (F z)) hn (clear_arena hi)
  · intro z
    rw [h.affine z,map_add,map_mul,turnC]
    rfl
  · exact fun z hz => (h.clean z (hs hz)).map turn
  intro z hz
  have hu := map_dvd turn (h.residue z (hs hz))
  rw [map_add,map_mul,map_mul,turnC,map_sub,h.fixed z (hs hz)] at hu
  exact hu
end Chord
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {w y c : K} {B V : Polynomial K} {r : I → K} {F : Decoders}
namespace Chord
variable (h : Chord r g t B V F a w)
open Koala73.Polar
include h
theorem sharp_packets (hs : s ⊆ t) : ∃ u : Polynomial K,
    Instance arena u g s 176547 (131071+B.natDegree-a) := by
  obtain ⟨u,hu⟩ := h.packets hs
  exact ⟨u,hu.diff,fun z hz => h.degree z (hs hz),hu.rich⟩
theorem primary_fast : Fast B (primary B V F w).α (primary B V F w).β 1 := by
  apply fast_wire Nat.one_pos h.slope
  rw [← h.affine w]
  exact h.clean w h.anchor
theorem secondary_fast : Fast (turn B) (secondary B V F w).α (secondary B V F w).β p := by
  apply fast_wire (show 0 < p by decide) (h.slope.map turn)
  have hu := (h.clean w h.anchor).map turn
  rw [h.affine w,map_add,map_mul,turnC] at hu
  exact hu
theorem pocket_limit : B.natDegree + a ≤ 15541 := by
  by_contra! hb
  obtain ⟨H,hc⟩ := Pocket19.range_checks hb h.cap h.price
  obtain ⟨u,hu,he⟩ := Finset.exists_subset_card_eq h.large
  obtain ⟨U,ht⟩ := h.sharp_packets hu
  have hv : Fintype.card K = fieldSize73 := Sol1.C64.native_field_card
  have hm : (secondary B V F w).D.natDegree = (primary B V F w).D.natDegree :=
    turn_degree _
  have hq : FastProfile p (Fintype.card K) u.card arena.card
      (primary B V F w).D.natDegree 176547 (131071+B.natDegree-a) 13 19 19
      (Pocket19.limitX B.natDegree) H (Pocket19.limitR B.natDegree) := by
    rw [size_arena,hv,he]
    exact hc
  exact fast_impossible ht (h.primary_works hu) (h.secondary_works hu) h.sep h.primary_fast h.secondary_fast hm hq
end Chord
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
abbrev J := Fin 3
abbrev Space (E : Type) [CommRing E] := MvPolynomial J E
abbrev Series := Space (Polynomial K)
abbrev Forms := Space Generic
abbrev gen := MvPolynomial.map (σ := J) toGeneric
def jet (g : Decoders) (z : K) (j : J) := Polynomial.hasseDeriv j.val (g z)
def atJet (g : Decoders) (z : K) := toGeneric ∘ jet g z
theorem jet0 (g : Decoders) (z : K) : jet g z 0 = g z := by
  change Polynomial.hasseDeriv 0 _ = _
  simp
theorem to_curve (g : Decoders) (z : K) (p : Series) :
    eval (atJet g z) (gen p) = toGeneric (eval (jet g z) p) := by
  rw [atJet,gen,eval_map,eval₂_comp]
def wt : J → ℕ := ![77,242,484]
def group (j : J) : Fin 2 := if j = 0 then 0 else 1
def cost (k : Fin 2) : J → ℕ := fun j => wt j * colour group k j
def Bound {E : Type} [CommRing E] (n : ℕ) (p : Space E) : Prop :=
  ∀ k : Fin 2, WeightCap (cost k) n p
end Koala73.Slices.Orbit.Sail
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Koala73.Slices.Orbit.Sail
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
attribute [local irreducible] source
theorem injective (h : Packet r g t a) : Set.InjOn (atJet g) (t : Set K) := by
  intro x hx y hy he
  have hv : toGeneric (jet g x 0) = toGeneric (jet g y 0) := congrFun he 0
  rw [jet0,jet0] at hv
  exact h.inj hx hy (injGeneric hv)
theorem wpos (i : J) : 0 < wt i := by fin_cases i <;> decide
theorem wsz (i : J) : wt i ≤ 484 := by fin_cases i <;> decide
theorem wchar (i : J) : (wt i : Generic) ≠ 0 := by
  have hk : (wt i : K) ≠ 0 := fun hz => Nat.not_dvd_of_pos_of_lt (wpos i)
    ((wsz i).trans_lt (by decide : 484 < 2130706433))
    ((CharP.cast_eq_zero_iff K 2130706433 _).mp hz)
  simpa using (map_ne_zero_iff (toGeneric.comp Polynomial.C)
    (toGeneric.comp Polynomial.C).injective).mpr hk
end Koala73.Slices.Orbit.Sail
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
abbrev At := J → Generic
abbrev Seg := Blocks group
abbrev ProductRing := MvPolynomial Seg Generic
abbrev budget : ℕ := 247900 * 18634
def rateD (j : ℕ) := if j = 3 then 18636 else budget
theorem min_rate (j : ℕ) : 18636 ≤ rateD j := by
  rw [rateD];split <;> decide
theorem axis_size : Nat.card J = 3 := by simp [J]
theorem bill : GraphBill group 3 := by
  intro n
  let b : Fin 2 → ℕ := fun i => if i=0 then 1 else 2
  have he : (∏ i, (n + Fintype.card (Block group i)).choose (Fintype.card (Block group i))) =
      ∏ i, (n + b i).choose (b i) := by
    apply prod_congr rfl
    intro i _
    have h : Fintype.card (Block group i) = b i := by fin_cases i <;> decide +kernel
    rw [h]
  rw [axis_size]
  refine le_trans (le_of_eq ?_) (show (∏ i, (n + b i).choose (b i)) ≤ _ from ?_)
  · convert he using 1
    simp only [←Nat.card_eq_fintype_card]
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
  norm_num [b]
  have ht := Nat.add_one_mul_choose_eq (n+2) 2
  rw [show n+3=n+2+1 by omega,mul_comm 3]
  exact (Nat.mul_le_mul_right _ (show n+1 ≤ n+2+1 by omega)).trans_eq ht
theorem lift_cost {p : Forms} (h : Bound n p) (c : At) :
    ∃ Q : ProductRing, Q.totalDegree ≤ n ∧ seg group Q = pull wt c p := by
  exact seg_lift (b := group) (fun i => WeightCap.power (h i) c)
structure Grid (g : Decoders) (t : Finset K) (L : ℕ) where
  c : At
  T : Finset At
  P : Ideal ProductRing
  dense : Concentrated L (T.image (segPoint group)) P
  projected : ∀ x ∈ T, ∃ z ∈ t, project wt c x = atJet g z
theorem price (h : Packet r g t a) :
    allowance rateD (Nat.card J) * 3 < t.card * ∏ i, wt i := by
  rw [axis_size]
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right _ h.large)
  rw [show (∏ i : J, wt i) = 77*242*484 by norm_num [wt,Fin.prod_univ_succ,J]]
  decide +kernel
end Koala73.Slices.Orbit.Sail
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
theorem Grid.lower_dimension (V : Grid g t (18636)) {p : Forms}
    (hne : p ≠ 0) (hp : Bound 18634 p) (hz : ∀ z ∈ t, eval (atJet g z) p = 0) :
    dim V.P ≤ 2 := by
  obtain ⟨Q,hQ,heq⟩ := lift_cost hp V.c
  have hc : 1 < ((18636 : ℕ) : ℚ) := by exact_mod_cast (show 1 < 18636 by omega)
  have hd : (Fintype.card (Fin 2) : ℚ) < ((18636 : ℕ) : ℚ) := by
    rw [Fintype.card_fin]; exact_mod_cast (show 2 < 18636 by omega)
  have hm : Q ∈ V.P := by
    refine V.dense.impose (by linarith) (by decide : 0 < 1) ?_ ?_
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
      obtain ⟨z,hz',hproj⟩ := V.projected y hy
      rw [thick_one,aeval_eq_eval,seg_eval,heq,eval_pull,hproj,hz z hz']
    · rw [Nat.cast_one,mul_one]
      exact_mod_cast (hQ.trans_lt (show 18634 < 18636 by omega))
  have hP : (graph group Generic).IsPrime := RingHom.ker_isPrime _
  have hn : Q ∉ graph group Generic := by
    rw [graph,RingHom.mem_ker,heq]
    exact (map_ne_zero_iff _ (pull_injective _ wpos _)).mpr hne
  have hu := (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
    hP (f := Q) hn le_rfl).1
  have hr : dim V.P ≤ dim (graph group Generic ⊔ Ideal.span {Q}) :=
    natDegree_affineHilbertPolynomial_le_of_le
      (sup_le (V.dense.graph_le hc hd) ((Ideal.span_singleton_le_iff_mem _).mpr hm))
  exact (hr.trans hu).trans_eq (congrArg (· - 1) ((graph_dim _).trans axis_size))
abbrev Cloud (g : Decoders) (t : Finset K) := Grid g t budget
theorem choose (h : Packet r g t a) {p : Forms}
    (hne : p ≠ 0) (hp : Bound 18634 p) (hz : ∀ z ∈ t, eval (atJet g z) p = 0) :
    Nonempty (Cloud g t) := by
  have hcard := price h
  rw [← Finset.card_image_of_injOn (injective h)] at hcard
  obtain ⟨c,T,hT,hproj⟩ := full_fibres wpos wchar (t.image (atJet g))
  rw [← hT] at hcard
  let R' := rateD
  let y : ℕ → ℚ := fun i => (allowance R' i : ℚ)
  have hpos (i : ℕ) : 0 < y i := by
    unfold y
    exact_mod_cast (allowance_pos R' (fun j => lt_of_lt_of_le (by decide) (min_rate j)) i)
  obtain ⟨P,hcl,hu⟩ := bill.choose (T := T) (p := y) (by simp [y,allowance]) hpos
    (by unfold y; exact_mod_cast hcard)
  have hv : Concentrated (R' (dim P)) (T.image (segPoint group)) P := by
    refine ⟨y,hpos,?_,hcl⟩
    change (allowance R' (dim P - 1) : ℚ) * R' (dim P) ≤ allowance R' (dim P)
    suffices hh : allowance R' (dim P - 1) * R' (dim P) = allowance R' (dim P) by
      exact_mod_cast hh.le
    conv => rhs; rw [← Nat.sub_add_cancel hcl.positive,allowance,Nat.sub_add_cancel hcl.positive]
  have hm : ∀ x ∈ T, ∃ z ∈ t, project wt c x = atJet g z := by
    intro x hx
    obtain ⟨z,hz,hv⟩ := mem_image.mp (hproj x hx)
    exact ⟨z,hz,hv.symm⟩
  by_cases hd : dim P = 3
  · have hr : R' (dim P) = 18636 := by simp [R',rateD,hd]
    rw [hr] at hv
    let V : Grid g t (18636) := ⟨c,T,P,hv,hm⟩
    have hh : dim P ≤ 2 := V.lower_dimension hne hp hz
    omega
  · have hr : R' (dim P) = budget := by simp [R',rateD,hd]
    rw [hr] at hv
    exact ⟨⟨c,T,P,hv,hm⟩⟩
theorem Bound.mapped {p : Series} (hp : Bound n p) (φ : Polynomial K →+* Generic) :
    Bound n (MvPolynomial.map φ p) := fun k => (hp k).mapped _
theorem sample (h : Packet r g t a) {p : Series} (hn : p ≠ 0) (hc : Bound 18634 p)
    (hv : ∀ z ∈ t, eval (jet g z) p = 0) : Nonempty (Cloud g t) := by
  refine choose h ((map_ne_zero_iff _ (MvPolynomial.map_injective _ injGeneric)).mpr hn)
    (hc.mapped toGeneric) (fun z hz => ?_)
  rw [to_curve,hv z hz,map_zero]
end Koala73.Slices.Orbit.Sail
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
namespace Grid
variable (V : Cloud g t)
abbrev population := V.T.image (segPoint group)
abbrev sample := sites V.population V.P
def labels : Finset K := t.filter fun z =>
  ∃ x, segPoint group x ∈ V.sample ∧ project wt V.c x = atJet g z
theorem sub : V.labels ⊆ t := filter_subset _ _
theorem labelled (y : Seg → Generic) (hy : y ∈ V.sample) :
    ∃ z ∈ V.labels, ∃ x, y = segPoint group x ∧ project wt V.c x = atJet g z := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp hy).1
  obtain ⟨z,hz,hp⟩ := V.projected x hx
  exact ⟨z,mem_filter.mpr ⟨hz,x,hy,hp⟩,x,rfl,hp⟩
set_option linter.unusedSectionVars false in
include V in
theorem large : (Fintype.card (Fin 2) : ℚ) < budget := by
  rw [Fintype.card_fin]
  exact_mod_cast (show 2 < budget by decide)
set_option linter.unusedSectionVars false in
include V in
theorem one_lt : 1 < (budget : ℚ) := by
  exact_mod_cast (show 1 < budget by decide)
set_option linter.unusedSectionVars false in
include V in
theorem pay_pos : 0 < (budget : ℚ) := by linarith [V.one_lt]
def floor : Ideal (Forms) := V.P.comap (lineLift group)
def locus : Ideal (Forms) := downstairs wt V.c V.floor
theorem prime : V.locus.IsPrime := prime_down (V.dense.prime.comap _)
variable {p : Forms}
theorem on {z : K} (hp : p ∈ V.locus) (hz : z ∈ V.labels) :
    eval (atJet g z) p = 0 := by
  obtain ⟨x,hx,he⟩ := (mem_filter.mp hz).2
  have hv := (mem_filter.mp hx).2 _ (show lineLift group (pull wt V.c p) ∈ V.P from hp)
  rwa [aeval_eq_eval,seg_back,eval_pull,he] at hv
theorem identity (h : Bound n p) (he : n < budget) (hv : ∀ z ∈ V.labels, eval (atJet g z) p = 0) : p ∈ V.locus := by
  obtain ⟨Q,hQ,hq⟩ := lift_cost h V.c
  have hm : Q ∈ V.P := by
    refine V.dense.impose V.pay_pos (by decide : 0 < 1) ?_ ?_
    · intro y hy
      obtain ⟨z,hz,x,rfl,hx⟩ := V.labelled y hy
      rw [thick_one,aeval_eq_eval,seg_eval,hq,eval_pull,hx,hv z hz]
    · rw [Nat.cast_one,mul_one]; exact_mod_cast hQ.trans_lt he
  have hm' := V.dense.graph_mod V.one_lt V.large Q
  rw [hq] at hm'
  change lineLift group (pull wt V.c p) ∈ V.P
  simpa only [sub_sub_cancel] using V.P.sub_mem hm hm'
end Grid
end Koala73.Slices.Orbit.Sail
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {V : Cloud g t} {i : J} {p : Series}
structure Regular (V : Cloud g t) (i : J) (p : Series) : Prop where
  zero : gen p ∈ V.locus
  cap : Bound 18634 p
  last : ∀ j ∈ p.vars, j.val ≤ i.val
  diff : gen (pderiv i p) ∉ V.locus
theorem low_total {q : Forms} (hp : Bound 18634 q) : q.totalDegree ≤ 37268 := by
  apply Finset.sup_le
  intro e he
  have h₀ := hp 0 e he
  have h₁ := hp 1 e he
  change Finsupp.degree e ≤ 37268
  rw [Finsupp.degree_eq_weight_one]
  refine le_trans ?_ (Nat.add_le_add h₀ h₁)
  rw [Finsupp.weight_eq_sum,Finsupp.weight_eq_sum,Finsupp.weight_eq_sum,←sum_add_distrib]
  apply sum_le_sum
  intro j _
  simp only [smul_eq_mul,← mul_add]
  apply Nat.mul_le_mul_left
  have hh := wpos j
  unfold cost colour
  rcases show group j = 0 ∨ group j = 1 from by omega with h | h <;> simp [h] <;> omega
theorem reduce (V : Cloud g t) (hn : gen p ≠ 0) (hv : gen p ∈ V.locus)
    (hp : Bound 18634 p) (m : ℕ) (hm : (gen p).totalDegree ≤ m) :
    ∃ i q, Regular V i q := by
  induction m using Nat.strong_induction_on generalizing p with
  | ind m ih =>
    have hu : (gen p).vars.Nonempty := by
      by_contra hx
      have he := vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp hx)
      have hc : (gen p).coeff 0 ≠ 0 := fun hz => hn (by rw [he,hz,map_zero])
      have hunit : IsUnit (gen p) := he.symm ▸ (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C
      exact V.prime.ne_top (Ideal.eq_top_of_isUnit_mem V.locus hv hunit)
    let i := (gen p).vars.max' hu
    have hi : i ∈ (gen p).vars := max'_mem _ _
    let q := pderiv i p
    by_cases hq : gen q ∈ V.locus
    · have hd : (gen p).totalDegree < 2130706433 := (low_total (hp.mapped toGeneric)).trans_lt (by decide : 37268 < 2130706433)
      have he : gen q = pderiv i (gen p) := by rw [gen,←pderiv_map]
      have ha := active_partial hd hi
      have hb := partial_degree _ ha
      exact ih (gen q).totalDegree (by rw [he]; omega) (by rwa [he]) hq
        (fun k => ((hp k).pd _).mono (Nat.sub_le ..)) le_rfl
    refine ⟨i,p,hv,hp,fun j hj => ?_,hq⟩
    have hh : j ∈ (gen p).vars := by rwa [gen,vars_map_of_injective _ injGeneric]
    exact show j ≤ i from le_max' _ _ hh
end Koala73.Slices.Orbit.Sail
end
end
end GroupLegacyPart210

section GroupLegacyPart211
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {V : Cloud g t} {i : J} {p : Series}
def curve (i : J) (g : Decoders) (z : K) (j : J) := if j.val ≤ i.val then jet g z j else 0
def stride (i j : J) : Series :=
  if h : j.val < i.val then
    C ((j.val + 1 : ℕ) : Polynomial K) * MvPolynomial.X (⟨j.val+1,by unfold J at *;omega⟩ : J)
  else 0
theorem stride_zero (i : J) : stride i i = 0 := by simp [stride]
theorem stride_eval (i : J) (g : Decoders) (z : K) (j : J) (ht : j ≠ i) :
    eval (curve i g z) (stride i j) = Polynomial.derivative (curve i g z j) := by
  by_cases he : j.val < i.val
  · simp only [stride,he,dite_true,map_mul,eval_C,eval_X,curve,jet,
      show j.val+1 ≤ i.val by omega,he.le,ite_true]
    have hg := DFunLike.congr_fun (Polynomial.hasseDeriv_comp 1 j.val) (g z)
    rw [Polynomial.hasseDeriv_one,add_comm 1,Nat.choose_one_right] at hg
    rw [LinearMap.comp_apply,LinearMap.smul_apply,nsmul_eq_mul] at hg
    exact hg.symm
  have hh : ¬ j.val ≤ i.val := fun hu => ht (Fin.ext (Nat.le_antisymm hu (by omega)))
  simp [stride,he,curve,hh]
theorem curve_eq {q : Series} (h : ∀ j ∈ q.vars, j.val ≤ i.val)
    (g : Decoders) (z : K) : eval (curve i g z) q = eval (jet g z) q := by
  refine hom_congr_vars ?_ ?_ rfl
  · apply RingHom.ext; intro r; simp
  intro j hj _
  simp [curve,h j hj]
theorem curve_zero (h : Regular V i p) (hz : z ∈ V.labels) : eval (curve i g z) p = 0 := by
  rw [curve_eq h.last]
  have hv := V.on h.zero hz
  rw [to_curve] at hv
  exact (map_eq_zero_iff _ injGeneric).mp hv
theorem stride_cost (k : Fin 2) (i j : J) : WeightCap (cost k) (cost k j + cost k i) (stride i j) := by
  rw [stride]
  split
  · refine ((WeightCap.var _).scal _).mono ?_
    rename_i he
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      first | exact absurd he (by decide) | norm_num [cost,wt,group,colour,Fin.ext_iff]
  exact WeightCap.zero
def drive (h : Regular V i p) (k : Fin 2) : Motion (cost k) 18634 K where
  base := pderiv i p
  drift := 0
  vector := Motion.topStep i (stride i) p
  low := ((h.cap k).pd i).mono (Nat.sub_le ..)
  low' := WeightCap.zero
  steps := by
    intro j
    rw [Motion.topStep]
    split
    next he =>
      subst j
      have ha : WeightCap (cost k) (18634 + cost k i) (along (stride i) p) := by
        apply (((h.cap k).via (dotC_support p)).mono (Nat.le_add_right ..)).add
        exact WeightCap.sum fun q _ => (h.cap k).pd_mul q (stride_cost k i q)
      exact ha.neg.mono (add_comm ..).le
    · have hw : cost k i ≤ 484 := by
        unfold cost colour
        split <;> simp [wsz]
      exact ((stride_cost k i j).mul ((h.cap k).pd i)).mono (by omega)
end Koala73.Slices.Orbit.Sail
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {V : Cloud g t} {i : J} {p : Series}
open Motion
theorem square_path (h : Regular V i p) (ht : z ∈ V.labels) :
    (drive h 0).square.Path (curve i g z) := by
  let x := curve i g z
  let v := stride i
  have hi : v i = 0 := stride_zero i
  have hs : ∀ j, j ≠ i → eval x (v j) = Polynomial.derivative (x j) := stride_eval i g z
  have hz : eval x p = 0 := curve_zero h ht
  apply on_square
  intro j
  change eval x (topStep i v p j) = eval x (pderiv i p) * _
  rw [topStep]
  split
  next hu =>
    subst j
    let u := fun t => (C (Polynomial.derivative (x t)) : Series)
    have he := along_eval u x (by simp [u]) p
    rw [hz,map_zero,along,map_add,map_sum] at he
    rw [map_neg,along,map_add,map_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at he ⊢
    have hsum : (∑ j ∈ univ.erase i, eval x (pderiv j p * v j)) =
        ∑ j ∈ univ.erase i, eval x (pderiv j p * u j) := by
      refine sum_congr rfl fun j hj => ?_
      rw [map_mul,map_mul,hs _ (mem_erase.mp hj).1]
      simp [u]
    rw [hi,mul_zero,map_zero,zero_add,hsum]
    rw [map_mul,show eval x (u i) = Polynomial.derivative (x i) by simp [u]] at he
    linear_combination -he
  next hn => rw [map_mul,hs _ hn,mul_comm]
def clamp (i : J) : Forms →ₐ[Generic] Forms :=
  aeval fun j => if j.val ≤ i.val then MvPolynomial.X j else 0
theorem clamp_price (i : J) {w : J → ℕ} {m : ℕ} {q : Forms}
    (h : WeightCap w m q) : WeightCap w m (clamp i q) := by
  refine h.substitute (clamp i).toRingHom ?_ ?_
  · intro c; change WeightCap w 0 (clamp i (C c))
    rw [clamp,aeval_C]; exact WeightCap.const _
  · intro j; change WeightCap w (w j) (clamp i (MvPolynomial.X j))
    rw [clamp,aeval_X]; split
    · exact WeightCap.var _
    · exact WeightCap.zero
theorem clamp_apply (i : J) (z : K) (f : Decoders) (q : Series) :
    eval (atJet f z) (clamp i (gen q)) = toGeneric (eval (curve i f z) q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [clamp,gen]
  | add q r hq hr => rw [map_add,map_add,map_add,hq,hr,map_add,map_add]
  | mul_X q j hq =>
    rw [map_mul,map_mul,map_mul,hq,map_mul,map_mul,eval_X,gen,map_X,clamp,aeval_X]
    have h : atJet f z j = toGeneric (jet f z j) := by rfl
    unfold curve
    split <;> simp [h]
def gate (i : J) (p : Series) := gen ((pderiv i p)^2)
def factor (i : J) (p : Series) (g : Decoders) (z : K) := eval (atJet g z) (gate i p)
theorem gate_cost (h : Regular V i p) : Bound 37268 (gate i p) :=
  fun k => ((((h.cap k).pd i).mono (Nat.sub_le ..)).pow 2).mapped toGeneric
theorem gate_active (h : Regular V i p) : gate i p ∉ V.locus := by
  intro hm
  rw [gate,map_pow,pow_two] at hm
  exact h.diff ((V.prime.mem_or_mem hm).elim id id)
theorem factor_eq (h : Regular V i p) (z : K) :
    toGeneric (eval (curve i g z) (drive h 0).square.base) = factor i p g z := by
  change toGeneric (eval (curve i g z) ((pderiv i p)^2)) = _
  rw [factor,gate,to_curve,map_pow,map_pow,map_pow,map_pow]
  have hv : ∀ j ∈ (pderiv i p).vars, j.val ≤ i.val := by
    intro j hj
    apply h.last
    rw [←vars_map_of_injective _ injGeneric] at hj ⊢
    rw [←pderiv_map] at hj
    exact partial_vars hj
  rw [curve_eq hv]
end Koala73.Slices.Orbit.Sail
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {V : Cloud g t} {i : J} {p : Series}
def traceJet (h : Regular V i p) (j : ℕ) : Series :=
  (drive h 0).square.follow (MvPolynomial.X 0) j
theorem trace_cost (h : Regular V i p) (j : ℕ) :
    Bound (18634+j*37268) (traceJet h j) :=
  by
    intro k
    have he : traceJet h j = (drive h k).square.follow (MvPolynomial.X 0) j := by
      unfold traceJet
      induction j with
      | zero => rfl
      | succ j ih => rw [Motion.follow,Motion.follow,ih];rfl
    rw [he]
    exact (drive h k).square.follow_bound (m := 18634) ((WeightCap.var 0).mono (by
      unfold cost colour;split <;> simp [wt])) j
theorem trace_value (h : Regular V i p) (j : ℕ) (hz : z ∈ V.labels) :
    toGeneric (eval (curve i g z) (traceJet h j)) =
      factor i p g z ^ j * toGeneric (Polynomial.derivative^[j] (g z)) := by
  have he : curve i g z 0 = g z := by simp [curve,jet0]
  rw [traceJet,Motion.follow_apply _ (square_path h hz),eval_X,he,map_mul,map_pow,factor_eq]
def reader (h : Regular V i p) (m j : ℕ) : Forms :=
  C (toGeneric (Polynomial.C (j.factorial : K)⁻¹)) *
    (gate i p ^ (m-j) * clamp i (gen (traceJet h j)))
theorem reader_cost (h : Regular V i p) {j : ℕ} (hj : j ≤ m) :
    Bound (18634+m*37268) (reader h m j) := by
  intro k
  have hc := (trace_cost h j k).mapped toGeneric
  refine ((((gate_cost h k).pow (m-j)).mul (clamp_price i hc)).mono ?_).scal _
  omega
theorem reader_apply (h : Regular V i p) {j : ℕ} (hj : j ≤ m)
    (hm : m < 2130706433) (hz : z ∈ V.labels) :
    eval (atJet g z) (reader h m j) =
      factor i p g z ^ m * toGeneric (Polynomial.hasseDeriv j (g z)) := by
  rw [reader,map_mul,eval_C,map_mul,map_pow,clamp_apply,trace_value h j hz,
    ←hasse_from_iterate (Early.fac7 (hj.trans_lt hm)),map_mul]
  have he := Nat.sub_add_cancel hj
  conv_rhs => lhs; rw [←he,pow_add]
  unfold factor
  ring
end Koala73.Slices.Orbit.Sail
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {V : Cloud g t} {i : J} {p : Series}
namespace Grid
variable (V : Cloud g t)
theorem dim_locus : dim V.locus = dim V.P := by
  rw [locus,down_dim _ wpos]
  let g : Forms ⧸ V.floor →ₐ[Generic] ProductRing ⧸ V.P :=
    Ideal.quotientMapₐ V.P (lineLift group) le_rfl
  have hg (p : Forms) : g (Ideal.Quotient.mk V.floor p) =
      Ideal.Quotient.mk V.P (lineLift group p) := rfl
  apply (natDegree_affineHilbertPolynomial_eq_of_finite_of_injective g _ _).symm
  · apply RingHom.Finite.of_surjective
    intro a
    obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨Ideal.Quotient.mk V.floor (seg group P),?_⟩
    exact (Ideal.Quotient.eq.mpr (V.dense.graph_mod V.one_lt V.large P)).symm
  · intro a b hab
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [hg,hg,Ideal.Quotient.eq] at hab
    rw [Ideal.Quotient.eq]
    change lineLift group (u-v) ∈ V.P
    rwa [map_sub]
end Grid
def live (V : Cloud g t) (i : J) (p : Series) :=
  V.labels.filter (fun z => factor i p g z ≠ 0)
theorem has_live (h : Regular V i p) : (live V i p).Nonempty := by
  by_contra hn
  refine gate_active h (V.identity (gate_cost h) (by decide) (fun z hz => ?_))
  by_contra he
  exact hn ⟨z,mem_filter.mpr ⟨hz,he⟩⟩
theorem varied (h : Regular V i p) (a₀ : K) :
    ∃ y ∈ live V i p, g y ≠ g a₀ := by
  by_contra! hn
  have hp (j : J) : MvPolynomial.X j - C (atJet g a₀ j) ∈ V.locus := by
    let q : Forms := MvPolynomial.X j - C (atJet g a₀ j)
    have hc : Bound 484 q := fun k =>
      ((WeightCap.var _).mono (by unfold cost colour;split <;> simp [wsz])).sub ((WeightCap.const _).mono (by decide))
    have he : gate i p * q ∈ V.locus := by
      apply V.identity (n := 37268+484) (fun k => (gate_cost h k).mul (hc k)) (by decide)
      intro y hy
      rw [map_mul]
      by_cases hf : factor i p g y = 0
      · exact mul_eq_zero_of_left hf _
      have hh := hn y (mem_filter.mpr ⟨hy,hf⟩)
      have hx : atJet g y = atJet g a₀ := by funext l;simp [atJet,jet,hh]
      unfold q
      rw [map_sub,eval_X,eval_C,hx,sub_self,mul_zero]
    exact (V.prime.mem_or_mem he).resolve_left (gate_active h)
  have hs : zeroLocus Generic V.locus ⊆ {atJet g a₀} := by
    intro x hx
    apply Set.mem_singleton_iff.mpr
    funext j
    simpa [sub_eq_zero] using hx _ (hp j)
  have he := (finite_zeroLocus_iff_natDegree_affineHilbertPolynomial_eq_zero V.locus).mp
    ((Set.finite_singleton _).subset hs)
  exact V.dense.positive.ne' (V.dim_locus.symm.trans he)
end Koala73.Slices.Orbit.Sail
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Screen
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {P : Ideal (Forms J)} {v : J → ℕ} {s : ℕ}
theorem varying [Finite J] (hp : 0 < dim P) (x : K → J → Generic) :
    ∃ i : J, ∀ y : K, MvPolynomial.X i - C (x y i) ∉ P := by
  by_contra! he
  choose f hf using he
  have hs : zeroLocus Generic P ⊆ {fun i => x (f i) i} := by
    intro y hy
    apply Set.mem_singleton_iff.mpr
    funext i
    simpa [sub_eq_zero] using hy _ (hf i)
  have he := (finite_zeroLocus_iff_natDegree_affineHilbertPolynomial_eq_zero P).mp
    ((Set.finite_singleton _).subset hs)
  exact hp.ne' he
end Koala73.Slices.Orbit.Screen
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 770000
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
variable {U : F[X]} {M A : ℕ} {f : F → F[X]}
structure ScaleCap (F : Type*) [Field F] [Fintype F] (p M n E e d : ℕ) : Prop where
  fac : M < p
  bound : 2*M*d ≤ n+2*E
  expr : M*(n+E)+M*E ≤ e+M*M*d
  characteristic : e < p
  large : e*(2*M) < Fintype.card F
theorem scale_bridge {M : ℕ} (hh : 2*M*d ≤ n+2*E)
    (he : M*(n+E)+M*E ≤ e+M*M*d) (hm : m ≤ M) :
    m*(n+E)+m*E ≤ e+m*m*d := by
  have hw : (M+m)*d ≤ n+2*E := (Nat.mul_le_mul_right _ (by omega : M+m ≤ 2*M)).trans hh
  have hz := Nat.mul_le_mul_left (M-m) hw
  zify [hm] at hz he ⊢
  linarith only [hz,he]
variable [Fintype F] [CharP F p]
theorem scale_bill (hc : ScaleCap F p M n E e d) (hn : S.card ≤ n) (hu : U.natDegree ≤ n)
    (ht : Instance S U f s A d) (hr : Rooted q s f)
    (he : q.natDegree = m) (hm : 0 < m) (hM : m ≤ M)
    (hx : Fit q E d) (hz : ∀ i, narrow (q.coeff i) H)
    (hy : resultant q (derivative q) m m ≠ 0) (hb : resultant q (fleck q) m m ≠ 0)
    (hi : Top q s f d) : s.card*(A-d) ≤ priceTag M e (A-d)*H := by
  let P := board m S U q
  let v := fun z : F => (cert q m).map (evalRingHom z) = 0
  let a := s.filter v
  let b := s.filter fun z => ¬v z
  have ha : a.card ≤ (4*M+1)*H :=
    ((cert_narrow hz).few (cert_ne he hm hy hb) s).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hM) _))
  have hp : b.card*(A-d) ≤ 2*e*(2*M*H) := by
    by_cases hv : b.Nonempty
    · obtain ⟨z,hz'⟩ := hv
      have hz₀ : (cert q m).map (evalRingHom z) ≠ 0 := (mem_filter.mp hz').2
      obtain ⟨hdeg,hsep,_⟩ := spec_deg he hm hz₀
      have hP : P ≠ 0 := by
        have hw : specialize P z ≠ 0 := by
          rw [show P = board m S U q from rfl,read_board,← seed_eq]
          exact seed_ne (U:=U) hdeg hm (nodes_ne S) hsep
        exact fun h => hw (by rw [h,specialize,Polynomial.map_zero])
      have hPx (i : ℕ) : (P.coeff i).natDegree ≤ e :=
        seed_graded (A:=Polynomial F) (n:=n) (m:=m) (P:=q) (E:=E) (e:=e) (d:=d) (l:=(nodes S).map C) (U:=U.map C) hx
          (natDegree_map_le.trans ((nodes_deg S).le.trans hn))
          (natDegree_map_le.trans hu) (scale_bridge hc.bound hc.expr hM) i
      have hPz (i : ℕ) : narrow (P.coeff i) (2*M*H) :=
        ((Size.deg F).lift.lift.up
          (seed_height (m:=m) (H:=H) (q:=q) (Size.deg F) (constant_height (nodes S)) (constant_height U) hz)
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hM))) i
      obtain ⟨hd,hx',hz''⟩ := split_bounds hP hPx hPz
      have hww : P.primPart.natDegree ≤ 2*M := by
        rw [natDegree_primPart]
        exact (seed_width (m:=m) (q:=q) (l:=(nodes S).map C) (U:=U.map C)).trans (Nat.mul_le_mul_left 2 hM)
      apply total (isPrimitive_primPart P) hx' hz''
        ((Nat.mul_le_mul_left e hww).trans_lt hc.large)
      intro w hw
      obtain ⟨hw',hc'⟩ := mem_filter.mp hw
      obtain ⟨T,hT,hA,ht'⟩ := ht.rich w hw'
      obtain ⟨h₁,h₂⟩ := due (hM.trans_lt hc.fac) he hm hy
        (hd.trans_lt hc.characteristic) (show P = board m S U q from rfl) (z:=w) hc'
        hT ht' (hr w hw') (hi w hw' (by rwa [he]))
      exact ⟨h₁,Nat.sub_le_iff_le_add.mpr (hA.trans h₂)⟩
    simp [not_nonempty_iff_eq_empty.mp hv]
  have hcard : a.card+b.card = s.card := card_filter_add_card_filter_not ..
  rw [← hcard,add_mul,add_comm,priceTag,add_mul]
  exact Nat.add_le_add (by rwa [mul_assoc (2*e)]) (by
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ ha)
end Koala73.Polar
end
end
end GroupLegacyPart211

section GroupLegacyPart212
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 650000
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
variable {M A : ℕ} {U : F[X]} {f : F → F[X]} {c z : F}
variable [Fintype F] [CharP F p]
theorem scale_flat (hc : ScaleCap F p M n E e d) (hn : S.card ≤ n)
    (ht : Instance S U f s A d) (hr : Rooted q s f)
    (he : q.natDegree = m) (hm : 0 < m) (hM : m ≤ M)
    (hx : Fit q E d) (hz : ∀ i, narrow (q.coeff i) H)
    (hy : resultant q (derivative q) m m ≠ 0) (hb : resultant q (fleck q) m m ≠ 0)
    (hcard : n + 4*M*E + s.card*E < Fintype.card F) :
    s.card*(A-d) ≤ priceTag M e (A-d)*H := by
  let t := resultant q (derivative q) m m * resultant q (fleck q) m m
  have ht' : t.natDegree ≤ 4*M*E := by
    let v := Size.deg F[X]
    have hq : v.lift.ok q E := hx.limit
    have h₁ := v.res m m hq (v.der_ok hq)
    have h₂ := v.res m m hq (show v.lift.ok (fleck q) E from hx.fleck_ok.limit)
    apply le_trans (v.mul h₁ h₂)
    rw [show m*E+m*E+(m*E+m*E) = 4*m*E by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM)
  have hw (z : F) (hz : z ∈ s) : (slope q f z).natDegree ≤ E := by
    have hk : Fit (specialize q z) E d := hx.mapping (evalRingHom z)
    exact (hk.dy.eval_le (ht.deg z hz)).trans (Nat.sub_le _ _)
  obtain ⟨c,hcs,hc₁,hc₂⟩ := choose_point t (s:=s) (slope q f) (mul_ne_zero hy hb)
    ht' hw (S:=S) (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn _) _) hcard)
  obtain ⟨S',U',hS',hU',htm⟩ := ht.move hcs
  have hp : (speed F) (C c) = 0 := by rw [speed_eq,derivative_C]
  have hv := hx.shifting (C c)
  have hz' : ∀ i, narrow ((shift E d (C c) q).coeff i) H :=
    (Size.deg F).shift_ok (q:=q) (E:=E) (d:=d) (c:=C c) (natDegree_C _).le hz
  dsimp only [t] at hc₁
  rw [eval_mul] at hc₁
  refine scale_bill hc (hS'.le.trans hn) (hU'.trans hn) htm (hr.move hx ht.deg c)
    (shift_deg.trans he) hm hM hv hz' ?_ ?_
    (make_top hx (hm.trans_eq he.symm) hr ht.deg hc₂)
  · intro h
    apply (left_ne_zero_of_mul hc₁)
    rw [← shift_sep (c:=C c) hx,h,eval_zero]
  intro h
  apply (right_ne_zero_of_mul hc₁)
  rw [fleck,← shift_check hx hp]
  rw [fleck] at h
  rw [h,eval_zero]
end Koala73.Polar
end
end
end GroupLegacyPart212

section GroupLegacyPart213
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 370000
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
variable {M A : ℕ} {U : F[X]} {f : F → F[X]} {c z : F}
variable [Fintype F] [CharP F p] [Fact p.Prime]
theorem scale_cost (hc : ScaleCap F p M n E e d) (hn : S.card ≤ n)
    (hle : highZ q ≤ H) : Pays M n E e A d S U q := by
  induction H using Nat.strong_induction_on generalizing q with
  | ind H ih =>
    apply pay_all _ hle
    intro r hir hH
    by_cases hy : r.natDegree = 0
    · exact pay_const hy
    by_cases hz : highZ r = 0
    · exact pay_fixed hz
    intro hne hM hw t g ht hr hcard
    by_cases hflat : fleck r = 0
    · have hp : p.Prime := Fact.out
      obtain ⟨b,hb⟩ := pull_back hflat hp.ne_zero
      have hh := pull_cost hb hp.one_lt (Nat.pos_of_ne_zero hz)
      obtain ⟨hwb,hdb⟩ := pull_fit hb hp.pos hw
      have hnb : b ≠ 0 := by
        intro h
        rw [h,Polynomial.map_zero] at hb
        exact hne hb.symm
      let u := frobenius F p
      have hi : Function.Injective u := frobenius_inj F p
      have htu := ht.relabel u hi
      have hrt : Rooted b (t.image u) (g ∘ Function.invFun u) := by
        intro z hzt
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hzt
        rw [Function.comp_apply,Function.leftInverse_invFun hi]
        change eval (g x) (specialize b (x^p)) = 0
        rw [pull_eval hb]
        exact hr x hx
      have hu := ih (highZ b) (hh.trans_le hH) (q:=b) le_rfl hnb
        (hdb.le.trans hM) hwb htu hrt (by rwa [card_image_of_injective _ hi])
      rw [card_image_of_injective _ hi,hdb] at hu
      exact hu.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hh.le) _)
    have hm := Nat.pos_of_ne_zero hy
    have hmp : r.natDegree < p :=
      hM.trans_lt hc.fac
    exact (scale_flat hc hn ht hr rfl hm hM hw (highZ_le.mp le_rfl)
      (test_y hir hm hmp) (test_z hir hm hflat) hcard).trans (Nat.le_add_right _ _)
theorem scale_bound (hc : ScaleCap F p M n E e d) (hn : S.card ≤ n)
    (ht : Instance S U f s A d) (hr : Rooted q s f)
    (hq : q ≠ 0) (hM : q.natDegree ≤ M) (hx : Fit q E d)
    (hz : ∀ i, narrow (q.coeff i) H)
    (hcard : n + 4*M*E + s.card*E < Fintype.card F) :
    s.card*(A-d) ≤ priceTag M e (A-d)*H + M*(A-d) := by
  have h := highZ_le.mpr hz
  have ht' := scale_cost hc hn h hq hM hx ht hr hcard
  exact ht'.trans (Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_right _ hM))
end Koala73.Polar
end
end
end GroupLegacyPart213

section GroupLegacyPart214
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open Koala73.Square
variable {F : Type*} [Field F] {m n E M b s d H k w : ℕ}
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable {w' A a p e : ℕ} {S t : Finset F} {U : F[X]} {g : F → F[X]}
variable {D : F[X]} {α β : Polynomial (Polynomial F)} {v : Source F M E d H}
variable {P Q : Post F}
structure ScaleProfile (p N L n b A d m s M E H e : ℕ) : Prop where
  available : fastSpace M E d H n m b s 1 b p
  adequate : E ≤ m*A+(s*b+s*b)
  live : 0 < E
  degree : M < p
  bound : 2*M*d ≤ n+2*E
  expression : M*(n+E)+M*E ≤ e+M*M*d
  char : e < p
  field : e*(2*M) < N
  sites : n + 4*M*E + L*E < N
  tight : priceTag M e (A-d)*H + M*(A-d) < L*(A-d)
theorem scale_impossible [Fintype F] [CharP F p] [Fact p.Prime]
    (ht : Instance S U g t A d) (hp : Works P 1 S t g)
    (hq : Works Q p S t g) (hc : IsCoprime P.D Q.D)
    (hF : Fast P.D P.α P.β 1) (hG : Fast Q.D Q.α Q.β p)
    (hh : Q.D.natDegree = P.D.natDegree)
    (h : ScaleProfile p (Fintype.card F) t.card S.card P.D.natDegree A d m s M E H e) : False := by
  have hcap : ScaleCap F p M S.card E e d :=
    ⟨h.degree,h.bound,h.expression,h.char,h.field⟩
  obtain ⟨q,hn,hm,hf,hz,hr⟩ := generate_fast (m:=m) (s:=s) (M:=M) (E:=E) (H:=H) ht hp hq hc hF hG
    (by rw [hh]; exact h.available) (by rw [hh]; exact h.adequate) h.live
  exact h.tight.not_ge (scale_bound hcap le_rfl ht hr hn hm hf hz h.sites)
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
namespace BoundBox25
def fieldSize73 := (2130706433 : ℕ)^6
def listSize73 := 137259514797812246
def limitX (b : ℕ) := 17*176547+50*b
def limitR (b a : ℕ) := 25*(262144+limitX b)+25*limitX b-625*(131071+b-a)
theorem toll_c (n H : ℕ) : toll 25 H n 17 0 = 153*n*(H+1) := by
  rw [toll_formula,mul_zero,add_zero,show (∑ i : Fin 17, (17-i.val)) = 153 by decide +kernel]
theorem toll_p (b H p : ℕ) (h : 25*p ≤ H) : feeFast 25 H b 25 p = 325*b*(H+1)+2925*b*p := by
  exact fast_exact (t:=2600) h (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem supply_lower (E d H : ℕ) :
    26*E*(H+1) ≤ supply 25 E d H+325*d*(H+1) :=
  supply_floor (M:=25) (by decide +kernel) E d H
theorem room_enough (b a H : ℕ)
    (hh : 25*2130706433 ≤ H)
    (hc : 153*262144*(H+1)+(325*b*(H+1)+2925*b*1+
       (325*b*(H+1)+2925*b*2130706433))+325*(131071+b-a)*(H+1)<26*limitX b*(H+1)) :
    fastSpace 25 (limitX b) (131071+b-a) H 262144 17 b 25 1 b 2130706433 := by
  rw [fastSpace,toll_c,toll_p b H 1 (by omega),toll_p b H _ hh]
  exact Nat.add_lt_add_iff_right.mp (hc.trans_le (supply_lower ..))
def Covers (b a H : ℕ) :=
    ScaleProfile 2130706433 fieldSize73 listSize73 262144 b 176547
      (131071+b-a) 17 25 25 (limitX b) H (limitR b a)
theorem range_checks {b a : ℕ} (hl : 15092 ≤ b+a) (hu : b+a ≤ 15541) (ha : a ≤ b+3464) :
    ∃ H, Covers b a H := by
  by_cases h15104 : b ≤ 15104
  · refine ⟨404500000000,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,?_,?_,?_,?_,?_,?_⟩ <;>
      simp only [fieldSize73,listSize73,limitX,limitR,priceTag] <;> omega
  by_cases h15149 : b ≤ 15149
  · refine ⟨402300000000,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,?_,?_,?_,?_,?_,?_⟩ <;>
      simp only [fieldSize73,listSize73,limitX,limitR,priceTag] <;> omega
  refine ⟨395500000000,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [fieldSize73,listSize73,limitX,limitR,priceTag] <;> omega
end BoundBox25
end Koala73.Polar
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {w y c : K} {B V : Polynomial K} {r : I → K} {F : Decoders}
namespace Chord
variable (h : Chord r g t B V F a w)
open Koala73.Polar
include h
theorem scale_joint (hl : 137259514797812248 ≤ t.card) : B.natDegree+a ≤ 15091 := by
  by_contra! hb
  obtain ⟨H,hc⟩ := BoundBox25.range_checks hb h.pocket_limit h.price
  obtain ⟨u,hu,he⟩ := Finset.exists_subset_card_eq (show 137259514797812246 ≤ t.card by omega)
  obtain ⟨U,ht⟩ := h.sharp_packets hu
  have hv : Fintype.card K = fieldSize73 := Sol1.C64.native_field_card
  have hm : (secondary B V F w).D.natDegree = (primary B V F w).D.natDegree :=
    turn_degree _
  have hq : ScaleProfile p (Fintype.card K) u.card arena.card
      (primary B V F w).D.natDegree 176547 (131071+B.natDegree-a) 17 25 25
      (BoundBox25.limitX B.natDegree) H (BoundBox25.limitR B.natDegree a) := by
    rw [size_arena,hv,he]
    exact hc
  exact scale_impossible ht (h.primary_works hu) (h.secondary_works hu) h.sep h.primary_fast h.secondary_fast hm hq
end Chord
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Koala73.Slices.Orbit.Sail
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
theorem fee_simple {p : Series} (h : ∀ e ∈ p.support, e 0 ≤ 242 ∧ e 1 + 2*e 2 ≤ 77) :
    Bound 18634 p := by
  intro k e he
  obtain ⟨hx,hy⟩ := h e he
  rw [Finsupp.weight_eq_sum]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
  simp only [smul_eq_mul]
  fin_cases k <;> simp [cost,colour,wt,group,Fin.ext_iff] <;> omega
end Koala73.Slices.Orbit.Sail
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
open Filtration
open scoped Polynomial
variable {r : I → K} {d D : ℕ}
def pin : K →+* Generic := toGeneric.comp Polynomial.C
def pins : I ↪ Generic := P1.node.trans ⟨pin,pin.injective⟩
def strand (d : ℕ) (g : Decoders) (z : K) (i : Fin (d+1)) :=
  toGeneric (Polynomial.hasseDeriv i.val (g z))
theorem strand_eq (d : ℕ) (g : Decoders) (z : K) :
    jets d (toGeneric Polynomial.X) ((g z).map pin) = strand d g z := by
  funext i
  rw [jets,Polynomial.hasseDeriv_map,pin,centre_eval];rfl
theorem pins_away (i : I) : pins i ≠ toGeneric Polynomial.X :=
  fun he => Polynomial.X_ne_C (P1.node i) (injGeneric he.symm)
theorem Packet.strand_inj (hg : Packet r g t a) (d : ℕ) :
    Set.InjOn (strand d g) (t:Set K) := by
  intro x hx y hy he
  have hu := congrFun he 0
  simp only [strand,Fin.val_zero,Polynomial.hasseDeriv_zero,LinearMap.id_apply] at hu
  exact hg.inj hx hy (injGeneric hu)
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Ridge
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {k : ℕ}
local notation "J" => Fin (k+1)
local notation "Series" => MvPolynomial (Fin (k+1)) (Polynomial K)
local notation "Forms" => MvPolynomial (Fin (k+1)) Generic
local notation "At" => (Fin (k+1) → Generic)
abbrev Trio := MvPolynomial (Fin 3) (Polynomial K)
end Koala73.Slices.Orbit.Ridge
end
end

section
section Merged_R6960MarkedSheet
open scoped BigOperators
open Finset
namespace Lower6960.MarkedSheet
theorem omission {G I : Type*} [Group G] [Fintype G] [Fintype I] [MulAction G I]
    [MulAction.IsPretransitive G I] [DecidableEq I] (S : Finset I) (point : I) :
    Fintype.card I * (∑ g : G, if g • point ∉ S then 1 else 0 : ℕ) =
      Fintype.card G * (Fintype.card I - S.card) := by
  classical
  let misses (x : I) : ℕ := ∑ g : G, if g • x ∉ S then 1 else 0
  have const (x : I) : misses x = misses point := by
    obtain ⟨h,ho⟩ := MulAction.exists_smul_eq G point x
    rw [←ho]
    dsimp only [misses]
    simp_rw [←mul_smul]
    exact Equiv.sum_comp (Equiv.mulRight h) (fun g : G => if g • point ∉ S then (1:ℕ) else 0)
  have row (g : G) : (∑ x : I, if g • x ∉ S then 1 else 0 : ℕ) = Fintype.card I-S.card := by
    calc _ = ∑ x : I, if x ∉ S then (1:ℕ) else 0 :=
                Equiv.sum_comp (MulAction.toPerm g) (fun x : I => if x ∉ S then (1:ℕ) else 0)
         _ = (univ \ S).card := by
                simp only [Finset.sum_boole, Finset.sdiff_eq_filter, Nat.cast_id]
         _ = _ := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp
  calc _ = ∑ _x : I, misses point := by simp only [sum_const,card_univ,nsmul_eq_mul]; rfl
       _ = ∑ x : I, misses x := Finset.sum_congr rfl (fun x _ => (const x).symm)
       _ = ∑ g : G, ∑ x : I, if g • x ∉ S then 1 else 0 := Finset.sum_comm
       _ = _ := by simp_rw [row]; simp
end Lower6960.MarkedSheet
end Merged_R6960MarkedSheet
end
end GroupLegacyPart214
end UnitLegacyPart214

section UnitGrid7101
set_option linter.unusedSectionVars false

/- Adapted from the slope argument in Estuary001, 026, 027 and 029 at 39db4b51. -/
/- ChallisGrid7101 -/
section
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail.ChallisGrid7101
open Finset Koala73.Trim
end Koala73.Slices.Orbit.Sail.ChallisGrid7101
end
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail.ChallisGrid7101
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {r : I → K} {g : Decoders} {t u : Finset K} {d : ℕ} {S : Finset I}
def Present (r : I → K) (g : Decoders) (t : Finset K) (S : Finset I) : Prop :=
  ∀ z ∈ t, 178324 ≤ (S ∩ marks r (g z)).card
section
open Sail
attribute [local irreducible] Trim.width Trim.count Trim.supply
end
section
open Screen (OnCurve sees readErrors baseF shift_inj shift_ne)
open Koala73.Window (errors spanCost span_le)
variable {J : Type} {x : K → J → Generic} {B : Screen.Forms J} {G : ℕ → Screen.Forms J}
def level (d : ℕ) := (178324-d)*(178324-d)
def price (e m n : ℕ) := 178324*(e*m + spanCost e*n)
def priced (d e m n : ℕ) := price e m n + level d*(m+n)
theorem error_eq (h : OnCurve x g u B G d) {z : K} (hz : z ∈ sees x B u)
    (hd : (g z).natDegree ≤ d) :
    errors S (readErrors d r B G) (x z) = S \ marks r (g z) := by
  obtain ⟨hu,hb⟩ := mem_filter.mp hz
  ext i
  simp only [errors,mem_sdiff,marks,mem_filter,mem_univ,true_and,
    Screen.value h hu hd,mul_ne_zero_iff,pow_ne_zero _ hb,ne_eq,(map_eq_zero_iff _ baseF.injective),
    sub_eq_zero,not_false_eq_true]
theorem separate (hg : Packet r g t d) {y z : K} (hz : z ∈ t) (hy : y ∈ t)
    (hne : g z ≠ g y) {H : Finset I} (hs : H ⊆ S ∩ marks r (g y)) (hc : H.card = 178324) :
    178324-d ≤ (H ∩ (S \ marks r (g z))).card := by
  have hp : (H ∩ marks r (g z)).card ≤ (g z - g y).natDegree := by
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero (sub_ne_zero.mpr hne)
      P1.node.injective.injOn
    intro i hi
    rw [Polynomial.eval_sub,(mem_filter.mp (mem_inter.mp hi).2).2,
      (mem_filter.mp (mem_inter.mp (hs (mem_inter.mp hi).1)).2).2,sub_self]
  have hh := hp.trans ((Polynomial.natDegree_sub_le ..).trans (max_le (hg.degree _ hz) (hg.degree _ hy)))
  have he : H ∩ (S \ marks r (g z)) = H \ marks r (g z) := by
    ext i
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,(mem_inter.mp (hs h.1)).1,h.2⟩⟩
  rw [he]
  have := card_sdiff_add_card_inter H (marks r (g z))
  omega
theorem active (hg : Packet r g t d) (hp : Present r g t S) (hd : d ≤ 136304) (hs : u ⊆ t)
    (h : OnCurve x g u B G d) (hn : (sees x B u).Nonempty) :
    ∃ e, e+178324 ≤ S.card ∧ ∃ z ∈ sees x B u, ∃ q : Screen.Forms J, eval (x z) q ≠ 0 ∧
      (∀ (w : J → ℕ) m n, WeightCap w n B → (∀ l ≤ d, WeightCap w (m+l*n) (G l)) →
        WeightCap w (price e m n) q) ∧
      ∀ y ∈ sees x B u, g y ≠ g z → q ∈ thick (x y) (level d) := by
  obtain ⟨z,hz,hm⟩ := exists_max_image (sees x B u) (fun y => (S \ marks r (g y)).card) hn
  have ht : ∀ y ∈ sees x B u, y ∈ t := fun _ hy => hs (mem_filter.mp hy).1
  have hh : ∀ y ∈ sees x B u, errors S (readErrors d r B G) (x y) = S \ marks r (g y) :=
    fun y hy => error_eq h hy (hg.degree y (ht y hy))
  have hmass := hp _ (ht _ hz)
  obtain ⟨H,hH,hc⟩ := exists_subset_card_eq hmass
  have he : (S \ marks r (g z)).card + 178324 ≤ S.card := by
    have := card_sdiff_add_card_inter S (marks r (g z))
    omega
  have hcount : (S \ marks r (g z)).card + d + (178324-d) ≤ S.card := by omega
  have hsep : Disjoint H (errors S (readErrors d r B G) (x z)) := by
    rw [hh _ hz]
    exact disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 (mem_inter.mp (hH hi)).2
  obtain ⟨q,hq,hq',hq''⟩ := Window.cycle (c:=baseF ∘ r) (G:=G) (B:=B)
    shift_inj (fun i _ => shift_ne i)
    (congrArg Finset.card (hh z hz) : (errors S (readErrors d r B G) (x z)).card =
      (S \ marks r (g z)).card)
    (mem_filter.mp hz).2 (by decide : 0 < 178324) (Nat.sub_le 178324 d) hcount hc
    (hH.trans inter_subset_left) hsep
  refine ⟨_,he,z,hz,q,hq,hq',?_⟩
  intro y hy hne
  unfold readErrors at hh
  refine hq'' (x y) (mem_filter.mp hy).2 ?_ ?_
  · rw [hh y hy]
    exact hm y hy
  rw [hh y hy]
  exact separate hg (ht y hy) (ht z hz) hne hH hc
theorem capture (hg : Packet r g t d) (hpres : Present r g t S) (hd : d ≤ 136304) (hs : u ⊆ t)
    (h : OnCurve x g u B G d) (hn : (sees x B u).Nonempty)
    (hv : ∀ z, ∃ y ∈ sees x B u, g y ≠ g z)
    (j : J) (hx : ∀ z, x z j = toGeneric (g z))
    (P : Ideal (Screen.Forms J)) (hp : P.IsPrime)
    (hon : ∀ {q}, q ∈ P → ∀ {z}, z ∈ u → eval (x z) q = 0) :
    ∃ e, e+178324 ≤ S.card ∧ ∃ q : Screen.Forms J, q ∉ P ∧ (∀ z ∈ u, q ∈ thick (x z) (level d)) ∧
      ∀ (w : J → ℕ) m n, w j ≤ m → WeightCap w n B →
      (∀ l ≤ d, WeightCap w (m+l*n) (G l)) → WeightCap w (priced d e m n) q := by
  obtain ⟨e,he,z,hz,q,hq,hw,hm⟩ := ChallisGrid7101.active hg hpres hd hs h hn
  let f := (MvPolynomial.X j - C (x z j)) * B
  refine ⟨e,he,q * f ^ (level d), ?_, ?_, ?_⟩
  · intro ht'
    have hf := hp.mem_of_pow_mem _ ((hp.mem_or_mem ht').resolve_left
      (fun hh => hq (hon hh (mem_filter.mp hz).1)))
    obtain ⟨y,hy,hy'⟩ := hv z
    have hyz := hon hf (mem_filter.mp hy).1
    unfold f at hyz
    rw [map_mul,map_sub,eval_X,eval_C,hx,hx] at hyz
    exact hy' (injGeneric (sub_eq_zero.mp ((mul_eq_zero.mp hyz).resolve_right (mem_filter.mp hy).2)))
  · intro y hy
    by_cases hf : eval (x y) f = 0
    · have hu : f ∈ thick (x y) 1 := by rw [thick_one,aeval_eq_eval,hf]
      exact Ideal.mul_mem_left _ _ (thick_pow (x y) _ (Ideal.pow_mem_pow hu _))
    have ht' : eval (x y) B ≠ 0 :=
      fun hb => hf (by unfold f;rw [map_mul,hb,mul_zero])
    have hne : g y ≠ g z :=
      fun hh => hf (by unfold f;rw [map_mul,map_sub,eval_X,eval_C,hx,hx,hh,sub_self,zero_mul])
    exact Ideal.mul_mem_right _ _ (hm y (mem_filter.mpr ⟨hy,ht'⟩) hne)
  intro w m n hj hb hG
  have hl : WeightCap w m (MvPolynomial.X j - C (x z j)) :=
    ((WeightCap.var (w:=w) _).mono hj).sub ((WeightCap.const _).mono (Nat.zero_le _))
  exact (hw w m n hb hG).mul ((hl.mul hb).pow _)
end
section
open Sail
variable {V : Cloud g t} {i : Sail.J} {p : Series}
end
end Koala73.Slices.Orbit.Sail.ChallisGrid7101
end
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
open Twin
variable {u : Words} {f g : Decoders} {s t : Finset K}
variable {w : K} {J : Finset I}
namespace Sail.ChallisGrid7101
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
end Sail.ChallisGrid7101
end Koala73.Slices.Orbit
end
end

/- HemlockGrid71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail.Hemlock7101
open Finset Koala73.Trim
theorem load_cost : width 77 242 (count 77 185) = 18068114 := by
  have hh := charged (W:=77) (B:=242) (m:=185)
  rw [show tally 77 (debit 77 242 185) = 36136228 by decide +kernel] at hh
  omega
theorem zero_degree : width 77 242 (supply (185*178324) 0) = 10524466576520 := by
  have hh := earned (E:=185*178324) (d:=0) (by decide : 77 ≤ 242) (by decide)
  rw [show tally 77 (credit 242 (185*178324) 0) = 21048933153040 by decide +kernel] at hh
  omega
theorem one_degree : width 77 242 (supply (185*178324) 1) = 10524422036700 := by
  have hh := earned (E:=185*178324) (d:=1) (by decide : 77 ≤ 242) (by decide)
  rw [show tally 77 (credit 242 (185*178324) 1) = 21048844073400 by decide +kernel] at hh
  omega
theorem slope_cost (d : ℕ) :
    10524466576520 ≤ width 77 242 (supply (185*178324) d) + d*44539820 := by
  have hstep (i b c : ℕ) (hi : i+b+c ≤ 185*178324) :
      supply (185*178324) 0 i b c + d*supply (185*178324) 1 i b c ≤
        supply (185*178324) d i b c + d*supply (185*178324) 0 i b c := by
    unfold supply
    rw [zero_mul,Nat.sub_zero,one_mul,Nat.mul_sub]
    have := Nat.mul_le_mul_left d (by omega : i+b+c ≤ 185*178324+(b+2*c))
    omega
  have hh : width 77 242 (supply (185*178324) 0) + d*width 77 242 (supply (185*178324) 1) ≤
      width 77 242 (supply (185*178324) d) + d*width 77 242 (supply (185*178324) 0) := by
    simp only [width,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro c hc
    apply sum_le_sum
    intro b hb
    apply sum_le_sum
    intro i hi
    have := mem_range.mp hc
    have := mem_range.mp hb
    have := mem_range.mp hi
    exact hstep i b c (by omega)
  rw [zero_degree,one_degree] at hh
  omega
theorem site_price {n d : ℕ} (hd : d ≤ 135438) (hs : n+d ≤ 382938) :
    n * width 77 242 (count 77 185) < width 77 242 (supply (185*178324) d) := by
  rw [load_cost]
  have := slope_cost d
  omega
end Koala73.Slices.Orbit.Sail.Hemlock7101
end
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail.Hemlock7101
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {r : I → K} {g : Decoders} {t u : Finset K} {d : ℕ} {S : Finset I}
open ChallisGrid7101 (Present)
section
open Sail
attribute [local irreducible] Trim.width Trim.count Trim.supply
theorem shortened (h : Packet r g t d) (hm : Present r g t S)
    (hd : 127607 ≤ d) (hu : d ≤ 135438) (hs : S.card+d ≤ 382938) :
    ∃ (V : Cloud g t), ∃ i p, Regular V i p := by
  let x : ↥S → K := fun i => P1.node i.val
  let y : ↥S → K := fun i => r i.val
  have hx : Function.Injective x := fun i j h => Subtype.ext (P1.node.injective h)
  obtain ⟨p,hp,hc,hv⟩ := Trim.equation (m:=185) (n:=178324) (d:=d) (W:=77) (B:=242)
    x y hx (by omega) (by decide) (by decide)
    (by rw [Fintype.card_coe]; exact site_price hu hs)
  have hh := fee_simple hc
  have ht (z : K) (hz : z ∈ t) : eval (jet g z) p = 0 := by
    let H : Finset ↥S := univ.filter fun i => i.val ∈ marks r (g z)
    apply hv _ (h.degree z hz) H
    · have ha : S ∩ marks r (g z) ⊆ H.image Subtype.val := by
        intro i hi
        obtain ⟨hi,hj⟩ := mem_inter.mp hi
        exact mem_image.mpr ⟨⟨i,hi⟩,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩
      exact (hm z hz).trans ((card_le_card ha).trans card_image_le)
    intro i hi
    exact (mem_filter.mp (mem_filter.mp hi).2).2
  obtain ⟨V⟩ := sample h hp hh ht
  have he : gen p ∈ V.locus := by
    apply V.identity (hh.mapped toGeneric) (by decide)
    intro z hz
    rw [to_curve,ht z (V.sub hz),map_zero]
  exact ⟨V,reduce V ((map_ne_zero_iff _ (MvPolynomial.map_injective _ injGeneric)).mpr hp)
    he hh _ le_rfl⟩
end
section
open Screen (OnCurve sees readErrors baseF shift_inj shift_ne)
open Koala73.Window (errors spanCost span_le)
theorem quote_ok {e : ℕ} (he : e+178324 ≤ S.card)
    (hd : 127607 ≤ d) (hu : d ≤ 135438) (hs : S.card+d ≤ 382938) :
    ChallisGrid7101.priced d e 18634 37268 < Sail.budget * ChallisGrid7101.level d := by
  have hr : 3*(e+1) ≤ 5*(178324-d) := by omega
  have ht : 9*(e*e)+18*e+9 ≤ 25*ChallisGrid7101.level d := by
    calc
      _ = 3*(e+1)*(3*(e+1)) := by ring
      _ ≤ 5*(178324-d)*(5*(178324-d)) := Nat.mul_le_mul hr hr
      _ = 25*ChallisGrid7101.level d := by unfold ChallisGrid7101.level; ring
  have hh := span_le e
  have hp : 0 < ChallisGrid7101.level d := by
    unfold ChallisGrid7101.level
    exact Nat.mul_pos (by omega) (by omega)
  unfold ChallisGrid7101.priced ChallisGrid7101.price Sail.budget
  omega
end
section
open Sail
variable {V : Cloud g t} {i : Sail.J} {p : Series}
theorem exclude (h : Regular V i p) (hg : Packet r g t d) (hp : Present r g t S)
    (hd : 127607 ≤ d) (hu : d ≤ 135438) (hs : S.card+d ≤ 382938) : False := by
  let G := fun j => reader h j j
  have hv : Screen.OnCurve (atJet g) g V.labels (gate i p) G d :=
    fun _ hz _ hj => reader_apply h le_rfl (hj.trans_lt (by omega)) hz
  have hx (z : K) : atJet g z 0 = toGeneric (g z) := by
    change toGeneric (jet g z 0) = _
    rw [jet0]
  obtain ⟨e,he,q,hn,hq,hw⟩ := ChallisGrid7101.capture hg hp (by omega) V.sub
    hv (has_live h) (varied h) 0 hx V.locus V.prime (fun hy _ hz => V.on hy hz)
  have hc : Bound (ChallisGrid7101.priced d e 18634 37268) q := by
    intro k
    exact hw (cost k) 18634 37268 (by unfold cost colour; split <;> simp [wt]) (gate_cost h k)
      (fun _ _ => reader_cost h le_rfl k)
  obtain ⟨Q,hQ,hgQ⟩ := lift_cost hc V.c
  have hm := V.dense.graph_mod V.one_lt V.large Q
  rw [hgQ] at hm
  have hpos : 0 < ChallisGrid7101.level d := by
    unfold ChallisGrid7101.level
    exact Nat.mul_pos (by omega) (by omega)
  apply hn
  have hr : Q ∈ V.P := by
    refine V.dense.impose_relative V.pay_pos hpos hm ?_ ?_
    · intro x hu'
      obtain ⟨z,hz,y,rfl,hh⟩ := V.labelled x hu'
      change pull wt V.c q ∈ (thick (segPoint group y) (ChallisGrid7101.level d)).comap (lineLift group)
      refine seg_back_thick (b:=group) (x:=y) (n:=ChallisGrid7101.level d) (thick_pull wt V.c y ?_)
      rw [hh]
      exact hq z hz
    · exact_mod_cast hQ.trans_lt (quote_ok he hd hu hs)
  change lineLift group (pull wt V.c q) ∈ V.P
  simpa only [sub_sub_cancel] using V.P.sub_mem hr hm
theorem grid (hg : Packet r g t d) (hp : Present r g t S)
    (hd : 127607 ≤ d) (hu : d ≤ 135438) : 382938 < S.card+d := by
  by_contra! hs
  obtain ⟨V,i,p,h⟩ := shortened hg hp hd hu hs
  exact Hemlock7101.exclude h hg hp hd hu hs
end
end Koala73.Slices.Orbit.Sail.Hemlock7101
end
end
end UnitGrid7101
