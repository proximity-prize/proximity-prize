-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart203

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
