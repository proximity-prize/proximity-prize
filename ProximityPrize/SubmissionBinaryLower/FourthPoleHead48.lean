import ProximityPrize.SubmissionBinaryLower.FourthPoleExpansion48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K : Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
namespace Graph
variable {q d : ℕ} (g : Graph K q d)
theorem range_zero (E:ℕ→ K[X]) {m:ℕ} (size:d+2*m< g.S.card*d)
    (ed:∀u< q,(E u).natDegree≤ m)
    (div:∀z∈g.S,g.r z∣∑u∈Finset.range q,E u*C z^u) :
    ∀u< q,E u=0 := by
  rcases g.hq with h|h
  · have eq : E 0=0 := by
      apply g.poly_zero
      · have := ed 0 (by omega)
        omega
      intro z hz
      simpa only [h,Finset.sum_range_one,pow_zero,mul_one] using div z hz
    intro u hu
    rwa [show u=0 by omega]
  have e := g.linear_zero (E 0) (E 1) size (ed 0 (by omega)) (ed 1 (by omega)) (by omega)
    (fun z hz => by simpa only [h,Finset.sum_range_succ,Finset.sum_range_zero,
      zero_add,pow_zero,pow_one,mul_one,mul_comm (E 1)] using div z hz)
  intro u hu
  rcases (show u=0 ∨ u=1 by omega) with rfl|rfl
  · exact e.1
  · exact e.2

theorem layer_head (D j:ℕ) (P:K[X][X]) (hP:∀i,(P.coeff i).natDegree≤ q*D)
    (hd:j≤ D) (zero:∀k< j,∀u< q,g.jet D k u P=0) (z:K) :
    ∃R:K[X], g.B^D*P.map (evalRingHom z) =
      g.r z^j*(g.layer D j P z)+g.r z^(j+1)*R := by
  rw [g.layer_expand D P hP z]
  let a := fun k:ℕ => g.layer D k P z*g.r z^k
  have ss : Finset.range (j+1) ⊆ Finset.range (D+1) := Finset.range_mono (by omega)
  have dvd : g.r z^(j+1)∣ ∑k∈Finset.range (D+1)\Finset.range (j+1),a k := by
    refine Finset.dvd_sum fun k hk => ?_
    have h := (Finset.mem_sdiff.mp hk).2
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (Nat.le_of_not_gt (fun e => h (Finset.mem_range.mpr e)))) _
  obtain ⟨R,eq⟩:=dvd
  refine ⟨R,?_⟩
  change (∑k∈Finset.range (D+1),a k) = _
  rw [← Finset.sum_sdiff ss,eq,Finset.sum_range_succ]
  have h : ∑k∈Finset.range j,a k=0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hh : g.layer D k P z=0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      rw [zero k (Finset.mem_range.mp hk) u (Finset.mem_range.mp hu),zero_mul]
    exact mul_eq_zero_of_left hh _
  rw [h,zero_add,add_comm]
  unfold a
  rw [mul_comm (g.layer D j P z)]

theorem jet_zero (D j m:ℕ) (P:K[X][X]) (hP:∀i,(P.coeff i).natDegree≤ q*D)
    (pm:P.natDegree≤ m) (size:d+2*(m+D*d)< g.S.card*d) (hd:j≤ D)
    (div:∀z∈g.S,g.r z^(j+1)∣P.map (evalRingHom z)) :
    ∀u< q,g.jet D j u P=0 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    refine g.range_zero (fun u => g.jet D j u P) size ?_ ?_
    · intro u _
      exact (g.jet_degree D j u m P pm).trans (Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.sub_le _ _)) _)
    intro z hz
    have H := g.layer_head D j P hP hd (fun k hk =>
      ih k hk (by omega) (fun y hy => (pow_dvd_pow _ (by omega : k+1≤ j+1)).trans (div y hy))) z
    obtain ⟨R,eq⟩:=H
    have dh := dvd_mul_of_dvd_right (div z hz) (g.B^D)
    rw [eq] at dh
    have e := (dvd_add_left (dvd_mul_right _ _)).mp dh
    rw [pow_succ] at e
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ (g.nz z hz))).mp e
end Graph


end
end ProximityPrize.SubmissionBinaryLower.Pole48
