import ProximityPrize.SubmissionLower.BandBridge
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Iris71.Certificate.Corridor
open Finset Iris71.Certificate
theorem tailLimit {μ : ℚ} {N k : ℕ} {L : Layers μ}
    (hm : 0 ≤ μ) (hN : 0 < N) (hk : k ≤ N) :
    ((N:ℚ)*μ - segment k N (L.density N)) * L.scale ≤
      ∑ i ∈ range L.n, min (k:ℚ) (N*L.R i) := by
  let z := segment k N (L.density N)
  change ((N:ℚ)*μ - z)*L.scale ≤ _
  have hp : segment k N (L.density N) ≤ z := le_rfl
  rw [upperBandSum hk] at hp
  have nn : ∀ j, 0 ≤ L.density N j := by
    intro j
    exact le_min (mul_nonneg (Nat.cast_nonneg _) hm)
      (div_nonneg (sum_nonneg (fun _ _ => by split <;> norm_num)) L.pos.le)
  by_cases hh : (N:ℚ)*μ ≤ z
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) L.pos.le).trans
      (sum_nonneg fun i hi => le_min (Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (L.lower i (mem_range.mp hi))))
  have hs (j) (hj : j ∈ range (N-k)) :
      L.density N (k+j) = L.count N (k+j) := by
    have hu := (single_le_sum (f:=fun a => L.density N (k+a))
      (fun i _ => nn (k+i)) hj).trans hp
    apply min_eq_right
    by_contra! h
    exact hh ((min_eq_left h.le).ge.trans hu)
  have ht := mul_le_mul_of_nonneg_right hp L.pos.le
  rw [sum_mul] at ht
  have he : ∀ j ∈ range (N-k), L.density N (k+j)*L.scale =
      ∑ i ∈ range L.n, (if strip N (k+j) < L.R i then (1:ℚ) else 0) := by
    intro j hj
    rw [hs j hj, Layers.count,div_mul_cancel₀ _ L.pos.ne']
  rw [sum_congr rfl he, sum_comm] at ht
  rw [sub_mul, sub_le_iff_le_add, mul_assoc]
  refine (mul_le_mul_of_nonneg_left L.total (Nat.cast_nonneg N)).trans ?_
  rw [mul_sum]
  refine le_trans ?_ (add_le_add le_rfl ht)
  rw [← sum_add_distrib]
  exact sum_le_sum fun i hi => splitBand hN hk (L.upper i (mem_range.mp hi))
end Iris71.Certificate.Corridor
namespace Iris71.Certificate.Ribbon.Store
open Finset Iris71.Certificate.Corridor Iris71.Dual
theorem Band.fromRefusal {M k fee s m : ℕ} {L : Layers (val M)}
    (hk : k ≤ 1024) (h : ¬ Reserve L k fee s)
    (hb : 1024*m + k*(s+215100) + 1024*fee ≤ 1024*M) :
    (Band.mk (8*k) N m).Covers L := by
  have hh : 8*k ≤ 8192 := by omega
  have a := tailLimit (L:=L) (val_nn M) (by decide : 0 < 8192) hh
  have e : ∑ i ∈ range L.n, min ((↑(8*k : ℕ)):ℚ) (8192*L.R i) =
      8 * ∑ i ∈ range L.n, min (k:ℚ) (1024*L.R i) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℚ) ≤ 8)]
    push_cast
    ring_nf
  push_cast at a e
  rw [e] at a
  unfold Reserve at h
  push_cast at h
  have ll : 1024*(val m)+(k:ℚ)*value (s+215100)+1024*value fee ≤ 1024*val M := by
    have hr : 1024*(m:ℚ)+k*(↑(s+215100 : ℕ):ℚ)+1024*fee ≤ 1024*(M:ℚ) := by exact_mod_cast hb
    unfold val value rat S
    norm_num at hr ⊢
    linarith only [hr]
  change 8192*val m ≤ segment (8*k) 8192 (L.density 8192)
  apply le_of_mul_le_mul_right _ L.pos
  push_cast at ll
  linarith only [a,lt_of_not_ge h,mul_le_mul_of_nonneg_right ll L.pos.le]
end Iris71.Certificate.Ribbon.Store

noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Certificate (rat rat_nonneg)
open Iris71.Certificate.Corridor
open scoped Classical
local notation "unitC" => Atlas71.Physical.factor
variable {M C G : ℕ} {N : Net Ω (Fin 5)} {rows : Layers (value M)}
variable {r : Bin} {l : List Bin}
theorem locateTicket {f : ℕ} (hz : r.lo = 0) (first : Ticketed rows (Prices f (r::l)) r.gap) (rt : Route M r l)
    (hL : Focus N firstProjection.π fourSlots (rest firstProjection.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows)
    (hR : Focus N secondProjection.π fourSlots (rest secondProjection.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows) :
    ∃ i j, Located N C rows (Prices f (r::l)) (r::l) i j := by
  have all (a : Bin) (ha : a ∈ r::l) : a.check = true := by
    clear first hz
    induction rt with
    | last u ht =>
      obtain rfl := List.mem_singleton.mp ha
      exact ((Bool.and_eq_true _ _).mp ht).1
    | step u v l ht _ ih =>
      rcases List.mem_cons.mp ha with rfl|ha
      · exact ((Bool.and_eq_true _ _).mp ht).1
      exact ih ha
  have init : Active N C rows r r.lo := by
    obtain ⟨hs,hc,_⟩ := clock_range (all r (by simp))
    have hl := hz
    unfold Active
    rw [hl,show rat 200 0 = 0 by norm_num [rat]]
    exact EitherPane.empty hs hc (Dual.val_nn _)
  obtain ⟨i,hi,j,hj,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := rt.select (A:=Active N C rows)
    (fees:=Prices f (r::l)) (fun a ha q => q.witness (all a ha) hL hR)
    (fun a ha hk => Or.inr ⟨a,ha,hk,rfl,rfl⟩) init
    first
  exact ⟨i,j,hi,hj,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
end Iris71.Geo
end
