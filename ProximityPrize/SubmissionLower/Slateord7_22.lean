-- SweepPersist
import ProximityPrize.SubmissionLower.Slateord7_7
import ProximityPrize.SubmissionLower.SurfaceRank
import ProximityPrize.SubmissionLower.SlimBurst
import ProximityPrize.SubmissionLower.DenseBurst
set_option linter.all false

set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}

namespace Trace
def pulse (v : ℕ) := if 181 ≤ v then 75054 else if 175 ≤ v then 75054 else if 165 ≤ v then 75054 else if 97 ≤ v then 79400 else if 55 ≤ v then 82300 else 81000
def bound (v : ℕ) := if 181 ≤ v then 188000 else if 175 ≤ v then 188000 else if 165 ≤ v then 188000 else if 97 ≤ v then 7400 else if 55 ≤ v then 4450 else 5400
theorem base_pulse (v : ℕ) : 75054 ≤ pulse v ∧ pulse v ≤ 89800 := by
  unfold pulse
  split_ifs <;> omega

theorem use_pulse {v : ℕ} {a b : ℚ} (hv : 21 ≤ v) (he : b ≤ (bound v:ℚ)*a) (hs : 165 ≤ v → b ≤ 900*a) (hsmall : v<55 → b ≤ 640*a) :
    SpanFits v (pulse v) a b := by
  unfold bound at he
  unfold pulse
  split
  · rename_i h
    rw [ite_eq_left h] at he
    exact Or.inl ⟨h,le_rfl,hs (by omega)⟩
  rename_i ha₁
  rw [ite_eq_right ha₁] at he
  right
  split
  · rename_i h
    rw [ite_eq_left h] at he
    exact Or.inl ⟨h,le_rfl,hs (by omega)⟩
  rename_i ha₀
  rw [ite_eq_right ha₀] at he
  right
  split
  · rename_i h
    rw [ite_eq_left h] at he
    exact Or.inl ⟨h,le_rfl,hs (by omega)⟩
  rename_i h₀
  rw [ite_eq_right h₀] at he
  right
  split
  · rename_i h
    rw [ite_eq_left h] at he
    exact Or.inl ⟨h,le_rfl,by simpa using he⟩
  rename_i h
  rw [ite_eq_right h] at he
  split
  · rename_i h'
    rw [ite_eq_left h'] at he
    exact Or.inr (Or.inl ⟨h',le_rfl,by simpa using he⟩)
  rename_i h'
  rw [ite_eq_right h'] at he
  exact Or.inr (Or.inr ⟨hv,le_rfl,hsmall (by omega)⟩)

theorem degree_budget {v : ℕ} :
    74879*438 ≤ (pulse v-74879)*bound v := by
  unfold pulse bound
  split_ifs <;> decide
end Trace

open Trace in
theorem Trace.wide_long [CharP E 2130706433] (h : Trace B₀ D T j₀ l s v₀ (pulse v₀))
    {i : Coord} (hjet : JetData f ι u d j₀ T i n) (h₀ : M.value = 0)
    (hreg : ∀ z ∈ T, M.Regular d (j₀ z))
    (h₁ : M.Small B₀.S s) (h₂ : M.Small B₀.T v₀)
    (hr : r.Valid b.d) (hn : 2*r.x ≤ n) (hmax : r.surface ≤ 74879)
    (hs : v₀ ≤ s) (hv : 21 ≤ v₀) (hs' : s ≤ 438) (hl : l ≤ 49584)
    (hp : G.IsPrime) (hd : dim G = 2) (hgd : affineDegree G ≤ 1800000) (hle : G ≤ D)
    (ht : Tangent (M.differential d) G)
    (hU : Prime U) (hU' : U ∈ G) (hU'' : pderiv 3 U ≠ 0) (hdeg : U.totalDegree ≤ 220)
    (hR : R ∈ G) (hR' : pderiv 3 R ∉ G)
    (hcheck : M.check d b ι u n r.x ∉ G) :
    M.check d b ι u n r.x ∈ D ∧
      Tangent (M.differential d) D := by
  let H := M.check d b ι u n r.x
  obtain ⟨hb,hx,hx',_⟩ := hr.bounds
  have h' : b.d ≤ r.x := by omega
  have hfee : Tariff B₀ s v₀ H (r.wt b.d) :=
    ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
  have hc := Motion.controlled h₁ h₂ hreg
  have hc' := hr.charges.1
  generalize hδ : (18718:ℕ) = δ at hc' hb
  let t := r.x-δ
  have ht' : 0 < t := by unfold t;omega
  have hq := base_pulse v₀
  have hlen : (pulse v₀-74879)*t < 2130706433 := by
    have ht₀ : t ≤ 37236 := by unfold t;omega
    exact lt_of_le_of_lt (Nat.mul_le_mul (show pulse v₀-74879 ≤ 15614 by omega) ht₀) (by decide)
  have hw : r.wt b.d ≤ 74879*t :=
    hc'.le.trans (Nat.mul_le_mul_right t hmax)
  have hstill : Still (M.differential d) D ((pulse v₀-74879)*t) H :=
    h.still hfee ht' (by
      have he : 74879*t+(pulse v₀-74879)*t=t*(pulse v₀) := by
        rw [← Nat.add_mul,Nat.add_sub_of_le (show 74879 ≤ pulse v₀ by omega),Nat.mul_comm]
      rw [←he]
      exact Nat.add_le_add_right hw _) (hjet.check hreg h₀ b hδ (by omega) hn)
      (fun z hz => Tangent.thickened (hreg z hz).velocity _) hc.deriv
  have htotal : 0 < (pulse v₀-74879)*t := Nat.mul_pos (by omega) ht'
  refine ⟨by simpa using hstill 0 htotal,?_⟩
  by_cases hz : affineDegree D ≤ 40000
  · exact h.tangent_lower hc hz (hv.trans hs) hv (by omega) (by omega) hjet.values
  by_cases hmid : affineDegree D ≤ (bound v₀:ℚ)*affineDegree G
  · by_cases hq' : 165 ≤ v₀ ∧ 900*affineDegree G ≤ affineDegree D
    · have hlim : bound v₀ = 188000 := by unfold bound;split_ifs <;> omega
      rw [hlim,Nat.cast_ofNat] at hmid
      exact h.tangent_dense hc hp hd hle ht hgd (le_of_not_ge hz) hq'.2 hmid hq'.1 hq.1 hs
    by_cases near : v₀ < 55 ∧ 640*affineDegree G ≤ affineDegree D
    · have hlim : bound v₀ = 5400 := by unfold bound;split_ifs <;> omega
      have hcost : 81000 ≤ pulse v₀ := by unfold pulse;split_ifs <;> omega
      rw [hlim,Nat.cast_ofNat] at hmid
      exact h.tangent_slim hc hp hd hle ht hgd (le_of_not_ge hz) near.2 hmid hv hcost hs
    exact h.tangent_wide hc hp hd hle ht hU hU' hU'' hdeg hR hR' hgd
      (le_of_not_ge hz) (use_pulse hv hmid (fun hh => le_of_not_ge fun hh' => hq' ⟨hh,hh'⟩)
        (fun hh => le_of_not_ge fun hh' => near ⟨hh,hh'⟩)) hs
  refine trace_tangent hp hd hle h.prime h.dim_eq ht hcheck hstill hlen ?_
  have hcost : H.totalDegree ≤ (pulse v₀-74879)*t*bound v₀ := by
    have hh := hfee.first
    rw [h.speeds.first] at hh
    exact (total_of_cap hh).trans ((Nat.mul_le_mul hw hs').trans (by
      have hbudget := Nat.mul_le_mul_right t (degree_budget (v:=v₀))
      rw [Nat.mul_right_comm 74879 438, Nat.mul_right_comm (pulse v₀-74879) (bound v₀)] at hbudget
      exact hbudget))
  calc
    _ ≤ (((pulse v₀-74879)*t*bound v₀:ℕ):ℚ)*affineDegree G :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcost) (affineDegree_nonneg _)
    _ = (((pulse v₀-74879)*t:ℕ):ℚ)*((bound v₀:ℚ)*affineDegree G) := by push_cast;ring
    _ < _ := mul_lt_mul_of_pos_left (lt_of_not_ge hmid) (by exact_mod_cast htotal)

end Aster71
end
