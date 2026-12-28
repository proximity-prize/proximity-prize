-- SweepPersist
import ProximityPrize.SubmissionLower.Slateord7_7
import ProximityPrize.SubmissionLower.SurfaceRank
set_option linter.all false
set_option Elab.async false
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
def pulse (v : ℕ) := if 181 ≤ v then 77263 else if 175 ≤ v then 77342 else if 165 ≤ v then 77552 else if 97 ≤ v then 79588 else if 55 ≤ v then 82651 else 90333
def bound (v : ℕ) := if 181 ≤ v then 14900 else if 175 ≤ v then 14400 else if 165 ≤ v then 13230 else if 97 ≤ v then 7400 else if 55 ≤ v then 4450 else 2225
theorem base_pulse (v : ℕ) : 77250 ≤ pulse v ∧ pulse v ≤ 90333 := by
  unfold pulse
  split_ifs <;> omega

theorem use_pulse {v : ℕ} {a b : ℚ} (hv : 25 ≤ v) (he : b ≤ (bound v:ℚ)*a) :
    SpanFits v (pulse v) a b := by
  unfold bound at he
  unfold pulse
  split
  · rename_i h
    rw [ite_eq_left h] at he
    exact Or.inl ⟨h,by decide,by simpa using he⟩
  rename_i ha₁
  rw [ite_eq_right ha₁] at he
  right
  split
  · rename_i h
    rw [ite_eq_left h] at he
    exact Or.inl ⟨h,by decide,by simpa using he⟩
  rename_i ha₀
  rw [ite_eq_right ha₀] at he
  right
  split
  · rename_i h
    rw [ite_eq_left h] at he
    exact Or.inl ⟨h,by decide,by simpa using he⟩
  rename_i h₀
  rw [ite_eq_right h₀] at he
  right
  split
  · rename_i h
    rw [ite_eq_left h] at he
    exact Or.inl ⟨h,by decide,by simpa using he⟩
  rename_i h
  rw [ite_eq_right h] at he
  split
  · rename_i h'
    rw [ite_eq_left h'] at he
    exact Or.inr (Or.inl ⟨h',by decide,by simpa using he⟩)
  rename_i h'
  rw [ite_eq_right h'] at he
  exact Or.inr (Or.inr ⟨hv,by decide,by simpa using he⟩)

theorem degree_budget {v : ℕ} :
    74968*456 ≤ (pulse v-74968)*bound v := by
  unfold pulse bound
  split_ifs <;> decide
/-- The residual plane after fixing the degree-nine factor has slope at most 164.
The determinant charge can use this smaller degree. -/
def slim (s v : ℕ) := if s ≤ 164 ∧ 55 ≤ v ∧ v < 97 then 77750 else pulse v
theorem slim_base (s v : ℕ) : 77250 ≤ slim s v ∧ slim s v ≤ 90333 := by
  unfold slim
  split
  · decide
  exact base_pulse _
theorem slim_span {s v : ℕ} {a b : ℚ} (hv : 25 ≤ v) (he : b ≤ (bound v:ℚ)*a) :
    SpanFits v (slim s v) a b := by
  unfold slim
  split
  · rename_i h
    have hu : bound v = 4450 := by unfold bound;split_ifs <;> omega
    rw [hu] at he
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2.1,by decide,by simpa using he⟩))))
  exact use_pulse hv he
theorem slim_budget {s v : ℕ} (hs : s ≤ 456) : 74968*s ≤ (slim s v-74968)*bound v := by
  unfold slim
  split
  · have hu : bound v = 4450 := by unfold bound;split_ifs <;> omega
    rw [hu]; omega
  exact (Nat.mul_le_mul_left _ hs).trans degree_budget

end Trace

open Trace in
theorem Trace.long_fit [CharP E 2130706433] {c₀ : ℕ} (h : Trace B₀ D T j₀ l s v₀ c₀)
    {i : Coord} (hjet : JetData f ι u d j₀ T i n) (h₀ : M.value = 0)
    (hreg : ∀ z ∈ T, M.Regular d (j₀ z))
    (h₁ : M.Small B₀.S s) (h₂ : M.Small B₀.T v₀)
    (hr : r.Valid b.d) (hn : 2*r.x ≤ n) (hmax : r.surface ≤ 74968)
    (hs : v₀ ≤ s) (hv : 25 ≤ v₀) (hq : 77250 ≤ c₀ ∧ c₀ ≤ 90333)
    (hs' : 74968*s ≤ (c₀-74968)*bound v₀)
    (hspan : ∀ a b : ℚ, b ≤ (bound v₀:ℚ)*a → SpanFits v₀ c₀ a b) (hl : l ≤ 49584)
    (hp : G.IsPrime) (hd : dim G = 2) (hgd : affineDegree G ≤ 1800000) (hle : G ≤ D)
    (ht : Tangent (M.differential d) G)
    (hU : Prime U) (hU' : U ∈ G) (hU'' : pderiv 3 U ≠ 0) (hdeg : U.totalDegree ≤ 229)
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
  generalize hδ : (18740:ℕ) = δ at hc' hb
  let t := r.x-δ
  have ht' : 0 < t := by unfold t;omega

  have hlen : (c₀-74968)*t < 2130706433 := by
    have ht₀ : t ≤ 37236 := by unfold t;omega
    exact lt_of_le_of_lt (Nat.mul_le_mul (show c₀-74968 ≤ 15614 by omega) ht₀) (by decide)
  have hw : r.wt b.d ≤ 74968*t :=
    hc'.le.trans (Nat.mul_le_mul_right t hmax)
  have hstill : Still (M.differential d) D ((c₀-74968)*t) H :=
    h.still hfee ht' (by
      have he : 74968*t+(c₀-74968)*t=t*c₀ := by
        rw [← Nat.add_mul,Nat.add_sub_of_le (show 74968 ≤ c₀ by omega),Nat.mul_comm]
      rw [←he]
      exact Nat.add_le_add_right hw _) (hjet.check hreg h₀ b hδ (by omega) hn)
      (fun z hz => Tangent.thickened (hreg z hz).velocity _) hc.deriv
  have htotal : 0 < (c₀-74968)*t := Nat.mul_pos (by omega) ht'
  refine ⟨by simpa using hstill 0 htotal,?_⟩
  by_cases hz : affineDegree D ≤ 40000
  · exact h.tangent_lower hc hz (hv.trans hs) hv (by omega) (by omega) hjet.values
  by_cases hmid : affineDegree D ≤ (bound v₀:ℚ)*affineDegree G
  · exact h.tangent_wide hc hp hd hle ht hU hU' hU'' hdeg hR hR' hgd
      (le_of_not_ge hz) (hspan _ _ hmid) hs
  refine trace_tangent hp hd hle h.prime h.dim_eq ht hcheck hstill hlen ?_
  have hcost : H.totalDegree ≤ (c₀-74968)*t*bound v₀ := by
    have hh := hfee.first
    rw [h.speeds.first] at hh
    exact (total_of_cap hh).trans ((Nat.mul_le_mul_right s hw).trans (by
      have hbudget := Nat.mul_le_mul_right t hs'
      rw [Nat.mul_right_comm 74968 s, Nat.mul_right_comm (c₀-74968) (bound v₀)] at hbudget
      exact hbudget))
  calc
    _ ≤ (((c₀-74968)*t*bound v₀:ℕ):ℚ)*affineDegree G :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcost) (affineDegree_nonneg _)
    _ = (((c₀-74968)*t:ℕ):ℚ)*((bound v₀:ℚ)*affineDegree G) := by push_cast;ring
    _ < _ := mul_lt_mul_of_pos_left (lt_of_not_ge hmid) (by exact_mod_cast htotal)

open Trace in
theorem Trace.wide_long [CharP E 2130706433] (h : Trace B₀ D T j₀ l s v₀ (pulse v₀))
    {i : Coord} (hjet : JetData f ι u d j₀ T i n) (h₀ : M.value = 0)
    (hreg : ∀ z ∈ T, M.Regular d (j₀ z))
    (h₁ : M.Small B₀.S s) (h₂ : M.Small B₀.T v₀)
    (hr : r.Valid b.d) (hn : 2*r.x ≤ n) (hmax : r.surface ≤ 74968)
    (hs : v₀ ≤ s) (hv : 25 ≤ v₀) (hs' : s ≤ 456) (hl : l ≤ 49584)
    (hp : G.IsPrime) (hd : dim G = 2) (hgd : affineDegree G ≤ 1800000) (hle : G ≤ D)
    (ht : Tangent (M.differential d) G)
    (hU : Prime U) (hU' : U ∈ G) (hU'' : pderiv 3 U ≠ 0) (hdeg : U.totalDegree ≤ 229)
    (hR : R ∈ G) (hR' : pderiv 3 R ∉ G)
    (hcheck : M.check d b ι u n r.x ∉ G) :
    M.check d b ι u n r.x ∈ D ∧
      Tangent (M.differential d) D  :=
  h.long_fit hjet h₀ hreg h₁ h₂ hr hn hmax hs hv (base_pulse v₀)
    ((Nat.mul_le_mul_left _ hs').trans degree_budget) (fun _ _ => use_pulse hv)
    hl hp hd hgd hle ht hU hU' hU'' hdeg hR hR' hcheck

open Trace in
theorem Trace.slim_long [CharP E 2130706433] (h : Trace B₀ D T j₀ l s v₀ (slim s v₀))
    {i : Coord} (hjet : JetData f ι u d j₀ T i n) (h₀ : M.value = 0)
    (hreg : ∀ z ∈ T, M.Regular d (j₀ z))
    (h₁ : M.Small B₀.S s) (h₂ : M.Small B₀.T v₀)
    (hr : r.Valid b.d) (hn : 2*r.x ≤ n) (hmax : r.surface ≤ 74968)
    (hs : v₀ ≤ s) (hv : 25 ≤ v₀) (hs' : s ≤ 456) (hl : l ≤ 49584)
    (hp : G.IsPrime) (hd : dim G = 2) (hgd : affineDegree G ≤ 1800000) (hle : G ≤ D)
    (ht : Tangent (M.differential d) G)
    (hU : Prime U) (hU' : U ∈ G) (hU'' : pderiv 3 U ≠ 0) (hdeg : U.totalDegree ≤ 229)
    (hR : R ∈ G) (hR' : pderiv 3 R ∉ G)
    (hcheck : M.check d b ι u n r.x ∉ G) :
    M.check d b ι u n r.x ∈ D ∧
      Tangent (M.differential d) D  :=
  h.long_fit hjet h₀ hreg h₁ h₂ hr hn hmax hs hv (slim_base s v₀)
    (slim_budget hs') (fun _ _ => slim_span hv)
    hl hp hd hgd hle ht hU hU' hU'' hdeg hR hR' hcheck

end Aster71
end
