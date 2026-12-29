import ProximityPrize.SubmissionLower.Arc018
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterPoleHigh71 -/
section
/-! Extra two-dimensional rate for a short regular scalar hypersurface
of derivative index six through ten. The rank bound only needs a
strict upper estimate for the leading coefficient. We take eleven
tenths of that coefficient to keep the ambient bound uniform. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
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

variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]

open MvPolynomial
variable {b₀ w₀ : ℕ}

/-- A surface rate is valid if the tangent test fits in the reserve assigned to it. -/
structure ReserveFresh (r : Rate) (d b s price extra steps : ℕ) : Prop where
  upper : (r.c+1)*(r.surface+extra) ≤ price^2
  room : r.wt d + steps ≤ (r.x-18788)*(r.surface+extra)
  size : steps < 2130706433
  positive : 0 < steps
  tangent : b*((37236*37236+2*37236)*s) ≤ steps*83000

def freshRate (b s : ℕ) := if b ≤ 10 ∧ s ≤ 18 then 87840 else if b ≤ 11 ∧ s ≤ 20 then 87867 else if b ≤ 12 ∧ s ≤ 22 then 87896 else if b ≤ 13 ∧ s ≤ 24 then 87927 else if b ≤ 14 ∧ s ≤ 26 then 87962 else if b ≤ 15 ∧ s ≤ 28 then 87999 else if b ≤ 18 ∧ s ≤ 34 then 88125 else if b ≤ 25 ∧ s ≤ 48 then 88548 else if b ≤ 28 ∧ s ≤ 54 then 88787 else if b ≤ 29 ∧ s ≤ 56 then 88880 else if b ≤ 30 ∧ s ≤ 58 then 88985 else if b ≤ 31 ∧ s ≤ 60 then 89094 else if b ≤ 32 ∧ s ≤ 62 then 89205 else if b ≤ 33 ∧ s ≤ 64 then 89320 else if b ≤ 34 ∧ s ≤ 66 then 89439 else if b ≤ 35 ∧ s ≤ 68 then 89561 else if b ≤ 36 ∧ s ≤ 70 then 89687 else if b ≤ 37 ∧ s ≤ 72 then 89816 else if b ≤ 38 ∧ s ≤ 74 then 89948 else 90083

theorem freshRate_floor (b s : ℕ) : 87840 ≤ freshRate b s := by
  unfold freshRate
  by_cases h : b ≤ 10 ∧ s ≤ 18
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 11 ∧ s ≤ 20
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 12 ∧ s ≤ 22
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 13 ∧ s ≤ 24
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 14 ∧ s ≤ 26
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 15 ∧ s ≤ 28
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 18 ∧ s ≤ 34
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 25 ∧ s ≤ 48
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 28 ∧ s ≤ 54
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 29 ∧ s ≤ 56
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 30 ∧ s ≤ 58
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 31 ∧ s ≤ 60
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 32 ∧ s ≤ 62
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 33 ∧ s ≤ 64
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 34 ∧ s ≤ 66
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 35 ∧ s ≤ 68
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 36 ∧ s ≤ 70
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 37 ∧ s ≤ 72
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 38 ∧ s ≤ 74
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  decide

theorem reserve_fresh_wide (hr : r.Valid b.d) (hb : b₀ ≤ 39) (hs : s ≤ 76) :
    ∃ extra steps, ReserveFresh r b.d b₀ s (freshRate b₀ s) extra steps := by
  have hc := hr.bounds.2.2.2.2.1
  have hp := hr.charges.2.2.1
  have hc_tight := hr.tight
  -- Interpolate the zero surcharge and the reserved 21 million steps.
  unfold freshRate
  by_cases h : b₀ ≤ 10 ∧ s ≤ 18
  · rw [if_pos h]
    refine ⟨178,3007072,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.charges.1
      rw [Nat.mul_comm r.surface] at h₁
      have h₂ := hr.fresh_cost
      rw [Nat.mul_add] at h₂ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  rw [if_neg h]
  by_cases h : b₀ ≤ 11 ∧ s ≤ 20
  · rw [if_pos h]
    refine ⟨218,3675310,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.charges.1
      rw [Nat.mul_comm r.surface] at h₁
      have h₂ := hr.fresh_cost
      rw [Nat.mul_add] at h₂ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  rw [if_neg h]
  by_cases h : b₀ ≤ 12 ∧ s ≤ 22
  · rw [if_pos h]
    refine ⟨261,4410372,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.charges.1
      rw [Nat.mul_comm r.surface] at h₁
      have h₂ := hr.fresh_cost
      rw [Nat.mul_add] at h₂ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  rw [if_neg h]
  by_cases h : b₀ ≤ 13 ∧ s ≤ 24
  · rw [if_pos h]
    refine ⟨308,5212258,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.charges.1
      rw [Nat.mul_comm r.surface] at h₁
      have h₂ := hr.fresh_cost
      rw [Nat.mul_add] at h₂ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  rw [if_neg h]
  by_cases h : b₀ ≤ 14 ∧ s ≤ 26
  · rw [if_pos h]
    refine ⟨360,6080968,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.charges.1
      rw [Nat.mul_comm r.surface] at h₁
      have h₂ := hr.fresh_cost
      rw [Nat.mul_add] at h₂ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  rw [if_neg h]
  by_cases h : b₀ ≤ 15 ∧ s ≤ 28
  · rw [if_pos h]
    refine ⟨415,7016501,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.charges.1
      rw [Nat.mul_comm r.surface] at h₁
      have h₂ := hr.fresh_cost
      rw [Nat.mul_add] at h₂ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  rw [if_neg h]
  by_cases h : b₀ ≤ 18 ∧ s ≤ 34
  · rw [if_pos h]
    refine ⟨604,10224044,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.charges.1
      rw [Nat.mul_comm r.surface] at h₁
      have h₂ := hr.fresh_cost
      rw [Nat.mul_add] at h₂ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  rw [if_neg h]
  by_cases h : b₀ ≤ 25 ∧ s ≤ 48
  · rw [if_pos h]
    refine ⟨1240,21000000,?_,hr.fresh_cost,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  rw [if_neg h]
  by_cases h : b₀ ≤ 28 ∧ s ≤ 54
  · rw [if_pos h]
    refine ⟨1601,25400000,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.fresh_cost
      have h₂ := hr.bounds.2.1
      rw [Nat.mul_add] at h₁ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  rw [if_neg h]
  by_cases h : b₀ ≤ 29 ∧ s ≤ 56
  · rw [if_pos h]
    refine ⟨1742,27130470,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.fresh_cost
      have h₂ := hr.bounds.2.1
      rw [Nat.mul_add] at h₁ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  rw [if_neg h]
  by_cases h : b₀ ≤ 30 ∧ s ≤ 58
  · rw [if_pos h]
    refine ⟨1901,29068360,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.fresh_cost
      have h₂ := hr.bounds.2.1
      rw [Nat.mul_add] at h₁ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  rw [if_neg h]
  by_cases h : b₀ ≤ 31 ∧ s ≤ 60
  · rw [if_pos h]
    refine ⟨2065,31073075,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.fresh_cost
      have h₂ := hr.bounds.2.1
      rw [Nat.mul_add] at h₁ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  rw [if_neg h]
  by_cases h : b₀ ≤ 32 ∧ s ≤ 62
  · rw [if_pos h]
    refine ⟨2234,33144613,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.fresh_cost
      have h₂ := hr.bounds.2.1
      rw [Nat.mul_add] at h₁ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  rw [if_neg h]
  by_cases h : b₀ ≤ 33 ∧ s ≤ 64
  · rw [if_pos h]
    refine ⟨2409,35282975,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.fresh_cost
      have h₂ := hr.bounds.2.1
      rw [Nat.mul_add] at h₁ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  rw [if_neg h]
  by_cases h : b₀ ≤ 34 ∧ s ≤ 66
  · rw [if_pos h]
    refine ⟨2590,37488161,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.fresh_cost
      have h₂ := hr.bounds.2.1
      rw [Nat.mul_add] at h₁ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  rw [if_neg h]
  by_cases h : b₀ ≤ 35 ∧ s ≤ 68
  · rw [if_pos h]
    refine ⟨2776,39760171,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.fresh_cost
      have h₂ := hr.bounds.2.1
      rw [Nat.mul_add] at h₁ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  rw [if_neg h]
  by_cases h : b₀ ≤ 36 ∧ s ≤ 70
  · rw [if_pos h]
    refine ⟨2967,42099004,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.fresh_cost
      have h₂ := hr.bounds.2.1
      rw [Nat.mul_add] at h₁ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  rw [if_neg h]
  by_cases h : b₀ ≤ 37 ∧ s ≤ 72
  · rw [if_pos h]
    refine ⟨3164,44504662,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.fresh_cost
      have h₂ := hr.bounds.2.1
      rw [Nat.mul_add] at h₁ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  rw [if_neg h]
  by_cases h : b₀ ≤ 38 ∧ s ≤ 74
  · rw [if_pos h]
    refine ⟨3366,46977143,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.fresh_cost
      have h₂ := hr.bounds.2.1
      rw [Nat.mul_add] at h₁ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  rw [if_neg h]
  refine ⟨3574,49516448,?_,?_,by decide,by decide,?_⟩
  · rw [Nat.mul_add]
    omega
  · have h₁ := hr.fresh_cost
    have h₂ := hr.bounds.2.1
    rw [Nat.mul_add] at h₁ ⊢
    omega
  · exact (Nat.mul_le_mul hb (Nat.mul_le_mul_left _ hs)).trans (by decide)

theorem reserve_fresh (hr : r.Valid b.d) (hb : b₀ ≤ 28) (hs : s ≤ 54) :
    ∃ extra steps, ReserveFresh r b.d b₀ s (freshRate b₀ s) extra steps :=
  reserve_fresh_wide hr (hb.trans (by decide)) (hs.trans (by decide))

variable {steps extra price : ℕ}

theorem ReserveFresh.money (h : ReserveFresh r b.d b₀ s price extra steps) :
    ((r.c+1:ℚ)/l)*((↑(r.surface+extra:ℕ):ℚ)/l) ≤ (price:ℚ)^2/(l:ℚ)^2 := by
  rw [div_mul_div_comm,pow_two (l:ℚ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast h.upper

theorem Heavy.weakerFresh {c : ℚ} (h : Heavy B₀ D T j₀ s v₀ l c (r.surface+extra)) :
    Heavy B₀ D T j₀ s v₀ l c r.surface := by
  refine ⟨h.prime,h.dim_eq,h.sites,h.scale,h.left,h.right,h.pos,h.curves,?_⟩
  intro h'
  apply h.excess
  exact cap_mono h' (fun _ => le_rfl) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (Nat.le_add_right _ _)) (by positivity)) h.pos) (coeff_nonneg h.dim_eq.le))

theorem Heavy.poleFresh [CharP E 2130706433]
    (spec : ReserveFresh r b.d b₀ s price extra steps)
    (h : Heavy B₀ D T j₀ s v₀ l ((r.c+1:ℚ)/l) (r.surface+extra))
    (hr : r.Valid b.d) (hn : 2*r.x ≤ n)
    (hJ : JetData f ι u d j₀ T 3 n)
    (hm : ∀ z ∈ T,(scalarMotion d R).Regular d (j₀ z))
    (hs : Speeds B₀ l s v₀) (h₁ : (scalarMotion d R).Small B₀.S s)
    (h₂ : (scalarMotion d R).Small B₀.T v₀)
    (hv : 7 ≤ v₀) (hs' : v₀ ≤ s)
    (hR : R ∈ D) (hq : Prime R) (hdeg : R.totalDegree ≤ b₀) (hbnd : b₀ ≤ 39)
    (hsep : pderiv 3 R ∉ D)
    (hf : (scalarMotion d R).check d b ι u n r.x ∉ Ideal.span {R}) :
    Invariant D T b ι u d j₀ n r B₀ l s v₀ R := by
  let M₀ := scalarMotion d R
  let Q := M₀.check d b ι u n r.x
  obtain ⟨hb,hx,_,_,_,ht,_⟩ := hr.bounds
  have h' : b.d ≤ r.x := by omega
  have hfee : Tariff B₀ s v₀ Q (r.wt b.d) :=
    ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
  have hw : 18788 < r.x := by omega
  have he := spec.room
  generalize hδ : (18788:ℕ) = δ₁ at hw he
  have hc := Motion.controlled h₁ h₂ hm
  have hQ : Still (M₀.differential d) D steps Q := h.still hfee
    (t:=r.x-δ₁) (by omega) he (hJ.check hm rfl b hδ hw.le hn)
    (fun z hz => Tangent.thickened (hm z hz).velocity _) hc.deriv
  refine ⟨h.weakerFresh,hJ,hR,hsep,hm,h₁,h₂,?_,hQ 0 spec.positive⟩
  have hzero : Tangent (M₀.differential d) (Ideal.span {R}) :=
    Tangent.principal (by unfold M₀;rw [scalar_fixed];exact Ideal.zero_mem _)
  have hT := hzero.inside ((Ideal.span_singleton_le_iff_mem _).mpr hR)
    (Ideal.mem_span_singleton_self R)
  by_cases hl : affineDegree D ≤ 83000
  · refine Tangent.low h.prime h.dim_eq hq hR hsep (hT 100)
      (p:=2130706433) (by decide) (by omega) ?_
    intro F hF hF'
    have hh : F.totalDegree ≤ 83000 := by exact_mod_cast hF'.trans hl
    have ht' : Tariff B₀ s v₀ F 41500 := by
      constructor
      · rw [hs.first]
        exact (WeightCap.of_total hh).mono (by omega)
      rw [hs.second]
      exact (weight_ordinary (k:=3) (fun i => by omega) _).mono (by omega)
    exact h.still ht' (t:=1) (by decide) (by omega)
      (fun z hz => thick_one.mpr (h.sites z hz _ hF)) hc.samples hc.deriv
  apply Tangent.test h.prime h.dim_eq hq hf (hT steps) hQ (p:=2130706433) spec.size
  have hd : Q.totalDegree ≤ (37236*37236+2*37236)*s := by
    have ht' := hfee.first
    rw [hs.first] at ht'
    have ha := hr.bounds.2.2.1
    have hw' : r.wt b.d ≤ 37236*37236+2*37236 :=
      (Nat.sub_le _ _).trans (Nat.add_le_add (Nat.mul_le_mul ha ha) (Nat.mul_le_mul_left _ ha))
    exact (total_of_cap ht').trans (Nat.mul_le_mul_right _ hw')
  have hq' : (R.totalDegree:ℚ)*Q.totalDegree ≤ steps*83000 := by
    exact_mod_cast (Nat.mul_le_mul hdeg hd).trans spec.tangent
  change (R.totalDegree:ℚ)*Q.totalDegree < _
  exact lt_of_le_of_lt hq' (mul_lt_mul_of_pos_left (lt_of_not_ge hl) (by exact_mod_cast spec.positive))

end Aster71
end
end

/- AsterPoleAmbient71 -/
section
/-! The shifted determinant does not vanish identically on a small
hypersurface carrying a large regular sample. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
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

variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]

open MvPolynomial
variable {b₀ w₀ : ℕ}

theorem JetData.ambientFreshWide
    (h : JetData f ι (ν Polynomial.X) d j₀ T 3 n) (hb : PhysicalBase k d ι n)
    (hr : r.Valid b.d) (ht₀ : 1 < T.card) (ht : 13700000000000*v₀^2*R.totalDegree < T.card)
    (hq : Prime R) (hR : ShortEq k R)
    (hv : ∀ z ∈ T,eval (j₀ z) R = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hW : (scalarMotion d R).Small Fin.val v₀) (hv₀ : 0 < v₀) :
    (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x ∉ Ideal.span {R} := by
  intro hc
  have hp := Ideal.isPrime_span_singleton_of_prime hq
  have hd : dim (Ideal.span {R}) = 3 := by
    have hh := natDegree_affineHilbertPolynomial_span_singleton_add_one hq.ne_zero hp.ne_top
    rw [Nat.card_eq_fintype_card,Fintype.card_fin] at hh
    exact Nat.succ.inj hh
  have hs (z : K) (hz : z ∈ T) : j₀ z ∈ zeroLocus E (Ideal.span {R}) := by
    intro F hF
    rw [aeval_eq_eval]
    exact (Ideal.span_singleton_le_iff_mem (RingHom.ker (eval (j₀ z)))).mpr (hv z hz) hF
  have hm (z : K) (hz : z ∈ T) : (scalarMotion d R).Regular d (j₀ z) :=
    (h.aligned z hz).full_regular (hv z hz) (ha z hz)
  have ht' : Tangent ((scalarMotion d R).differential d) (Ideal.span {R}) :=
    Tangent.principal (by rw [scalar_fixed];exact Ideal.zero_mem _)
  have hn := hb.length
  have hx := hr.bounds.2.2.1
  obtain ⟨F,inst,φ,he,⟨g⟩⟩ := h.assemble rfl hm hr (by omega) hp ht₀ hs ht'
    (by rw [scalar_rate,sub_self];exact Ideal.zero_mem _) hc
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hseen : ∀ z ∈ T,Sees φ (scalarMotion d R) g.deriv (j₀ z) := by
    intro z _ A _ _ e
    exact point_le fun i => e i (g.orbit.lower i)
  have hG : R ∈ RingHom.ker φ := he ▸ Ideal.mem_span_singleton_self R
  have hd' : dim (RingHom.ker φ) = 3 := he ▸ hd
  have hg := g.covered (lifted E) hbase h rfl hm hseen (by rwa [←he]) hx (by omega)
  let L := (affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hl : 0 < L := leadingCoeff_affineHilbertPolynomial_pos (RingHom.ker_isPrime φ).ne_top
  obtain ⟨κ₀,hι⟩ := hb.inclusion
  have hu := g.scalar_rank (m:=2) hbase hι hb.deriv h.fresh hb.char hr (by omega) hb.upper
    hW (fun i hi => by omega) hv₀ hG hR (chart_three hG hR hq.ne_zero) hd'
    (e:=11*L/10) (by change L<11*L/10;linarith)
    (a:=7700000000*(v₀:ℚ)^2*L) (by
      push_cast
      norm_num
      linarith only [show 0 < (v₀:ℚ)^2*L by positivity])
  have hu' := hg.mass (RingHom.ker_isPrime φ) hd' (by decide)
    (fun z hz => ⟨0,regular_three (by rw [←he];exact hs z hz) hG (ha z hz)⟩) hu
    (b:=13700000000000*(v₀:ℚ)^2*L) (by
      norm_num [Nat.factorial]
      linarith only [show 0 < (v₀:ℚ)^2*L by positivity])
  rw [←he] at hu'
  have hh := cap_points (by simp) hs hu'
  have he' : (6:ℚ)*L = R.totalDegree := by
    have hh' := affineDegree_span_singleton hq.ne_zero
    rw [he,affineDegree,show (affineHilbertPolynomial (RingHom.ker φ)).natDegree = 3 from hd'] at hh'
    simpa [Nat.factorial,L] using hh'
  norm_num [Nat.factorial] at hh
  have hh' : (T.card:ℚ) ≤ 13700000000000*(v₀:ℚ)^2*R.totalDegree := by
    rw [←he']
    convert hh using 1 <;> ring
  exact (not_lt_of_ge hh') (by exact_mod_cast ht)

theorem JetData.ambientFresh
    (h : JetData f ι (ν Polynomial.X) d j₀ T 3 n) (hb : PhysicalBase k d ι n)
    (hr : r.Valid b.d) (ht : 60000000000000000 ≤ T.card ∧ (v₀ ≤ 7 ∨ 90000000000000000 ≤ T.card))
    (hq : Prime R) (hdeg : R.totalDegree ≤ 28) (hR : ShortEq k R)
    (hv : ∀ z ∈ T,eval (j₀ z) R = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hW : (scalarMotion d R).Small Fin.val v₀) (hv₀ : 0 < v₀)
    (hmax : v₀ ≤ 15 ∨ v₀ ≤ 17 ∧ R.totalDegree ≤ 21 ∨ v₀ ≤ 19 ∧ R.totalDegree ≤ 15) :
    (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x ∉ Ideal.span {R} := by
  refine h.ambientFreshWide hb hr (by have := ht.1;omega) ?_ hq hR hv ha hW hv₀
  rcases ht with ⟨ht,hv₇|ht'⟩
  · rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hv₇ 2) hdeg)).trans_lt
      (lt_of_lt_of_le (by decide : 13700000000000*(7^2*28) < 60000000000000000) ht)
  have hbnd : v₀^2*R.totalDegree ≤ 6300 := by
    rcases hmax with hmax|⟨hv,hb⟩|⟨hv,hb⟩
    · exact (Nat.mul_le_mul (Nat.pow_le_pow_left hmax 2) hdeg).trans (by decide)
    · exact (Nat.mul_le_mul (Nat.pow_le_pow_left hv 2) hb).trans (by decide)
    · exact (Nat.mul_le_mul (Nat.pow_le_pow_left hv 2) hb).trans (by decide)
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ hbnd).trans_lt
    (lt_of_lt_of_le (by decide : 13700000000000*6300 < 90000000000000000) ht')

end Aster71
end
end

/- AsterPoleSurface71 -/
section
/-! Regular samples on a sufficiently populated hypersurface enjoy the
smaller square rate without a second physical equation. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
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

variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]

open MvPolynomial
variable {b₀ w₀ : ℕ}

theorem JetData.pole_surfaceFresh [CharP E 2130706433]
    (h : JetData f ι (ν Polynomial.X) d j₀ T 3 n) (hb : PhysicalBase k d ι n)
    (hr : r.Valid b.d) (ht₀ : 1 < T.card) (ht : 13700000000000*v₀^2*b₀ < T.card)
    (hq : Prime R) (hR : ShortEq k R)
    (hv : ∀ z ∈ T,eval (j₀ z) R = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hs : Speeds B₀ l s v₀) (hl : l ≤ 49584) (h3 : 3 ∣ l)
    (hdeg : Law R 3 b₀ w₀) (hi : 3 ∈ R.vars) (hmax : b₀ ≤ 39)
    (hb₀ : 2*(b₀-1) ≤ s) (hw₀ : 2*(w₀-3)+1 ≤ v₀)
    (hv₀ : 7 ≤ v₀) (hs' : v₀ ≤ s) (hmax' : s ≤ 76) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 ((freshRate b₀ s:ℚ)^2/(l:ℚ)^2) := by
  obtain ⟨κ₀,hι⟩ := hb.inclusion
  have ht' := (Nat.mul_le_mul_left (13700000000000*v₀^2) hdeg.ordinary).trans_lt ht
  have hf := h.ambientFreshWide hb hr ht₀ ht' hq hR hv ha (hdeg.second (d:=d) hw₀) hs.index
  have h₁ : (scalarMotion d R).Small B₀.S s :=
    by rw [hs.first];exact hdeg.first hs.ordinary hb₀
  have h₂ : (scalarMotion d R).Small B₀.T v₀ :=
    by rw [hs.second];exact hdeg.second hw₀
  have hn := hb.length
  have hc := hr.bounds.2.2.2.1
  have hx := hr.bounds.2.2.1
  have ht' := hr.bounds.2.2.2.2.2.2.2.2.2.1
  have hcurve := h.curve hdeg hi (p:=2130706433) (by omega) hs hb₀ hw₀ hr (by omega) (by omega)
  obtain ⟨extra,steps,spec⟩ := reserve_fresh_wide hr hmax hmax'
  refine RateCap.mono ?_ spec.money
  intro D hD hp hd
  rw [←load_incident]
  let U := incident D T j₀
  have hu : U ⊆ T := incident_sub
  have hsites (z : K) (hz : z ∈ U) : j₀ z ∈ zeroLocus E D := (mem_incident.mp hz).2
  have hreg (z : K) (hz : z ∈ U) : (scalarMotion d R).Regular d (j₀ z) :=
    (h.aligned z (hu hz)).full_regular (hv z (hu hz)) (ha z (hu hz))
  by_contra hh
  have hH : Heavy B₀ D U j₀ s v₀ l ((r.c+1:ℚ)/l) (r.surface+extra) :=
    ⟨hp,hd,hsites,hs.pos,hs.horizontal,hs.vertical,by positivity,
      (hcurve.restrict hD).sub hu,hh⟩
  have hD' := hD (Ideal.mem_span_singleton_self R)
  have hsep : pderiv 3 R ∉ D := by
    intro h'
    have he : U.card = 0 := card_eq_zero.mpr (eq_empty_of_forall_notMem
      (fun z hz => ha z (hu hz) (by rw [←aeval_eq_eval];exact hsites z hz _ h')))
    exact hh (load_unit hd (by rw [he,Nat.cast_zero];positivity))
  have hI := hH.poleFresh spec hr (by omega) (h.sub hu (le_refl 3)) hreg hs h₁ h₂ hv₀ hs'
    hD' hq hdeg.ordinary hmax hsep hf
  exact hI.closed hι hb.deriv hb.char hr (by omega) hb.upper hs.index hl h3 hs.second
    (fun i => by rw [hs.first,mul_one];exact (Nat.mul_le_mul_left _ hs').trans hs.horizontal)
    hs.vertical hR (chart_two hD' hR hq hf hI.singular (Or.inr rfl))

end Aster71
end
end

/- AsterBandRate71 -/
section
/-! The three scalar surface bounds with a common
scale. All are used with the same curve estimate. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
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

variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]

namespace Census
open MvPolynomial
variable {b₀ u₀ : ℕ} {w₀ : K → ℕ} {a₀ : ℚ}
  [CharP E 2130706433]

namespace Band
variable (h : Band B₀ R b₀ u₀ s v₀ l)
include h

theorem poleFresh (hr : r.Valid b.d)
    (hp : PhysicalBase k d ι n)
    (hj : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (ht₀ : 1 < T.card) (ht : 13700000000000*v₀^2*b₀ < T.card) (hR : ShortEq k R)
    (hv : ∀ z ∈ T,eval (j₀ z) R = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hb : b₀ ≤ 39) (hv₀ : 7 ≤ v₀) (hs : v₀ ≤ s) (hs' : s ≤ 76) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 ((freshRate b₀ s:ℚ)^2/(l:ℚ)^2) := by
  exact hj.pole_surfaceFresh hp hr ht₀ ht h.prime hR hv ha h.speed
    h.scale h.multiple h.law h.active hb h.deg h.indexSpeed hv₀ hs hs'

end Band
end Census
end Aster71
end
end
