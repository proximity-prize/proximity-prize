import ProximityPrize.SubmissionLower.Arc018
import ProximityPrize.SubmissionLower.Arc028
import ProximityPrize.SubmissionLower.Arc037
set_option linter.all false
set_option Elab.async false

section AgMerge_Arc117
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
  room : r.wt d + steps ≤ (r.x-18740)*(r.surface+extra)
  size : steps < 2130706433
  positive : 0 < steps
  tangent : b*((37236*37236+2*37236)*s) ≤ steps*83000

def freshRate (b s : ℕ) := if b ≤ 10 ∧ s ≤ 18 then 87636 else if b ≤ 11 ∧ s ≤ 20 then 87661 else if b ≤ 12 ∧ s ≤ 22 then 87689 else if b ≤ 13 ∧ s ≤ 24 then 87719 else if b ≤ 14 ∧ s ≤ 26 then 87752 else if b ≤ 25 ∧ s ≤ 48 then 88315 else 88554

theorem reserve_fresh (hr : r.Valid b.d) (hb : b₀ ≤ 28) (hs : s ≤ 54) :
    ∃ extra steps, ReserveFresh r b.d b₀ s (freshRate b₀ s) extra steps := by
  have hc := hr.bounds.2.2.2.2.1
  have hp := hr.charges.2.2.1
  -- Interpolate the zero surcharge and the reserved 21 million steps.
  unfold freshRate
  split
  next h =>
    refine ⟨171,3007072,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.charges.1
      rw [Nat.mul_comm r.surface] at h₁
      have h₂ := hr.fresh_cost
      rw [Nat.mul_add] at h₂ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  split
  next h =>
    refine ⟨209,3675310,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.charges.1
      rw [Nat.mul_comm r.surface] at h₁
      have h₂ := hr.fresh_cost
      rw [Nat.mul_add] at h₂ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  split
  next h =>
    refine ⟨250,4410372,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.charges.1
      rw [Nat.mul_comm r.surface] at h₁
      have h₂ := hr.fresh_cost
      rw [Nat.mul_add] at h₂ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  split
  next h =>
    refine ⟨296,5212258,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.charges.1
      rw [Nat.mul_comm r.surface] at h₁
      have h₂ := hr.fresh_cost
      rw [Nat.mul_add] at h₂ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  split
  next h =>
    refine ⟨345,6080968,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.charges.1
      rw [Nat.mul_comm r.surface] at h₁
      have h₂ := hr.fresh_cost
      rw [Nat.mul_add] at h₂ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  split
  next h =>
    refine ⟨1190,21000000,?_,hr.fresh_cost,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  refine ⟨1550,25400000,?_,?_,by decide,by decide,?_⟩
  · rw [Nat.mul_add]
    omega
  · have h₁ := hr.fresh_cost
    have h₂ := hr.bounds.2.1
    rw [Nat.mul_add] at h₁ ⊢
    omega
  · exact (Nat.mul_le_mul hb (Nat.mul_le_mul_left _ hs)).trans (by decide)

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
    (hv : 7 ≤ v₀) (hs' : v₀ ≤ s) (hmax : s ≤ 54)
    (hR : R ∈ D) (hq : Prime R) (hdeg : R.totalDegree ≤ b₀) (hbnd : b₀ ≤ 28)
    (hsep : pderiv 3 R ∉ D)
    (hf : (scalarMotion d R).check d b ι u n r.x ∉ Ideal.span {R}) :
    Invariant D T b ι u d j₀ n r B₀ l s v₀ R := by
  let M₀ := scalarMotion d R
  let Q := M₀.check d b ι u n r.x
  obtain ⟨hb,hx,_,_,_,ht,_⟩ := hr.bounds
  have h' : b.d ≤ r.x := by omega
  have hfee : Tariff B₀ s v₀ Q (r.wt b.d) :=
    ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
  have hw : 18740 < r.x := by omega
  have he := spec.room
  generalize hδ : (18740:ℕ) = δ₁ at hw he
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

theorem JetData.ambientFresh
    (h : JetData f ι (ν Polynomial.X) d j₀ T 3 n) (hb : PhysicalBase k d ι n)
    (hr : r.Valid b.d) (ht : 60000000000000000 ≤ T.card ∧ (v₀ ≤ 7 ∨ 90000000000000000 ≤ T.card))
    (hq : Prime R) (hdeg : R.totalDegree ≤ 28) (hR : ShortEq k R)
    (hv : ∀ z ∈ T,eval (j₀ z) R = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hW : (scalarMotion d R).Small Fin.val v₀) (hv₀ : 0 < v₀) (hmax : v₀ ≤ 15 ∨ v₀ ≤ 17 ∧ R.totalDegree ≤ 21 ∨ v₀ ≤ 19 ∧ R.totalDegree ≤ 15) :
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
  obtain ⟨F,inst,φ,he,⟨g⟩⟩ := h.assemble rfl hm hr (by omega) hp (by omega) hs ht'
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
  rcases ht with ⟨ht,ht'|ht'⟩
  · have ht'' : (60000000000000000:ℚ) ≤ T.card := by exact_mod_cast ht
    have hm' : (v₀:ℚ)^2*R.totalDegree ≤ 7^2*28 := by
      exact_mod_cast Nat.mul_le_mul (Nat.pow_le_pow_left ht' 2) hdeg
    rw [←he'] at hm'
    linarith only [ht'',hh,hm']
  have ht'' : (90000000000000000:ℚ) ≤ T.card := by exact_mod_cast ht'
  have hm' : (v₀:ℚ)^2*R.totalDegree ≤ 6300 := by
    have hbnd : v₀^2*R.totalDegree ≤ 6300 := by
      rcases hmax with hmax|⟨hv,hb⟩|⟨hv,hb⟩
      · exact (Nat.mul_le_mul (Nat.pow_le_pow_left hmax 2) hdeg).trans (by decide)
      · exact (Nat.mul_le_mul (Nat.pow_le_pow_left hv 2) hb).trans (by decide)
      · exact (Nat.mul_le_mul (Nat.pow_le_pow_left hv 2) hb).trans (by decide)
    exact_mod_cast hbnd
  rw [←he'] at hm'
  linarith only [ht'',hh,hm']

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
    (hr : r.Valid b.d) (ht : 60000000000000000 ≤ T.card ∧ (v₀ ≤ 7 ∨ 90000000000000000 ≤ T.card))
    (hq : Prime R) (hR : ShortEq k R)
    (hv : ∀ z ∈ T,eval (j₀ z) R = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hs : Speeds B₀ l s v₀) (hl : l ≤ 49584) (h3 : 3 ∣ l)
    (hdeg : Law R 3 b₀ w₀) (hi : 3 ∈ R.vars) (hmax : b₀ ≤ 28)
    (hb₀ : 2*(b₀-1) ≤ s) (hw₀ : 2*(w₀-3)+1 ≤ v₀)
    (hv₀ : 7 ≤ v₀) (hv' : v₀ ≤ 15 ∨ v₀ ≤ 17 ∧ b₀ ≤ 21 ∨ v₀ ≤ 19 ∧ b₀ ≤ 15) (hs' : v₀ ≤ s) (hmax' : s ≤ 54) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 ((freshRate b₀ s:ℚ)^2/(l:ℚ)^2) := by
  obtain ⟨κ₀,hι⟩ := hb.inclusion
  have hf := h.ambientFresh hb hr ht hq (hdeg.ordinary.trans hmax) hR hv ha
    (hdeg.second (d:=d) hw₀) hs.index (by
      rcases hv' with hl|⟨hl,hb⟩|⟨hl,hb⟩
      · exact Or.inl hl
      · exact Or.inr (Or.inl ⟨hl,hdeg.ordinary.trans hb⟩)
      · exact Or.inr (Or.inr ⟨hl,hdeg.ordinary.trans hb⟩))
  have h₁ : (scalarMotion d R).Small B₀.S s :=
    by rw [hs.first];exact hdeg.first hs.ordinary hb₀
  have h₂ : (scalarMotion d R).Small B₀.T v₀ :=
    by rw [hs.second];exact hdeg.second hw₀
  have hn := hb.length
  have hc := hr.bounds.2.2.2.1
  have hx := hr.bounds.2.2.1
  have ht' := hr.bounds.2.2.2.2.2.2.2.2.2.1
  have hcurve := h.curve hdeg hi (p:=2130706433) (by omega) hs hb₀ hw₀ hr (by omega) (by omega)
  obtain ⟨extra,steps,spec⟩ := reserve_fresh hr hmax hmax'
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
  have hI := hH.poleFresh spec hr (by omega) (h.sub hu (le_refl 3)) hreg hs h₁ h₂ hv₀ hs' hmax'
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
    (ht : 60000000000000000 ≤ T.card ∧ (v₀ ≤ 7 ∨ 90000000000000000 ≤ T.card)) (hR : ShortEq k R)
    (hv : ∀ z ∈ T,eval (j₀ z) R = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hb : b₀ ≤ 28) (hv₀ : 7 ≤ v₀) (hv' : v₀ ≤ 15 ∨ v₀ ≤ 17 ∧ b₀ ≤ 21 ∨ v₀ ≤ 19 ∧ b₀ ≤ 15) (hs : v₀ ≤ s) (hs' : s ≤ 54) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 ((freshRate b₀ s:ℚ)^2/(l:ℚ)^2) := by
  exact hj.pole_surfaceFresh hp hr ht h.prime hR hv ha h.speed
    h.scale h.multiple h.law h.active hb h.deg h.indexSpeed hv₀ hv' hs hs'

end Band
end Census
end Aster71
end
end
end AgMerge_Arc117

section AgMerge_JointToll
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

theorem jump_score (hf : f ≠ 0) {x : Φ} (hs : score v 0 f < v.val x) :
    score v 0 f + 1 ≤ v.val x := by
  obtain ⟨j,_,he,_⟩ := v.first 0 hf
  rw [zero_mul, add_zero] at he
  rw [←he] at hs ⊢
  exact v.jump hs

theorem discrete_shift (hz : Holds v z 0) (hμ : 0 < μ) (hf : f ≠ 0)
    (he : 0 ≤ η) (ht : η*lift v μ z f ≤ 1) :
    Prices v η (taylor z f) f.natDegree (score v 0 f) (lift v μ z f) := by
  have hp := price_shift hz hμ hf
  refine ⟨hp.low,hp.high,hp.plain,fun i hi => ?_⟩
  rcases le_or_gt (lift v μ z f) (i:ℚ) with h|h
  · linarith only [hp.plain i hi,mul_le_mul_of_nonneg_left h he]
  have hj := jump_score hf (show score v 0 f < v.val ((taylor z f).coeff i) by
    linarith only [hp.tilt i hi,mul_lt_mul_of_pos_left h hμ])
  linarith only [hj,ht,mul_nonneg he (Nat.cast_nonneg (α:=ℚ) i)]

theorem moving_gain_capped (hv : Steady v δ) (hz : Holds v z 0) (hc : δ z=0) (hμ : 0<μ)
    (hu : 0≤score v 0 h) (hh : h≠0) (hf : f∈parts h) (hl : h.natDegree≤l)
    (ha : 0<lift v μ z f) (he : coeffDer δ f≠0) :
    Holds v (moving δ h l a) (((min a (copies h f):ℕ):ℚ)*copies h f) := by
  have step (g) (hg : g ∈ parts h) :
      Holds v (trial δ h g l^quota δ h a g)
        (l*(copies h g*score v 0 g)+(if g=f then ((min a (copies h f):ℕ):ℚ)*copies h f else 0)) := by
    by_cases hgf : g=f
    · subst g
      rw [quota,ite_eq_left he,ite_eq_left rfl]
      refine ((strong_trial hv hz hc hμ hu hh hf hl ha).pow (min a (copies h f))).mono ?_
      have h₁ : ((min a (copies h f):ℕ):ℚ)≤copies h f := Nat.cast_le.mpr (min_le_right ..)
      have h₃ := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℚ) l)
        (monic_nonpos v (good hh hf).2.1)
      have h₄ := mul_le_mul_of_nonpos_right h₁ h₃
      linarith only [h₄]
    rw [ite_eq_right hgf,add_zero]
    refine ((basic_trial hv hu g l).pow (quota δ h a g)).mono ?_
    have h₁ : (quota δ h a g:ℚ)≤copies h g := by exact_mod_cast (quota_le δ h a g).1
    have h₂ := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℚ) l)
      (monic_nonpos v (good hh hg).2.1)
    rw [mul_left_comm (l:ℚ)]
    exact mul_le_mul_of_nonpos_right h₁ h₂
  have hs := Holds.prod step
  rw [sum_add_distrib,←mul_sum,sum_ite_eq',ite_eq_left hf] at hs
  refine (((Holds.self v h.leadingCoeff).pow l).mul hs).mono ?_
  have h₁ := mul_nonneg (Nat.cast_nonneg (α:=ℚ) l) hu
  rw [score_sum _ hh] at h₁
  linarith only [h₁]

/-- The integral valuation upgrades any positive lift to a matching order of
the derivation resultant.  Below the unit threshold we rescale the tilt. -/
theorem paired_lift (hv : Steady v δ) (hz : Holds v z 0) (hc : δ z=0) (hμ : 0<μ)
    (hf : f≠0) (ha : 0<lift v μ z f) :
    Holds v (resultant f (coeffDer δ f) f.natDegree f.natDegree)
      (2*f.natDegree*score v 0 f+lift v μ z f) := by
  rw [←resultant_shift f (show (coeffDer δ f).natDegree≤f.natDegree from turn_degree δ 1 _) z,
    shift_fixed hc]
  have aux {r : ℚ} (hp : Prices v r (taylor z f) f.natDegree (score v 0 f) (lift v μ z f))
      (hr : 0≤r) (h : 1≤r*lift v μ z f) :
      Holds v (resultant (taylor z f) (coeffDer δ (taylor z f)) f.natDegree f.natDegree)
        (2*f.natDegree*score v 0 f+lift v μ z f) := by
    refine (resultant_price hp (hp.steady hv) hr).mono ?_
    linarith only [mul_le_mul_of_nonneg_right h ha.le]
  rcases le_total 1 (μ*lift v μ z f) with he|_
  · exact aux (price_shift hz hμ hf) hμ.le he
  have hi := inv_mul_cancel₀ ha.ne'
  exact aux (discrete_shift hz hμ hf (inv_nonneg.mpr ha.le) hi.le) (inv_nonneg.mpr ha.le) hi.ge

theorem trial_lift (hv : Steady v δ) (hz : Holds v z 0) (hc : δ z=0) (hμ : 0<μ)
    (hu : 0≤score v 0 h) (hh : h≠0) (hf : f∈parts h) (hl : h.natDegree≤l) :
    Holds v (trial δ h f l) (l*score v 0 f+copies h f*lift v μ z f) := by
  rcases (lift_nonneg hz hμ (good hh hf).1.ne_zero).eq_or_lt with he|ha
  · rw [←he,mul_zero,add_zero]
    exact basic_trial hv hu f l
  have h₁ := paired_lift hv hz hc hμ (good hh hf).1.ne_zero ha
  rw [trial_identity hh hf hl]
  refine ((((Holds.nat v _).pow _).mul (h₁.pow _)).mul (simple_price _ _ _)).mono ?_
  obtain ⟨hd,hs⟩ := rest_formula v hh hf
  rw [hd,hs]
  have h₂ := mul_nonneg (Nat.cast_nonneg (α:=ℚ) f.natDegree) hu
  have h₃ := mul_le_mul_of_nonpos_right (show (h.natDegree:ℚ)≤l by exact_mod_cast hl)
    (monic_nonpos v (good hh hf).2.1)
  linarith only [h₂,h₃]

theorem trial_sum (hv : Steady v δ) (hz : Holds v z 0) (hc : δ z=0) (hμ : 0<μ)
    (hu : 0≤score v 0 h) (hh : h≠0) (hl : h.natDegree≤l) (a : ℕ) :
    Holds v (moving δ h l a)
      (∑ f∈parts h,(quota δ h a f:ℚ)*(copies h f*lift v μ z f)) := by
  have step (f) (hf : f ∈ parts h) :
      Holds v (trial δ h f l^quota δ h a f)
        (l*(copies h f*score v 0 f)+(quota δ h a f:ℚ)*(copies h f*lift v μ z f)) := by
    refine ((trial_lift hv hz hc hμ hu hh hf hl).pow (quota δ h a f)).mono ?_
    have h₁ : (quota δ h a f:ℚ)≤copies h f := by exact_mod_cast (quota_le δ h a f).1
    have h₂ := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℚ) l)
      (monic_nonpos v (good hh hf).2.1)
    linarith only [mul_le_mul_of_nonpos_right h₁ h₂]
  have hs := Holds.prod step
  rw [sum_add_distrib,←mul_sum] at hs
  refine (((Holds.self v h.leadingCoeff).pow l).mul hs).mono ?_
  have h₁ := mul_nonneg (Nat.cast_nonneg (α:=ℚ) l) hu
  rw [score_sum _ hh] at h₁
  linarith only [h₁]

theorem collision_diagonal (hz : Holds v z 0) (hμ : 0<μ) (hh : h≠0) (hl : h.natDegree≤l) :
    Holds v (collision h l) (2*l*score v 0 h+μ*((lift v μ z h)^2-
      ∑ f∈parts h,(copies h f:ℚ)*(copies h f*lift v μ z f))) := by
  have hp : Holds v (cluster h)
      (∑ f∈parts h,∑ g∈parts h,((copies h f*copies h g:ℕ):ℚ)*price v μ z f g) := by
    unfold cluster
    refine Holds.prod fun f hf => Holds.prod fun g hg => ?_
    exact (pulse_price hz hμ (good hh hf).1.ne_zero (good hh hg).1.ne_zero).pow _
  rw [total_price _ _ _ hh] at hp
  refine (((Holds.self v h.leadingCoeff).pow (2*l)).mul hp).mono ?_
  have h₂ := mul_le_mul_of_nonpos_right (show (h.natDegree:ℚ)≤l by exact_mod_cast hl)
    (total_nonpos v hh)
  push_cast
  linarith only [h₂]

theorem charge_joint (hμ : 0<μ) (ha : 0≤α) (ht : α<τ)
    (hy : τ*β≤τ*α*γ+(τ-α)*η)
    (hx : 2*κ*ω+μ*(γ^2-β)≤q₀)
    (hs : μ*τ*(τ-α)≤2*κ*ω+μ*(γ^2-α*γ)) :
    1 ≤ q₀/(μ*τ*(τ-α)) + η/(τ*τ) := by
  have ht' := ha.trans_lt ht
  have hp := sub_pos.mpr ht
  have hc : τ*μ*τ*(τ-α) ≤ τ*q₀+μ*(τ-α)*η := by
    linarith only [mul_le_mul_of_nonneg_left hy hμ.le,
      mul_le_mul_of_nonneg_left hx ht'.le,mul_le_mul_of_nonneg_left hs ht'.le]
  field_simp
  <;> linarith only [hc]

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

theorem Local.combined (hv : Local v φ.toRingHom u) (hd : Steady v δ) (hc : δ z=0)
    (hz : Holds v z 0) (hz' : IsAlgebraic E z) (hμ : 0<μ) (hh : h≠0)
    (hu : 0≤score v 0 h) (hl : h.natDegree≤l) (he : h.eval z≠0)
    (hm : Guarded E δ h a) (ha : (a:ℚ)≤τ) (hl' : τ≤l) (hs : slanted φ u μ τ z h) :
    ∀ (x y : ℚ), 0 ≤ x → 0 ≤ y →
      v.val (collision h l) ≤ x → v.val (moving δ h l ⌈τ⌉₊) ≤ y →
      collision h l ≠ 0 → moving δ h l ⌈τ⌉₊ ≠ 0 →
      (a:ℚ) < τ → 1 ≤ x/(μ*τ*(τ-a)) + y/(τ*τ) := by
  intro x y hx hy hxy hyx hn₁ hn₂ hlt
  have ht := lt_of_le_of_lt (Nat.cast_nonneg _) hlt
  have h₁ := mul_pos (mul_pos hμ ht) (sub_pos.mpr hlt)
  have h₂ := mul_pos ht ht
  by_cases hy' : τ*τ ≤ y
  · exact le_add_of_nonneg_of_le (div_nonneg hx h₁.le) ((one_le_div h₂).mpr hy')
  have h₃ := hv.sloped hz hh hu hs
  let A := ⌈τ⌉₊
  have hA : τ ≤ (A:ℚ) := Nat.le_ceil _
  have hy₀ := (trial_sum hd hz hc hμ hu hh hl A hn₂).trans hyx
  have hx₀ := (collision_diagonal hz hμ hh hl hn₁).trans hxy
  have hsup := supporting hu hμ.le (Nat.cast_nonneg _) ha hl' (β:=lift v μ z h)
    (by rw [gain_eq hμ,gain,add_sub_cancel];exact h₃)
  apply charge_joint hμ (Nat.cast_nonneg _) hlt _ hx₀ hsup
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hy₀ (sub_nonneg.mpr hlt.le)))
  rw [lift_sum _ _ _ hh,mul_sum,mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun f hf => ?_
  have hg := lift_nonneg hz hμ (good hh hf).1.ne_zero
  rcases hg.eq_or_lt with hz₀|hp
  · simp [←hz₀]
  have hpos := mul_nonneg (Nat.cast_nonneg (α:=ℚ) (copies h f)) hp.le
  rcases le_or_gt (copies h f) a with hba|hb
  · have hb' := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hba : (copies h f:ℚ)≤a) ht.le
    have hq := mul_nonneg (sub_nonneg.mpr hlt.le) (mul_nonneg
      (Nat.cast_nonneg (α:=ℚ) (quota δ h A f)) hpos)
    linarith only [mul_le_mul_of_nonneg_right hb' hpos,hq]
  have hd' : coeffDer δ f≠0 := by
    intro hd₀
    have he' : f.eval z≠0 := by
      obtain ⟨r,hr⟩ := (good hh hf).2.2
      intro he₀
      exact he (by rw [hr,Polynomial.eval_mul,he₀,zero_mul])
    exact hp.not_ge (hv.no_gain hz' hμ (good hh hf).1.ne_zero he' (hm f hf hd₀ hb))
  have hb' : (copies h f:ℚ) ≤ τ := by
    by_contra! hbig
    have hm' := (moving_gain_capped (a:=A) hd hz hc hμ hu hh hf hl hp hd' hn₂).trans hyx
    rw [Nat.cast_min] at hm'
    exact hy' ((mul_le_mul (le_min hA hbig.le) hbig.le ht.le
      (ht.le.trans (le_min hA hbig.le))).trans hm')
  rw [quota,ite_eq_left hd',Nat.cast_min,min_eq_right (hb'.trans hA)]
  have hq := mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg (α:=ℚ) a)
  linarith only [mul_le_mul_of_nonneg_right hq hpos]

end Aster71.Gauge
end
end AgMerge_JointToll

section AgMerge_JointDeck
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
noncomputable section
namespace Aster71.Deck
open Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {J : Type} {I₀ I₁ I₂ I₃ : Finset J}
  {j₀ : J → Coord → E} {v₀ : J → Scale Φ} {ζ : J → E}
  {A₀ C₀ : ℚ} {b₀ u₀ l₀ : ℕ}
open Layers

theorem Setting.totalOrder (hb : Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
    (hp : Asymptotic φ B₀.S B₀.T a b S) (hm : x∈S) (hx : x≠0)
    (hs : I₁⊆I₀) :
    (∑ z∈I₁,(v₀ z).val x) ≤ A₀/720 * charge B₀ l₀ b₀ u₀ a b := by
  obtain ⟨y,c,hy,hp⟩ := hp
  refine coefficient_le (c:=∑ z∈I₁,(v₀ z).val y) (d:=A₀/720 * charge B₀ l₀ b₀ u₀ c c) ?_
  intro n
  have hn := mul_ne_zero hy (pow_ne_zero n hx)
  have hu := hb.order_bound (hp n _ (Submodule.pow_mem_pow _ hm n)) hn hs
  rw [charge_add,charge_mul] at hu
  have hv' : (∑ z∈I₁,((v₀ z).val y+n*(v₀ z).val x)) ≤ ∑ z∈I₁,(v₀ z).val (y*x^n) :=
    Finset.sum_le_sum fun z hz => ((Holds.self _ _).mul ((Holds.self (v₀ z) x).pow n)) hn
  rw [sum_add_distrib,←mul_sum] at hv'
  linarith only [hu,hv']

theorem Setting.sumPlus (hb : Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
    (hp : Asymptotic φ B₀.S B₀.T a b S) (hm : x∈S) (hx : x≠0)
    (hs : I₁⊆I₀) :
    (∑ z∈I₁,max 0 ((v₀ z).val x)) ≤ A₀/720 * charge B₀ l₀ b₀ u₀ a b := by
  have ht := hb.totalOrder hp hm hx
    ((filter_subset (fun z => 0 ≤ (v₀ z).val x) I₁).trans hs)
  rw [sum_filter] at ht
  simpa only [max_def] using ht

def shared (l k : ℕ) (μ τ M N : ℚ) :=
  (l:ℚ)+2*l*M/(μ*τ*(τ-k))+(2*l*M+(⌈τ⌉₊:ℚ)*l*N)/(τ*τ)

variable {d₀ : Derivation ℤ E E}

theorem Setting.combined [CharP Φ 2130706433]
    (hb : Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
    (hf : Fractions φ.toRingHom) (hd : Follows φ H d₀ δ)
    (hi : Function.Injective ζ) (hz : ∀ z,d₀ (ζ z)=0)
    (ha : ∀ z∈I₀,Aligned d₀ (j₀ z) 3) (hs : b₀-1≤s) (ht : u₀-3+1≤t)
    (hh : h≠0) (hp : h∈Banner.roof φ l a b n) (hl : l<2130706433)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hguard : Guarded E δ h k)
    (hslant : ∀ z∈I₀,slanted φ (j₀ z) μ τ (algebraMap E Φ (ζ z)) h) :
    (I₀.card:ℚ) ≤ shared l k μ τ (ticket B₀ l₀ b₀ u₀ A₀ a b) (ticket B₀ l₀ b₀ u₀ A₀ s t) := by
  have hcap := main_cap hb.scene.standard hp
  have hlen := (Banner.mem_palette.mp hp).1
  let I := I₀.filter fun z => h.eval (algebraMap E Φ (ζ z))≠0
  let J₀ := I₀.filter fun z => h.eval (algebraMap E Φ (ζ z))=0
  have hsI : I ⊆ I₀ := filter_subset ..
  have ht₀ : J₀.card ≤ l := by
    have hg := (algebraMap E Φ).injective.comp hi
    exact (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hh hg.injOn
      (fun z hz => (mem_filter.mp hz).2)).trans hlen
  have hsplit : J₀.card + I.card = I₀.card :=
    card_filter_add_card_filter_not (s:=I₀) _
  have hg := hd.growth hb.scene.standard hb.model.law hs ht hcap
  have he := collision_ne hh (hlen.trans_lt hl) l
  have he' := moving_ne hh (hlen.trans_lt hl) hlen δ ⌈τ⌉₊
  have hx := hb.sumPlus ((asymptotic_spread hf hh hcap).pow (2*l))
    (collision_space E hh hlen) he hsI
  have hy := hb.sumPlus (moving_cost hf hh hlen ⌈τ⌉₊ hcap hg)
    (moving_space E hh δ l ⌈τ⌉₊) he' hsI
  rw [charge_mul,Nat.cast_mul,Nat.cast_ofNat] at hx
  rw [charge_add,charge_mul,charge_mul] at hy
  push_cast at hy
  let L := collision h l
  let R := moving δ h l ⌈τ⌉₊
  let x := fun z => max 0 ((v₀ z).val L)
  let y := fun z => max 0 ((v₀ z).val R)
  have h₁ : (∑ z∈I,x z) ≤ 2*l*ticket B₀ l₀ b₀ u₀ A₀ a b := by
    unfold ticket x L
    linarith only [hx]
  have h₂ : (∑ z∈I,y z) ≤ 2*l*ticket B₀ l₀ b₀ u₀ A₀ a b +
      (⌈τ⌉₊:ℚ)*l*ticket B₀ l₀ b₀ u₀ A₀ s t := by
    unfold ticket y R
    linarith only [hy]
  have h₃ : ∀ z ∈ I, 1 ≤ x z/(μ*τ*(τ-k)) + y z/(τ*τ) := by
    intro z hI
    obtain ⟨hZ,hne⟩ := mem_filter.mp hI
    have hv := hb.points z hZ
    have hh₀ := hb.scene.orders z hZ
    rw [thick_one,aeval_eq_eval] at hh₀
    exact hv.combined (hv.steady hf hd (shift_site (ha z hZ) hh₀)) (hd.constant (hz z))
      (hv.constant _) (isAlgebraic_algebraMap _) hμ hh (hv.roof hh hp) hlen hne
      hguard hk.le hτ (hslant z hZ) (x z) (y z)
      (le_max_left ..) (le_max_left ..) (le_max_right ..) (le_max_right ..) he he' hk
  have h₄ := sum_le_sum h₃
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,←sum_div,←sum_div] at h₄
  have hpτ := lt_of_le_of_lt (Nat.cast_nonneg _) hk
  rw [←hsplit,Nat.cast_add,shared,add_assoc]
  refine add_le_add (Nat.cast_le.mpr ht₀) (h₄.trans (add_le_add ?_ ?_))
  · exact div_le_div_of_nonneg_right h₁ (mul_nonneg (by positivity) (sub_nonneg.mpr hk.le))
  exact div_le_div_of_nonneg_right h₂ (by positivity)

end Aster71.Deck
end
end AgMerge_JointDeck

section AgMerge_Arc118
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterCoastSpeed71 -/
section
/-! Choose the tile and exact rates for the four terminal indices. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests

def vertical (u : ℕ) := if u=5 then 3 else 2*u-5
def horizontal (b u : ℕ) :=
  if u=5 then b-1 else max (2*(b-1)) ((33*(2*u-5)+19)/20)
def radius (u : ℕ) := if u=5 then 2 else 1
def hazard (u : ℕ) := if u=5 then 1 else 2
def rate (b u : ℕ) := if u=5 then 117300 else freshRate b (horizontal b u)
def floorCash (u : ℕ) : ℕ := if u=6 then 60000000000 else 90000000000

theorem bounds (h : core b u₁) :
    2≤b ∧ b≤28 ∧ 5≤u₁ ∧ u₁≤12 ∧
    0<vertical u₁ ∧ vertical u₁<horizontal b u₁ ∧
    b-1≤horizontal b u₁ ∧ u₁-3+1≤vertical u₁ ∧ horizontal b u₁≤54 ∧
    (u₁≠5 → 2*(b-1)≤horizontal b u₁ ∧ 2*(u₁-3)+1≤vertical u₁ ∧
      7≤vertical u₁ ∧ (vertical u₁≤15 ∨ vertical u₁≤17 ∧ b≤21 ∨ vertical u₁≤19 ∧ b≤15)) := by
  unfold core narrow at h
  unfold horizontal vertical
  split <;> omega

structure Tile (B : Box Coord) (s t : ℕ) : Prop extends Room B where
  x : B.a=6*s
  y : B.b=6*t
  speed : Speeds B 6 s t

theorem tile (ht : 0<t) (hs : t<s) : ∃ B : Box Coord,Tile B s t := by
  have hh : 6*t≤6*s := Nat.mul_le_mul_left _ hs.le
  have h := standard ht hh
  exact ⟨scalarBox (6*s) t ht hh,⟨h,Nat.mul_lt_mul_of_pos_left hs (by decide),
    dvd_mul_right ..⟩,rfl,rfl,⟨h.first,h.second,by decide,ht.trans hs,ht,le_rfl,le_rfl⟩⟩

def price (b u a w : ℕ) : ℚ :=
  let s := horizontal b u
  let t := vertical u
  (rate b u:ℚ)^2 * Census.mixed s t b u a w

theorem Tile.price_eq (hx : Tile B₁ (horizontal b u₁) (vertical u₁)) (a w : ℕ) :
    ticket B₁ 6 b u₁ ((rate b u₁:ℚ)^2) a w = price b u₁ a w := by
  unfold ticket Aster71.Layers.charge price
  rw [hx.x,hx.y]
  unfold Census.mixed
  push_cast
  ring

end Aster71.Swell
end
end

/- AsterCoastCosts71 -/
section
/-! Use integer prices rounded upwards in units of one million labels. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests

def gross (b u a w : ℕ) : ℕ :=
  let s := horizontal b u
  let t := vertical u
  rate b u ^ 2 * t * ((6*u*a+6*w*b)*t+12*u*w*s-11*u*w*t)

def bill (b u a w : ℕ) : ℕ := (gross b u a w + 35999999)/36000000

def billRate (b u : ℕ) := bill b u (b-1) (u-2)

def cash (b u : ℕ) := income b u/1000000 - (Tests.fee b u b u+719999999)/720000000 - 18

theorem gross_identity (ht : vertical u₁≤horizontal b u₁) (a w : ℕ) :
    (gross b u₁ a w:ℚ) = 36 * price b u₁ a w := by
  have he : 11*u₁*w*vertical u₁ ≤
      (6*u₁*a+6*w*b)*vertical u₁+12*u₁*w*horizontal b u₁ := by
    refine (Nat.mul_le_mul_left _ ht).trans (le_add_left ?_)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  unfold gross price
  dsimp only
  rw [Nat.cast_mul,Nat.cast_sub he]
  unfold Census.mixed
  push_cast
  ring

theorem price_le (hp : core b u₁) (a w : ℕ) :
    price b u₁ a w ≤ 1000000*(bill b u₁ a w:ℚ) := by
  have he := gross_identity (bounds hp).2.2.2.2.2.1.le a w
  have hh : (gross b u₁ a w:ℚ) ≤ 36000000*(bill b u₁ a w:ℚ) := by
    exact_mod_cast (show gross b u₁ a w ≤ 36000000*bill b u₁ a w by unfold bill;omega)
  linarith only [he,hh]

theorem cash_le (hx : floorCash u₁≤cash b u₁) :
    1000000*((cash b u₁:ℚ)+18)+Layers.discard b u₁ ≤ income b u₁ := by
  have h : 720*(1000000*(cash b u₁+18))+Tests.fee b u₁ b u₁≤720*income b u₁ := by
    unfold cash at *
    unfold floorCash at hx
    split at hx <;> omega
  have h' : 720*(1000000*((cash b u₁:ℚ)+18))+(Tests.fee b u₁ b u₁:ℚ)≤720*(income b u₁:ℚ) := by
    exact_mod_cast h
  rw [fee_eq] at h'
  unfold Layers.discard
  linarith only [h']

end Aster71.Swell
end
end

/- AsterCoastRates71 -/
section
/-! The regular sample set carries the two required section rates for every terminal pair. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)

theorem simple_surface (hm : Model B₁ H b 5) (g : Concrete k₀ family J)
    (hx : Tile B₁ s 3) (hb : b-1≤s)
    (ht : I₀⊆family.labels) (hh : ∀ z∈I₀,eval (J z) H=0)
    (he : ∀ z∈I₀,eval (J z) (pderiv 3 H)≠0) :
    RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _ => 1) 1 (117300/(6:ℚ)) ∧
    RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _ => 1) 2 (117300^2/(6:ℚ)^2) := by
  have h₁ := g.rates.bounds.2.2.2.1
  have h₂ := g.rates.bounds.2.2.2.2.2.2.2.2.2.1
  have hc := Coast.simple_curve (g.jets.sub ht (le_refl 3)) hm.law hx.speed hb hh he g.rates
    (by omega) (by omega)
  have hy : (g.rate.c:ℚ)+1≤117300 := by exact_mod_cast g.rates.bounds.2.2.2.2.1
  have hy' : (g.rate.c:ℚ)≤117300 := by linarith
  constructor
  · exact hc.mono (div_le_div_of_nonneg_right hy' (by positivity))
  refine (hc.surface (by omega) hx.speed.pos).mono ?_
  rw [div_mul_div_comm,Nat.cast_ofNat,←pow_two (6:ℚ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [pow_two]
  exact mul_le_mul hy' hy (by positivity) (by positivity)

theorem tile_rates (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hp : core b u₁) (hx : Tile B₁ (horizontal b u₁) (vertical u₁))
    (ht : 60000000000000000 ≤ I₀.card ∧ (vertical u₁ ≤ 7 ∨ 90000000000000000 ≤ I₀.card)) (hr : ShortEq k₀ H)
    (he : ∀ z∈I₀,eval (J z) (pderiv 3 H)≠0) :
    B₁.Scene H I₀ J (fun _ => 1) (((rate b u₁:ℚ)^2)/(6:ℚ)^2) (117300/(6:ℚ)) := by
  obtain ⟨_,hb,_,_,_,hv,hs,_,hw,hg⟩ := bounds hp
  have hm := h.model hx.toRoom
  have h₁ : ∀ z∈I₀,H∈thick (J z) 1 := fun z hz => by
    rw [thick_one,aeval_eq_eval];exact h.vanishes z hz
  have h₂ : 0<∑ _z∈I₀,(1:ℕ) := by simpa using card_pos.mpr h.nonempty
  by_cases hu : u₁=5
  · subst u₁
    obtain ⟨ha,hb⟩ := simple_surface hm g hx hs h.inside h.vanishes he
    rw [rate,ite_eq_left rfl,Nat.cast_ofNat]
    exact ⟨h.prime,hx.toStandard,h₁,h₂,hb,ha,by positivity,by positivity⟩
  obtain ⟨h₃,h₄,h₅,h₆⟩ := hg hu
  have hB : Band B₁ H b u₁ (horizontal b u₁) (vertical u₁) 6 :=
    ⟨hm,h.active,h.small,hx.speed,by decide,by decide,h₃,h₄⟩
  have hj := g.jets.sub h.inside (le_refl 3)
  rw [g.base_eq] at hj
  rw [rate,ite_eq_right hu]
  exact hB.scene g.rates (by decide) hj h₁ h₂ (by unfold freshRate;split_ifs <;> norm_num)
    (hB.poleFresh g.rates g.properties hj ht hr h.vanishes he hb h₅ h₆ hv.le hw)

end Aster71.Swell
end
end

/- AsterCoastRegular71 -/
section
/-! Discard the singular contacts and choose a coordinate field and a tile at the regular samples. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)

theorem field (hp : Prime H) :
    ∃ (Φ : Type) (_ : Field Φ) (_ : Algebra E Φ) (φ : MvPolynomial Coord E →ₐ[E] Φ),
      Banner.principal φ H ∧ Fractions φ.toRingHom := by
  obtain ⟨L,hL,ρ,he,hf⟩ := fraction_point (Ideal.span {H})
    (Ideal.isPrime_span_singleton_of_prime hp)
  let _ : Algebra E L := (ρ.comp MvPolynomial.C).toAlgebra
  let φ : MvPolynomial Coord E →ₐ[E] L := { ρ with commutes' := fun _ => rfl }
  refine ⟨L,hL,inferInstance,φ,fun P => ?_,hf⟩
  rw [←Ideal.mem_span_singleton,he,RingHom.mem_ker]
  rfl

def clearSet (H : MvPolynomial Coord E) (J : K → Coord → E) (I : Finset K) :=
  I.filter fun z => eval (J z) (pderiv 3 H)≠0

theorem clear_price (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁) :
    1000000*((cash b u₁:ℚ)+18) < (clearSet H J I₀).card ∧
    60000000000000000 ≤ (clearSet H J I₀).card ∧
      (vertical u₁ ≤ 7 ∨ 90000000000000000 ≤ (clearSet H J I₀).card) := by
  have hs := h.singular g.toSetup
  have hc : ((I₀.filter (fun z => eval (J z) (pderiv 3 H)=0)).card:ℚ) +
      (clearSet H J I₀).card = I₀.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=I₀)
      (fun z => eval (J z) (pderiv 3 H)=0)
  have ht : 1000000*((cash b u₁:ℚ)+18) < (clearSet H J I₀).card := by
    linarith only [hs,hc,cash_le hx,(Nat.cast_lt.mpr hn : (income b u₁:ℚ)<I₀.card)]
  refine ⟨ht,?_⟩
  have h₁ : 1000000*(cash b u₁+18) < (clearSet H J I₀).card := by exact_mod_cast ht
  unfold floorCash at hx
  split at hx
  next he => exact ⟨by omega,Or.inl (by rw [he];decide)⟩
  exact ⟨by omega,Or.inr (by omega)⟩

theorem regular (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom) :
    ∃ (B₁ : Box Coord) (v₀ : K → Scale Φ),Tile B₁ (horizontal b u₁) (vertical u₁) ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((rate b u₁:ℚ)^2) (117300/6) := by
  have hs : clearSet H J I₀⊆I₀ := filter_subset _ _
  have ht := (clear_price h g hn hx).2
  have hh := h.restrict hs (card_pos.mp (by have := ht.1;omega))
  have he : ∀ z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0 := fun z hz => (mem_filter.mp hz).2
  obtain ⟨_,_,_,_,hv,hs',_⟩ := bounds hp
  obtain ⟨B,hB⟩ := tile hv hs'
  have hT := tile_rates hh g hp hB ht hr he
  obtain ⟨v,hv⟩ := has_setting (A₀:=((rate b u₁:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only [Nat.cast_ofNat] using hT) he
  exact ⟨B,v,hB,hv⟩

end Aster71.Swell
end
end

/- AsterCoastSelect71 -/
section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)

theorem select (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((cash b u₁:ℚ)+18) < shared l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hφ hf
  have hv : Plane.Multiplicity φ δ (radius u₁) := by
    unfold radius
    split
    · subst u₁
      exact Plane.mixed_multiplicity hφ hf hsep hd hSet.model.law (hm rfl)
    · exact Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

end Aster71.Swell
end
end

/- AsterCoastConvex71 -/
section
/-! A positive reciprocal product is convex on the positive quadrant. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {α β x y x' y' z z' θ : ℚ}

def blend (θ x y : ℚ) := (1-θ)*x+θ*y

theorem blend.mono (h : 0≤θ) (h' : θ≤1) (hx : x≤x') (hy : y≤y') :
    blend θ x y≤blend θ x' y' :=
  add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr h'))
    (mul_le_mul_of_nonneg_left hy h)

@[simp] theorem blend.self (θ x : ℚ) : blend θ x x=x := by unfold blend;ring

theorem blend.add (θ x y x' y' : ℚ) :
    blend θ x y + blend θ x' y' = blend θ (x+x') (y+y') := by unfold blend;ring

theorem blend.scale (z θ x y : ℚ) :
    z * blend θ x y = blend θ (z*x) (z*y) := by unfold blend;ring

theorem blend.lt (h : 0≤θ) (h' : θ≤1) (hx : x<z) (hy : y<z) :
    blend θ x y < z := by
  have hm := blend.mono h h' (le_max_left x y) (le_max_right x y)
  rw [blend.self] at hm
  exact hm.trans_lt (max_lt hx hy)

theorem blend.pos (h : 0≤θ) (h' : θ≤1) (hx : 0<x) (hy : 0<y) :
    0 < blend θ x y := by
  have hm := blend.mono h h' (min_le_left x y) (min_le_right x y)
  rw [blend.self] at hm
  exact (lt_min hx hy).trans_le hm

theorem plane_one (hx : 0<x) (hy : 0<y) : 3-x-y≤1/(x*y) := by
  rw [le_div_iff₀ (mul_pos hx hy)]
  rcases le_total 0 ((x-1)*(y-1)) with h|h
  · linarith only [h,mul_nonneg (sq_nonneg (x-1)) hy.le,mul_nonneg (sq_nonneg (y-1)) hx.le]
  · linarith only [mul_nonpos_of_nonneg_of_nonpos (mul_pos hx hy).le h,sq_nonneg (1-x*y)]

def support (α β x y : ℚ) := (3-x/α-y/β)/(α*β)

theorem support.le (ha : 0<α) (hb : 0<β) (hx : 0<x) (hy : 0<y) :
    support α β x y≤1/(x*y) := by
  have he := div_le_div_of_nonneg_right (plane_one (div_pos hx ha) (div_pos hy hb))
    (mul_pos ha hb).le
  refine he.trans_eq ?_
  field_simp

theorem support.blend_eq (α β x y x' y' θ : ℚ) :
    support α β (blend θ x x') (blend θ y y') =
      blend θ (support α β x y) (support α β x' y') := by
  unfold support blend
  ring

theorem reciprocal (h : 0≤θ) (h' : θ≤1)
    (hx : 0<x) (hx' : 0<x') (hy : 0<y) (hy' : 0<y') :
    1/(blend θ x x'*blend θ y y') ≤ blend θ (1/(x*y)) (1/(x'*y')) := by
  have ha := blend.pos h h' hx hx'
  have hb := blend.pos h h' hy hy'
  have hm := blend.mono h h' (support.le ha hb hx hy) (support.le ha hb hx' hy')
  rw [←support.blend_eq,support,div_self ha.ne',div_self hb.ne',
    show (3:ℚ)-1-1=1 by norm_num] at hm
  exact hm

theorem fraction (h : 0≤θ) (h' : θ≤1)
    (hx : 0<x) (hx' : 0<x') (hy : 0<y) (hy' : 0<y') (hz : 0≤z) :
    z/(blend θ x x'*blend θ y y') ≤ blend θ (z/(x*y)) (z/(x'*y')) := by
  have he := mul_le_mul_of_nonneg_left (reciprocal h h' hx hx' hy hy') hz
  rw [blend.scale z,mul_one_div,mul_one_div,mul_one_div] at he
  exact he

end Aster71.Swell
end
end

/- AsterCoastCut71 -/
section
/-! The two rational limits used at each pole node admit linear interpolation. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

def Cut (c m n t : ℕ) (x y z r : ℚ) :=
  (m:ℚ)/(x*r)+n/r+t/(y*z)<c

variable {θ x y z x' y' z' R R' : ℚ}

theorem Cut.interpolate (h : 0≤θ) (h' : θ≤1)
    (hx : 0<x) (hx' : 0<x') (hy : 0<y) (hy' : 0<y') (hz : 0<z) (hz' : 0<z')
    (hR : 0<R) (hR' : 0<R')
    (h₀ : Cut c m n t x y z R) (h₁ : Cut c m n t x' y' z' R') :
    Cut c m n t (blend θ x x') (blend θ y y') (blend θ z z') (blend θ R R') := by
  have hm := fraction h h' hx hx' hR hR' (Nat.cast_nonneg m)
  have hn := fraction h h' hR hR' zero_lt_one zero_lt_one (Nat.cast_nonneg n)
  rw [blend.self,mul_one,mul_one,mul_one] at hn
  have ht := fraction h h' hy hy' hz hz' (Nat.cast_nonneg t)
  have hs := add_le_add (add_le_add hm hn) ht
  rw [blend.add,blend.add] at hs
  exact hs.trans_lt (blend.lt h h' h₀ h₁)

def cutTest (c m n t x y z r : ℕ) :=
  decide (969*(m+n*x)*(y*z)+t*(x*r)<c*(x*r)*(y*z))

theorem cut_sound (hi : 0 < i) (hj : 0<j) (hk : 0<k) (hr : 0<r)
    (h : cutTest c m n t i j k r=true) : Cut c m n t i j k ((r:ℚ)/969) := by
  simp only [cutTest,decide_eq_true_eq] at h
  have he : 969*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(c:ℚ)*(i*r)*(j*k) := by exact_mod_cast h
  have h₁ : (0:ℚ) < i := by exact_mod_cast hi
  have h₂ : (0:ℚ)<j := by exact_mod_cast hj
  have h₃ : (0:ℚ)<k := by exact_mod_cast hk
  have h₄ : (0:ℚ)<r := by exact_mod_cast hr
  unfold Cut
  field_simp
  linarith only [he]

def both (b u a w l : ℕ) := 2*l*bill b u a w
def drift (b u l : ℕ) := l*billRate b u

structure Offer (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0≤k
  above : 969*k<y
  cap : y≤969*l
  gain : Cut (cash b u) (969*(both b u a w l+drift b u l)) (drift b u l)
    (969*both b u a w l*47282) y (y-969*k) y (y/969)
  bend : Cut (cash b u) (969*(both b u a w l+drift b u l)) (drift b u l)
    (969*both b u a w l*hazard u) y (y-969*k) e (y/969)

theorem Offer.interpolate (h : 0≤θ) (h' : θ≤1) (he : 0<e)
    (h₀ : Offer b u a w l e x y) (h₁ : Offer b u a w l e x' y') :
    Offer b u a w l e (blend θ x x') (blend θ y y') := by
  have hx := h₀.step
  have hx' := h₁.step
  have hy := h₀.above
  have hy' := h₁.above
  have hp : 0<y := by linarith only [hx,hy]
  have hp' : 0<y' := by linarith only [hx',hy']
  have ht : 0<x+1 := by linarith only [hx]
  have ht' : 0<x'+1 := by linarith only [hx']
  have hz : (0:ℚ)<e := by exact_mod_cast he
  have hY : blend θ (y/969) (y'/969)=blend θ y y'/969 := by unfold blend;ring
  have hD : blend θ (y-969*x) (y'-969*x') = blend θ y y'-969*blend θ x x' := by unfold blend;ring
  constructor
  · exact (blend.self θ 0).symm.le.trans (blend.mono h h' hx hx')
  · have hd := blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
    rw [hD] at hd
    exact sub_pos.mp hd
  · exact (blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
  · have hr := Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy') hp hp' (by positivity) (by positivity) h₀.gain h₁.gain
    rwa [hY,hD] at hr
  · have hr := Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
    rwa [hY,hD,blend.self] at hr

end Aster71.Swell
end
end

/- AsterCoastSlope71 -/
section
/-! Choose a slant with the required derivative and multiplicity costs. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {μ τ κ y : ℚ}

def nodeTest (b u a w l e k y : ℕ) :=
  let m := both b u a w l
  let n := drift b u l
  decide (969*k<y ∧ y≤969*l) &&
    cutTest (cash b u) (969*(m+n)) n (969*m*47282) y (y-969*k) y y &&
    cutTest (cash b u) (969*(m+n)) n (969*m*hazard u) y (y-969*k) e y

theorem node_sound (he : 0<e) (h : nodeTest b u a w l e k j=true) :
    Offer b u a w l e k j := by
  simp only [nodeTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hb⟩,h₀⟩,h₁⟩ := h
  have hp := Nat.sub_pos_of_lt ha
  have hx := cut_sound ((Nat.zero_le _).trans_lt ha) hp ((Nat.zero_le _).trans_lt ha) ((Nat.zero_le _).trans_lt ha) h₀
  have hy := cut_sound ((Nat.zero_le _).trans_lt ha) hp he ((Nat.zero_le _).trans_lt ha) h₁
  rw [Nat.cast_sub ha.le,Nat.cast_mul,Nat.cast_ofNat] at hx hy
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast ha,by exact_mod_cast hb,hx,hy⟩

def Slash (c m n k : ℕ) (μ τ : ℚ) :=
  ((m:ℚ)+n)/(τ*τ)+n/τ+m/(μ*τ*(τ-k))<c

theorem slash (hp : 0<y) (he : 0<e)
    (hc : Cut c (969*(m+n)) n (969*m*47282) y (y-969*k) y (y/969))
    (hd : Cut c (969*(m+n)) n (969*m*t) y (y-969*k) e (y/969)) :
    Slash c m n k (969/max 47282 ((t:ℚ)*y/e)) (y/969) := by
  unfold Cut at hc hd
  have hpay : (((969*(m+n):ℕ):ℚ))/(y*(y/969))=((m:ℚ)+n)/((y/969)*(y/969)) := by
    push_cast
    ring
  rw [hpay] at hc hd
  unfold Slash
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/969-k=(y-969*k)/969 := by ring
  rw [hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
      intro h'
      rw [h',zero_mul,zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    by_cases hz : y-969*k=0
    · simp [hz]
    · push_cast
      field_simp
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    by_cases hz : y-969*k=0
    · simp [hz]
    · push_cast
      field_simp

theorem Offer.slope (he : 0<e) (h : Offer b u a w l e k y) :
    ∃ κ μ τ : ℚ,47282≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 969=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      Slash (cash b u) (both b u a w l) (drift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47282 ((hazard u:ℚ)*y/e)
  have hk : 47282≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,969/κ,y/969,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
    ?_,?_,?_,slash hy he h.gain h.bend⟩
  · field_simp
  · field_simp
  · have he' : (0:ℚ)<e := by exact_mod_cast he
    have hz : (hazard u:ℚ)*y≤κ*e := (div_le_iff₀ he').mp (le_max_right ..)
    field_simp
    linarith only [hz]

end Aster71.Swell
end
end

/- AsterCoastToll71 -/
section
/-! A passing node leaves insufficient room for the regular sample count. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

open Tests
variable {μ τ : ℚ}

theorem Slash.toll (hp : core b u) (hl : l<18000000) (hμ : 0<μ) (hk : k<τ)
    (hh : Slash (cash b u) (both b u a w l) (drift b u l) k μ τ) :
    Deck.shared l k μ τ (price b u a w) (price b u (b-1) (u-2)) ≤
      1000000*((cash b u:ℚ)+18) := by
  let x : ℚ := ⌈τ⌉₊
  let D := μ*τ*(τ-k)
  have hτ := (Nat.cast_nonneg _).trans_lt hk
  have hx : 0≤x := by unfold x;positivity
  have hD : 0<D := mul_pos (mul_pos hμ ((Nat.cast_nonneg _).trans_lt hk)) (sub_pos.mpr hk)
  have h₀ : 2*(l:ℚ)*price b u a w ≤ 1000000*(both b u a w l:ℚ) := by
    unfold both
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le hp a w)
      (show (0:ℚ)≤2*l by positivity)]
  have h₁ : x*l*price b u (b-1) (u-2) ≤ 1000000*x*(drift b u l:ℚ) := by
    unfold drift billRate
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le hp (b-1) (u-2))
      (show (0:ℚ)≤x*l by positivity)]
  have h₂ : (l:ℚ)≤18000000 := by exact_mod_cast hl.le
  have hx' : x ≤ τ+1 := (Nat.ceil_lt_add_one hτ.le).le
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
    (by norm_num : (0:ℚ)≤1000000)) (Nat.cast_nonneg (drift b u l))
  have h₃ := add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
    (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
  refine h₃.trans ?_
  have he : (1000000*(both b u a w l:ℚ)+1000000*(τ+1)*(drift b u l:ℚ))/(τ*τ) =
      1000000*(((both b u a w l:ℚ)+drift b u l)/(τ*τ)+(drift b u l:ℚ)/τ) := by
    field_simp
    <;> ring
  rw [he,mul_div_assoc]
  change ((both b u a w l:ℚ)+drift b u l)/(τ*τ)+(drift b u l:ℚ)/τ+(both b u a w l:ℚ)/D<_ at hh
  linarith only [hh]

def Suitable (b u a w l e q t r : ℕ) := ∃ (k:ℕ) (y:ℚ),
  q*t<6*radius u*(k+1) ∧ y<r+1 ∧ Offer b u a w l e k y

end Aster71.Swell
end
end

/- AsterCoastBill71 -/
section
/-! Integer radii between consecutive interpolation nodes and their total contribution. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

structure Node where
  step : ℕ
  level : ℕ

def march (k i x : ℕ) : List Node → ℕ
  | [] => x
  | ⟨j,y⟩ :: xs =>
    if k≤j then x + (k-i)*(y-x)/(j-i) else march k j y xs

def bdr (u q i x : ℕ) (xs : List Node) (t : ℕ) := march (q*t/(6*radius u)) i x xs

def vol (a w t : ℕ) :=
  let r := t%2
  let m := (t+6-3*r)/6
  (w+1-t)*m*(2*a+1+r+m-w)/2

def count (a w b u q t : ℕ) :=
  vol a w t-(if q≤t then vol (a-b) (w-u) (t-q) else 0)

def total (a w b u q i x : ℕ) (xs : List Node) :=
  Contact.loop (fun t => count a w b u q t*bdr u q i x xs t) (w+1)

end Aster71.Swell
end
end

/- AsterCoastMarch71 -/
section
/-! Round the ordinate down and allow any cutoff up to the first tested abscissa. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {x y : ℕ} {xs : List Node}

theorem rounded (a b : ℕ) (hb : 0<b) :
    (a:ℚ)/b<(a/b:ℕ)+1 := by
  rw [div_lt_iff₀ (by exact_mod_cast hb : (0:ℚ)<b)]
  exact_mod_cast (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)

theorem Offer.segment (he : 0<e) (hi : i<j) (hx : x≤y) (hk : k≤j)
    (h₀ : Offer b u a w l e i x) (h₁ : Offer b u a w l e j y) :
    ∃ (s:ℕ) (z:ℚ),k≤s ∧ z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
      Offer b u a w l e s z := by
  by_cases h : k≤ i
  · refine ⟨i,x,h,?_,h₀⟩
    rw [Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,Nat.add_zero]
    linarith
  have hp : 0<j-i := Nat.sub_pos_of_lt hi
  let θ : ℚ := (k-i:ℕ)/(j-i:ℕ)
  have hD : (0:ℚ)<(j-i:ℕ) := by exact_mod_cast hp
  have ht : 0≤θ := by unfold θ;positivity
  have ht' : θ≤1 := by
    rw [show θ=((k-i:ℕ):ℚ)/(j-i:ℕ) from rfl,div_le_iff₀ hD,one_mul]
    exact_mod_cast (Nat.sub_le_sub_right hk i)
  have hI : blend θ i j = k := by
    have hd : (0:ℚ)<(j:ℚ)-i := sub_pos.mpr (by exact_mod_cast hi)
    unfold blend θ
    rw [Nat.cast_sub (by omega : i≤k),Nat.cast_sub hi.le]
    field_simp
    ring
  have hY : blend θ x y = (x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ) := by
    unfold blend θ
    rw [Nat.cast_mul,Nat.cast_sub hx]
    ring
  refine ⟨k,blend θ x y,le_rfl,?_,hI ▸ Offer.interpolate ht ht' he h₀ h₁⟩
  rw [hY,Nat.cast_add,add_assoc]
  exact add_lt_add_right (rounded _ _ hp) _

def chain (b u a w l e i x : ℕ) : List Node → Bool
  | [] => decide (u*w/(6*radius u)≤ i)
  | ⟨j,y⟩ :: xs => decide (i<j ∧ x≤y) && nodeTest b u a w l e j y &&
      chain b u a w l e j y xs

theorem march_sound (he : 0<e) (hk : k≤u*w/(6*radius u))
    (h : chain b u a w l e i x xs=true) (ho : Offer b u a w l e i x) :
    ∃ (s:ℕ) (z:ℚ),k≤s ∧ z<(march k i x xs:ℚ)+1 ∧ Offer b u a w l e s z := by
  induction xs generalizing i x with
  | nil =>
    rw [chain,decide_eq_true_eq] at h
    exact ⟨i,x,hk.trans h,by rw [march];linarith,ho⟩
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    rw [chain,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hi,hx⟩,hj⟩,hh⟩ := h
    rw [march]
    split
    · rename_i hkj
      exact Offer.segment he hi hx hkj ho (node_sound he hj)
    · exact ih hh (node_sound he hj)

theorem bdr_sound (he : 0<e) (hq : q≤u) (ht : t≤w)
    (h : chain b u a w l e i x xs=true) (ho : nodeTest b u a w l e i x=true) :
    Suitable b u a w l e q t (bdr u q i x xs t) := by
  obtain ⟨s,z,hs,hz,hh⟩ := march_sound he
    (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) h (node_sound he ho)
  have hr : 0<6*radius u := by unfold radius;split <;> decide
  refine ⟨s,z,?_,hz,hh⟩
  rw [Nat.mul_comm (6*radius u)]
  exact (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)

end Aster71.Swell
end
end

/- AsterCoastRows71 -/
section
/-! Count tail slices by parametrizing the second and third derivative exponents. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

open Contact Biv Koala73.Geometry.Halyard71

def tails (w t : ℕ) := (sheets w).filter (fun x => 2*x.2.1+3*x.2.2.1=t)

theorem slices (a w q t : ℕ) :
    (Banner.row a w q t).card =
      if q≤t then ∑ x ∈ tails w (t-q),(a+1-prefixDegree x) else 0 := by
  by_cases hq : q≤t
  · rw [ite_eq_left hq]
    let f (x : Shape) := if Banner.tail x+q=t then 1 else 0
    have he : (Banner.row a w q t).card = ∑ x ∈ Contact.entries a w w,f x := by
      simp [f,Banner.row]
    rw [he,tails,sum_filter]
    refine sheet_transfer a w _ _ fun b c d s _ => ?_
    simp_rw [f,Banner.tail_eq]
    change ∑ _ ∈ range (a+1-(b+c+d)),(if 2*c+3*d+q=t then 1 else 0) =
      (if 2*c+3*d=t-q then a+1-(b+c+d) else 0)
    simp [show (2*c+3*d+q=t)=(2*c+3*d=t-q) from propext (by omega)]
  · rw [ite_eq_right hq,card_eq_zero]
    exact eq_empty_of_forall_notMem fun x hx =>
      hq (by rw [←(mem_filter.mp hx).2];exact Nat.le_add_left ..)

def num (t : ℕ) := (t+6-3*(t%2))/6
def third (t i : ℕ) := t%2+2*i
def second (t i : ℕ) := (t-3*third t i)/2
def chart (w t : ℕ) (p : ℕ×ℕ) : Cell :=
  (p.2,second t p.1,third t p.1,w-t-p.2)

theorem tails_mem : (b,c,d,s) ∈ tails w t ↔ b+2*c+3*d+s=w ∧ 2*c+3*d=t := by
  rw [tails,mem_filter,sheet_mem]

theorem parameters (hi : i<num t) : 2*second t i+3*third t i=t := by
  unfold second third
  unfold num at hi
  omega

theorem tail_sum (a w t : ℕ) :
    ∑ x ∈ tails w t,(a+1-prefixDegree x) =
      ∑ i ∈ range (num t),∑ j ∈ range (w+1-t),(a+1-(j+second t i+third t i)) := by
  symm
  rw [←sum_product']
  refine sum_bij' (fun x _ => chart w t x) (fun y _ => (y.2.2.1/2,y.1))
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i,j⟩ hij
    simp only [mem_product,mem_range] at hij
    rw [chart,tails_mem]
    have he := parameters hij.1
    exact ⟨by simp only;omega,he⟩
  · rintro ⟨b,c,d,s⟩ h
    rw [tails_mem] at h
    simp only [mem_product,mem_range,num]
    refine ⟨(Nat.le_div_iff_mul_le (by decide : 0<6)).mpr ?_,by omega⟩
    have hd : t%2=d%2 := by omega
    omega
  · rintro ⟨i,j⟩ _
    simp only [chart,third,Prod.mk.injEq,and_true]
    omega
  · rintro ⟨b,c,d,s⟩ h
    rw [tails_mem] at h
    simp only [chart,second,third,Prod.mk.injEq,true_and]
    omega

end Aster71.Swell
end
end

/- AsterCoastVolume71 -/
section
/-! Sum the affine lengths of the value-coordinate fibers in each slice. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

theorem descending {f : ℕ → ℕ} (h : ∀ j<n,2*f j+2*j=k+(n-1)) :
    2*∑ j ∈ range n,f j = n*k := by
  have he : ∑ j ∈ range n,(2*f j+2*j) = ∑ _ ∈ range n,(k+(n-1)) :=
    sum_congr rfl fun j hj => h j (mem_range.mp hj)
  rw [sum_add_distrib,←mul_sum,←mul_sum,mul_comm 2 (∑ j ∈ range n,j),
    sum_range_id_mul_two,sum_const,card_range,smul_eq_mul,mul_add] at he
  exact Nat.add_right_cancel he

theorem ascending (m k : ℕ) :
    ∑ i ∈ range m,(k+1+2*i)=m*(k+m) := by
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,←mul_sum,
    mul_comm 2 (∑ i ∈ range m,i),sum_range_id_mul_two]
  cases m with
  | zero => simp
  | succ m => rw [Nat.succ_sub_one];ring

theorem cross (ha : w≤a) (hi : i<num t) :
    2*(∑ j ∈ range (w+1-t),(a+1-(j+second t i+third t i))) =
      (w+1-t)*(2*a+1+t%2-w+1+2*i) := by
  refine descending fun j hj => ?_
  have h := parameters hi
  have hh : third t i=t%2+2*i := rfl
  omega

theorem volume (ha : w≤a) (t : ℕ) :
    ∑ x ∈ tails w t,(a+1-Biv.prefixDegree x)=vol a w t := by
  rw [tail_sum]
  have he :
      2*(∑ i ∈ range (num t),∑ j ∈ range (w+1-t),(a+1-(j+second t i+third t i))) =
        (w+1-t)*(num t)*(2*a+1+t%2+num t-w) := by
    rw [mul_sum,sum_congr rfl (fun i hi => cross ha (mem_range.mp hi)),←mul_sum,ascending,
      mul_assoc,show 2*a+1+t%2-w+num t=2*a+1+t%2+num t-w by omega]
  change _=(w+1-t)*(num t)*(2*a+1+t%2+num t-w)/2
  rw [←he,Nat.mul_div_cancel_left _ (by decide)]

theorem count_eq (ha : w≤a) (ht : w-u≤a-b) (q t : ℕ) :
    Banner.increment a w b u q t=count a w b u q t := by
  rw [Banner.increment,slices,slices,ite_eq_left (Nat.zero_le _),Nat.sub_zero,volume ha,
    volume ht,count]

theorem total_eq (ha : w≤a) (ht : w-u≤a-b) (q i x : ℕ) (xs : List Node) :
    ∑ t ∈ range (w+1),Banner.increment a w b u q t*bdr u q i x xs t =
      total a w b u q i x xs := by
  rw [total,Contact.loop_eq]
  simp_rw [count_eq ha ht]

end Aster71.Swell
end
end

/- AsterCoastChart71 -/
section
/-! Test the pole dimension and all slanted-contact nodes for a fixed terminal pair. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

def start (u : ℕ) := if u=5 then 5 else 3

structure Page (b u a w l e c : ℕ) : Prop where
  floor : floorCash u≤cash b u
  small : b*a<2130706433
  labels : a≤l
  bound : l<18000000
  positive : 0<e
  large : w≤a
  residual : w-u≤a-b
  supply : ∀ q,start u≤q → q≤u → ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),Banner.increment a w b u q t*r t)≤c ∧
      ∀ t≤w,Suitable b u a w l e q t (r t)

def pageTest (b u a w l e i x : ℕ) (xs : List Node) :=
  decide (floorCash u≤cash b u ∧ b*a<2130706433 ∧ a≤l ∧ l<18000000 ∧
    0<e ∧ w≤a ∧ w-u≤a-b) && nodeTest b u a w l e i x && chain b u a w l e i x xs

theorem page {x : ℕ} {xs : List Node}
    (h : pageTest b u a w l e i x xs=true)
    (hs : ∀ q,start u≤q → q≤u → total a w b u q i x xs≤c) :
    Page b u a w l e c := by
  simp only [pageTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩,hc⟩ := h
  refine ⟨hf,hb,hl,hh,he,ha,ht,fun q hi hq =>
    ⟨bdr u q i x xs,?_,fun t hw => bdr_sound he hq hw hc hn⟩⟩
  exact (total_eq ha ht q i x xs).le.trans (hs q hi hq)

end Aster71.Swell
end
end

/- AsterCoastReject71 -/
section
/-! A contact triangle at all regular samples contradicts the two pole budget inequalities. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)

theorem reject (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (page : Page b u₁ a w l e c)
    (hs : Suitable b u₁ a w l e (Banner.width H) n r)
    (hd : d≤969) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47282*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  obtain ⟨k,y,hu,hy,ho⟩ := hs
  obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
  refine (hcost.toll hp page.bound hμ hk).not_gt
    (select hh g hn page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
      hμ hk hτ hu ?_)
  intro z hz i j hij
  have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
  have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
  have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
  have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
  obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47282:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
  exact ht z hz i j h₅ h₆

end Aster71.Swell
end
end
end AgMerge_Arc118

set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterCoastTrace71 -/
section
/-! Construct each regular contact triangle with its own set of designated grid hits. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

structure Trace (ρ : K →+* k) (fam : Family) (D : Polynomial k) (S : Axis k) : Prop where
  positive : 0<D.natDegree
  short : D.natDegree≤969
  fits : Contact.Fits fam (131071+D.natDegree)
  sites : ∀ i,IsCoprime D (localX (grid ρ i))
  clean : IsCoprime D S.determinant
  residue : ∀ z∈fam.labels,S.residue D (ρ z) ((fam.g z).map ρ)

namespace Trace
variable (τ : Trace ρ fam D S)
include τ

theorem nonzero : D≠0 := fun he => τ.positive.ne' (by rw [he,Polynomial.natDegree_zero])

theorem hit (hz : z∈fam.labels) (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hv : eval (state ((fam.g z).map ρ)) H=0)
    (hr : eval (state ((fam.g z).map ρ)) (pderiv 3 H)≠0) :
    ∃ J : Finset I,∃ δ : ℕ,J.card=178353 ∧
      Sprig.Hit (grid ρ) (word ρ fam) J μ H ((fam.g z).map ρ) (locator (grid ρ) J*D)
        (131071+D.natDegree) (178353-(131071+D.natDegree)) δ 47282 := by
  obtain ⟨J,hJ,hits⟩ := chosen ρ fam hz
  have hp : ((fam.g z).map ρ).natDegree ≤ 131071+D.natDegree := (Polynomial.natDegree_map_le ..).trans (τ.fits z hz)
  have hs := regular_sum (grid_inj ρ) hp hits hμ hr
  change (∑ i ∈ J,μ i)+(131071+D.natDegree) ≤ altitude (131071+D.natDegree) H+J.card at hs
  have hn := τ.short
  have hh : (∑ i ∈ J,μ i)≤altitude (131071+D.natDegree) H+(178353-(131071+D.natDegree)) := by
    omega
  obtain ⟨δ,he⟩ := Nat.exists_eq_add_of_le hh
  refine ⟨J,δ,hJ,grid_inj ρ,by omega,hp,?_,hits,?_,hμ,he.symm,hv,hr⟩
  · refine (Polynomial.natDegree_mul_le ..).trans ?_
    rw [locator_degree,hJ]
    omega
  · intro i hi
    rw [Polynomial.eval_mul,(locator_eval _ _ (grid_inj ρ) i).mpr hi,zero_mul]

theorem cost_eq (ha : Biv.allowed (131071+D.natDegree)
    (altitude (131071+D.natDegree) H) m e) (hc : J.card=178353) (a : ℕ) :
    limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e + D.natDegree*a +
      e*(altitude (131071+D.natDegree) H+(178353-(131071+D.natDegree))) =
      m*J.card+D.natDegree*a := by
  rw [hc,←Nat.add_sub_assoc ha.1]
  unfold limitAt
  have h := ha.fee
  omega

end Trace
end Aster71.Swell
end
end

/- AsterCoastContact71 -/
section
/-! Read the rational-span interpolation output on the regular part of the common factor. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

end Aster71.Swell
end
end

/- AsterCoastCorners71 -/
section
/-! Interpolate the pole surplus on the trapezoid of allowable heights and pole degrees. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

open Biv Banner Contact
variable {L δ i' h' k' : ℕ}

def Good (b u a w l m e δ c L h : ℕ) :=
  let n := limitAt (131071+h) L m e
  debit l a w b u n h δ c < credit l a w b u n L h

theorem Good.linear (hp : 0<p+q)
    (hj : OnLine p q i j k) (hh : OnLine p q i' h' k')
    (hi : allowed (131071+i') i m e) (hd : allowed (131071+h') j m e)
    (hk : allowed (131071+k') k m e)
    (h₀ : Good b u a w l m e δ c i i') (h₁ : Good b u a w l m e δ c k k') :
    Good b u a w l m e δ c j h' := by
  have ht := hj.limits ((OnLine.fixed p q 131071).add hh) hi hd hk
  have hr := ((((((ht.right (sizeBox (a-b) (w-u))).add
    (OnLine.fixed p q (131071*degBox a w))).add (hh.right (derBox a w))).add
    (OnLine.fixed p q (262144*δ))).add (OnLine.fixed p q c)).scale (l+1)).add
    (hh.right (poleBox a w))
  have hs := (((((ht.right (sizeBox a w)).add (hj.right (sizeBox (a-b) (w-u)))).add
    (OnLine.fixed p q (131071*degBox (a-b) (w-u)))).add
    (hh.right (derBox (a-b) (w-u)))).scale (l+1)).add (hh.right (poleBox (a-b) (w-u)))
  exact hr.below.strict hs hp h₀ h₁

theorem allowed_down (ha : allowed 131071 j m e) (hl : L≤j) (hh : h≤969) :
    allowed (131071+h) L m e := by
  have hx := Nat.mul_le_mul_left e (show L+178353-(131071+h)≤j+178353-131071 by omega)
  exact ⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩

theorem lower_line (hh : h≤969) (hline : OnLine p q 0 h 969) (hi : i=131071*b ∨ 132040*b≤ i) :
    OnLine p q i (max i ((131071+h)*b)) (max i (132040*b)) := by
  rcases hi with hi|hi
  · rw [hi,max_eq_right (Nat.mul_le_mul_right b (Nat.le_add_right ..)),
      max_eq_right (Nat.mul_le_mul_right b (by decide : 131071≤132040))]
    exact ((OnLine.fixed p q 131071).add hline).right b
  · have hx := (Nat.mul_le_mul_right b (show 131071+h≤132040 by omega)).trans hi
    rw [max_eq_left hx,max_eq_left hi]
    exact OnLine.fixed ..

end Aster71.Swell
end
end

/- AsterCoastTrapezoid71 -/
section
/-! Four verified corners imply all integer heights on each step. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

open Biv Banner Contact
variable {L δ : ℕ}

theorem Good.trapezoid (hs : allowed 131071 j m e)
    (hi : i=131071*b ∨ 132040*b≤ i) (hj : max i (132040*b)≤j)
    (h₀ : Good b u a w l m e δ c i 0) (h₁ : Good b u a w l m e δ c (max i (132040*b)) 969)
    (h₂ : Good b u a w l m e δ c j 0) (h₃ : Good b u a w l m e δ c j 969)
    (hh : h≤969) (hl : i≤L) (hr : L≤j) (hd : (131071+h)*b≤L) :
    Good b u a w l m e δ c L h := by
  obtain ⟨p,q,hp,hq⟩ := weights (Nat.zero_le _) hh
  have hh₀ := (max_le hl hd)
  have hx := allowed_down hs (hh₀.trans hr) hh
  have hy := allowed_down hs le_rfl hh
  have hA := Good.linear hp (lower_line hh hq hi) hq
    (allowed_down hs (hl.trans hr) (by decide)) hx
    (allowed_down hs hj le_rfl) h₀ h₁
  have hB := Good.linear hp (OnLine.fixed p q j) hq
    (allowed_down hs le_rfl (by decide)) hy
    (allowed_down hs le_rfl le_rfl) h₂ h₃
  obtain ⟨r,s,hp,hr'⟩ := weights hh₀ hr
  exact Good.linear hp hr' (OnLine.fixed r s h) hx (allowed_down hs hr hh) hy hA hB

def corner (b u a w l m e δ c L h : ℕ) :=
  let n := limitAt (131071+h) L m e
  decide ((l+1)*(n*massFast (a-b) (w-u)+131071*degFast a w+h*derFast a w+262144*δ+c)
    +h*poleFast a w <
    (l+1)*(n*massFast a w+L*massFast (a-b) (w-u)+131071*degFast (a-b) (w-u)+
      h*derFast (a-b) (w-u))+h*poleFast (a-b) (w-u))

theorem corner_sound (ha : w≤a) (ht : w-u≤a-b) (hc : corner b u a w l m e δ c L h=true) :
    Good b u a w l m e δ c L h := by
  unfold Good
  dsimp only [debit,credit]
  rw [mass_fast ha,mass_fast ht,deg_fast ha,deg_fast ht,der_fast ha,der_fast ht,
    pole_fast ha,pole_fast ht]
  exact of_decide_eq_true hc

end Aster71.Swell
end
end

/- AsterCoastFinance71 -/
section
/-! Check a finite list of pole interpolation intervals together with its common tail budget. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

open Biv Banner Contact
variable {L δ : ℕ}

structure Block where
  depth : ℕ
  scale : ℕ
  top : ℕ
  charge : ℕ

def Block.passes (b u a w l d c i : ℕ) (x : Block) :=
  let m := x.depth
  let e := x.scale
  let j := x.top
  let δ := x.charge
  decide (d≤e ∧ (i=131071*b ∨ 132040*b≤ i) ∧ max i (132040*b)≤j ∧
    e*(j+178353-131071)+j+131071*(a-b)≤m*178353) &&
    corner b u a w l m e δ c i 0 && corner b u a w l m e δ c (max i (132040*b)) 969 &&
    corner b u a w l m e δ c j 0 && corner b u a w l m e δ c j 969 &&
    meterTest b u a w m e δ

def Funds (b u a w l d c L h : ℕ) :=
  ∃ m e δ,d≤e ∧ allowed (131071+h) L m e ∧ Funding b u L h l a w m e δ c

theorem Block.sound {x : Block} (p : Page b u a w l d c)
    (hx : x.passes b u a w l d c i=true) (hh : h≤969) (hl : i≤L) (hr : L≤x.top)
    (hd : (131071+h)*b≤L) :
    Funds b u a w l d c L h := by
  rcases x with ⟨m,e,j,δ⟩
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨he,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩ := hx
  change L≤j at hr
  have ha : allowed 131071 j m e := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L m e := by
    have hv := Nat.mul_le_mul_left e (show L+178353-(131071+h)≤j+178353-131071 by omega)
    unfold limitAt
    omega
  exact ⟨m,e,δ,he,allowed_down ha hr hh,meter_sound hm,p.large,p.residual,p.labels,hw,
    Good.trapezoid ha hi hj (corner_sound p.large p.residual h₀)
      (corner_sound p.large p.residual h₁) (corner_sound p.large p.residual h₂)
      (corner_sound p.large p.residual h₃) hh hl hr hd⟩

def finance (b u a w l d c : ℕ) : ℕ → List Block → Bool
  | i,[] => decide ((b+u)*178353< i)
  | i,x::xs => x.passes b u a w l d c i && finance b u a w l d c (x.top+1) xs

def Plan (b u : ℕ) := ∃ a w l d c,Page b u a w l d c ∧
  ∀ h L,h≤969 → (131071+h)*b≤L → L≤(b+u)*178353 → Funds b u a w l d c L h

end Aster71.Swell
end
end

/- AsterCoastClosure71 -/
section
/-! Fund the simultaneous interpolant and eliminate all possible tails. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

end Aster71.Swell
end
end

/- AsterCoastChord71 -/
section
/-! Pass a chord to a split divisor of degree exactly equal to the gap. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

open Koala73.Slices Koala73.Slices.Orbit

theorem split_factor [IsAlgClosed k] (hn : n≤P.natDegree) :
    ∃ D : Polynomial k,D∣P ∧ D.natDegree=n := by
  induction n generalizing P with
  | zero => exact ⟨1,one_dvd _,Polynomial.natDegree_one⟩
  | succ n ih =>
    have hp : P.natDegree≠0 := by omega
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root P (Polynomial.degree_ne_of_natDegree_ne hp)
    have he : P≠0 := fun hz => hp (by rw [hz,Polynomial.natDegree_zero])
    obtain ⟨Q,hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hx
    rw [hQ] at he hn
    rw [Polynomial.natDegree_mul (left_ne_zero_of_mul he) (right_ne_zero_of_mul he),
      Polynomial.natDegree_X_sub_C] at hn
    obtain ⟨D,hD,hf⟩ := ih (P:=Q) (by omega)
    have hd : D≠0 := ne_zero_of_dvd_ne_zero (right_ne_zero_of_mul he) hD
    refine ⟨(Polynomial.X-Polynomial.C x)*D,?_,?_⟩
    · rw [hQ]
      exact mul_dvd_mul_left _ hD
    rw [Polynomial.natDegree_mul (left_ne_zero_of_mul he) hd,
      Polynomial.natDegree_X_sub_C,hf,add_comm]

def axis (ρ : K →+* k) (F : Decoders) (V : Polynomial K) (w : K) : Axis k :=
  ⟨(F 0).map ρ,(F 1-F 0).map ρ,V.map ρ,ρ w⟩

variable {B V : Polynomial K} {F : Decoders} {w₀ : K}

end Aster71.Swell
end
end

/- AsterCoastRunning71 -/
section
/-! Evaluate each secant only on its own interval of rows. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

def stop (w u q j : ℕ) := min (w+1) (((j+1)*(6*radius u)-1)/q+1)

theorem stop_mono (hi : i≤j) : stop w u q i≤stop w u q j := by
  exact min_le_min le_rfl (Nat.add_le_add_right
    (Nat.div_le_div_right (Nat.sub_le_sub_right
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right hi _)) _)) _)

theorem stop_iff (hq : 0<q) (ht : t<w+1) :
    t<stop w u q j ↔ q*t/(6*radius u)≤j := by
  have hr : 0<6*radius u := by unfold radius;split <;> decide
  have hp := Nat.mul_pos (Nat.succ_pos j) hr
  rw [stop,lt_min_iff,and_iff_right ht,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hq,
    ←Nat.lt_succ_iff (n:=j),Nat.div_lt_iff_lt_mul hr,Nat.mul_comm t q]
  simp only [Nat.succ_eq_add_one] at hp ⊢
  omega

def run (a w b u q r i x : ℕ) : List Node → ℕ
  | [] => Contact.loop (fun n => count a w b u q (r+n)*x) (w+1-r)
  | ⟨j,y⟩ :: xs =>
    let s := stop w u q j
    Contact.loop (fun n =>
      let t := r+n
      count a w b u q t * (x+(q*t/(6*radius u)-i)*(y-x)/(j-i))) (s-r) +
      run a w b u q s j y xs

variable {x : ℕ} {xs : List Node}

theorem run_eq (hq : 0<q) (hr : r≤stop w u q i)
    (h : chain b u a w l e i x xs=true) :
    run a w b u q r i x xs =
      ∑ t ∈ Ico r (w+1),count a w b u q t*bdr u q i x xs t := by
  induction xs generalizing r i x with
  | nil =>
    rw [run,Contact.loop_eq,sum_Ico_eq_sum_range]
    rfl
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    rw [chain,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    have hi : r≤stop w u q j := hr.trans (stop_mono h.1.1.1.le)
    have hs : stop w u q j≤w+1 := min_le_left ..
    rw [run,←sum_Ico_consecutive _ hi hs,ih le_rfl h.2,Contact.loop_eq]
    refine congrArg₂ (·+·) ?_ ?_
    · rw [sum_Ico_eq_sum_range]
      refine sum_congr rfl fun n hn => ?_
      have ht : r+n<stop w u q j := by rw [mem_range] at hn;omega
      rw [bdr,march,ite_eq_left ((stop_iff hq (ht.trans_le hs)).mp ht)]
    · refine sum_congr rfl fun t ht => ?_
      obtain ⟨hs,ht⟩ := mem_Ico.mp ht
      simp only [bdr,march,ite_eq_right (mt (stop_iff hq ht).mpr (not_lt.mpr hs))]

theorem run_page (h : pageTest b u a w l e i x xs=true)
    (hs : ∀ q,start u≤q → q≤u → run a w b u q 0 i x xs≤c) :
    Page b u a w l e c := by
  refine page h fun q hi hq => ?_
  have hp : 0<q := by unfold start at hi;split at hi <;> omega
  rw [pageTest,Bool.and_eq_true] at h
  have he := hs q hi hq
  rw [run_eq hp (Nat.zero_le _) h.2,←range_eq_Ico] at he
  rw [total,Contact.loop_eq]
  exact he

end Aster71.Swell
end
end

/- AsterCoastGroups71 -/
section
/-! Split lengthy lists of interpolation intervals into bounded kernel checks. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

def Coverage (b u a w l d c i j : ℕ) :=
  ∀ h L,h≤969 → (131071+h)*b≤L → i≤L → L<j → Funds b u a w l d c L h

def pack (b u a w l d c j : ℕ) : ℕ → List Block → Bool
  | i,[] => decide (j≤ i)
  | i,x::xs => x.passes b u a w l d c i && pack b u a w l d c j (x.top+1) xs

theorem agree {xs : List Block} (p : Page b u a w l d c)
    (hx : pack b u a w l d c j i xs=true) : Coverage b u a w l d c i j := by
  induction xs generalizing i with
  | nil =>
    rw [pack,decide_eq_true_eq] at hx
    intro h L hh hd hl hr
    omega
  | cons x xs ih =>
    rw [pack,Bool.and_eq_true] at hx
    intro h L hh hd hl hr
    by_cases he : L≤x.top
    · exact x.sound p hx.1 hh hl he hd
    exact ih hx.2 h L hh hd (by omega) hr

theorem Coverage.join (h₀ : Coverage b u a w l d c i j) (h₁ : Coverage b u a w l d c j k) :
    Coverage b u a w l d c i k := by
  intro h L hh hd hl hr
  rcases lt_or_ge L j with he|he
  · exact h₀ h L hh hd hl he
  exact h₁ h L hh hd he hr

theorem assemble (p : Page b u a w l d c)
    (hg : Coverage b u a w l d c (131071*b) ((b+u)*178353+1)) : Plan b u := by
  refine ⟨a,w,l,d,c,p,fun h L hh hd hr => hg h L hh hd ?_ (Nat.lt_succ_of_le hr)⟩
  exact (Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd

end Aster71.Swell
end
end
