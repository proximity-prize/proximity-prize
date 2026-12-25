-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Arc017
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

set_option Elab.async true
section
set_option autoImplicit false
set_option Elab.async true
set_option linter.unusedSectionVars false

/- AsterCensusModel71 -/
section
/-! A prime scalar equation of two known degrees has explicit
volume and mixed costs for every box displacement. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

variable {E : Type} [Field E] {H : MvPolynomial Coord E}
open Koala73.Loom

structure Model (B : Box Coord) (H : MvPolynomial Coord E) (b u : ℕ) : Prop where
  room : Room B
  prime : Prime H
  degree : weightedTotalDegree B.S H = b
  index : weightedTotalDegree B.T H = u

namespace Model
variable (h : Model B H b u)
include h

theorem frame : H ∈ B.frame E b u :=
  B.mem_frame.mpr ⟨cap_equiv.mp h.degree.le,cap_equiv.mp h.index.le⟩

theorem size (hb : b ≤ a) (hu : u ≤ w) :
    (B.size (Ideal.span {H}) a w:ℚ) =
      (B.count a w:ℚ) - B.count (a-b) (w-u) := by
  have hp := B.size_principal h.prime.ne_zero h.degree h.index (a-b) (w-u)
  rw [Nat.add_sub_of_le hb,Nat.add_sub_of_le hu] at hp
  rw [eq_sub_iff_add_eq]
  exact_mod_cast hp

theorem cubic (a w : ℕ) :
    Cubic (fun n => (B.size (Ideal.span {H}) (B.a*n+a) (B.b*n+w):ℚ))
      (volume B.a B.b b u/6) (mixed B.a B.b b u a w/2 + part B.a B.b b u) := by
  let r := w%6
  let t := (w+5*u)%6
  refine ⟨part1 B.a B.b a w r-part1 B.a B.b ((a:ℚ)-b) ((w:ℚ)-u) t,
    portion a w r - portion ((a:ℚ)-b) ((w:ℚ)-u) t,?_⟩
  filter_upwards [h.room.fit w b u] with n hn
  have hb : b ≤ B.a*n+a := by omega
  have hu : u ≤ B.b*n+w := by omega
  have hk : 6 ∣ B.b*n := dvd_mul_of_dvd_left h.room.even n
  have he : (B.b*n+w)%6=r := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hk,zero_add,Nat.mod_mod]
  rw [h.size hb hu,count h.room.toStandard (by omega),count h.room.toStandard (by omega),
    he,sub_mod hk hu,Nat.cast_sub hb,Nat.cast_sub hu,Nat.cast_add,Nat.cast_add,Nat.cast_mul,
    Nat.cast_mul]
  exact expand_diff B.a B.b b u a w n r t

theorem leading : coeff (B.chart E) (Ideal.span {H}) 3 = volume B.a B.b b u / 6 := by
  apply (B.ray (hyper_dim h.prime).le).eq (h.cubic 0 0).leading
  simp [Box.onRay]

theorem cost (a w : ℕ) :
    Box.Mixed B (Ideal.span {H}) a w (mixed B.a B.b b u a w / 2) := by
  intro n
  have hd := (h.cubic (n*a) (n*w)).diff (h.cubic 0 0)
  have he : mixed B.a B.b b u (↑(n*a)) (↑(n*w))/2 + part B.a B.b b u -
      (mixed B.a B.b b u (↑(0:ℕ)) (↑(0:ℕ))/2 + part B.a B.b b u) =
       n*(mixed B.a B.b b u a w /2) := by
    unfold mixed
    push_cast
    ring
  rw [he] at hd
  exact hd.replace (by simp [Box.rise])

end Model
end Aster71.Census
end
end

/- AsterModelCount71 -/
section
/-! A scalar model gives the count on a proper auxiliary cut,
including the singular part discarded by the linear graph. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

variable {E J : Type} [Field E] {F H : MvPolynomial Coord E}
  {T : Finset J} {x : J → Coord → E} {A C : ℚ}

namespace Model
variable (h : Model B H b u)
include h

theorem law : Law H 3 b u := by
  obtain ⟨h₁,h₂⟩ := B.mem_frame.mp h.frame
  rw [h.room.first] at h₁
  rw [h.room.second] at h₂
  exact ⟨total_of_cap h₁,h₂,fun i _ => by fin_cases i <;> decide⟩

theorem portion_bound (hs : B.Scene H T x (fun _ => 1) A C)
    (hf : F ∉ Ideal.span {H}) (ht : F ∈ B.frame E a w) :
    ((T.filter (fun z => eval (x z) F = 0)).card:ℚ) ≤
      A * mixed B.a B.b b u a w := by
  let j : J → ℕ := fun z => if eval (x z) F = 0 then 1 else 0
  have h₀ : ∀ z ∈ T,F ∈ Ideal.span {H} ⊔ thick (x z) (j z) := by
    intro z _
    apply Ideal.mem_sup_right
    unfold j
    split
    · rw [thick_one,aeval_eq_eval];assumption
    exact in_thick.mpr (fun _ h₀ => by omega)
  have hh := hs.proper hf ht (h.cost a w) h₀
  have he : (∑ z ∈ T,j z*1:ℕ) = (T.filter (fun z => eval (x z) F = 0)).card := by
    simp [j,sum_boole]
  rw [he] at hh
  linarith only [hh]

theorem derivative_bound (hs : B.Scene H T x (fun _ => 1) A C)
    (hd : pderiv 3 H ≠ 0) :
    ((T.filter (fun z => eval (x z) (pderiv 3 H) = 0)).card:ℚ) ≤
      A * mixed B.a B.b b u b u := by
  have hf := B.mem_frame.mp h.frame
  exact h.portion_bound hs (partial_out hd)
    (B.mem_frame.mpr ⟨(hf.1.pd 3).mono (Nat.sub_le ..),(hf.2.pd 3).mono (Nat.sub_le ..)⟩)

end Model
end Aster71.Census
end
end

/- AsterGraphTotal71 -/
section
/-! Linear scalar laws of index at most five. Graph regular samples
and add back the zeros of the denominator using the scalar surface estimate. -/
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

namespace Census.Model
open MvPolynomial
variable {a₀ c₀ : ℚ}

theorem graph_count [CharP E 2130706433]
    (hm : Model B₀ R y (v₀+2))
    (hp : PhysicalBase k d ι n)
    (hj : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (hr : r.Valid b.d) (hsc : B₀.Scene R T j₀ (fun _ => 1) a₀ c₀)
    (hs : s ≤ 17) (hv : 0 < v₀) (hv' : v₀ ≤ 3) (hy : y ≤ s+1) (hw : v₀ ≤ s)
    (hd : pderiv 3 R ≠ 0) (hshort : ShortEq k R)
    (h₁ : firstCost s v₀ ≤ e)
    (h₂ : pderiv 2 (pderiv 3 R) ≠ 0 → 3 ≤ v₀ → secondCost s v₀ ≤ e) :
    (T.card:ℚ) ≤ 560000000000000*e + a₀*mixed B₀.a B₀.b y (↑(v₀+2:ℕ)) y (↑(v₀+2:ℕ)) := by
  obtain ⟨G,rfl,hb⟩ := graph_decomp hm.law hv hv' hw hy
  let p := fun z => eval (j₀ z) (pderiv 3 G.law) = 0
  have hh : ∀ z ∈ T.filter (fun z => ¬p z),eval (j₀ z) G.law = 0 := by
    intro z hz
    simpa only [thick_one,aeval_eq_eval] using hsc.orders z (mem_filter.mp hz).1
  have ha : ∀ z ∈ T.filter (fun z => ¬p z),eval (j₀ z) G.A ≠ 0 := by
    intro z hz
    rw [←G.pd_law]
    exact (mem_filter.mp hz).2
  have hh' : G.a ≠ 0 → 3 ≤ v₀ → secondCost s v₀ ≤ e := by
    rw [G.pd_law] at h₂
    exact h₂
  have hg := Graph.regular_count hp (hj.sub (filter_subset _ _) le_rfl)
    hr hb hs (by omega : v₀ ≤ 4) hh ha hshort h₁ hh'
  have hc := hm.derivative_bound hsc hd
  rw [←card_filter_add_card_filter_not p,Nat.cast_add,add_comm]
  exact add_le_add hg hc

end Census.Model
end Aster71
end
end

/- AsterPoleHigh71 -/
section
/-! Extra two-dimensional rate for a short regular scalar hypersurface
of derivative index six through eight. -/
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

theorem Rate.Valid.pole_bound (h : r.Valid b.d) :
    ((r.c+1:ℚ)/l)*((↑(r.surface+1700:ℕ):ℚ)/l) ≤ (89100:ℚ)^2/(l:ℚ)^2 := by
  rw [div_mul_div_comm,pow_two (l:ℚ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have ht := h.charges.2.2.1
  have hc := h.tight
  have h' : (r.c+1)*(r.surface+1700) ≤ 89100^2 := by
    rw [mul_add]
    omega
  exact_mod_cast h'

theorem Rate.Valid.pole_check (h : r.Valid b.d) :
    r.wt b.d + 21000000 ≤ (r.x-18639)*(r.surface+1700) := by
  have he := h.charges.1
  have hx := h.bounds.2.1
  rw [mul_add,mul_comm _ r.surface];omega

theorem Rate.Valid.pole_deg (h : r.Valid b.d) (hs : s ≤ 38) :
    r.wt b.d * s ≤ (37278*37278+2*37278)*38 := by
  have hx := h.bounds.2.2.1
  exact Nat.mul_le_mul ((Nat.sub_le _ _).trans
    (Nat.add_le_add (Nat.mul_le_mul hx hx) (Nat.mul_le_mul_left _ hx))) hs

theorem Heavy.weaker {c : ℚ} (h : Heavy B₀ D T j₀ s v₀ l c (r.surface+1700)) :
    Heavy B₀ D T j₀ s v₀ l c r.surface := by
  refine ⟨h.prime,h.dim_eq,h.sites,h.scale,h.left,h.right,h.pos,h.curves,?_⟩
  intro h'
  apply h.excess
  exact cap_mono h' (fun _ => le_rfl) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (Nat.le_add_right _ _)) (by positivity)) h.pos) (coeff_nonneg h.dim_eq.le))

theorem Heavy.pole [CharP E 2130706433]
    (h : Heavy B₀ D T j₀ s v₀ l ((r.c+1:ℚ)/l) (r.surface+1700))
    (hr : r.Valid b.d) (hn : 2*r.x ≤ n)
    (hJ : JetData f ι u d j₀ T 3 n)
    (hm : ∀ z ∈ T,(scalarMotion d R).Regular d (j₀ z))
    (hs : Speeds B₀ l s v₀) (h₁ : (scalarMotion d R).Small B₀.S s)
    (h₂ : (scalarMotion d R).Small B₀.T v₀)
    (hv : 7 ≤ v₀) (hs' : v₀ ≤ s) (hmax : s ≤ 38)
    (hR : R ∈ D) (hq : Prime R) (hdeg : R.totalDegree ≤ 20)
    (hsep : pderiv 3 R ∉ D)
    (hf : (scalarMotion d R).check d b ι u n r.x ∉ Ideal.span {R}) :
    Invariant D T b ι u d j₀ n r B₀ l s v₀ R := by
  let M₀ := scalarMotion d R
  let Q := M₀.check d b ι u n r.x
  obtain ⟨hb,hx,_,_,_,ht,_⟩ := hr.bounds
  have h' : b.d ≤ r.x := by omega
  have hfee : Tariff B₀ s v₀ Q (r.wt b.d) :=
    ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
  have hw : 18639 < r.x := by omega
  have he := hr.pole_check
  generalize hδ : (18639:ℕ) = δ₁ at hw he
  have hc := Motion.controlled h₁ h₂ hm
  have hQ : Still (M₀.differential d) D 21000000 Q := h.still hfee
    (t:=r.x-δ₁) (by omega) he (hJ.check hm rfl b hδ hw.le hn)
    (fun z hz => Tangent.thickened (hm z hz).velocity _) hc.deriv
  refine ⟨h.weaker,hJ,hR,hsep,hm,h₁,h₂,?_,hQ 0 (by decide)⟩
  have hzero : Tangent (M₀.differential d) (Ideal.span {R}) :=
    Tangent.principal (by unfold M₀;rw [scalar_fixed];exact Ideal.zero_mem _)
  have hT := hzero.inside ((Ideal.span_singleton_le_iff_mem _).mpr hR)
    (Ideal.mem_span_singleton_self R)
  by_cases hl : affineDegree D ≤ 50300
  · refine Tangent.low h.prime h.dim_eq hq hR hsep (hT 100)
      (p:=2130706433) (by decide) (by omega) ?_
    intro F hF hF'
    have hh : F.totalDegree ≤ 50300 := by exact_mod_cast hF'.trans hl
    have ht' : Tariff B₀ s v₀ F 25150 := by
      constructor
      · rw [hs.first]
        exact (WeightCap.of_total hh).mono (by omega)
      rw [hs.second]
      exact (weight_ordinary (k:=3) (fun i => by omega) _).mono (by omega)
    exact h.still ht' (t:=1) (by decide) (by omega)
      (fun z hz => thick_one.mpr (h.sites z hz _ hF)) hc.samples hc.deriv
  apply Tangent.test h.prime h.dim_eq hq hf (hT 21000000) hQ (p:=2130706433) (by decide)
  have hd : Q.totalDegree ≤ (37278*37278+2*37278)*38 := by
    have ht' := hfee.first
    rw [hs.first] at ht'
    exact (total_of_cap ht').trans (hr.pole_deg hmax)
  have hq' : (R.totalDegree:ℚ)*Q.totalDegree ≤ 20*((37278*37278+2*37278)*38) := by
    exact_mod_cast Nat.mul_le_mul hdeg hd
  change (R.totalDegree:ℚ)*Q.totalDegree < _
  norm_num
  linarith only [hq',hl]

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

theorem JetData.ambient
    (h : JetData f ι (ν Polynomial.X) d j₀ T 3 n) (hb : PhysicalBase k d ι n)
    (hr : r.Valid b.d) (ht : 100000000000000000 ≤ T.card)
    (hq : Prime R) (hdeg : R.totalDegree ≤ 20) (hR : ShortEq k R)
    (hv : ∀ z ∈ T,eval (j₀ z) R = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hW : (scalarMotion d R).Small Fin.val v₀) (hv₀ : 0 < v₀) (hmax : v₀ ≤ 11) :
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
    (e:=2*L) (by change L<2*L;linarith)
    (a:=15000000000*(v₀:ℚ)^2*L) (by
      push_cast
      norm_num
      linarith only [show 0 < (v₀:ℚ)^2*L by positivity])
  have hu' := hg.mass (RingHom.ker_isPrime φ) hd' (by decide)
    (fun z hz => ⟨0,regular_three (by rw [←he];exact hs z hz) hG (ha z hz)⟩) hu
    (b:=30000000000000*(v₀:ℚ)^2*L) (by
      norm_num [Nat.factorial]
      linarith only [show 0 < (v₀:ℚ)^2*L by positivity])
  rw [←he] at hu'
  have hh := cap_points (by simp) hs hu'
  have he' : (6:ℚ)*L = R.totalDegree := by
    have hh' := affineDegree_span_singleton hq.ne_zero
    rw [he,affineDegree,show (affineHilbertPolynomial (RingHom.ker φ)).natDegree = 3 from hd'] at hh'
    simpa [Nat.factorial,L] using hh'
  have ht'' : (100000000000000000:ℚ) ≤ T.card := by exact_mod_cast ht
  have hm' : (v₀:ℚ)^2*R.totalDegree ≤ 11^2*20 := by
    exact_mod_cast Nat.mul_le_mul (Nat.pow_le_pow_left hmax 2) hdeg
  rw [←he'] at hm'
  norm_num [Nat.factorial] at hh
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

theorem JetData.pole_surface [CharP E 2130706433]
    (h : JetData f ι (ν Polynomial.X) d j₀ T 3 n) (hb : PhysicalBase k d ι n)
    (hr : r.Valid b.d) (ht : 100000000000000000 ≤ T.card)
    (hq : Prime R) (hR : ShortEq k R)
    (hv : ∀ z ∈ T,eval (j₀ z) R = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hs : Speeds B₀ l s v₀) (hl : l ≤ 49584) (h3 : 3 ∣ l)
    (hdeg : Law R 3 b₀ w₀) (hi : 3 ∈ R.vars) (hmax : b₀ ≤ 20)
    (hb₀ : 2*(b₀-1) ≤ s) (hw₀ : 2*(w₀-3)+1 ≤ v₀)
    (hv₀ : 7 ≤ v₀) (hv' : v₀ ≤ 11) (hs' : v₀ ≤ s) (hmax' : s ≤ 38) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 (89100^2/(l:ℚ)^2) := by
  obtain ⟨κ₀,hι⟩ := hb.inclusion
  have hf := h.ambient hb hr ht hq (hdeg.ordinary.trans hmax) hR hv ha
    (hdeg.second (d:=d) hw₀) hs.index hv'
  have h₁ : (scalarMotion d R).Small B₀.S s :=
    by rw [hs.first];exact hdeg.first hs.ordinary hb₀
  have h₂ : (scalarMotion d R).Small B₀.T v₀ :=
    by rw [hs.second];exact hdeg.second hw₀
  have hn := hb.length
  have hc := hr.bounds.2.2.2.1
  have hx := hr.bounds.2.2.1
  have ht' := hr.bounds.2.2.2.2.2.2.2.2.2.1
  have hcurve := h.curve hdeg hi (p:=2130706433) (by omega) hs hb₀ hw₀ hr (by omega) (by omega)
  refine RateCap.mono ?_ hr.pole_bound
  intro D hD hp hd
  rw [←load_incident]
  let U := incident D T j₀
  have hu : U ⊆ T := incident_sub
  have hsites (z : K) (hz : z ∈ U) : j₀ z ∈ zeroLocus E D := (mem_incident.mp hz).2
  have hreg (z : K) (hz : z ∈ U) : (scalarMotion d R).Regular d (j₀ z) :=
    (h.aligned z (hu hz)).full_regular (hv z (hu hz)) (ha z (hu hz))
  by_contra hh
  have hH : Heavy B₀ D U j₀ s v₀ l ((r.c+1:ℚ)/l) (r.surface+1700) :=
    ⟨hp,hd,hsites,hs.pos,hs.horizontal,hs.vertical,by positivity,
      (hcurve.restrict hD).sub hu,hh⟩
  have hD' := hD (Ideal.mem_span_singleton_self R)
  have hsep : pderiv 3 R ∉ D := by
    intro h'
    have he : U.card = 0 := card_eq_zero.mpr (eq_empty_of_forall_notMem
      (fun z hz => ha z (hu hz) (by rw [←aeval_eq_eval];exact hsites z hz _ h')))
    exact hh (load_unit hd (by rw [he,Nat.cast_zero];positivity))
  have hI := hH.pole hr (by omega) (h.sub hu (le_refl 3)) hreg hs h₁ h₂ hv₀ hs' hmax'
    hD' hq (hdeg.ordinary.trans hmax) hsep hf
  exact hI.closed hι hb.deriv hb.char hr (by omega) hb.upper hs.index hl h3 hs.second
    (fun i => by rw [hs.first,mul_one];exact (Nat.mul_le_mul_left _ hs').trans hs.horizontal)
    hs.vertical hR (chart_two hD' hR hq hf hI.singular (Or.inr rfl))

end Aster71
end
end

/- AsterBand71 -/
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

structure Band (B : Box Coord) (R : MvPolynomial Coord E) (b u s v l : ℕ) : Prop extends
    Model B R b u where
  active : 3 ∈ R.vars
  small : b ≤ 201
  speed : Speeds B l s v
  scale : l ≤ 49584
  multiple : 3 ∣ l
  deg : 2*(b-1) ≤ s
  indexSpeed : 2*(u-3)+1 ≤ v

namespace Band
variable (h : Band B₀ R b₀ u₀ s v₀ l)
include h

theorem derivative : pderiv 3 R ≠ 0 :=
  active_partial (h.law.ordinary.trans_lt
    (show b₀ < 2130706433 by have := h.small;omega)) h.active

theorem curve (hr : r.Valid b.d) (hn : 1074556 ≤ n)
    (hj : JetData f ι u d j₀ T 3 n) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 1 (116800/(l:ℚ)) := by
  have hβ := hr.bounds.2.2.2.2.2.2.2.2.2.1
  have hc := hr.bounds.2.2.2.1
  have hb := h.small
  have hl := h.scale
  refine (hj.curve h.law h.active (p:=2130706433) (by omega) h.speed h.deg
    h.indexSpeed hr (by omega) (by omega)).mono ?_
  exact div_le_div_of_nonneg_right (by exact_mod_cast hr.bounds.2.2.2.2.1) (by positivity)

theorem scene (hr : r.Valid b.d) (hn : 1074556 ≤ n)
    (hj : JetData f ι u d j₀ T 3 n)
    (ho : ∀ z ∈ T,R ∈ thick (j₀ z) (w₀ z)) (hw : 0 < ∑ z ∈ T,w₀ z)
    (ha : 0 ≤ a₀)
    (hh : RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 (a₀/(l:ℚ)^2)) :
    B₀.Scene R T j₀ w₀ (a₀/(l:ℚ)^2) (116800/(l:ℚ)) :=
  ⟨h.prime,h.room.toStandard,ho,hw,hh,h.curve hr hn hj,by positivity,by positivity⟩

theorem ordinary (hr : r.Valid b.d) (hn : 1074556 ≤ n)
    (hj : JetData f ι u d j₀ T 3 n) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 (116800^2/(l:ℚ)^2) := by
  have hβ := hr.bounds.2.2.2.2.2.2.2.2.2.1
  have hc := hr.bounds.2.2.2.1
  have hb := h.small
  have hl := h.scale
  exact (hj.surface h.law h.active (p:=2130706433) (by omega) h.speed h.deg h.indexSpeed
    hr (by omega) (by omega)).mono (by rw [div_pow])

end Band
end Census
end Aster71
end
end

/- AsterProjected71 -/
section
/-! Project away the last coordinate by evaluating it at zero.
A linear cut recovers exactly the three-coordinate mixed cost. -/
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

omit [Infinite E] [CharP E 2130706433] in
theorem frozen (hj : JetData f ι u d j₀ T 3 n) (i : Coord) :
    JetData f ι u d (freeze i ∘ j₀) T i n := by
  have h₀ (z : K) : (freeze i ∘ j₀) z 0 = j₀ z 0 := by
    simp [freeze]
  refine ⟨hj.constant,hj.unit,hj.char,hj.fresh,hj.inside,?_,?_,?_⟩
  · simpa only [h₀] using hj.values
  · intro z hz
    rw [h₀,hj.init _ hz]
  intro z hz j hj'
  simp only [Function.comp_apply,freeze,ite_eq_left hj'.le,
    ite_eq_left (show (⟨j.val+1,by omega⟩ : Coord) ≤ i from hj')]
  exact hj.aligned _ hz _ (hj'.trans_le (by fin_cases i <;> decide))

omit [Infinite E] [CharP E 2130706433] in
theorem outside (hp : Prime R) (hr : pderiv 3 R = 0) :
    MvPolynomial.X 3 ∉ Ideal.span {R} := by
  intro h
  obtain ⟨F,he⟩ := Ideal.mem_span_singleton.mp h
  have h₀ := congrArg (pderiv 3) he
  rw [pderiv_X_self,pderiv_mul,hr,zero_mul,zero_add] at h₀
  exact hp.not_unit (isUnit_of_dvd_one ⟨_,h₀⟩)

theorem Model.projected
    (hm : Model B₀ R b₀ u₀)
    (hj : JetData f ι u d j₀ T 3 n)
    (hr : r.Valid b.d) (hn : 1074556 ≤ n)
    (hvar : i₀ ∈ R.vars) (ha : active R i₀) (hi : i₀ < 3)
    (ht : T.Nonempty) (he : ∀ z ∈ T,eval (j₀ z) R = 0)
    (hs : Speeds B₀ 6 s v₀) (hb : 2*(b₀-1) ≤ s) (hw : 2*(u₀-i₀.val)+1 ≤ v₀)
    (hdeg : b₀ ≤ 201) :
    (T.card:ℚ) ≤ (116800/6)^2 * mixed B₀.a B₀.b b₀ u₀ 1 3 := by
  have h₀ := frozen hj i₀
  have hl : Law R i₀ b₀ u₀ := ⟨hm.law.ordinary,hm.law.index,ha⟩
  have hc := hr.bounds.2.2.2.1
  have hβ := hr.bounds.2.2.2.2.2.2.2.2.2.1
  have hchar : b₀ < 2130706433 := by omega
  have hscene : B₀.Scene R T (freeze i₀ ∘ j₀) (fun _ => 1)
      ((116800/6)^2) ((r.c+1:ℚ)/6) := by
    refine ⟨hm.prime,hm.room.toStandard,?_,?_,?_,?_,by norm_num,by positivity⟩
    · intro z hz
      rw [thick_one,aeval_eq_eval,Function.comp_apply,kept_value (kept_iff.mpr ha),he _ hz]
    · simpa using card_pos.mpr ht
    · simpa only [Nat.cast_ofNat] using h₀.surface hl hvar hchar hs hb hw hr (by omega) (by omega)
    simpa only [Nat.cast_ofNat] using h₀.curve hl hvar hchar hs hb hw hr (by omega) (by omega)
  have hf : MvPolynomial.X 3 ∈ B₀.frame E 1 3 := by
    rw [B₀.mem_frame,hs.first,hs.second]
    exact ⟨WeightCap.var _,WeightCap.var _⟩
  have hh := hm.portion_bound hscene (outside hm.prime (ha.silent hi)) hf
  simpa [freeze,hi.not_ge] using hh

end Census
end Aster71
end
end

/- AsterTypeCap71 -/
section
/-! Normalization of a prime scalar law, valid for every
admissible choice of the two caps. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

variable {E : Type} [Field E] {H : MvPolynomial Coord E}
open Koala73.Loom

def idx (H : MvPolynomial Coord E) := weightedTotalDegree Fin.val H

theorem one_weight (H : MvPolynomial Coord E) :
    weightedTotalDegree (fun _ => 1) H = H.totalDegree :=
  le_antisymm (cap_equiv.mpr (WeightCap.of_total le_rfl))
    (total_of_cap (highest _ _))

theorem idx_le (H : MvPolynomial Coord E) : idx H ≤ 3*H.totalDegree := by
  apply cap_equiv.mpr
  intro z hz
  have he := le_totalDegree hz
  change z.degree ≤ H.totalDegree at he
  rw [Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum] at he
  rw [Finsupp.weight_eq_sum]
  refine (sum_le_sum (g:=fun j => 3*(z j • (1:ℕ))) (fun j _ => ?_)).trans ?_
  · simp only [smul_eq_mul,mul_one,mul_comm 3]
    exact Nat.mul_le_mul_left _ (show j.val ≤ 3 by omega)
  rw [←mul_sum]
  exact Nat.mul_le_mul_left _ he

structure TypeCap (H : MvPolynomial Coord E) (b u : ℕ) : Prop where
  prime : Prime H
  degree : H.totalDegree = b
  index : idx H = u

namespace TypeCap
variable (h : TypeCap H b u)
include h

theorem active_last : ∃ i ∈ H.vars, active H i := by
  have hn := has_variable (Ideal.isPrime_span_singleton_of_prime h.prime).ne_top
    (Ideal.mem_span_singleton_self H) h.prime.ne_zero
  exact ⟨_,max'_mem _ hn,fun _ hi => le_max' _ _ hi⟩

theorem index_le : u ≤ 3*b := by rw [←h.degree,←h.index];exact idx_le H

theorem degree_pos : 0 < b := by
  obtain ⟨i,hi,_⟩ := h.active_last
  obtain ⟨x,hx,hx'⟩ := coord_term hi
  obtain ⟨y,rfl⟩ := lower_term hx'
  have he := le_totalDegree hx
  change Finsupp.degree (y+Finsupp.single i 1) ≤ H.totalDegree at he
  rw [map_add,Finsupp.degree_single,h.degree] at he
  omega

theorem mem_index {j : Coord} (hj : j ∈ H.vars) : j.val ≤ u := by
  obtain ⟨x,hx,hx'⟩ := coord_term hj
  obtain ⟨y,rfl⟩ := lower_term hx'
  have he := (highest Fin.val H) _ hx
  rw [map_add,Finsupp.weight_single,one_smul,←idx,h.index] at he
  omega

theorem model (hB : Room B) : Model B H b u :=
  ⟨hB,h.prime,by rw [hB.first,one_weight,h.degree],by rw [hB.second];exact h.index⟩

theorem variable_pos (hu : 0 < u) {i : Coord} (hi : active H i) : 0 < i.val := by
  by_contra hh
  have he : WeightCap Fin.val 0 H := by
    intro z hz
    rw [Finsupp.weight_eq_sum]
    exact (sum_eq_zero fun j _ => by
      by_cases h₀ : z j = 0
      · simp [h₀]
      have hj := hi j ((mem_vars_iff_mem_support j).mpr ⟨z,hz,Finsupp.mem_support_iff.mpr h₀⟩)
      rw [show j.val=0 by omega,smul_zero]).le
  exact hu.not_ge (h.index.symm.trans_le (cap_equiv.mpr he))

theorem single {J : Type} {T : Finset J} {x : J → Coord → E}
    (hu : u = 0) (hi : Set.InjOn (fun z => x z 0) (T : Set J))
    (he : ∀ z ∈ T,eval (x z) H = 0) : T.card ≤ b := by
  refine (value_bound (i:=0) (fun j hj => ?_) h.prime.ne_zero hi he).trans_eq h.degree
  have := h.mem_index hj
  exact Fin.ext (show j.val=0 by omega)

end TypeCap
end Aster71.Census
end
end

/- AsterTwist71 -/
section
/-! Coefficient transport, descent of fixed elements and normalized divisors over a Galois extension. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Factors
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4

variable {E L : Type} [Field E] [Field L] [Algebra E L] [IsGalois E L]
  {H D : MvPolynomial Coord E}
  {F G P Q : MvPolynomial Coord L} {x : Coord → E}
  {a : Coord →₀ ℕ} {b u n m : ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L

def twist (g : Aut) := MvPolynomial.mapEquiv Coord g.toRingEquiv

theorem twist_base (g : Aut) (H : MvPolynomial Coord E) : twist g (ρ H) = ρ H := by
  ext a
  unfold twist
  rw [mapEquiv_apply,coeff_map,coeff_map]
  exact g.commutes _

theorem twist_comp (g h : Aut) (P : MvPolynomial Coord L) :
    twist g (twist h P) = twist (h.trans g) P := by
  ext a
  simp only [twist,mapEquiv_apply,coeff_map]
  rfl

theorem twist_refl (P : MvPolynomial Coord L) : twist (AlgEquiv.refl : Aut) P = P := by
  ext a
  rw [twist,mapEquiv_apply,coeff_map]
  rfl

theorem fixed (h : ∀ g : Aut,twist g P = P) :
    ∃ R : MvPolynomial Coord E,ρ R = P := by
  rw [←Set.mem_range,mem_range_map_iff_coeffs_subset]
  intro c hc
  obtain ⟨i,_,rfl⟩ := mem_coeffs_iff.mp hc
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=E) (P.coeff i)).mpr
  intro g
  have ht := congrArg (fun F : MvPolynomial Coord L => F.coeff i) (h g)
  simp only [twist,mapEquiv_apply,coeff_map] at ht
  exact ht

theorem normalize (hn : P ≠ 0) :
    ∃ Q : MvPolynomial Coord L, Associated P Q ∧ ∃ a,Q.coeff a = 1 := by
  obtain ⟨a,ha⟩ := support_nonempty.mpr hn
  have he := mem_support_iff.mp ha
  have hu := (isUnit_iff_ne_zero.mpr (inv_ne_zero he)).map (MvPolynomial.C (σ:=Coord))
  exact ⟨P * MvPolynomial.C (P.coeff a)⁻¹,⟨hu.unit,rfl⟩,a,by
    rw [mul_comm,coeff_C_mul,inv_mul_cancel₀ he]⟩

theorem normalized_eq (hp : P.coeff a = 1) (hq : Q.coeff a = 1)
    (h : Associated P Q) : P = Q := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨c,_,hc⟩ := isUnit_iff_eq_C_of_isReduced.mp v.isUnit
  rw [hc,mul_comm,coeff_C_mul,hp,mul_one] at hq
  rw [hc,hq,map_one,mul_one]

theorem fixed_divisor (hp : P.coeff a = 1) (h : ∀ g : Aut, Associated P (twist g P)) :
    ∃ R : MvPolynomial Coord E,ρ R = P := by
  apply fixed
  intro g
  refine (normalized_eq hp ?_ (h g)).symm
  rw [twist,mapEquiv_apply,coeff_map,hp,map_one]

end Aster71.Factors
end
end

/- AsterOrbitHull71 -/
section
/-! Descend the least common multiple of the conjugates. Its existence follows by minimizing total degree, without an orbit enumeration. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Factors
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4

variable {E L : Type} [Field E] [Field L] [Algebra E L] [IsGalois E L]
  {H D : MvPolynomial Coord E}
  {F G P Q : MvPolynomial Coord L} {x : Coord → E}
  {a : Coord →₀ ℕ} {b u n m : ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L

def Covers (E : Type) [Field E] [Algebra E L] (P F : MvPolynomial Coord L) :=
  ∀ g : L ≃ₐ[E] L,twist g P ∣ F

theorem Covers.base (h : P ∣ ρ H) : Covers E P (ρ H) := by
  intro g
  simpa only [twist_base] using map_dvd (twist g) h

theorem Covers.move (h : Covers E P F) (g : Aut) : Covers E P (twist g F) := by
  intro t
  have hh := map_dvd (twist g) (h (t.trans g.symm))
  rw [twist_comp,show (t.trans g.symm).trans g = t by ext x;simp] at hh
  exact hh

theorem Covers.left (h : Covers E P F) : P ∣ F := by
  simpa only [twist_refl] using h (AlgEquiv.refl : Aut)

theorem equal_degree (h : F ∣ G) (hn : G ≠ 0) (he : G.totalDegree ≤ F.totalDegree) :
    Associated F G := by
  obtain ⟨R,rfl⟩ := h
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at he
  have ht := totalDegree_eq_zero_iff_eq_C.mp (show R.totalDegree=0 by omega)
  have h₀ : R.coeff 0 ≠ 0 := by
    intro hx
    rw [hx,map_zero] at ht
    exact hn (by rw [ht,mul_zero])
  have hu := isUnit_iff_eq_C_of_isReduced.mpr ⟨_,isUnit_iff_ne_zero.mpr h₀,ht⟩
  exact ⟨hu.unit,rfl⟩

theorem Covers.minimal (h : Covers E P F) (hf : F ≠ 0) :
    ∃ Q : MvPolynomial Coord L,Q ≠ 0 ∧ Covers E P Q ∧
      ∀ G,Covers E P G → Q ∣ G := by
  letI : GCDMonoid (MvPolynomial Coord L) := UniqueFactorizationMonoid.toGCDMonoid _
  let W (n : ℕ) := ∃ Q : MvPolynomial Coord L,Q ≠ 0 ∧ Covers E P Q ∧ Q.totalDegree = n
  have hx : ∃ n,W n := ⟨_,F,hf,h,rfl⟩
  obtain ⟨Q,hQ,hc,hd⟩ := Nat.find_spec hx
  refine ⟨Q,hQ,hc,fun G hg => ?_⟩
  have hu := gcd_dvd_left Q G
  have hv := gcd_dvd_right Q G
  have hn := ne_zero_of_dvd_ne_zero hQ hu
  have hw : Covers E P (gcd Q G) := fun g => dvd_gcd (hc g) (hg g)
  have hz : Q.totalDegree ≤ (gcd Q G).totalDegree := hd.le.trans
    (Nat.find_min' hx ⟨_,hn,hw,rfl⟩)
  exact (equal_degree hu hQ hz).dvd'.trans hv

theorem Covers.descend (h : Covers E P F) (hf : F ≠ 0) :
    ∃ R : MvPolynomial Coord E, Covers E P (ρ R) ∧
      ∀ G,Covers E P G → ρ R ∣ G := by
  obtain ⟨Q,hQ,hc,hv⟩ := h.minimal hf
  obtain ⟨M,hm,a,ha⟩ := normalize hQ
  have hm' : Covers E P M := fun g => (hc g).trans hm.dvd
  have hs (G) (hg : Covers E P G) : M ∣ G := hm.dvd'.trans (hv G hg)
  have hh (g : Aut) : Associated M (twist g M) := by
    refine associated_of_dvd_dvd (hs _ (hm'.move g)) ?_
    have hh := map_dvd (twist g) (hs _ (hm'.move g.symm))
    rwa [twist_comp,show g.symm.trans g = (AlgEquiv.refl : Aut) by ext x;simp,twist_refl] at hh
  obtain ⟨R,rfl⟩ := fixed_divisor ha hh
  exact ⟨R,hm',hs⟩

end Aster71.Factors
end
end

/- AsterSingleOrbit71 -/
section
/-! A base prime is the least common multiple of the conjugates of any one of its factors. Every factor lies in that same orbit. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Factors
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4

variable {E L : Type} [Field E] [Field L] [Algebra E L] [IsGalois E L]
  {H D : MvPolynomial Coord E}
  {F G P Q : MvPolynomial Coord L} {x : Coord → E}
  {a : Coord →₀ ℕ} {b u n m : ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L

theorem reflect_dvd (h : ρ D ∣ ρ H) : D ∣ H := by
  by_cases hd : D = 0
  · rw [hd,map_zero,zero_dvd_iff] at h
    have h₀ := (map_eq_zero_iff _ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mp h
    exact h₀.symm ▸ dvd_zero _
  obtain ⟨Q,hq⟩ := h
  have hn : ρ D ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr hd
  have ht (g : Aut) : twist g Q = Q := by
    have he := congrArg (twist g) hq
    rw [twist_base,map_mul,twist_base,hq] at he
    exact (mul_left_cancel₀ hn he).symm
  obtain ⟨R,rfl⟩ := fixed ht
  rw [←map_mul] at hq
  exact ⟨R,MvPolynomial.map_injective _ (algebraMap E L).injective hq⟩

theorem all_conjugates (hH : Prime H) (hp : Prime P) (hd : P ∣ ρ H)
    (hf : Covers E P F) : ρ H ∣ F := by
  have hn := (map_ne_zero_iff (ρ) (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr
    hH.ne_zero
  obtain ⟨R,hc,hm⟩ := (Covers.base hd).descend hn
  have hu : ¬ IsUnit R := fun hh => hp.not_isUnit (isUnit_of_dvd_unit hc.left (hh.map ρ))
  have hd' := reflect_dvd (hm _ (Covers.base hd))
  have he := (hH.irreducible.dvd_iff.mp hd').resolve_left hu
  exact (map_dvd ρ he.dvd).trans (hm _ hf)

theorem transitive (hH : Prime H) (hp : Prime P) (hd : P ∣ ρ H)
    (hq : Prime Q) (hq' : Q ∣ ρ H) : ∃ g : Aut,Associated (twist g P) Q := by
  obtain ⟨R,hr⟩ := hq'
  have hn := (map_ne_zero_iff (ρ) (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr
    hH.ne_zero
  have hR : R ≠ 0 := right_ne_zero_of_mul (hr ▸ hn)
  by_contra! ht
  have hc : Covers E P R := by
    intro g
    have hg : Prime (twist g P) := (MulEquiv.prime_iff _).mpr hp
    have hh := Covers.base hd g
    rw [hr] at hh
    exact (hg.dvd_or_dvd hh).resolve_left (fun h' => ht g (hg.associated_of_dvd hq h'))
  have hl := all_conjugates hH hp hd hc
  obtain ⟨W,hw⟩ := hl
  rw [hr,mul_comm Q,mul_assoc] at hw
  exact hq.not_isUnit (isUnit_of_dvd_one ⟨W,mul_left_cancel₀ hR ((mul_one R).trans hw)⟩)

theorem moved (hH : Prime H) (hp : Prime P) (hd : P ∣ ρ H) (hn : ¬Prime (ρ H)) :
    ∃ g : Aut,¬ P ∣ twist g P := by
  by_contra! ht
  have hc : Covers E P P := fun g =>
    (hp.associated_of_dvd ((MulEquiv.prime_iff _).mpr hp) (ht g)).dvd'
  exact hn ((associated_of_dvd_dvd hd (all_conjugates hH hp hd hc)).prime hp)

end Aster71.Factors
end
end

/- AsterConjugatePoints71 -/
section
/-! All factors of a base prime contain every base-rational sample of the prime. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Factors
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4

variable {E L : Type} [Field E] [Field L] [Algebra E L] [IsGalois E L]
  {H D : MvPolynomial Coord E}
  {F G P Q : MvPolynomial Coord L} {x : Coord → E}
  {a : Coord →₀ ℕ} {b u n m : ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L

theorem prime_through {x : Coord → L} (h : F ≠ 0) (he : eval x F = 0) :
    ∃ Q : MvPolynomial Coord L,Prime Q ∧ Q ∣ F ∧ eval x Q = 0 := by
  induction F using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact False.elim (h rfl)
  | h₂ a ha => exact False.elim ((ha.map (eval x)).ne_zero he)
  | h₃ a p ha hp ih =>
    rw [map_mul] at he
    rcases mul_eq_zero.mp he with he|he
    · exact ⟨p,hp,dvd_mul_right ..,he⟩
    obtain ⟨Q,hQ,hd,hx⟩ := ih ha he
    exact ⟨Q,hQ,hd.trans (dvd_mul_left ..),hx⟩

def extPoint (L : Type) [Field L] [Algebra E L] (x : Coord → E) := algebraMap E L ∘ x

theorem eval_base (x : Coord → E) (H : MvPolynomial Coord E) :
    eval (extPoint L x) (ρ H) = algebraMap E L (eval x H) :=
  (map_eval _ _ _).symm

theorem eval_twist (g : Aut) (x : Coord → E) (P : MvPolynomial Coord L) :
    eval (extPoint L x) (twist g P) = g (eval (extPoint L x) P) := by
  have he : g.toRingEquiv.toRingHom ∘ extPoint L x = extPoint L x :=
    funext (fun i => g.commutes _)
  have h := map_eval g.toRingEquiv.toRingHom (extPoint L x) P
  rw [he] at h
  exact h.symm

theorem through (hH : Prime H) (hp : Prime P) (hd : P ∣ ρ H) (hx : eval x H = 0) :
    eval (extPoint L x) P = 0 := by
  have hn := (map_ne_zero_iff (ρ) (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr
    hH.ne_zero
  obtain ⟨Q,hQ,hq,hx'⟩ := prime_through hn (show eval (extPoint L x) (ρ H) = 0
    by rw [eval_base,hx,map_zero])
  obtain ⟨g,hg⟩ := transitive hH hp hd hQ hq
  have hz := map_dvd (eval (extPoint L x)) hg.dvd'
  rw [hx',zero_dvd_iff,eval_twist] at hz
  exact (map_eq_zero_iff g g.injective).mp hz

end Aster71.Factors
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

theorem solid (hr : r.Valid b.d)
    (hp : PhysicalBase k d ι n)
    (hj : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (hR : PolyBox k m R) (hm : m ≤ 1100000000)
    (haux : ∃ F, F ∉ Ideal.span {R} ∧ F.totalDegree ≤ 7652 ∧ ShortEq k F ∧
      ∀ z ∈ T, eval (j₀ z) F = 0) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 (7720000000/(l:ℚ)^2) := by
  obtain ⟨κ₀,hι⟩ := hp.inclusion
  have hn := hp.length
  have hx := hr.bounds.2.2.1
  exact hj.solid h.speed hι hp.deriv hp.char hr
    (by omega) hp.upper h.scale h.multiple (h.speed.vertical.trans h.room.flat.le)
    h.law h.deg h.indexSpeed h.active h.small h.prime hR hm haux

theorem pole (hr : r.Valid b.d)
    (hp : PhysicalBase k d ι n)
    (hj : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (ht : 100000000000000000 ≤ T.card) (hR : ShortEq k R)
    (hv : ∀ z ∈ T,eval (j₀ z) R = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hb : b₀ ≤ 20) (hv₀ : 7 ≤ v₀) (hv' : v₀ ≤ 11) (hs : v₀ ≤ s) (hs' : s ≤ 38) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 (89100^2/(l:ℚ)^2) := by
  exact hj.pole_surface hp hr ht h.prime hR hv ha h.speed
    h.scale h.multiple h.law h.active hb h.deg h.indexSpeed hv₀ hv' hs hs'

theorem unit (hr : r.Valid b.d) (hn : 1074556 ≤ n)
    (hj : JetData f ι u d j₀ T 3 n)
    (hv : ∀ z ∈ T,eval (j₀ z) R = 0) (ht : T.Nonempty) :
    B₀.Scene R T j₀ (fun _ => 1) (116800^2/(l:ℚ)^2) (116800/(l:ℚ)) := by
  apply h.scene hr hn hj _ _ (by norm_num) (h.ordinary hr hn hj)
  · intro z hz
    rw [thick_one,aeval_eq_eval]
    exact hv z hz
  simpa using card_pos.mpr ht

end Band
end Census
end Aster71
end
end

/- AsterLayerExact71 -/
section
/-! Exact ambient multiplicities and the effect of division
on the order of a section at each sample. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

def Exact (x : Coord → E) (F : MvPolynomial Coord E) (n : ℕ) :=
  ∃ a, Stem (around x F) a ∧ a.degree = n

namespace Exact

theorem of_ne (x : Coord → E) (hf : F ≠ 0) : ∃ n, Exact x F n := by
  obtain ⟨a,ha⟩ := Stem.of_ne (around_ne x hf)
  exact ⟨_,a,ha,rfl⟩

theorem contact (h : Exact x F n) : F ∈ thick x n := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ha.thick

theorem upper (h : Exact x F n) : n ≤ F.totalDegree := by
  obtain ⟨a,ha,rfl⟩ := h
  exact (le_totalDegree (mem_support_iff.mpr ha.nonzero)).trans (around_degree ..)

theorem order (h : Exact x F n) : F ∈ thick x m ↔ m ≤ n := by
  constructor
  · obtain ⟨a,ha,rfl⟩ := h
    exact fun hh => le_of_not_gt (fun he => ha.nonzero (in_thick.mp hh _ he))
  exact fun he => thick_anti x he h.contact

theorem vanishes (h : Exact x F n) : eval x F = 0 ↔ 0 < n := by
  rw [←aeval_eq_eval,←thick_one,h.order]
  rfl

theorem absent (hx : eval x F ≠ 0) : Exact x F 0 := by
  obtain ⟨n,hn⟩ := of_ne x (show F ≠ 0 by rintro rfl;exact hx (map_zero _))
  exact Nat.eq_zero_of_not_pos (mt hn.vanishes.mpr hx) ▸ hn

theorem regular (hf : eval x F = 0) (hd : eval x (pderiv 3 F) ≠ 0) : Exact x F 1 := by
  obtain ⟨n,hn⟩ := of_ne x (show F ≠ 0 by rintro rfl;exact hd (by rw [map_zero,map_zero]))
  have hpos := hn.vanishes.mp hf
  have hlt : ¬2 ≤ n := by
    intro he
    apply hd
    rw [←aeval_eq_eval,←thick_one]
    exact partial_thick 3 (hn.order.mpr he)
  rwa [show 1=n by omega]

theorem mul (hf : Exact x F m) (hg : Exact x G n) : Exact x (F*G) (m+n) := by
  obtain ⟨a,ha,rfl⟩ := hf
  obtain ⟨b,hb,rfl⟩ := hg
  exact ⟨_,by rw [map_mul];exact ha.mul hb,map_add Finsupp.degree a b⟩

theorem pow (h : Exact x F m) (i : ℕ) : Exact x (F^i) (i*m) := by
  induction i with
  | zero =>
    rw [pow_zero,zero_mul]
    exact absent (by rw [map_one];exact one_ne_zero)
  | succ i ih =>
    rw [pow_succ,Nat.succ_mul]
    exact ih.mul h

theorem divide (h : Exact x F m) (hG : F*G ∈ thick x n) : G ∈ thick x (n-m) := by
  by_cases hg : G=0
  · rw [hg];exact Ideal.zero_mem _
  obtain ⟨a,ha⟩ := of_ne x hg
  have he := (h.mul ha).order.mp hG
  exact ha.order.mpr (by omega)

end Exact
end Aster71.Layers
end
end

/- AsterMandatory71 -/
section
/-! Excess incidence on a selected factor forces a prescribed
power in every layer. This step only uses the ordinary surface bound. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

theorem frame_factor (hf : F*G ∈ B.frame E a w) (hn : F ≠ 0) (hn' : G ≠ 0) :
    weightedTotalDegree B.S F ≤ a ∧ weightedTotalDegree B.T F ≤ w ∧
    G ∈ B.frame E (a-weightedTotalDegree B.S F) (w-weightedTotalDegree B.T F) := by
  obtain ⟨h₁,h₂⟩ := B.mem_frame.mp hf
  rw [←cap_equiv,weight_mul _ hn hn'] at h₁ h₂
  exact ⟨by omega,by omega,B.mem_frame.mpr ⟨cap_equiv.mp (by omega),cap_equiv.mp (by omega)⟩⟩

theorem factor_small (hf : F*G ∈ B.frame E a w) (hn : F ≠ 0) :
    G ∈ B.frame E a w := by
  by_cases he : G = 0
  · rw [he];exact Submodule.zero_mem _
  exact B.frame_mono (Nat.sub_le _ _) (Nat.sub_le _ _) (frame_factor hf hn he).2.2

def regular (H : MvPolynomial Coord E) (T : Finset J) (y : J → Coord → E) :=
  T.filter fun z => eval (y z) (pderiv 3 H) ≠ 0

theorem regular_mass (hm : Model B H b u) (hh : B.Scene H T y (fun _ => 1) A C)
    (hd : pderiv 3 H ≠ 0) :
    (T.card:ℚ)-A*mixed B.a B.b b u b u ≤ (regular H T y).card := by
  have h₀ := hm.derivative_bound hh hd
  have hx := card_filter_add_card_filter_not (s:=T) (fun z => eval (y z) (pderiv 3 H) = 0)
  change _ + (regular H T y).card = _ at hx
  rw [←hx,Nat.cast_add]
  linarith only [h₀]

theorem regular_force (hm : Model B H b u) (hh : B.Scene H T y (fun _ => 1) A C)
    (hl : A*mixed B.a B.b b u a w < ((z:ℚ)+1)*(regular H T y).card)
    (hf : F ∈ B.frame E a w)
    (ho : ∀ x ∈ regular H T y,F ∈ thick (y x) j) (hz : z < j) :
    H ∣ F := by
  by_contra hn
  let v := fun x => if eval (y x) (pderiv 3 H) ≠ 0 then j else 0
  have hc (x) (hx : x ∈ T) : F ∈ Ideal.span {H} ⊔ thick (y x) (v x) := by
    apply Ideal.mem_sup_right
    unfold v
    split
    · rename_i he
      exact ho _ (mem_filter.mpr ⟨hx,he⟩)
    exact in_thick.mpr (fun _ h => by omega)
  have h₀ := hh.proper (fun h => hn (Ideal.mem_span_singleton.mp h)) hf (hm.cost a w) hc
  have he : (∑ x ∈ T,v x*1:ℕ) = j*(regular H T y).card := by
    simp only [v,mul_one,←sum_filter,sum_const,smul_eq_mul]
    exact mul_comm _ _
  rw [he,Nat.cast_mul] at h₀
  have hi : ((z:ℚ)+1)*(regular H T y).card ≤ j*(regular H T y).card := by
    exact_mod_cast Nat.mul_le_mul_right _ hz
  linarith only [hl,h₀,hi]

theorem mandatory (hm : Model B H b u) (hh : B.Scene H T y (fun _ => 1) A C)
    (hl : A*mixed B.a B.b b u a w < ((z:ℚ)+1)*(regular H T y).card)
    (hf : F ∈ B.frame E a w)
    (ho : ∀ x ∈ regular H T y,F ∈ thick (y x) j) :
    H^(j-z) ∣ F := by
  induction j generalizing F with
  | zero => simp
  | succ j ih =>
    by_cases hz : z < j+1
    · obtain ⟨G,rfl⟩ := regular_force hm hh hl hf ho hz
      rw [show j+1-z=j-z+1 by omega,pow_succ']
      apply mul_dvd_mul_left
      apply ih (factor_small hf hm.prime.ne_zero)
      intro x hx
      obtain ⟨hx₀,hx₁⟩ := mem_filter.mp hx
      have he := hh.orders x hx₀
      rw [thick_one,aeval_eq_eval] at he
      exact (Exact.regular he hx₁).divide (ho x hx)
    rw [Nat.sub_eq_zero_of_le (by omega : j+1 ≤ z),pow_zero]
    exact one_dvd _

end Aster71.Layers
end
end

/- AsterPrior71 -/
section
/-! Requirements on a product removed from every section.
Both the empty product and two prescribed primes are allowed. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

def flat := scalarBox 6 1 (by decide) (by decide)

theorem flat_standard : flat.Standard := standard _ _

theorem cap_eq (h : B.Standard) (a w : ℕ) : B.frame E a w = flat.frame E a w := by
  ext F
  rw [B.mem_frame,flat.mem_frame,h.first,h.second,flat_standard.first,flat_standard.second]

theorem flat_mem : F ∈ flat.frame E a w ↔ F.totalDegree ≤ a ∧ idx F ≤ w := by
  rw [flat.mem_frame,flat_standard.first,flat_standard.second,←cap_equiv,←cap_equiv,one_weight,idx]

structure Prior (D : MvPolynomial Coord E) (T : Finset J) (y : J → Coord → E)
    (a w r t z : ℕ) : Prop where
  ne : D ≠ 0
  degree : r ≤ D.totalDegree
  index : t ≤ idx D
  divides : ∀ {j F},F ∈ flat.frame E a w → (∀ x ∈ T,F ∈ thick (y x) j) → D^(j-z) ∣ F

namespace Prior

theorem none (T : Finset J) (y : J → Coord → E) (a w z : ℕ) :
    Prior 1 T y a w 0 0 z :=
  ⟨one_ne_zero,by omega,by omega,fun _ _ => by simp⟩

theorem narrow (h : Prior D T y a w r t z) {a' w' r' t' z' : ℕ}
    (ha : a' ≤ a) (hw : w' ≤ w) (hr : r' ≤ r) (ht : t' ≤ t) (hz : z ≤ z') :
    Prior D T y a' w' r' t' z' := by
  refine ⟨h.ne,hr.trans h.degree,ht.trans h.index,fun {j F} hF he => ?_⟩
  exact (pow_dvd_pow _ (Nat.sub_le_sub_left hz j)).trans
    (h.divides (flat.frame_mono ha hw hF) he)

theorem two (h : Prior D T y a w r t z) {r' t' : ℕ}
    (h' : Prior G T y a w r' t' z) (hc : IsRelPrime D G) :
    Prior (D*G) T y a w (r+r') (t+t') z := by
  refine ⟨mul_ne_zero h.ne h'.ne,?_,?_,?_⟩
  · rw [totalDegree_mul_of_isDomain h.ne h'.ne]
    exact Nat.add_le_add h.degree h'.degree
  · rw [idx,weight_mul _ h.ne h'.ne]
    exact Nat.add_le_add h.index h'.index
  intro j F hF he
  rw [mul_pow]
  exact hc.pow.mul_dvd (h.divides hF he) (h'.divides hF he)

theorem of_model (hm : Model B H b u) (hh : B.Scene H S y (fun _ => 1) A C)
    (hd : pderiv 3 H ≠ 0) (hs : S ⊆ T)
    (hl : A*mixed B.a B.b b u a w <
      ((z:ℚ)+1)*((S.card:ℚ)-A*mixed B.a B.b b u b u)) :
    Prior H T y a w b u z := by
  have hb := hm.degree
  have hu := hm.index
  rw [hm.room.first,one_weight] at hb
  rw [hm.room.second] at hu
  refine ⟨hm.prime.ne_zero,hb.ge,hu.ge,fun {j F} hF ho => ?_⟩
  rw [←cap_eq hm.room.toStandard] at hF
  exact mandatory hm hh (hl.trans_le (mul_le_mul_of_nonneg_left
    (regular_mass hm hh hd) (by positivity))) hF (fun x hx => ho x (hs (mem_filter.mp hx).1))

end Prior
end Aster71.Layers
end
end

end
