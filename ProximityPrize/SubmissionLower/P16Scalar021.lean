import ProximityPrize.SubmissionLower.P16PlaneGuard
import ProximityPrize.SubmissionLower.P16Slateord7_8
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.Ideal

set_option linter.all false
set_option Elab.async false

-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
open Pine71

noncomputable section
namespace Pine71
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

def stripFee (s v : ℕ) : ℕ :=
  if v ≤ s ∧ 25 ≤ v ∧ s ≤ 438 ∧ 77750 ≤ Trace.slim s v then Trace.slim s v * 75298 + 117790 else 7718000000

theorem stripFee_pos (s v : ℕ) : 0 < stripFee s v := by
  unfold stripFee
  split <;> omega

theorem plane_strip (hm : Model B₀ R b₀ u₀)
    (hj : JetData f ι (ν Polynomial.X) d j₀ T i₀ n)
    (hr : r.Valid b.d) (hd : PhysicalBase k d ι n)
    (hvar : i₀ ∈ R.vars) (ha : active R i₀) (hi : i₀ < 3)
    (hz : ∀ z ∈ T, ∀ i : Coord, i₀ < i → j₀ z i = 0)
    (hs : Speeds B₀ 6 s v₀) (hb : 2*(b₀-1) ≤ s) (hw : 2*(u₀-i₀.val)+1 ≤ v₀)
    (hdeg : b₀ ≤ 240) (hR : ShortEq k R) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 ((stripFee s v₀:ℚ)/(6:ℚ)^2) := by
  have hl : Law R i₀ b₀ u₀ := ⟨hm.law.ordinary,hm.law.index,ha⟩
  have hβ := hr.bounds.2.2.2.2.2.2.2.2.2.1
  have hc₀ := hr.bounds.2.2.2.1
  have ht := hr.bounds.2.2.2.2.2.1
  have hx := hr.bounds.2.2.1
  have hn := hd.length
  intro P hP hprime hdim
  let U := incident P T j₀
  let C₀ := (r.c+1:ℚ)/6
  have hpos : 0 < (Trace.slim s v₀:ℚ) := by
    exact_mod_cast (show 0 < Trace.slim s v₀ by have := (Trace.slim_base s v₀).1; omega)
  let A : ℚ := if v₀ ≤ s ∧ 25 ≤ v₀ ∧ s ≤ 438 ∧ 77750 ≤ Trace.slim s v₀ then ((Trace.slim s v₀:ℚ)*75298)/6^2 else C₀*((r.surface:ℚ)/6)
  have hc' : (r.c:ℚ)+1 ≤ 117790 := by exact_mod_cast (show r.c+1 ≤ 117790 by have := hr.tight;omega)
  have ha' : C₀*(49584/6) ≤ A := by
    unfold A
    split
    · rename_i hcost
      have hmin : (77750:ℚ) ≤ Trace.slim s v₀ := by exact_mod_cast hcost.2.2.2
      unfold C₀
      linarith only [hc',hmin]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (by exact_mod_cast (show 49584 ≤ r.surface from ht)) (by norm_num)) (by unfold C₀;positivity)
  have hent : A+C₀*(1/6) ≤ (stripFee s v₀:ℚ)/6^2 := by
    unfold stripFee A
    split
    · unfold C₀;push_cast;linarith only [hc']
    exact hr.scalar_end (l:=6)
  have hdirect : A ≤ (stripFee s v₀:ℚ)/6^2 := le_trans (le_add_of_nonneg_right
    (by unfold C₀;positivity)) hent
  let M := coeff (B₀.chart E) P 2
  have hm₀ : 0 ≤ M := coeff_nonneg hdim.le
  have hC : 0 ≤ C₀ := by unfold C₀;positivity
  have hU : U ⊆ T := incident_sub
  have hv (z : K) (hu : z ∈ U) : j₀ z ∈ zeroLocus E P := (mem_incident.mp hu).2
  have h := hj.sub hU (le_refl i₀)
  have hc := ((h.curve hl hvar (by omega : b₀<2130706433) hs hb hw hr (by omega) (by omega)).restrict hP)
  have hbase := hP (Ideal.mem_span_singleton_self R)
  rw [←load_incident]
  by_cases hh : Cap (load P U j₀ (fun _ => 1)) 2 (A*M)
  · exact cap_mono hh (fun _ => le_rfl) (mul_le_mul_of_nonneg_right hdirect hm₀)
  have he : Heavy B₀ P U j₀ s v₀ 6 C₀ 49584 :=
    ⟨hprime,hdim,hv,hs.pos,hs.horizontal,hs.vertical,hC,hc,fun h₀ =>
      hh (cap_mono h₀ (fun _ => le_rfl) (mul_le_mul_of_nonneg_right ha' hm₀))⟩
  have htop (i : Coord) (hi' : i₀ < i) : MvPolynomial.X i ∈ P := by
    apply he.contains (hs.ordinary_charge _) (t:=1) (by decide)
    · rw [totalDegree_X];omega
    intro z hu
    rw [thick_one,aeval_eq_eval,eval_X,hz _ (hU hu) _ hi']
  have h₃ := htop 3 hi
  have ha₂ : active R 2 := fun a ha' => (ha _ ha').trans (by omega)
  have hi₂ : i₀ = 2 := by
    by_contra hne
    have hh' : i₀ < 2 := by omega
    have hm' := Plane.divisible hprime hdim h₃ hm.prime hbase ha₂ (htop 2 hh')
      (by simp [active])
    obtain ⟨F,hf⟩ := Ideal.mem_span_singleton.mp hm'
    have hh'' := congrArg (pderiv 2) hf
    rw [pderiv_X_self,pderiv_mul,ha.silent hh',zero_mul,zero_add] at hh''
    exact hm.prime.not_isUnit (isUnit_of_dvd_one ⟨_,hh''⟩)
  subst i₀
  have hsep : pderiv 2 R ∉ P := fun h' =>
    partial_out (active_partial (hl.ordinary.trans_lt (by omega : b₀ < 2130706433)) hvar)
      (Plane.divisible hprime hdim h₃ hm.prime hbase ha₂ h' (active_pd ha₂))
  let S := U.filter (fun z => eval (j₀ z) (pderiv 2 R) ≠ 0)
  have hS : S ⊆ U := filter_subset _ _
  have hcap : Cap (load P S j₀ (fun _ => 1)) 2 (A*M) := by
    by_contra h'
    have he' : Heavy B₀ P S j₀ s v₀ 6 C₀ 49584 :=
      ⟨hprime,hdim,fun z hu => hv z (hS hu),hs.pos,hs.horizontal,hs.vertical,hC,hc.sub hS,fun h₀ =>
        h' (cap_mono h₀ (fun _ => le_rfl) (mul_le_mul_of_nonneg_right ha' hm₀))⟩
    have hj' := h.sub hS le_rfl
    have hreg (z : K) (hu : z ∈ S) : (planeMotion d R).Regular d (j₀ z) := by
      have hm' : eval (j₀ z) R = 0 := by
        rw [←aeval_eq_eval];exact hv z (hS hu) _ hbase
      have heq : freeze 2 (j₀ z) = j₀ z := by
        funext i
        unfold freeze
        split
        · rfl
        exact (hz _ (hU (hS hu)) _ (by omega)).symm
      have ha' := (hj'.aligned z hu).regular ha hm' (mem_filter.mp hu).2
      rwa [heq] at ha'
    have h₁ : (planeMotion d R).Small B₀.S s := by
      rw [hs.first];exact hl.first hs.ordinary hb
    have h₂ : (planeMotion d R).Small B₀.T v₀ := by
      rw [hs.second];exact hl.second hw
    have htan := Plane.tangent (d:=d) hprime hdim h₃ hm.prime hbase ha
    obtain ⟨κ',hι⟩ := hd.inclusion
    have hwidth : 6*v₀ ≤ B₀.a := hs.vertical.trans hm.room.flat.le
    have hneq : (planeMotion d R).check d b ι (ν Polynomial.X) n r.x ∉ P := by
      intro hsing
      have hg : PlaneStable P S b ι (ν Polynomial.X) d j₀ n r B₀ 6 s v₀ R 49584 :=
        ⟨he',hj',h₃,hbase,hsep,hreg,h₁,h₂,htan,hsing⟩
      refine hg.closed le_rfl hι hd.deriv hd.char hr (by omega) hd.upper hs.index (by decide)
        (by decide) hs.second ?_ hs.vertical hR
        (chart_two hbase hR hm.prime (outside hm.prime (ha.silent (by decide))) h₃
          (Or.inl (Plane.short_top k)))
      intro i
      rw [hs.first,mul_one]
      exact hwidth
    apply hneq
    by_cases hsp : v₀ ≤ s ∧ 25 ≤ v₀ ∧ s ≤ 438 ∧ 77750 ≤ Trace.slim s v₀
    · have hc₂ := Trace.scalar_rate hj' hs hι hd.deriv hd.char hr (by omega) hd.upper (by decide)
        (by decide) hwidth hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2 hprime hdim h₃ htan h₁ h₂ hreg hbase hm.prime
        (hm.law.ordinary.trans hdeg) hR ha (fun z hz => (mem_filter.mp hz).2) hneq
      have hm' : ((Trace.slim s v₀:ℚ)/(6:ℚ))*(r.surface/6) ≤ A := by
        rw [show A = ((Trace.slim s v₀:ℚ)*75298)/6^2 from if_pos hsp]
        linarith only [mul_le_mul_of_nonneg_left
          (show (r.surface:ℚ) ≤ 75298 by exact_mod_cast hr.ceiling) hpos.le]
      have heavy : Heavy B₀ P S j₀ s v₀ 6 ((Trace.slim s v₀:ℚ)/(6:ℚ)) r.surface :=
        ⟨hprime,hdim,fun z hu => hv z (hS hu),hs.pos,hs.horizontal,hs.vertical,
          by positivity,hc₂,fun h₀ => h' (cap_mono h₀ (fun _ => le_rfl)
            (mul_le_mul_of_nonneg_right hm' hm₀))⟩
      exact heavy.singular hr (by omega) hj' hreg rfl h₁ h₂
    rw [show A = C₀*((r.surface:ℚ)/6) from if_neg hsp] at h'
    have heavy : Heavy B₀ P S j₀ s v₀ 6 C₀ r.surface :=
      ⟨hprime,hdim,fun z hu => hv z (hS hu),hs.pos,hs.horizontal,hs.vertical,hC,hc.sub hS,h'⟩
    exact heavy.singular hr (by omega) hj' hreg rfl h₁ h₂
  have he' := hc.discard (d:=2) hC (by decide) le_rfl hprime hdim hsep
    (hl.allowed hs hb hw) (a:=A) hcap
  exact cap_mono he' (fun _ => le_rfl) (mul_le_mul_of_nonneg_right hent hm₀)

theorem Model.narrowIndex
    (hm : Model B₀ R b₀ u₀)
    (hj : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (hr : r.Valid b.d) (hd : PhysicalBase k d ι n) (hR : ShortEq k R)
    (hvar : i₀ ∈ R.vars) (ha : active R i₀) (hi : i₀ < 3)
    (ht : T.Nonempty) (he : ∀ z ∈ T,eval (j₀ z) R = 0)
    (hs : Speeds B₀ 6 s v₀) (hb : 2*(b₀-1) ≤ s) (hw : 2*(u₀-i₀.val)+1 ≤ v₀)
    (hdeg : b₀ ≤ 240) :
    (T.card:ℚ) ≤ ((stripFee s v₀:ℚ)/(6:ℚ)^2) * mixed B₀.a B₀.b b₀ u₀ 1 3 := by
  have hn := hd.length
  have h₀ := frozen hj i₀
  have hl : Law R i₀ b₀ u₀ := ⟨hm.law.ordinary,hm.law.index,ha⟩
  have hc := hr.bounds.2.2.2.1
  have hβ := hr.bounds.2.2.2.2.2.2.2.2.2.1
  have hchar : b₀ < 2130706433 := by omega
  have hscene : B₀.Scene R T (freeze i₀ ∘ j₀) (fun _ => 1)
      (((stripFee s v₀:ℚ)/(6:ℚ)^2)) ((r.c+1:ℚ)/6) := by
    refine ⟨hm.prime,hm.room.toStandard,?_,?_,?_,?_,by have := stripFee_pos s v₀; positivity,by positivity⟩
    · intro z hz
      rw [thick_one,aeval_eq_eval,Function.comp_apply,kept_value (kept_iff.mpr ha),he _ hz]
    · simpa using card_pos.mpr ht
    · exact plane_strip hm h₀ hr hd hvar ha hi
        (by intro z _ i hi'; simp [freeze,hi'.not_ge]) hs hb hw hdeg hR
    simpa only [Nat.cast_ofNat] using h₀.curve hl hvar hchar hs hb hw hr (by omega) (by omega)
  have hf : MvPolynomial.X 3 ∈ B₀.frame E 1 3 := by
    rw [B₀.mem_frame,hs.first,hs.second]
    exact ⟨WeightCap.var _,WeightCap.var _⟩
  have hh := hm.portion_bound hscene (outside hm.prime (ha.silent hi)) hf
  simpa [freeze,hi.not_ge] using hh

end Census
end Pine71
end
