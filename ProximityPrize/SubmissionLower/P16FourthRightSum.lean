import ProximityPrize.SubmissionLower.P16ScalarGrid
import ProximityPrize.SubmissionLower.P16BevelBank
set_option Elab.async false
set_option linter.all false

section
set_option autoImplicit false
section
/-! Start with a factor above the uniform price. Prefer an index at least five so all higher-index exceptions cost at most the uniform price in the remaining case. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

open Tests
structure First (f : Family) (y : K → Coord → E) (R H : MvPolynomial Coord (Polynomial k))
    : Prop extends Rich f y R H (primary.price (index H)) where
  cap : possible broad H.totalDegree (index H)
  choice : Favored f y R H

end Pine71.Raw
end
end

/- AsterAlternatives71 -/
section
/-! After the arithmetic surplus checks a physical ordinary or terminal factor must exist. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]

structure Source (ρ : K →+* k) (fam : Family) (R : Form k) (E : Type)
    [Field E] [Algebra (Polynomial k) E] : Prop where
  seed : Seed fam (fieldJet E ρ fam) R
  fits : accepts (grid ρ) (word ρ fam) 204 R
  table : Nonempty (Concrete k fam (fieldJet E ρ fam))

end Pine71.Contact
end
end

/- AsterSectionCharge71 -/
section
/-! Combining the regular and exceptional points in a single proper section. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

theorem regular_section (h : Rich fam jets R H n) (g : Setup fam jets)
    (hb : F ∈ box k a w w) (hn : ¬ H ∣ F)
    (hz : ∀ z ∈ fam.labels,eval (state ((fam.g z).map ρ)) H = 0 →
      eval (state ((fam.g z).map ρ)) (pderiv 3 H) ≠ 0 →
      eval (state ((fam.g z).map ρ)) F = 0) :
    (n:ℚ) < Layers.slice H.totalDegree (Raw.index H)
      (a+H.totalDegree) (w+Raw.index H) := by
  have hf : toE F ∈ flat.frame E a w := by
    rw [flat_mem,base_degree,base_index]
    exact full_box.mp hb
  have hH : toE H ∈ flat.frame E H.totalDegree (Raw.index H) := by
    rw [flat_mem,base_degree,base_index]
    exact ⟨le_rfl,le_rfl⟩
  have hd := flat.mem_frame.mp hH
  have hp : pderiv 3 (toE H) ∈ flat.frame E H.totalDegree (Raw.index H) :=
    flat.mem_frame.mpr ⟨(hd.1.pd 3).mono (Nat.sub_le ..),(hd.2.pd 3).mono (Nat.sub_le ..)⟩
  refine lt_of_lt_of_le (Nat.cast_lt.mpr h.large) (h.full.intersection g
    (flat.frame_mul hf hp) ?_ ?_)
  · intro he
    rcases h.full.prime.dvd_or_dvd he with h₁|h₂
    · exact hn ((local_dvd h.prime h.degree_pos).mp h₁)
    exact partial_out h.full.derivative (Ideal.mem_span_singleton.mpr h₂)
  intro z hz'
  obtain ⟨hl,he⟩ := mem_filter.mp hz'
  rw [map_mul,mul_eq_zero,pderiv_map]
  exact or_iff_not_imp_right.mpr fun ht =>
    read_zero.mpr (hz z hl (read_zero.mp he) (mt read_zero.mpr ht))

end Pine71.Contact
end
end

/- AsterTallStrip71 -/
section
/-! Removing a tall fixed factor never exhausts the available contact at the grid. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {ι : Type} {pin msg : ι → k}

variable [CharP k 2130706433]

theorem remove_tall (hH : Atom R H) (hh : (H.totalDegree+Raw.index H)*178315 ≤ altitude d H)
    (hf : F ≠ 0) (ha : altitude d F < m*178315) (hp : accepts pin msg m F)
    (hb : F ∈ box k a w w) :
    ∃ G ∈ box k a w w,¬H ∣ G ∧ ∃ n,altitude d G < n*178315 ∧ accepts pin msg n G := by
  suffices ∀ q,∀ F ∈ box k a w w,F.totalDegree < q → F ≠ 0 →
      ∀ m,altitude d F < m*178315 → accepts pin msg m F →
      ∃ G ∈ box k a w w,¬H ∣ G ∧ ∃ n,altitude d G < n*178315 ∧ accepts pin msg n G from
    this (F.totalDegree+1) F hb (Nat.lt_succ_self _) hf m ha hp
  intro q
  induction q with
  | zero => exact fun _ _ h => False.elim (Nat.not_lt_zero _ h)
  | succ q ih =>
    intro F hb hq hf m ha hp
    by_cases he : H ∣ F
    · obtain ⟨G,rfl⟩ := he
      have hn := right_ne_zero_of_mul hf
      have hr := hH.prime.ne_zero
      rw [full_box,totalDegree_mul_of_isDomain hr hn,index_mul hr hn] at hb
      rw [totalDegree_mul_of_isDomain hr hn] at hq
      rw [altitude_mul hr hn] at ha
      have hd := hH.degree_pos
      refine ih G (full_box.mpr ⟨by omega,by omega⟩) (by omega) hn
        (m-(H.totalDegree+Raw.index H)) ?_ ?_
      · rw [Nat.sub_mul]
        omega
      intro i
      obtain ⟨j,hj⟩ := precision_exists hH (pin i) (msg i)
      exact (pow_dvd_pow _ (Nat.sub_le_sub_left (contact_bound hH hj.divides) _)).trans
        (hj.cancel.mp (hp i))
    exact ⟨F,hb,he,m,ha,hp⟩

end Pine71.Contact
end
end

/- AsterQuotientObstruction71 -/
section
/-! A sufficiently cheap grid quotient excludes a heavy fixed factor, including the separate high-height case. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

def Fits (fam : Family) (d : ℕ) :=
  ∀ z ∈ fam.labels,(fam.g z).natDegree ≤ d

theorem chosen (ρ : K →+* k) (fam : Family) (hz : z ∈ fam.labels) :
    ∃ s : Finset I,s.card=178315 ∧
      ∀ i ∈ s,((fam.g z).map ρ).eval (grid ρ i) = word ρ fam i := by
  obtain ⟨s,hs,hc⟩ := fam.choose_hits hz
  refine ⟨s,hc,fun i hi => ?_⟩
  rw [grid,Polynomial.eval_map_apply,fam.mem_hits.mp (hs hi)]
  rfl

theorem tall_cost (h : Rich fam jets R H n) (g : Source ρ fam R E)
    (hh : (H.totalDegree+Raw.index H)*178315 ≤ altitude d H)
    (hd : d ≤ 132102) (ht : Fits fam d) :
    (n:ℚ) < Layers.slice H.totalDegree (Raw.index H)
      (275+H.totalDegree) (120+Raw.index H) := by
  obtain ⟨G,hb,hn,t,hg,ha⟩ := remove_tall h.toAtom hh g.seed.ne
    ((altitude_mono hd R).trans_lt g.seed.height) g.fits
    (full_box.mpr ⟨g.seed.degree,g.seed.order⟩)
  obtain ⟨table⟩ := g.table
  apply regular_section h table.toSetup hb hn
  intro z hz h₁ _
  obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
  apply read_congruent (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (ht z hz))
    hs (μ:=fun _ => t) (H:=H) _ h₁
  · rw [sum_const,smul_eq_mul,hc,mul_comm]
    exact hg
  exact fun i => ⟨0,by rw [mul_zero,sub_zero];exact ha i⟩

theorem grid_cost (h : Rich fam jets R H n) (g : Source ρ fam R E)
    (hd : Fits fam d) (hm : Meter H.totalDegree (Raw.index H) a w m e δ)
    (hg : Gain d (altitude d H) H.totalDegree (Raw.index H) a w m e δ) :
    (n:ℚ) < Layers.slice H.totalDegree (Raw.index H)
      (a+H.totalDegree) (w+Raw.index H) := by
  choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨F,hF,hn,he⟩ := hm.pick h.toAtom hμ IRSProfile.card_index hg
  obtain ⟨table⟩ := g.table
  have hf : F ≠ 0 := fun h => hn (h ▸ dvd_zero H)
  obtain ⟨x,hx⟩ := support_nonempty.mpr hf
  have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨hb,hh⟩ := (physical_iff hp).mp hF
  apply regular_section h table.toSetup hb hn
  intro z hz h₁ h₂
  obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
  exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
    hs hc hμ he h₁ h₂ hh

end Pine71.Contact
end
end

/- AsterGridRoute71 -/
section
/-! Separate the ordinary and small-degree exclusions into pure numerical statements. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests

open Pine71.Bevel Pine71.Bevel.Flat

theorem slope_cost (h : Rich fam jets R H n) (g : Nonempty (Concrete k fam jets))
    (hd : Fits fam d) (hm : meter H.totalDegree (Raw.index H) a w j (topSlope H) m e δ=true)
    (hg : advantage H.totalDegree (Raw.index H) a w j (topSlope H) d
       (limitAt d (altitude d H) m e) (altitude d H) δ) :
    (n:ℚ) < Layers.slice H.totalDegree (Raw.index H)
      (a+H.totalDegree) (w+Raw.index H) := by
  choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
  have ha := h.toAtom
  have ht : ∀ i,Pine71.Contact.Precision (grid ρ i) (word ρ fam i) H (μ i) :=
    fun i => ⟨(hμ i).divides,(hμ i).next⟩
  obtain ⟨F,hF,hn,he⟩ := Pine71.Bevel.Flat.separate ha ht IRSProfile.card_index hm hg
  change F ∈ physical k a w w d (limitAt d (altitude d H) m e) at hF
  obtain ⟨table⟩ := g
  have hf : F ≠ 0 := fun h => hn (h ▸ dvd_zero H)
  obtain ⟨x,hx⟩ := support_nonempty.mpr hf
  have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨hb,hh⟩ := (physical_iff hp).mp hF
  apply regular_section h table.toSetup hb hn
  intro z hz h₁ h₂
  obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
  exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
    hs hc hμ he h₁ h₂ hh

def Tight (d b u n a w m : ℕ) :=
  d ≤ 132102 ∧ a+b ≤ 7652 ∧
  m*178315+(132102-d)*a+36378096+(a+b+(w+u))*102332 < 2130706433 ∧
  7718000000*mv b u (originRate b u) (a+b) (w+u) < 720*n
instance : Decidable (Tight d b u n a w m) := by unfold Tight;infer_instance

theorem tight_section (h : Rich fam jets R H n)
    (g : Concrete k fam jets) (hr : Seed fam jets R)
    (hb : F ∈ box k a w w) (hn : ¬ H ∣ F)
    (hz : ∀ z ∈ fam.labels,eval (state ((fam.g z).map ρ)) H = 0 →
      eval (state ((fam.g z).map ρ)) (pderiv 3 H) ≠ 0 →
      eval (state ((fam.g z).map ρ)) F = 0)
    (hh : altitude d F < m*178315)
    (hc : Tight d H.totalDegree (Raw.index H) n a w m) : False := by
  obtain ⟨hd,hdeg,hg,hnn⟩ := hc
  have hf : toE F ∈ flat.frame E a w := by
    rw [flat_mem,base_degree,base_index]
    exact full_box.mp hb
  have hH : toE H ∈ flat.frame E H.totalDegree (Raw.index H) := by
    rw [flat_mem,base_degree,base_index]
    exact ⟨le_rfl,le_rfl⟩
  have hp : pderiv 3 (toE H) ∈ flat.frame E H.totalDegree (Raw.index H) :=
    flat.mem_frame.mpr ⟨((flat.mem_frame.mp hH).1.pd 3).mono (Nat.sub_le ..),
      ((flat.mem_frame.mp hH).2.pd 3).mono (Nat.sub_le ..)⟩
  let G := F * pderiv 3 H
  have hmap : toE G = toE F * pderiv 3 (toE H) := by rw [pderiv_map];exact map_mul _ _ _
  have hcap : toE G ∈ flat.frame E (a+H.totalDegree) (w+Raw.index H) := by
    rw [hmap];exact flat.frame_mul hf hp
  have hout : toE G ∉ Ideal.span {toE H} := by
    rw [hmap]
    intro he
    rcases h.full.prime.dvd_or_dvd (Ideal.mem_span_singleton.mp he) with h₁|h₂
    · exact hn ((local_dvd h.prime h.degree_pos).mp h₁)
    exact partial_out h.full.derivative (Ideal.mem_span_singleton.mpr h₂)
  have heval : ∀ z ∈ hits fam jets H,eval (jets z) (toE G)=0 := by
    intro z hz'
    obtain ⟨hl,he⟩ := mem_filter.mp hz'
    rw [hmap,map_mul,mul_eq_zero,pderiv_map]
    exact or_iff_not_imp_right.mpr fun ht =>
      read_zero.mpr (hz z hl (read_zero.mp he) (mt read_zero.mpr ht))
  have hs : ShortEq k (toE G) := by
    refine ⟨G,_,_,⟨?_,?_⟩,hg,rfl⟩
    · have hG : G ≠ 0 := by
        intro he
        exact hout (by rw [he,map_zero];exact zero_mem _)
      have hh' : altitude 132102 F ≤ m*178315+(132102-d)*a := by
        apply altitude_iff.mpr
        intro i hi
        have h₀ : i.degree ≤ a := (le_totalDegree hi).trans (full_box.mp hb).1
        have h₁ := (ceiling d F i hi).trans hh.le
        have h₂ := Nat.mul_le_mul_left (132102-d) h₀
        rw [show 132102 = d + (132102-d) by omega,add_mul,←add_assoc,Nat.add_sub_cancel_left]
        exact Nat.add_le_add h₁ h₂
      have hh'' : Sheet Fin.val (H.totalDegree+Raw.index H) 36378096 H := by
        constructor
        · intro i hi
          have h₀ := (le_totalDegree hi).trans (h.toAtom.degree hr)
          have h₁ := (ceiling 132102 H i hi).trans (h.toAtom.short_height hr).le
          omega
        · intro i hi
          exact Nat.add_le_add (le_totalDegree hi) (le_weightedTotalDegree Fin.val hi)
      apply altitude_iff.mp
      rw [show G = F * pderiv 3 H from rfl,altitude_mul (left_ne_zero_of_mul hG) (right_ne_zero_of_mul hG)]
      exact Nat.add_le_add hh' (altitude_iff.mpr (Layers.sheet_partial hh'').1)
    intro i hi
    have H₀ := hcap
    rw [flat_mem,base_degree,base_index] at H₀
    exact Nat.add_le_add ((le_totalDegree hi).trans H₀.1)
      ((le_weightedTotalDegree Fin.val hi).trans H₀.2)
  obtain ⟨B,l,hB⟩ := origin_gauge h.full.low h.full.small
  have hband := hB.band h.full.toTypeCap h.full.active
  have hj := g.jets_at h.full.inside
  have hrate := hband.solid g.rates g.properties hj (h.toAtom.box hr) (by decide)
    ⟨_,hout,(flat_mem.mp hcap).1.trans hdeg,hs,heval⟩
  have scene := hband.scene g.rates (by decide) hj (w₀:=fun _ => 1)
    (fun z hz => thick_one.mpr (by rw [aeval_eq_eval];exact h.full.vanishes z hz))
    (by simpa using card_pos.mpr h.full.nonempty) (by norm_num) hrate
  rw [←cap_eq hB.toStandard] at hcap
  have hh₁ := (h.full.model hB.toRoom).portion_bound scene hout hcap
  rw [filter_true_of_mem heval] at hh₁
  have he : (7718000000:ℚ)*(mv H.totalDegree (Raw.index H) (originRate H.totalDegree (Raw.index H))
      (a+H.totalDegree) (w+Raw.index H):ℚ) < 720*n := by exact_mod_cast hnn
  rw [mv_eq (show 33*vRate (Raw.index H) ≤ originRate H.totalDegree (Raw.index H) from le_max_left ..),←hB.mixed_eq] at he
  have heq := renormalize hB.speed.pos B H.totalDegree (Raw.index H) (a+H.totalDegree) (w+Raw.index H) 7718000000
  have hn₁ := Nat.cast_lt (α:=ℚ) |>.mpr h.large
  linarith only [hh₁,he,heq,hn₁]

theorem tight_cost (h : Rich fam jets R H n) (hr : Seed fam jets R)
    (g : Nonempty (Concrete k fam jets))
    (hd : Fits fam d) (hm : Meter H.totalDegree (Raw.index H) a w m e δ)
    (hg : Gain d (altitude d H) H.totalDegree (Raw.index H) a w m e δ)
    (hc : Tight d H.totalDegree (Raw.index H) n a w m) : False := by
  choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨F,hF,hn,he⟩ := hm.pick h.toAtom hμ IRSProfile.card_index hg
  obtain ⟨table⟩ := g
  have hf : F ≠ 0 := fun h => hn (h ▸ dvd_zero H)
  obtain ⟨x,hx⟩ := support_nonempty.mpr hf
  have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨hb,hh⟩ := (physical_iff hp).mp hF
  apply tight_section h table hr hb hn _ (hh.trans_le (Nat.sub_le ..)) hc
  intro z hz h₁ h₂
  obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
  exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
    hs hc hμ he h₁ h₂ hh


def SlopeSupply (d b u n r L : ℕ) :=
  ∃ a w y m e δ, meter b u a w y r m e δ=true ∧
    advantage b u a w y r d (limitAt d L m e) L δ ∧ Below b u (a+b) (w+u) n

structure GridCertificate (d b u n : ℕ) : Prop where
  tall : Below b u (275+b) (120+u) n
  supply : ∀ L : ℕ,d*b ≤ L → L ≤ (b+u)*178315 →
    ∀ r : ℕ,b ≤ r → r ≤ b+u →
      (∃ a w m e δ,Meter b u a w m e δ ∧ Gain d L b u a w m e δ ∧ Below b u (a+b) (w+u) n) ∨
      SlopeSupply d b u n r L ∨
      (∃ a w m e δ,Meter b u a w m e δ ∧ Gain d L b u a w m e δ ∧ Tight d b u n a w m)

theorem grid_reject (g : Source ρ fam R E) (h : Rich fam jets R H n)
    (hh : GridCertificate d H.totalDegree (Raw.index H) n)
    (hd : d ≤ 132102) (hf : Fits fam d) : False := by
  by_cases he : (H.totalDegree+Raw.index H)*178315 ≤ altitude d H
  · exact hh.tall.sound.not_ge (tall_cost h g he hd hf).le
  have hs := Pine71.Bevel.slope_range H
  rcases hh.supply (altitude d H) (altitude_degree d h.prime.ne_zero) (le_of_not_ge he)
    (Pine71.Bevel.topSlope H) hs.1 hs.2 with ⟨a,w,m,e,δ,hm,hg,hc⟩ | ⟨a,w,y,m,e,δ,hm,hg,hc⟩ | ⟨a,w,m,e,δ,hm,hg,hc⟩
  · exact hc.sound.not_ge (grid_cost h g hf hm hg).le
  · exact hc.sound.not_ge (Pine71.Contact.slope_cost h g.table hf hm hg).le
  exact tight_cost h g.seed g.table hf hm hg hc

end Pine71.Contact
end
end
end

section
section
section UnitFourthLeft1
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed.FourthLeft
open Finset
open scoped Classical

theorem sum1 : subtotal capacity 1 = 4559770259430 ∧ subtotal (demand 165) 1 = 15507947 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum6 : subtotal capacity 6 = 3347862821100 ∧ subtotal (demand 165) 6 = 12280392 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum10 : subtotal capacity 10 = 2485192641828 ∧ subtotal (demand 165) 10 = 9731486 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum13 : subtotal capacity 13 = 1905732951150 ∧ subtotal (demand 165) 13 = 7851989 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum16 : subtotal capacity 16 = 1390106274219 ∧ subtotal (demand 165) 16 = 6033235 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum23 : subtotal capacity 23 = 484085573055 ∧ subtotal (demand 165) 23 = 2387079 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum27 : subtotal capacity 27 = 0 ∧ subtotal (demand 165) 27 = 0 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum28 : subtotal capacity 28 = 0 ∧ subtotal (demand 165) 28 = 0 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum29 : subtotal capacity 29 = 0 ∧ subtotal (demand 165) 29 = 0 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum30 : subtotal capacity 30 = 0 ∧ subtotal (demand 165) 30 = 0 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum31 : subtotal capacity 31 = 0 ∧ subtotal (demand 165) 31 = 0 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum32 : subtotal capacity 32 = 0 ∧ subtotal (demand 165) 32 = 0 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel

end Pine71.Contact.JointSeed.FourthLeft
end
end UnitFourthLeft1

section UnitFourthLeft2
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed.FourthLeft
open Finset
open scoped Classical

theorem sum2 : subtotal capacity 2 = 4306177547700 ∧ subtotal (demand 165) 2 = 14858626 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum5 : subtotal capacity 5 = 3578784969918 ∧ subtotal (demand 165) 5 = 12922441 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum9 : subtotal capacity 9 = 2691459309462 ∧ subtotal (demand 165) 9 = 10365207 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum14 : subtotal capacity 14 = 1726106682972 ∧ subtotal (demand 165) 14 = 7235332 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum17 : subtotal capacity 17 = 1234004518425 ∧ subtotal (demand 165) 17 = 5450732 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum22 : subtotal capacity 22 = 587098532736 ∧ subtotal (demand 165) 22 = 2840251 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum26 : subtotal capacity 26 = 234110102550 ∧ subtotal (demand 165) 26 = 1229550 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel

end Pine71.Contact.JointSeed.FourthLeft
end
end UnitFourthLeft2

section UnitFourthLeft3
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed.FourthLeft
open Finset
open scoped Classical

theorem sum3 : subtotal capacity 3 = 4058066390610 ∧ subtotal (demand 165) 3 = 14211444 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum4 : subtotal capacity 4 = 3815560845552 ∧ subtotal (demand 165) 4 = 13566107 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum8 : subtotal capacity 8 = 2904075933480 ∧ subtotal (demand 165) 8 = 11001529 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum15 : subtotal capacity 15 = 1553450658138 ∧ subtotal (demand 165) 15 = 6625206 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum19 : subtotal capacity 19 = 948533271639 ∧ subtotal (demand 165) 19 = 4342077 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum20 : subtotal capacity 20 = 819461095935 ∧ subtotal (demand 165) 20 = 3820026 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum24 : subtotal capacity 24 = 391583512983 ∧ subtotal (demand 165) 24 = 1969623 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel

end Pine71.Contact.JointSeed.FourthLeft
end
end UnitFourthLeft3

section UnitFourthLeftSum
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed.FourthLeft
open Finset
open scoped Classical

theorem table (g : ℕ → ℕ → ℕ → ℕ) (data : ℕ → ℕ) (h : ∀ i : ℕ,i<33 → subtotal g i = data i) :
    rows 96 26 g = loop data 33 := by
  unfold rows
  rw [show 96/3+1=33 by decide,loop_eq,loop_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

def value0 (i : ℕ) := ([4818720468408,4559770259430,4306177547700,4058066390610,3815560845552,3578784969918,3347862821100,3122918456490,2904075933480,2691459309462,2485192641828,2285399987970,2092205405280,1905732951150,1726106682972,1553450658138,1390106274219,1234004518425,1087511190426,948533271639,819461095935,698177543607,587098532736,484085573055,391583512983,307433687418,234110102550,0,0,0,0,0,0] : List ℕ)[i]?.getD 0
def value1 (i : ℕ) := ([16159821,15507947,14858626,14211444,13566107,12922441,12280392,11640026,11001529,10365207,9731486,9100912,8474151,7851989,7235332,6625206,6033235,5450732,4889937,4342077,3820026,3314907,2840251,2387079,1969623,1578796,1229550,0,0,0,0,0,0] : List ℕ)[i]?.getD 0
theorem values (i : ℕ) (hi : i<33) :
    subtotal capacity i = value0 i ∧ subtotal (demand 165) i = value1 i := by
  interval_cases i
  · exact sum0
  · exact sum1
  · exact sum2
  · exact sum3
  · exact sum4
  · exact sum5
  · exact sum6
  · exact sum7
  · exact sum8
  · exact sum9
  · exact sum10
  · exact sum11
  · exact sum12
  · exact sum13
  · exact sum14
  · exact sum15
  · exact sum16
  · exact sum17
  · exact sum18
  · exact sum19
  · exact sum20
  · exact sum21
  · exact sum22
  · exact sum23
  · exact sum24
  · exact sum25
  · exact sum26
  · exact sum27
  · exact sum28
  · exact sum29
  · exact sum30
  · exact sum31
  · exact sum32
theorem calc0 : heightSum 132102 (165*178315-0) = 57433590632481 := by
  rw [← col_rows (show 0<132102 by decide) _]
  refine Eq.trans (table capacity value0 (fun i hi => (values i hi).1)) ?_
  decide +kernel
theorem calc1 : bill 165 = 219388829 := by
  rw [← fee_rows 165]
  refine Eq.trans (table (demand 165) value1 (fun i hi => (values i hi).2)) ?_
  decide +kernel

end Pine71.Contact.JointSeed.FourthLeft
end
end UnitFourthLeftSum
end

section
section UnitFourthRight2
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed.FourthRight
open Finset
open scoped Classical

theorem sum2 : subtotal capacity 2 = 3998894856033 ∧ subtotal (demand 165) 2 = 14021851 ∧ subtotal (demand 161) 2 = 13183197 ∧ subtotal (demand 160) 2 = 12978051 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum5 : subtotal capacity 5 = 3289671496944 ∧ subtotal (demand 165) 5 = 12085116 ∧ subtotal (demand 161) 5 = 11368329 ∧ subtotal (demand 160) 5 = 11192830 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum9 : subtotal capacity 9 = 2429215812870 ∧ subtotal (demand 165) 9 = 9528208 ∧ subtotal (demand 161) 9 = 8974041 ∧ subtotal (demand 160) 9 = 8838216 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum14 : subtotal capacity 14 = 1503905958414 ∧ subtotal (demand 165) 14 = 6424485 ∧ subtotal (demand 161) 14 = 6063885 ∧ subtotal (demand 160) 14 = 5975408 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum17 : subtotal capacity 17 = 1043599799175 ∧ subtotal (demand 165) 17 = 4699611 ∧ subtotal (demand 161) 17 = 4442688 ∧ subtotal (demand 160) 17 = 4379611 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum22 : subtotal capacity 22 = 454202449554 ∧ subtotal (demand 165) 22 = 2242381 ∧ subtotal (demand 161) 22 = 2125857 ∧ subtotal (demand 160) 22 = 2097216 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum26 : subtotal capacity 26 = 0 ∧ subtotal (demand 165) 26 = 0 ∧ subtotal (demand 161) 26 = 0 ∧ subtotal (demand 160) 26 = 0 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum27 : subtotal capacity 27 = 0 ∧ subtotal (demand 165) 27 = 0 ∧ subtotal (demand 161) 27 = 0 ∧ subtotal (demand 160) 27 = 0 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum28 : subtotal capacity 28 = 0 ∧ subtotal (demand 165) 28 = 0 ∧ subtotal (demand 161) 28 = 0 ∧ subtotal (demand 160) 28 = 0 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum29 : subtotal capacity 29 = 0 ∧ subtotal (demand 165) 29 = 0 ∧ subtotal (demand 161) 29 = 0 ∧ subtotal (demand 160) 29 = 0 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum30 : subtotal capacity 30 = 0 ∧ subtotal (demand 165) 30 = 0 ∧ subtotal (demand 161) 30 = 0 ∧ subtotal (demand 160) 30 = 0 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel

end Pine71.Contact.JointSeed.FourthRight
end
end UnitFourthRight2

section UnitFourthRight3
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed.FourthRight
open Finset
open scoped Classical

theorem sum3 : subtotal capacity 3 = 3756650958723 ∧ subtotal (demand 165) 3 = 13374714 ∧ subtotal (demand 161) 3 = 12576465 ∧ subtotal (demand 160) 3 = 12381139 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum4 : subtotal capacity 4 = 3520201863930 ∧ subtotal (demand 165) 4 = 12729143 ∧ subtotal (demand 161) 4 = 11971551 ∧ subtotal (demand 160) 4 = 11786116 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum8 : subtotal capacity 8 = 2634832015728 ∧ subtotal (demand 165) 8 = 10163879 ∧ subtotal (demand 161) 8 = 9569355 ∧ subtotal (demand 160) 8 = 9423674 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum15 : subtotal capacity 15 = 1341620370624 ∧ subtotal (demand 165) 15 = 5831969 ∧ subtotal (demand 161) 15 = 5507360 ∧ subtotal (demand 160) 15 = 5427698 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum19 : subtotal capacity 19 = 780451614801 ∧ subtotal (demand 165) 19 = 3643296 ∧ subtotal (demand 161) 19 = 3447936 ∧ subtotal (demand 160) 19 = 3399951 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum20 : subtotal capacity 20 = 662884191036 ∧ subtotal (demand 165) 20 = 3151758 ∧ subtotal (demand 161) 20 = 2984460 ∧ subtotal (demand 160) 20 = 2943358 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum24 : subtotal capacity 24 = 283301196684 ∧ subtotal (demand 165) 24 = 1456155 ∧ subtotal (demand 161) 24 = 1382221 ∧ subtotal (demand 160) 24 = 1364040 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel

end Pine71.Contact.JointSeed.FourthRight
end
end UnitFourthRight3
end

section
section UnitFourthRight0
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed.FourthRight
open Finset
open scoped Classical

theorem sum0 : subtotal capacity 0 = 4500271357044 ∧ subtotal (demand 165) 0 = 15321511 ∧ subtotal (demand 161) 0 = 14403219 ∧ subtotal (demand 160) 0 = 14178750 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum7 : subtotal capacity 7 = 2846862647553 ∧ subtotal (demand 165) 7 = 10802206 ∧ subtotal (demand 161) 7 = 10167057 ∧ subtotal (demand 160) 7 = 10011461 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum11 : subtotal capacity 11 = 2037722395215 ∧ subtotal (demand 165) 11 = 8267266 ∧ subtotal (demand 161) 11 = 7792593 ∧ subtotal (demand 160) 11 = 7676199 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum12 : subtotal capacity 12 = 1852093030998 ∧ subtotal (demand 165) 12 = 7643511 ∧ subtotal (demand 161) 12 = 7207767 ∧ subtotal (demand 160) 12 = 7100896 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum18 : subtotal capacity 18 = 908161866600 ∧ subtotal (demand 165) 18 = 4163682 ∧ subtotal (demand 161) 18 = 3938218 ∧ subtotal (demand 160) 18 = 3882852 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum21 : subtotal capacity 21 = 553319916120 ∧ subtotal (demand 165) 21 = 2680121 ∧ subtotal (demand 161) 21 = 2539333 ∧ subtotal (demand 160) 21 = 2504736 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum25 : subtotal capacity 25 = 211810066695 ∧ subtotal (demand 165) 25 = 1113210 ∧ subtotal (demand 161) 25 = 1057410 ∧ subtotal (demand 160) 25 = 1043685 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel

end Pine71.Contact.JointSeed.FourthRight
end
end UnitFourthRight0

section UnitFourthRight1
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed.FourthRight
open Finset
open scoped Classical

theorem sum1 : subtotal capacity 1 = 4246809630570 ∧ subtotal (demand 165) 1 = 14670696 ∧ subtotal (demand 161) 1 = 13791993 ∧ subtotal (demand 160) 1 = 13577124 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum6 : subtotal capacity 6 = 3065183783055 ∧ subtotal (demand 165) 6 = 11442731 ∧ subtotal (demand 161) 6 = 10766793 ∧ subtotal (demand 160) 6 = 10601249 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum10 : subtotal capacity 10 = 2230137964269 ∧ subtotal (demand 165) 10 = 8895771 ∧ subtotal (demand 161) 10 = 8381589 ∧ subtotal (demand 160) 10 = 8255535 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum13 : subtotal capacity 13 = 1673373796908 ∧ subtotal (demand 165) 13 = 7025444 ∧ subtotal (demand 161) 13 = 6627945 ∧ subtotal (demand 160) 13 = 6530434 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum16 : subtotal capacity 16 = 1188882701106 ∧ subtotal (demand 165) 16 = 5259926 ∧ subtotal (demand 161) 16 = 4969726 ∧ subtotal (demand 160) 16 = 4898494 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel
theorem sum23 : subtotal capacity 23 = 363371937318 ∧ subtotal (demand 165) 23 = 1829489 ∧ subtotal (demand 161) 23 = 1735485 ∧ subtotal (demand 160) 23 = 1712374 := by simp only [← capJ_eq, ← costJ_eq]; decide +kernel

end Pine71.Contact.JointSeed.FourthRight
end
end UnitFourthRight1
end

section UnitFourthRightSum
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed.FourthRight
open Finset
open scoped Classical

theorem table (g : ℕ → ℕ → ℕ → ℕ) (data : ℕ → ℕ) (h : ∀ i : ℕ,i<31 → subtotal g i = data i) :
    rows 92 25 g = loop data 31 := by
  unfold rows
  rw [show 92/3+1=31 by decide,loop_eq,loop_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

def value0 (i : ℕ) := ([4500271357044,4246809630570,3998894856033,3756650958723,3520201863930,3289671496944,3065183783055,2846862647553,2634832015728,2429215812870,2230137964269,2037722395215,1852093030998,1673373796908,1503905958414,1341620370624,1188882701106,1043599799175,908161866600,780451614801,662884191036,553319916120,454202449554,363371937318,283301196684,211810066695,0,0,0,0,0] : List ℕ)[i]?.getD 0
def value1 (i : ℕ) := ([15321511,14670696,14021851,13374714,12729143,12085116,11442731,10802206,10163879,9528208,8895771,8267266,7643511,7025444,6424485,5831969,5259926,4699611,4163682,3643296,3151758,2680121,2242381,1829489,1456155,1113210,0,0,0,0,0] : List ℕ)[i]?.getD 0
def value2 (i : ℕ) := ([14403219,13791993,13183197,12576465,11971551,11368329,10766793,10167057,9569355,8974041,8381589,7792593,7207767,6627945,6063885,5507360,4969726,4442688,3938218,3447936,2984460,2539333,2125857,1735485,1382221,1057410,0,0,0,0,0] : List ℕ)[i]?.getD 0
def value3 (i : ℕ) := ([14178750,13577124,12978051,12381139,11786116,11192830,10601249,10011461,9423674,8838216,8255535,7676199,7100896,6530434,5975408,5427698,4898494,4379611,3882852,3399951,2943358,2504736,2097216,1712374,1364040,1043685,0,0,0,0,0] : List ℕ)[i]?.getD 0
theorem values (i : ℕ) (hi : i<31) :
    subtotal capacity i = value0 i ∧ subtotal (demand 165) i = value1 i ∧ subtotal (demand 161) i = value2 i ∧ subtotal (demand 160) i = value3 i := by
  interval_cases i
  · exact sum0
  · exact sum1
  · exact sum2
  · exact sum3
  · exact sum4
  · exact sum5
  · exact sum6
  · exact sum7
  · exact sum8
  · exact sum9
  · exact sum10
  · exact sum11
  · exact sum12
  · exact sum13
  · exact sum14
  · exact sum15
  · exact sum16
  · exact sum17
  · exact sum18
  · exact sum19
  · exact sum20
  · exact sum21
  · exact sum22
  · exact sum23
  · exact sum24
  · exact sum25
  · exact sum26
  · exact sum27
  · exact sum28
  · exact sum29
  · exact sum30
theorem calc0 : heightSum 132102 (165*178315-132102) = 51377433677967 := by
  rw [← col_rows (show 0<132102 by decide) _]
  refine Eq.trans (table capacity value0 (fun i hi => (values i hi).1)) ?_
  decide +kernel
theorem calc1 : bill 165 = 198468130 := by
  rw [← fee_rows 165]
  refine Eq.trans (table (demand 165) value1 (fun i hi => (values i hi).2.1)) ?_
  decide +kernel
theorem calc2 : bill 161 = 186976473 := by
  rw [← fee_rows 161]
  refine Eq.trans (table (demand 161) value2 (fun i hi => (values i hi).2.2.1)) ?_
  decide +kernel
theorem calc3 : bill 160 = 184161097 := by
  rw [← fee_rows 160]
  refine Eq.trans (table (demand 160) value3 (fun i hi => (values i hi).2.2.2)) ?_
  decide +kernel

end Pine71.Contact.JointSeed.FourthRight
end
end UnitFourthRightSum

section UnitFourthEquation
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.JointSeed.Fourth
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Koala73.Geometry.HalyardP16
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
abbrev Pair (α : k) := Image α 165 × Image α 164

def rhs (α : k) : Form k →ₗ[k] Pair α :=
  ((project α 165).comp (LinearMap.mulLeft k (xx 3))).prod (project α 164)

theorem rhs_val (α : k) (G : Form k) :
    rhs α G = (project α 165 (xx 3 * G), project α 164 G) := rfl

def descend (α : k) : Image α 165 →ₗ[k] Pair α :=
  ((closed α 165).restrictScalars k).liftQ (rhs α) (by
    intro G hG
    have h : lineX α^165 ∣ G := Ideal.mem_span_singleton.mp hG
    rw [LinearMap.mem_ker, rhs_val, Prod.mk_eq_zero, project_zero, project_zero]
    exact ⟨dvd_mul_of_dvd_right h _, (pow_dvd_pow _ (by decide : 164 ≤ 165)).trans h⟩)

theorem descend_val (α : k) (G : Form k) : descend α (project α 165 G) = rhs α G := rfl

def up (α : k) : Image α 160 →ₗ[k] Image α 164 :=
  ((closed α 160).restrictScalars k).liftQ
    ((project α 164).comp (LinearMap.mulLeft k (lineX α ^ 4))) (by
      intro G hG
      have h : lineX α^160 ∣ G := Ideal.mem_span_singleton.mp hG
      rw [LinearMap.mem_ker, LinearMap.comp_apply,LinearMap.mulLeft_apply,project_zero]
      rw [show 164=4+160 by decide,pow_add]
      exact mul_dvd_mul dvd_rfl h)

theorem up_val (α : k) (G : Form k) :
    up α (project α 160 G) = project α 164 (lineX α ^ 4 * G) := rfl

def earlyKeys := FourthRight.tiles.sigma fun x => range (min 4 (FourthRight.charge 165 x))

theorem early_count : earlyKeys.card + FourthRight.bill 161 = FourthRight.bill 165 := by
  simp only [earlyKeys,card_sigma,card_range,FourthRight.bill,←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold FourthRight.charge Tickets.Joint.fee
  dsimp only
  omega

def early (α : k) : Submodule k (Pair α) :=
  Submodule.span k (Set.range fun j : ↥earlyKeys => descend α (col α 165 j.val.1 j.val.2))

instance finite_early : Module.Finite k (early α) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem early_bound (α : k) : finrank k (early α) ≤ earlyKeys.card := by
  rw [early,←Fintype.card_coe]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _

def together (α : k) : Submodule k (Pair α) :=
  ((FourthLeft.targets α 165).map (LinearMap.inl k _ _) ⊔
    (FourthRight.targets α 160).map ((LinearMap.inr k _ _).comp (up α))) ⊔ early α

instance finite_together : Module.Finite k (together α) := by
  unfold together
  infer_instance

private theorem sup_le_add {M : Type} [AddCommGroup M] [Module k M] (S T : Submodule k M)
    [Module.Finite k S] [Module.Finite k T] :
    finrank k (S ⊔ T : Submodule k M) ≤ finrank k S + finrank k T :=
  (Nat.le_add_right ..).trans (Submodule.finrank_sup_add_finrank_inf_eq S T).le

theorem together_bound (α : k) :
    finrank k (together α) ≤ FourthLeft.bill 165 + FourthRight.bill 160 + earlyKeys.card := by
  unfold together
  refine (sup_le_add _ _).trans (Nat.add_le_add ?_ (early_bound _))
  refine (sup_le_add _ _).trans (Nat.add_le_add ?_ ?_)
  · exact (Submodule.finrank_map_le _ _).trans (FourthLeft.targets_bound ..)
  · exact (Submodule.finrank_map_le _ _).trans (FourthRight.targets_bound ..)

theorem from_left {v : Image α 165} (h : v ∈ FourthLeft.targets α 165) :
    (v, (0 : Image α 164)) ∈ together α :=
  Submodule.mem_sup_left (Submodule.mem_sup_left ⟨v,h,rfl⟩)

theorem from_right {v : Image α 160} (h : v ∈ FourthRight.targets α 160) :
    ((0 : Image α 165),up α v) ∈ together α :=
  Submodule.mem_sup_left (Submodule.mem_sup_right ⟨v,h,rfl⟩)

theorem spill (α : k) (h : ℕ) (ha : a+b+c+d ≤ 221) (hw : b+2*c+3*d ≤ 92)
    (hd : d ≤ 25) (hc : c+d ≤ 40) (htop : FourthRight.headroom (a+b+c+d) (b+c+d)) :
    project α 165 (xx 3 * (unitJet α).raw (h+4) a b c d) ∈ FourthLeft.targets α 165 := by
  have hh : a+b+c+d + (b+c+d) ≤ 277 := by
    unfold FourthRight.headroom FourthRight.topCap at htop
    omega
  have M := FourthLeft.raw_tile α h 165 (a:=a+1) (b:=b) (c:=c) (d:=d)
    (by omega) (by omega) (by omega) (by omega) (by unfold FourthLeft.headroom FourthLeft.topCap; omega)
  have N := FourthLeft.raw_tile α (h+1) 165 (a:=a) (b:=b+1) (c:=c) (d:=d)
    (by omega) (by omega) (by omega) (by omega) (by unfold FourthLeft.headroom FourthLeft.topCap; omega)
  have P := FourthLeft.raw_tile α (h+2) 165 (a:=a) (b:=b) (c:=c+1) (d:=d)
    (by omega) (by omega) (by omega) (by omega) (by unfold FourthLeft.headroom FourthLeft.topCap; omega)
  have S := FourthLeft.raw_tile α (h+3) 165 (a:=a) (b:=b) (c:=c) (d:=d+1)
    (by omega) (by omega) (by omega) (by omega) (by unfold FourthLeft.headroom FourthLeft.topCap; omega)
  have L := Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ M N) P) S
  rw [← map_sub,← map_add,← map_sub] at L
  convert L using 2
  simp only [Jet.raw,unitJet,pow_add,pow_one]
  unfold lead
  ring

theorem late (α : k) (h : ℕ) (ha : a+b+c+d ≤ 221) (hw : b+2*c+3*d ≤ 92)
    (hd : d ≤ 25) (hc : c+d ≤ 40) (htop : FourthRight.headroom (a+b+c+d) (b+c+d)) :
    rhs α ((unitJet α).raw (h+4) a b c d) ∈ together α := by
  have H := from_left (spill α h ha hw hd hc htop)
  have G := from_right (FourthRight.raw_tile α h 160 ha hw hd hc htop)
  rw [up_val] at G
  have HH := Submodule.add_mem _ H G
  rw [Prod.mk_add_mk,add_zero,zero_add] at HH
  rw [rhs_val]
  convert HH using 3
  simp only [unitJet,Jet.raw,pow_add]
  ring

theorem descend_targets (α : k) :
    FourthRight.targets α 165 ≤ (together α).comap (descend α) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨⟨x,h⟩,hx⟩,rfl⟩
  rw [FourthRight.keys, mem_sigma,mem_range] at hx
  change descend α (col α 165 x h) ∈ together α
  by_cases hh : h < 4
  · have H : (⟨x,h⟩ : Σ _ : Shape, ℕ) ∈ earlyKeys :=
      mem_sigma.mpr ⟨hx.1,mem_range.mpr (lt_min hh hx.2)⟩
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range.mpr ⟨⟨_,H⟩,rfl⟩))
  obtain ⟨hl,hw,hd,hc,ht⟩ := FourthRight.tile.mp hx.1
  rw [deg_eq] at hl ht
  rw [ord_eq] at hw
  rw [col,descend_val,←Nat.sub_add_cancel (Nat.le_of_not_gt hh)]
  exact late α (h-4) hl hw hd hc ht

def signal (α β : k) : Form k × Form k →ₗ[k] Pair α :=
  ((LinearMap.inl k _ _).comp (channel α β 165)).coprod
    ((descend α).comp (channel α β 165))

theorem signal_val (α β : k) (F G : Form k) :
    signal α β (F,G) =
      (project α 165 (tube α β F + xx 3 * tube α β G), project α 164 (tube α β G)) := by
  rw [map_add]
  change (((project α 165 (tube α β F),0) : Pair α) + rhs α (tube α β G)) = _
  rw [rhs_val,Prod.mk_add_mk,zero_add]

abbrev Left (k : Type) [Field k] := FourthLeft.collect k 132102 (165*178315-0)
abbrev Right (k : Type) [Field k] := FourthRight.collect k 132102 (165*178315-132102)
abbrev Both (k : Type) [Field k] := ↥(Left k) × ↥(Right k)

def send (α β : k) : Both k →ₗ[k] Pair α :=
  (signal α β).comp ((Left k).subtype.prodMap (Right k).subtype)

theorem sent (α β : k) :
    (⊤ : Submodule k (Both k)).map (send α β) ≤ together α := by
  rintro _ ⟨⟨F,G⟩,_,rfl⟩
  have L := FourthLeft.collected α β 165 132102 (165*178315-0) ⟨F.1,F.2,rfl⟩
  have H := FourthRight.collected α β 165 132102 (165*178315-132102) ⟨G.1,G.2,rfl⟩
  exact Submodule.add_mem _ (from_left L) (descend_targets α H)

theorem sent_bound (α β : k) :
    finrank k ↥((⊤ : Submodule k (Both k)).map (send α β)) ≤
      FourthLeft.bill 165 + FourthRight.bill 160 + earlyKeys.card :=
  (Submodule.finrank_mono (sent α β)).trans (together_bound _)


theorem combined_surplus :
    FourthLeft.heightSum 132102 (165*178315-0) +
      FourthRight.heightSum 132102 (165*178315-132102) =
      262144*(FourthLeft.bill 165 + FourthRight.bill 160 + earlyKeys.card) + 10363576496 := by
  have he := early_count
  rw [FourthRight.calc2, FourthRight.calc1] at he
  rw [FourthLeft.calc0, FourthRight.calc0, FourthLeft.calc1, FourthRight.calc3]
  omega

private theorem pair_dimension {U V : Type} [AddCommGroup U] [AddCommGroup V]
    [Module k U] [Module k V] [Module.Finite k U] [Module.Finite k V] :
    finrank k (U × V) = finrank k U + finrank k V := Module.finrank_prod

theorem interpolate {ι : Type} [Fintype ι] (pin msg : ι → k)
    (hn : Fintype.card ι = 262144) :
    ∃ F ∈ Left k, ∃ G ∈ Right k, (F ≠ 0 ∨ G ≠ 0) ∧
      ∀ i, lineX (pin i)^165 ∣ tube (pin i) (msg i) F + xx 3 * tube (pin i) (msg i) G ∧
        lineX (pin i)^164 ∣ tube (pin i) (msg i) G := by
  by_contra he
  have hk (x : Both k) (_ : x ∈ (⊤ : Submodule k (Both k)))
      (hx : ∀ i, send (pin i) (msg i) x = 0) : x ∈ (⊥ : Submodule k (Both k)) := by
    refine (Submodule.mem_bot k).mpr ?_
    by_contra h₀
    apply he
    refine ⟨x.1.1,x.1.2,x.2.1,x.2.2,?_,?_⟩
    · by_contra! h
      exact h₀ (Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))
    intro i
    have H := hx i
    change signal (pin i) (msg i) (x.1.val,x.2.val) = 0 at H
    rwa [signal_val,Prod.mk_eq_zero,project_zero,project_zero] at H
  let : ∀ i : ι, Module k (Pair (pin i)) := fun i => inferInstanceAs (Module k (Pair (pin i)))
  have H := simultaneous (k:=k) (M:=Both k) (V:=⊤) (W:=⊥) (I:=ι) (P:=fun i => Pair (pin i)) (fun i => send (pin i) (msg i)) hk
  have h₀ : finrank k (Both k) =
      FourthLeft.heightSum 132102 (165*178315-0) +
      FourthRight.heightSum 132102 (165*178315-132102) := by
    exact (pair_dimension (k:=k) (U:=↥(Left k)) (V:=↥(Right k))).trans
      (congrArg₂ Nat.add (series_dim k FourthLeft.tiles (fun x => 165*178315-0-132102*x.degree))
        (series_dim k FourthRight.tiles (fun x => 165*178315-132102-132102*x.degree)))
  rw [finrank_bot,Nat.add_zero,finrank_top,h₀,combined_surplus] at H
  have ht := H.trans (sum_le_sum (fun i _ => sent_bound (pin i) (msg i)))
  rw [sum_const,card_univ,hn,smul_eq_mul] at ht
  omega

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}
variable {P : Polynomial k}

def last (P : Polynomial k) := Polynomial.derivative (state P 3)

theorem higher (α : k) (P : Polynomial k) :
    localX α^5 ∣ 4*defect (localX α) (Polynomial.C (P.eval α)) (state P) + localX α^4*last P := by
  induction P using Polynomial.induction_on with
  | C x => simp [last,defect,state]
  | add P Q hp hq =>
    convert dvd_add hp hq using 1
    simp only [last, Polynomial.eval_add,state_add,defect,map_add,Pi.add_apply]
    ring
  | monomial n x hp =>
    generalize he : Polynomial.C x*Polynomial.X^n = P at hp
    rw [pow_succ _ n,←mul_assoc,he,Polynomial.eval_mul,Polynomial.eval_X]
    have h : 4*defect (localX α) (Polynomial.C (P.eval α*α)) (state (P*Polynomial.X)) +
        localX α^4*last (P*Polynomial.X) = Polynomial.C α *
        (4*defect (localX α) (Polynomial.C (P.eval α)) (state P) + localX α^4 * last P) +
        localX α^5 * last P := by
      rw [last,last,state_mul]
      simp only [defect,tick,Matrix.cons_val,Pi.add_apply,localX,map_mul,
        Polynomial.derivative_add,Polynomial.derivative_mul,Polynomial.derivative_X,state,
        Polynomial.derivative_ofNat]
      ring
    rw [h]
    exact dvd_add (dvd_mul_of_dvd_right hp _) (dvd_mul_right ..)

variable [CharP k 2130706433]

theorem read_four (hp : P.eval α = β)
    (hF : lineX α^165 ∣ tube α β F + xx 3 * tube α β G)
    (hG : lineX α^164 ∣ tube α β G) :
    localX α^165 ∣ 24 * eval (state P) F - last P * eval (state P) G := by
  subst β
  obtain ⟨y,h₁,h₂,h₃,h₄⟩ :=
    (state_moves α P).output (six_unit (RingHom.id (Polynomial k)))
  have ht (U : Form k) : eval y (tube α (P.eval α) U) = eval (state P) U := by
    induction U using MvPolynomial.induction_on with
    | C p => rw [tube_C,eval_C,eval_C]
    | add U V h k => rw [map_add,map_add,map_add,h,k]
    | mul_X U i ih =>
      rw [map_mul,map_mul,map_mul,ih,tube_X,eval_X]
      congr 1
      fin_cases i <;> simp [lead,lineX,eval_C,eval_X,h₁,h₂,h₃,h₄]
  have h := higher α P
  rw [defect,h₁,h₂,h₃,h₄,show localX α^5=localX α^4*localX α by ring] at h
  have he : localX α ∣ 24*y 3 + last P := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero 4 (show localX α ≠ 0 from Polynomial.X_sub_C_ne_zero α))).mp
    convert h using 1
    ring
  have hy := map_dvd (eval y) hF
  rw [map_pow,lineX,eval_C,map_add,map_mul,ht,ht,eval_X] at hy
  have hh := mul_dvd_mul he (read_order (P:=P) rfl hG)
  rw [←pow_succ'] at hh
  convert dvd_sub (dvd_mul_of_dvd_right hy 24) hh using 1
  ring

theorem vanishing (ρ : K →+* k) (fam : Family) (fit : Fits fam 132102)
    (hF : altitude 132102 F < 165*178315)
    (hG : altitude 132102 G < 165*178315-132102)
    (h : ∀ i, lineX (grid ρ i)^165 ∣ tube (grid ρ i) (word ρ fam i) F +
        xx 3 * tube (grid ρ i) (word ρ fam i) G ∧
        lineX (grid ρ i)^164 ∣ tube (grid ρ i) (word ρ fam i) G)
    {z : K} (hz : z ∈ fam.labels) :
    let P := (fam.g z).map ρ
    24 * eval (state P) F = last P * eval (state P) G := by
  intro P
  have hd : P.natDegree ≤ 132102 := (Polynomial.natDegree_map_le ..).trans (fit z hz)
  have he : (last P).natDegree ≤ 132102 :=
    (Polynomial.natDegree_derivative_le ..).trans ((Nat.sub_le ..).trans (state_deg hd 3))
  by_contra ht
  obtain ⟨s,hs,hq⟩ := chosen ρ fam hz
  have hb := roots_bound (J:=s) (μ:=fun _ => 165) (grid_inj ρ) (sub_ne_zero.mpr ht)
    (fun i hi => read_four (hq i hi) (h i).1 (h i).2)
  rw [sum_const,hs,smul_eq_mul] at hb
  have ha := Polynomial.natDegree_sub_le (24 * eval (state P) F) (last P * eval (state P) G)
  have h1 := Polynomial.natDegree_mul_le (p:=(24:Polynomial k)) (q:=eval (state P) F)
  have h2 := Polynomial.natDegree_mul_le (p:=last P) (q:=eval (state P) G)
  have h3 := read_degree hd F
  have h4 := read_degree hd G
  have h₀ : (24:Polynomial k).natDegree = 0 := by
    rw [←map_ofNat (Polynomial.C (R:=k)),Polynomial.natDegree_C]
  omega

structure Result (ρ : K →+* k) (fam : Family) (F G : Form k) : Prop where
  live : F ≠ 0 ∨ G ≠ 0
  left : F.totalDegree ≤ 222 ∧ Raw.index F ≤ 96
  right : G.totalDegree ≤ 221 ∧ Raw.index G ≤ 92
  fh : altitude 132102 F < 165*178315
  gh : altitude 132102 G < 165*178315-132102
  hits : ∀ z ∈ fam.labels, let P := (fam.g z).map ρ
    24 * eval (state P) F = last P * eval (state P) G

theorem exists_equation (ρ : K →+* k) (fam : Family) (fit : Fits fam 132102) :
    ∃ F G, Result ρ fam F G := by
  obtain ⟨F,hF,G,hG,ne,hit⟩ := interpolate (grid ρ) (word ρ fam) IRSProfile.card_index
  obtain ⟨hf,ha⟩ := (physical_iff (by decide : 0 < 165*178315-0)).mp (FourthLeft.collect_physical hF)
  obtain ⟨hg,hb⟩ := (physical_iff (by decide : 0 < 165*178315-132102)).mp (FourthRight.collect_physical hG)
  exact ⟨F,G,ne,full_box.mp (box_mono le_rfl le_rfl (by decide : 26 ≤ 96) hf),
    full_box.mp (box_mono le_rfl le_rfl (by decide : 25 ≤ 92) hg),
    ha,hb,fun _ hz => vanishing ρ fam fit ha hb hit hz⟩
end Pine71.Contact.JointSeed.Fourth
end
end UnitFourthEquation
end
