import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import ProximityPrize.SubmissionLower.FS16FastScalar33
set_option Elab.async false

/- Arc035 -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section
/-! Start with a factor above the uniform price. Prefer an index at least five so all higher-index exceptions cost at most the uniform price in the remaining case. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Raw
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

end FS16Aster71.Raw
end
end

/- AsterAlternatives71 -/
section
/-! After the arithmetic surplus checks a physical ordinary or terminal factor must exist. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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
  fits : accepts (grid ρ) (word ρ fam) 186 R
  table : Nonempty (Concrete k fam (fieldJet E ρ fam))

end FS16Aster71.Contact
end
end

/- AsterSectionCharge71 -/
section
/-! Combining the regular and exceptional points in a single proper section. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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

end FS16Aster71.Contact
end
end

/- AsterTallStrip71 -/
section
/-! Removing a tall fixed factor never exhausts the available contact at the grid. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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

end FS16Aster71.Contact
end
end

/- AsterQuotientObstruction71 -/
section
/-! A sufficiently cheap grid quotient excludes a heavy fixed factor, including the separate high-height case. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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
    (hd : d ≤ 132062) (ht : Fits fam d) :
    (n:ℚ) < Layers.slice H.totalDegree (Raw.index H)
      (251+H.totalDegree) (109+Raw.index H) := by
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

end FS16Aster71.Contact
end
end

/- AsterGridRoute71 -/
section
/-! Separate the ordinary and small-degree exclusions into pure numerical statements. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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

open FS16Aster71.Bevel FS16Aster71.Bevel.Flat

theorem slope_cost (h : Rich fam jets R H n) (g : Nonempty (Concrete k fam jets))
    (hd : Fits fam d) (hm : meter H.totalDegree (Raw.index H) a w j (topSlope H) m e δ=true)
    (hg : advantage H.totalDegree (Raw.index H) a w j (topSlope H) d
       (limitAt d (altitude d H) m e) (altitude d H) δ) :
    (n:ℚ) < Layers.slice H.totalDegree (Raw.index H)
      (a+H.totalDegree) (w+Raw.index H) := by
  choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
  have ha := h.toAtom
  have ht : ∀ i,FS16Aster71.Contact.Precision (grid ρ i) (word ρ fam i) H (μ i) :=
    fun i => ⟨(hμ i).divides,(hμ i).next⟩
  obtain ⟨F,hF,hn,he⟩ := FS16Aster71.Bevel.Flat.separate ha ht IRSProfile.card_index hm hg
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
  d ≤ 132062 ∧ a+b ≤ 7652 ∧
  m*178315+(132080-d)*a+33172000+(a+b+(w+u))*102332 < 2130706433 ∧
  7695000000*mv b u (originRate b u) (a+b) (w+u) < 720*n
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
      have hh' : altitude 132080 F ≤ m*178315+(132080-d)*a := by
        apply altitude_iff.mpr
        intro i hi
        have h₀ : i.degree ≤ a := (le_totalDegree hi).trans (full_box.mp hb).1
        have h₁ := (ceiling d F i hi).trans hh.le
        have h₂ := Nat.mul_le_mul_left (132080-d) h₀
        rw [show 132080 = d + (132080-d) by omega,add_mul,←add_assoc,Nat.add_sub_cancel_left]
        exact Nat.add_le_add h₁ h₂
      have hh'' : Sheet Fin.val (H.totalDegree+Raw.index H) 33172000 H := by
        constructor
        · intro i hi
          have h₀ := (le_totalDegree hi).trans (h.toAtom.degree hr)
          have h₁ := (ceiling 132062 H i hi).trans (h.toAtom.short_height hr).le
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
  have he : (7695000000:ℚ)*(mv H.totalDegree (Raw.index H) (originRate H.totalDegree (Raw.index H))
      (a+H.totalDegree) (w+Raw.index H):ℚ) < 720*n := by exact_mod_cast hnn
  rw [mv_eq (show 33*vRate (Raw.index H) ≤ originRate H.totalDegree (Raw.index H) from le_max_left ..),←hB.mixed_eq] at he
  have heq := renormalize hB.speed.pos B H.totalDegree (Raw.index H) (a+H.totalDegree) (w+Raw.index H) 7695000000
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
  tall : Below b u (251+b) (109+u) n
  supply : ∀ L : ℕ,d*b ≤ L → L ≤ (b+u)*178315 →
    ∀ r : ℕ,b ≤ r → r ≤ b+u →
      (∃ a w m e δ,Meter b u a w m e δ ∧ Gain d L b u a w m e δ ∧ Below b u (a+b) (w+u) n) ∨
      SlopeSupply d b u n r L ∨
      (∃ a w m e δ,Meter b u a w m e δ ∧ Gain d L b u a w m e δ ∧ Tight d b u n a w m)

theorem grid_reject (g : Source ρ fam R E) (h : Rich fam jets R H n)
    (hh : GridCertificate d H.totalDegree (Raw.index H) n)
    (hd : d ≤ 132062) (hf : Fits fam d) : False := by
  by_cases he : (H.totalDegree+Raw.index H)*178315 ≤ altitude d H
  · exact hh.tall.sound.not_ge (tall_cost h g he hd hf).le
  have hs := FS16Aster71.Bevel.slope_range H
  rcases hh.supply (altitude d H) (altitude_degree d h.prime.ne_zero) (le_of_not_ge he)
    (FS16Aster71.Bevel.topSlope H) hs.1 hs.2 with ⟨a,w,m,e,δ,hm,hg,hc⟩ | ⟨a,w,y,m,e,δ,hm,hg,hc⟩ | ⟨a,w,m,e,δ,hm,hg,hc⟩
  · exact hc.sound.not_ge (grid_cost h g hf hm hg).le
  · exact hc.sound.not_ge (FS16Aster71.Contact.slope_cost h g.table hf hm hg).le
  exact tight_cost h g.seed g.table hf hm hg hc

end FS16Aster71.Contact
end
end
end

/- Arc037 -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section

section
/-! A finite test sufficient for the full quotient tariff at every possible contact. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {δ : ℕ}

def hot (a w m : ℕ) :=
  let n := max m (a+2*w)
  decide (costFast a w n ≤ n*massFast a w-degFast a w)

def meterTest (b u a w m e δ : ℕ) :=
  decide (b≤a ∧ u≤w ∧ w≤a ∧ w-u≤a-b) &&
    hot (a-b) (w-u) m &&
    Tests.check (fun j => decide (costFast a w (m-e*j) ≤
      δ + costFast (a-b) (w-u) (m-(e+1)*j))) (b+u+1)

theorem hot_sound (ha : w≤a) (h : hot a w m=true) :
    ∃ n,m≤n ∧ Contact.Balanced a w n := by
  let n := max m (a+2*w)
  refine ⟨n,le_max_left ..,le_max_right ..,?_⟩
  have hd : 1*a≤n := by unfold n;omega
  rw [cost_fast ha,linear_fast ha hd,one_mul]
  exact of_decide_eq_true h

theorem meter_sound (h : meterTest b u a w m e δ=true) :
    Contact.Meter b u a w m e δ := by
  simp only [meterTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hb,hu,hw,ht⟩,hg⟩,hj⟩ := h
  refine ⟨hb,hu,hot_sound ht hg,fun j h => ?_⟩
  rw [cost_fast hw,cost_fast ht]
  exact of_decide_eq_true (Tests.checked hj (Nat.lt_succ_of_le h))

end FS16Aster71.Biv
end
end

end
/- AsterWeightedPoints71 -/
section
/-! Arithmetic of integral affine and convex interpolation along a closed interval. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def OnLine (p q a b c : ℕ) := (p+q)*b=p*a+q*c
def BelowLine (p q a b c : ℕ) := (p+q)*b≤p*a+q*c

theorem weights (hl : a≤b) (hh : b≤c) : ∃ p q,0<p+q ∧ OnLine p q a b c := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hh
  by_cases hz : 0<t+s
  · exact ⟨t,s,hz,by unfold OnLine;ring⟩
  exact ⟨1,0,by decide,by unfold OnLine;simp;omega⟩

theorem OnLine.below (h : OnLine p q a b c) : BelowLine p q a b c := h.le

theorem OnLine.fixed (p q u : ℕ) : OnLine p q u u u := Nat.add_mul _ _ _

theorem OnLine.add (h : OnLine p q a b c) (k : OnLine p q i j l) :
    OnLine p q (a+i) (b+j) (c+l) := by
  unfold OnLine at *
  rw [Nat.mul_add,h,k]
  ring

theorem OnLine.scale (h : OnLine p q a b c) (v : ℕ) :
    OnLine p q (v*a) (v*b) (v*c) := by
  unfold OnLine at *
  rw [mul_left_comm,h]
  ring

theorem OnLine.sub (h : OnLine p q a b c) (k : OnLine p q i j l)
    (ha : i≤a) (hb : j≤b) (hc : l≤c) :
    OnLine p q (a-i) (b-j) (c-l) := by
  unfold OnLine at *
  have hp := Nat.mul_le_mul_left p ha
  have hq := Nat.mul_le_mul_left q hc
  rw [Nat.mul_sub,h,k,Nat.mul_sub,Nat.mul_sub]
  omega

theorem OnLine.cut (h : OnLine p q a b c) (k : OnLine p q i j l) :
    BelowLine p q (a-i) (b-j) (c-l) := by
  unfold BelowLine
  rw [Nat.mul_sub,h,k,Nat.mul_sub,Nat.mul_sub]
  omega

theorem BelowLine.add (h : BelowLine p q a b c) (k : BelowLine p q i j l) :
    BelowLine p q (a+i) (b+j) (c+l) := by
  unfold BelowLine at *
  rw [Nat.mul_add,Nat.mul_add p,Nat.mul_add q]
  omega

theorem BelowLine.strict (h : BelowLine p q a b c) (k : OnLine p q i j l)
    (hp : 0<p+q) (ha : a < i) (hc : c < l) : b < j := by
  have h₁ := Nat.mul_le_mul_left p ha
  have h₂ := Nat.mul_le_mul_left q hc
  rw [Nat.mul_succ] at h₁ h₂
  refine Nat.lt_of_mul_lt_mul_left (show (p+q)*b < (p+q)*j from ?_)
  unfold OnLine at k
  unfold BelowLine at h
  omega

end FS16Aster71.Biv
end
end

/- AsterSecant71 -/
section
/-! The smaller-box column cost is convex under affine change of height. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {L D P Q : ℕ}

theorem OnLine.right (h : OnLine p q a b c) (d : ℕ) :
    OnLine p q (a*d) (b*d) (c*d) := by simpa only [mul_comm d] using h.scale d

theorem OnLine.columns (h : OnLine p q i j l) (a w d : ℕ) :
    BelowLine p q (Contact.columns a w w d i) (Contact.columns a w w d j)
      (Contact.columns a w w d l) := by
  simp only [Contact.columns,BelowLine,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun x _ => h.cut (OnLine.fixed p q (d*x.degree))

def allowed (d L m e : ℕ) :=
  d≤178315 ∧ e*(L+178315-d)+L≤m*178315

theorem allowed.mono (h : allowed d L m e) (hi : i≤L) : allowed d i m e := by
  exact ⟨h.1,(Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
    (Nat.add_le_add_right hi _) _)) hi).trans h.2⟩

theorem allowed.fee (h : allowed d L m e) : e*(L+178315-d)≤m*178315 :=
  (Nat.le_add_right _ _).trans h.2

theorem allowed.limit (h : allowed d L m e) : L≤Contact.limitAt d L m e := by
  have := h.2
  unfold Contact.limitAt
  omega

theorem OnLine.limits (h : OnLine p q i j l) (g : OnLine p q a b c)
    (hi : allowed a i m e) (hj : allowed b j m e) (hl : allowed c l m e) :
    OnLine p q (Contact.limitAt a i m e) (Contact.limitAt b j m e) (Contact.limitAt c l m e) := by
  have he := (h.add (OnLine.fixed p q 178315)).sub g (hi.1.trans (Nat.le_add_left _ _))
    (hj.1.trans (Nat.le_add_left _ _)) (hl.1.trans (Nat.le_add_left _ _))
  exact (OnLine.fixed p q _).sub (he.scale e) hi.fee hj.fee hl.fee

def relaxed (d L b u a w m e δ : ℕ) :=
  let n := Contact.limitAt d L m e
  262144*δ+Contact.columns (a-b) (w-u) (w-u) d (n-L)+d*degBox a w < n*sizeBox a w

theorem relaxed.sound {δ : ℕ} (h : relaxed d L b u a w m e δ) :
    Contact.Gain d L b u a w m e δ :=
  Nat.lt_of_add_lt_add_right (lt_of_lt_of_le h (linear_lower a w d _))

theorem interpolate {δ : ℕ} (h₁ : relaxed d i b u a w m e δ)
    (h₂ : relaxed d l b u a w m e δ) (h₃ : allowed d l m e) (hi : i≤j) (hl : j≤l) :
    Contact.Gain d j b u a w m e δ := by
  obtain ⟨p,q,hp,hg⟩ := weights hi hl
  have ha := h₃.mono (hi.trans hl)
  have hb := h₃.mono hl
  have hx := hg.limits (OnLine.fixed p q d) ha hb h₃
  have he := hx.sub hg ha.limit hb.limit h₃.limit
  have hr := (((OnLine.fixed p q (262144*δ)).below.add
    (he.columns (a-b) (w-u) d)).add (OnLine.fixed p q (d*degBox a w)).below)
  exact relaxed.sound (hr.strict (hx.right _) hp h₁ h₂)

end FS16Aster71.Biv
end
end

/- AsterGridStep71 -/
section
/-! A certificate for each interval of heights and a recursive finite covering test. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {δ L : ℕ}

def endTest (d L b u a w m e δ : ℕ) :=
  let n := Contact.limitAt d L m e
  decide (0<d ∧ w≤a ∧ w-u≤a-b ∧ d*(w-u)≤n-L ∧
    262144*δ+columnsFast (a-b) (w-u) d (n-L)+d*degFast a w < n*massFast a w)

theorem end_sound (h : endTest d L b u a w m e δ=true) : relaxed d L b u a w m e δ := by
  simp only [endTest,decide_eq_true_eq] at h
  obtain ⟨hd,ha,ht,hw,he⟩ := h
  unfold relaxed
  dsimp only
  rw [columns_fast hd ht hw,deg_fast ha,mass_fast ha]
  exact he

structure Step where
  total : ℕ
  width : ℕ
  depth : ℕ
  step : ℕ
  high : ℕ
  toll : ℕ

def Step.passes (d b u n i : ℕ) (x : Step) :=
  let a := x.total
  let w := x.width
  let m := x.depth
  let e := x.step
  let j := x.high
  let δ := x.toll
  decide (d≤178315 ∧ e*(j+178315-d)+j ≤ m*178315 ∧ Tests.Below b u (a+b) (w+u) n) &&
    endTest d i b u a w m e δ && endTest d j b u a w m e δ && meterTest b u a w m e δ

def usable (d b u n L : ℕ) :=
  ∃ a w m e δ,Contact.Meter b u a w m e δ ∧ Contact.Gain d L b u a w m e δ ∧
    Tests.Below b u (a+b) (w+u) n

theorem Step.sound {x : Step} (h : x.passes d b u n i=true) (hi : i≤L) (hl : L≤x.high) :
    usable d b u n L := by
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hd,he,hb⟩,h₁⟩,h₂⟩,hm⟩ := h
  exact ⟨_,_,_,_,_,meter_sound hm,interpolate (end_sound h₁) (end_sound h₂) ⟨hd,he⟩ hi hl,hb⟩

def schedule (d b u n : ℕ) : ℕ → List Step → Bool
  | i,[] => decide ((b+u)*178315 < i)
  | i,x::xs => x.passes d b u n i && schedule d b u n (x.high+1) xs

theorem schedule_sound {xs : List Step} (h : schedule d b u n i xs=true)
    (hi : i≤L) (hl : L≤(b+u)*178315) : usable d b u n L := by
  induction xs generalizing i with
  | nil =>
    rw [schedule,decide_eq_true_eq] at h
    omega
  | cons x xs ih =>
    rw [schedule,Bool.and_eq_true] at h
    by_cases hx : L≤x.high
    · exact x.sound h.1 hi hx
    exact ih h.2 (by omega)

def gridTest (d b u n : ℕ) (xs : List Step) :=
  decide (Tests.Below b u (251+b) (109+u) n) && schedule d b u n (d*b) xs

theorem grid_sound {xs : List Step} (h : gridTest d b u n xs=true) :
    Contact.GridCertificate d b u n := by
  rw [gridTest,Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1,fun _ hi hl _ _ _ => Or.inl (schedule_sound h.2 hi hl)⟩

end FS16Aster71.Biv
end
end

/- Shared terms of the ordinary and terminal tests. -/
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
noncomputable section
namespace FS16Aster71.Tests
open Layers Raw Census Finset Biv
def income (b u : ℕ) : ℕ := (
  if b=15 ∧ u=5 then 13290 else
  if b=18 ∧ u=6 then 16610 else
  if b=17 ∧ u=7 then 18600 else
  if b=18 ∧ u=7 then 17500 else
  if b=19 ∧ u=7 then 15260 else
  if b=16 ∧ u=8 then 14780 else
  if b=17 ∧ u=8 then 16080 else
  if b=18 ∧ u=8 then 14780 else
  if b=8 ∧ u=7 then 22500 else
  if b=9 ∧ u=7 then 16540 else
  if b=13 ∧ u=6 then 22000 else
  if b=14 ∧ u=6 then 19500 else
  if b=10 ∧ u=7 then 22500 else
  if b=17 ∧ u=6 then 23100 else
  if b=11 ∧ u=7 then 19900 else
  if b=12 ∧ u=7 then 19900 else
  if b=14 ∧ u=7 then 19900 else
  if b=15 ∧ u=7 then 21500 else
  if b=16 ∧ u=7 then 19900 else

  if b=3 ∧ u=6 then 14000 else if b=4 ∧ u=6 then 14500 else if b=8 ∧ u=6 then 19500 else
  if b=9 ∧ u=6 then 19500 else if b=10 ∧ u=6 then 19500 else
  if b=5 ∧ u=6 then 13500 else if b=6 ∧ u=6 then 14500 else if b=7 ∧ u=6 then 21000 else
  if b=12 ∧ u=6 then 22320 else if b=11 ∧ u=6 then 19500 else if b=13 ∧ u=7 then 20500 else if b=14 ∧ u=7 then 16600 else if b=11 ∧ u=7 then 16600 else if b=12 ∧ u=7 then 16600 else if b=15 ∧ u=7 then 16600 else if b=16 ∧ u=7 then 16600 else 
  
  if u=5 then (if b≤6 then 5000 else if b≤7 then 7520 else if b≤8 then 8860 else if b≤9 then 8980 else if b≤10 then 10288 else if b≤11 then 11643 else if b≤12 then 12997 else if b≤13 then 14352 else if b≤14 then 15707 else if b≤15 then 11200 else if b≤16 then 11510 else if b≤17 then 11770 else if b≤18 then 11880 else 14500) else
  if u=6 then (if b≤2 then 6400 else if b≤3 then 7600 else if b≤4 then 10360 else if b≤5 then 11100 else if b≤6 then 12380 else if b≤7 then 13780 else if b≤8 then 15880 else if b≤9 then 16220 else if b≤10 then 16710 else if b≤11 then 16980 else if b≤12 then 17710 else if b≤13 then 17080 else if b≤14 then 17180 else if b≤15 then 16800 else if b=16 then 17665 else if b≤17 then 17000 else if b≤18 then 14000 else 11600) else
  if u=7 then (if b≤3 then 10930 else if b≤4 then 14660 else if b≤7 then 14970 else if b≤9 then 15120 else if b≤10 then 12900 else if b≤17 then 15500 else if b≤22 then 11620 else 17600) else
  if u=8 then (if b≤5 then 11560 else if b≤12 then 11710 else if b≤18 then 12010 else if b≤21 then 12310 else 12240) else
  if u=9 then (if b≤5 then 16600 else if b≤10 then 14700 else if b≤11 then 13800 else 12320) else
  (17500)) * 10000000000000
def middle (b u : ℕ) : ℕ := (
  if u=5 then (if b≤6 then 5000 else if b≤7 then 7520 else if b≤8 then 8860 else if b≤9 then 8980 else if b≤13 then 8000 else if b≤14 then 10880 else if b≤15 then 11200 else if b≤16 then 11510 else if b≤17 then 11770 else if b≤18 then 11880 else 14500) else
  if u=6 then (if b≤2 then 6400 else if b≤3 then 7600 else if b≤4 then 10360 else if b≤5 then 11100 else if b≤6 then 12380 else if b≤7 then 13780 else if b≤8 then 14100 else if b≤9 then 15100 else if b≤10 then 15400 else if b≤11 then 16100 else if b≤12 then 16400 else if b≤13 then 17080 else if b≤14 then 17180 else if b≤15 then 16800 else if b≤17 then 17000 else if b≤18 then 14000 else 11600) else
  if u=7 then (if b≤3 then 10930 else if b≤4 then 14660 else if b≤7 then 14970 else if b≤9 then 15120 else if b≤10 then 12900 else if b≤17 then 15500 else if b≤22 then 11620 else 17600) else
  if u=8 then (if b≤5 then 11560 else if b≤12 then 11710 else if b≤18 then 12010 else if b≤21 then 12310 else 12240) else
  if u=9 then (if b≤5 then 16600 else if b≤10 then 14700 else if b≤11 then 13800 else 12320) else
  (17500)) * 10000000000000

def narrow (b u : ℕ) :=
  (u=5 ∧ 2≤b ∧ b≤19) ∨
  (u=6 ∧ 2≤b ∧ b≤21) ∨
  (u=7 ∧ 3≤b ∧ b≤23) ∨
  (u=8 ∧ 3≤b ∧ b≤24) ∨
  (u=9 ∧ 3≤b ∧ b≤25) ∨
  (u=10 ∧ 6≤b ∧ b≤23)

def core (b u : ℕ) :=
  (narrow b u ∨
    (u=5 ∧ b=20) ∨ (u=6 ∧ b=22) ∨ (u=7 ∧ b=24) ∨
    (u=8 ∧ 25≤b ∧ b≤27) ∨ (u=9 ∧ 26≤b ∧ b≤29) ∨
    (u=10 ∧ (b=4 ∨ b=5 ∨ 24≤b ∧ b≤35)) ∨
    (u=11 ∧ 4≤b ∧ b≤31) ∨ (u=12 ∧ 12≤b ∧ b≤26)) ∧ (u=5 → 15≤b)

end FS16Aster71.Tests
end
/- AsterAlternatives71 -/
section
/-! After the arithmetic surplus checks a physical ordinary or terminal factor must exist. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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


open Tests
local notation "jets" => fieldJet E ρ fam
structure PrimeCase (fam : Family) (y : K → Coord → E) (R H : Form k) : Prop
    extends Rich fam y R H (income H.totalDegree (Raw.index H)) where
  band : core H.totalDegree (Raw.index H)
  mixed : Raw.index H = 5 → mixedLead E H
  high : slice H.totalDegree (Raw.index H) (251+H.totalDegree) (109+Raw.index H) <
    income H.totalDegree (Raw.index H)
end FS16Aster71.Contact
end
end
end

/- Arc117 -/
set_option linter.all false
section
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
namespace FS16Aster71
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

end FS16Aster71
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
namespace FS16Aster71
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

end FS16Aster71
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
namespace FS16Aster71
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

end FS16Aster71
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
namespace FS16Aster71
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
end FS16Aster71
end
end
end

/- Arc118 -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterCoastSpeed71 -/
section
/-! Choose the tile and exact rates for the four terminal indices. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Swell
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
  if u=5 then b-1 else if u=7 ∧ (b=7 ∨ b=8) then 2*(b-1) else max (2*(b-1)) ((33*(2*u-5)+19)/20)
def radius (u : ℕ) := if u=5 then 2 else 1
def hazard (u : ℕ) := if u=5 then 1 else 2
def rate (b u : ℕ) := if u=5 then 117532 else freshRate b (horizontal b u)
def floorCash (u : ℕ) : ℕ := if u=6 then 60000000000 else 90000000000

theorem bounds (h : core b u₁) :
    2≤b ∧ b≤39 ∧ 5≤u₁ ∧ u₁≤12 ∧
    0<vertical u₁ ∧ vertical u₁<horizontal b u₁ ∧
    b-1≤horizontal b u₁ ∧ u₁-3+1≤vertical u₁ ∧ horizontal b u₁≤76 ∧
    (u₁≠5 → 2*(b-1)≤horizontal b u₁ ∧ 2*(u₁-3)+1≤vertical u₁ ∧
      7≤vertical u₁) := by
  unfold core narrow at h
  unfold horizontal vertical
  split_ifs <;> omega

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
  unfold ticket FS16Aster71.Layers.charge price
  rw [hx.x,hx.y]
  unfold Census.mixed
  push_cast
  ring

end FS16Aster71.Swell
end
end

/- AsterCoastCosts71 -/
section
/-! Use integer prices rounded upwards in units of one million labels. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Swell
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

end FS16Aster71.Swell
end
end

/- AsterCoastRates71 -/
section
/-! The regular sample set carries the two required section rates for every terminal pair. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Swell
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
    RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _ => 1) 1 (117532/(6:ℚ)) ∧
    RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _ => 1) 2 (117532^2/(6:ℚ)^2) := by
  have h₁ := g.rates.bounds.2.2.2.1
  have h₂ := g.rates.bounds.2.2.2.2.2.2.2.2.2.1
  have hc := Coast.simple_curve (g.jets.sub ht (le_refl 3)) hm.law hx.speed hb hh he g.rates
    (by omega) (by omega)
  have hy : (g.rate.c:ℚ)+1≤117532 := by exact_mod_cast g.rates.bounds.2.2.2.2.1
  have hy' : (g.rate.c:ℚ)≤117532 := by linarith
  constructor
  · exact hc.mono (div_le_div_of_nonneg_right hy' (by positivity))
  refine (hc.surface (by omega) hx.speed.pos).mono ?_
  rw [div_mul_div_comm,Nat.cast_ofNat,←pow_two (6:ℚ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [pow_two]
  exact mul_le_mul hy' hy (by positivity) (by positivity)

theorem tile_rates (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hp : core b u₁) (hx : Tile B₁ (horizontal b u₁) (vertical u₁))
    (ht₀ : 1 < I₀.card) (ht : 13700000000000*(vertical u₁)^2*b < I₀.card) (hr : ShortEq k₀ H)
    (he : ∀ z∈I₀,eval (J z) (pderiv 3 H)≠0) :
    B₁.Scene H I₀ J (fun _ => 1) (((rate b u₁:ℚ)^2)/(6:ℚ)^2) (117532/(6:ℚ)) := by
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
  obtain ⟨h₃,h₄,h₅⟩ := hg hu
  have hB : Band B₁ H b u₁ (horizontal b u₁) (vertical u₁) 6 :=
    ⟨hm,h.active,h.small,hx.speed,by decide,by decide,h₃,h₄⟩
  have hj := g.jets.sub h.inside (le_refl 3)
  rw [g.base_eq] at hj
  rw [rate,ite_eq_right hu]
  exact hB.scene g.rates (by decide) hj h₁ h₂ (by positivity)
    (hB.poleFresh g.rates g.properties hj ht₀ ht hr h.vanishes he hb h₅ hv.le hw)

end FS16Aster71.Swell
end
end

/- AsterCoastRegular71 -/
section
/-! Discard the singular contacts and choose a coordinate field and a tile at the regular samples. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Swell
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

private theorem wideCore_clear (hp : core b u₁) :
    13700000000000*(vertical u₁)^2*b ≤ 1000000*(cash b u₁+18) := by
  have hb₁ := (bounds hp).1
  have hb₂ := (bounds hp).2.1
  have hu₁ := (bounds hp).2.2.1
  have hu₂ := (bounds hp).2.2.2.1
  unfold core narrow at hp
  interval_cases u₁ <;> interval_cases b <;> first | decide | omega

theorem regular (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom) :
    ∃ (B₁ : Box Coord) (v₀ : K → Scale Φ),Tile B₁ (horizontal b u₁) (vertical u₁) ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((rate b u₁:ℚ)^2) (117532/6) := by
  have hs : clearSet H J I₀⊆I₀ := filter_subset _ _
  have ht' : 1000000*(cash b u₁+18) < (clearSet H J I₀).card := by
    exact_mod_cast (clear_price h g hn hx).1
  have ht := (wideCore_clear hp).trans_lt ht'
  have ht₀ : 1 < (clearSet H J I₀).card := by
    have h₀ := (clear_price h g hn hx).2.1
    omega
  have hh := h.restrict hs (card_pos.mp (Nat.zero_lt_of_lt ht))
  have he : ∀ z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0 := fun z hz => (mem_filter.mp hz).2
  obtain ⟨_,_,_,_,hv,hs',_⟩ := bounds hp
  obtain ⟨B,hB⟩ := tile hv hs'
  have hT := tile_rates hh g hp hB ht₀ ht hr he
  obtain ⟨v,hv⟩ := has_setting (A₀:=((rate b u₁:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only [Nat.cast_ofNat] using hT) he
  exact ⟨B,v,hB,hv⟩

end FS16Aster71.Swell
end
end

/- AsterCoastSelect71 -/
section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Swell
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

end FS16Aster71.Swell
end
end

/- AsterCoastConvex71 -/
section
/-! A positive reciprocal product is convex on the positive quadrant. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Swell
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

end FS16Aster71.Swell
end
end

/- AsterCoastCut71 -/
section
/-! The two rational limits used at each pole node admit linear interpolation. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Swell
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

def oldCutTest (c m n t x y z r : ℕ) :=
  decide (1007*(m+n*x)*(y*z)+t*(x*r)<c*(x*r)*(y*z))

theorem oldCut_sound (hi : 0 < i) (hj : 0<j) (hk : 0<k) (hr : 0<r)
    (h : oldCutTest c m n t i j k r=true) : Cut c m n t i j k ((r:ℚ)/1007) := by
  simp only [oldCutTest,decide_eq_true_eq] at h
  have he : 1007*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(c:ℚ)*(i*r)*(j*k) := by exact_mod_cast h
  have h₁ : (0:ℚ) < i := by exact_mod_cast hi
  have h₂ : (0:ℚ)<j := by exact_mod_cast hj
  have h₃ : (0:ℚ)<k := by exact_mod_cast hk
  have h₄ : (0:ℚ)<r := by exact_mod_cast hr
  unfold Cut
  field_simp
  linarith only [he]

def cutTest (c m n t x y z r : ℕ) :=
  decide (1007*(m+n*x)*(y*z)+t*(x*r)<c*(x*r)*(y*z))

theorem cut_sound (hi : 0 < i) (hj : 0<j) (hk : 0<k) (hr : 0<r)
    (h : cutTest c m n t i j k r=true) : Cut c m n t i j k ((r:ℚ)/1007) := by
  simp only [cutTest,decide_eq_true_eq] at h
  have he : 1007*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(c:ℚ)*(i*r)*(j*k) := by exact_mod_cast h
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
  above : 1007*k<y
  cap : y≤1007*l
  gain : Cut (cash b u) (1007*(both b u a w l+drift b u l)) (drift b u l)
    (1007*both b u a w l*47244) y (y-1007*k) y (y/1007)
  bend : Cut (cash b u) (1007*(both b u a w l+drift b u l)) (drift b u l)
    (1007*both b u a w l*hazard u) y (y-1007*k) e (y/1007)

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
  have hY : blend θ (y/1007) (y'/1007)=blend θ y y'/1007 := by unfold blend;ring
  have hD : blend θ (y-1007*x) (y'-1007*x') = blend θ y y'-1007*blend θ x x' := by unfold blend;ring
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

end FS16Aster71.Swell
end
end

/- AsterCoastSlope71 -/
section
/-! Choose a slant with the required derivative and multiplicity costs. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {μ τ κ y : ℚ}

def nodeTest (b u a w l e k y : ℕ) :=
  let m := both b u a w l
  let n := drift b u l
  decide (1007*k<y ∧ y≤1007*l) &&
    cutTest (cash b u) (1007*(m+n)) n (1007*m*47244) y (y-1007*k) y y &&
    cutTest (cash b u) (1007*(m+n)) n (1007*m*hazard u) y (y-1007*k) e y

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
    (hc : Cut c (1007*(m+n)) n (1007*m*47244) y (y-1007*k) y (y/1007))
    (hd : Cut c (1007*(m+n)) n (1007*m*t) y (y-1007*k) e (y/1007)) :
    Slash c m n k (1007/max 47244 ((t:ℚ)*y/e)) (y/1007) := by
  unfold Cut at hc hd
  have hpay : (((1007*(m+n):ℕ):ℚ))/(y*(y/1007))=((m:ℚ)+n)/((y/1007)*(y/1007)) := by
    push_cast
    ring
  rw [hpay] at hc hd
  unfold Slash
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/1007-k=(y-1007*k)/1007 := by ring
  rw [hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
      intro h'
      rw [h',zero_mul,zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    by_cases hz : y-1007*k=0
    · simp [hz]
    · push_cast
      field_simp
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    by_cases hz : y-1007*k=0
    · simp [hz]
    · push_cast
      field_simp

theorem oldSlash (hp : 0<y) (he : 0<e)
    (hc : Cut c (1007*(m+n)) n (1007*m*47244) y (y-1007*k) y (y/1007))
    (hd : Cut c (1007*(m+n)) n (1007*m*t) y (y-1007*k) e (y/1007)) :
    Slash c m n k (1007/max 47244 ((t:ℚ)*y/e)) (y/1007) := by
  unfold Cut at hc hd
  have hpay : (((1007*(m+n):ℕ):ℚ))/(y*(y/1007))=((m:ℚ)+n)/((y/1007)*(y/1007)) := by
    push_cast
    ring
  rw [hpay] at hc hd
  unfold Slash
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/1007-k=(y-1007*k)/1007 := by ring
  rw [hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
      intro h'
      rw [h',zero_mul,zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    by_cases hz : y-1007*k=0
    · simp [hz]
    · push_cast
      field_simp
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    by_cases hz : y-1007*k=0
    · simp [hz]
    · push_cast
      field_simp

theorem Offer.slope (he : 0<e) (h : Offer b u a w l e k y) :
    ∃ κ μ τ : ℚ,47244≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 1007=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      Slash (cash b u) (both b u a w l) (drift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47244 ((hazard u:ℚ)*y/e)
  have hk : 47244≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,1007/κ,y/1007,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
    ?_,?_,?_,slash hy he h.gain h.bend⟩
  · field_simp
  · field_simp
  · have he' : (0:ℚ)<e := by exact_mod_cast he
    have hz : (hazard u:ℚ)*y≤κ*e := (div_le_iff₀ he').mp (le_max_right ..)
    field_simp
    linarith only [hz]

end FS16Aster71.Swell
end
end

/- AsterCoastToll71 -/
section
/-! A passing node leaves insufficient room for the regular sample count. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Swell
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

end FS16Aster71.Swell
end
end

/- AsterCoastBill71 -/
section
/-! Integer radii between consecutive interpolation nodes and their total contribution. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Swell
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

end FS16Aster71.Swell
end
end

/- AsterCoastMarch71 -/
section
/-! Round the ordinate down and allow any cutoff up to the first tested abscissa. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Swell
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

end FS16Aster71.Swell
end
end

/- AsterCoastRows71 -/
section
/-! Count tail slices by parametrizing the second and third derivative exponents. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

open Contact Biv Koala73.Geometry.FS16Halyard71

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

end FS16Aster71.Swell
end
end

/- AsterCoastVolume71 -/
section
/-! Sum the affine lengths of the value-coordinate fibers in each slice. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Swell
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

end FS16Aster71.Swell
end
end

/- AsterCoastChart71 -/
section
/-! Test the pole dimension and all slanted-contact nodes for a fixed terminal pair. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Swell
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

end FS16Aster71.Swell
end
end

/- AsterCoastReject71 -/
section
/-! A contact triangle at all regular samples contradicts the two pole budget inequalities. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Swell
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
    (hd : d≤1007) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47244*j+d*i≤r → hazard u₁*j≤m →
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
  obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47244:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
  exact ht z hz i j h₅ h₆

end FS16Aster71.Swell
end
end
end
