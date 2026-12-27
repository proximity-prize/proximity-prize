-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky046
import ProximityPrize.SubmissionLower.TwiceQuoin7101
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasGrades71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
variable {family : Family}
def reclass (ρ : Entry) (f : Family) : Entry := {ρ with family := f}
structure Grades (P : Ideal R) (ρ : Entry) : Prop where
  H : ρ.H ≤ 1500
  J : ρ.J ≤ 1500
  full : Classified .full P → ρ.G ≤ 413 ∧ ρ.H ≤ 525 ∧ ρ.J ≤ 525
  front : Classified .front P → ρ.H ≤ 525
  back : Classified .back P → ρ.J ≤ 525
  weak : Classified .weak P → ρ.G ≤ 831
def Invoice (Q : Motion) (P : Ideal R) (x : ℚ) : Prop :=
  0 ≤ Q.A ∧ ∀ F : R, Prime F → Fixed F → SmallFactor F → staticFee slots F < Q.L → F ∈ P →
    x ≤ Q.A * staticFee slots F ^ 3
theorem Invoice.singleton {Q : Motion} (h : Invoice Q P x) (hx : 0 ≤ x) :
    Lens.Invoices Q (univ (α:=Unit)) (fun _ => P) (fun _ => x) := by
  intro F hf hh hb ht I hi he
  by_cases h₁ : () ∈ I
  · apply le_trans (sum_le_sum_of_subset_of_nonneg hi (f:=fun _ => x) (by intros;exact hx))
    simpa using h.2 F hf hh hb ht (he () h₁)
  have hi' : I = ∅ := eq_empty_iff_forall_notMem.mpr (by rintro ⟨⟩;exact h₁)
  rw [hi',sum_empty]
  exact mul_nonneg h.1 (pow_nonneg (area_pos ..) _)
theorem Stated.one (h : Stated N C E s P axis ρ) :
    Board N C E s (univ (α:=Unit)) (fun _ => P) (fun _ => axis) (fun _ => ρ) :=
  ⟨fun _ _ => h,fun _ _ _ _ _ => Subsingleton.elim ..⟩
theorem Stated.ceilings (h : Stated N C E (val p.gap) P axis ρ)
    (ss : Survey N G C E p tab) (hd : Designed p) (hc : Invoice p.G P ρ.N) :
    (ρ.family.strongG → ρ.G ≤ 413) ∧ (ρ.family.strongH → ρ.H ≤ 525) ∧
      (ρ.family.strongJ → ρ.J ≤ 525) ∧ (ρ.family.useG → ρ.G ≤ 831) := by
  have r := ss.recipe
  have hs := hc.singleton h.basic.samples
  have hH := invoice_equal (Q':=p.H) hs (r.L.2.1.trans r.L.1.symm) r.A.1
  have hg := invoice_equal (Q':=p.g) hs (r.L.2.2.1.trans r.L.1.symm) r.A.2.1
  refine ⟨?_,?_,?_,?_⟩
  · intro hf
    have hh := h.one.moment ss baseLens r.G ss.base hs Family.strongG Entry.G rfl
      (fun _ _ => h.basic.degree) (fun _ _ => h.degree)
      (fun _ _ => h.priceG r.fg) (fun _ _ => h.kind.sG r)
    simpa only [sum_const,card_univ,Fintype.card_unit,one_smul,ite_eq_left hf] using
      hd.strongG hh (fun _ _ => h.basic.endTime)
  · intro hf
    have hh := h.one.moment ss firstPane.lens (r.H firstPane) ss.left hH Family.strongH Entry.H rfl
      (fun _ _ => h.basic.height) (fun _ _ => h.height)
      (fun _ _ => h.priceH r.fh) (fun _ _ => h.kind.sH r)
    simpa only [sum_const,card_univ,Fintype.card_unit,one_smul,ite_eq_left hf] using
      hd.strongH hh (fun _ _ => h.basic.endTime)
  · intro hf
    have hh := h.one.moment ss secondPane.lens (r.H secondPane) ss.right hH Family.strongJ Entry.J rfl
      (fun _ _ => h.basic.reverse) (fun _ _ => h.reverse)
      (fun _ _ => h.priceJ r.fh) (fun _ _ => h.kind.sJ r)
    simpa only [sum_const,card_univ,Fintype.card_unit,one_smul,ite_eq_left hf] using
      hd.strongH hh (fun _ _ => h.basic.endTime)
  intro hf
  have hh := h.one.moment ss baseLens r.g ss.base hg Family.useG Entry.G rfl
    (fun _ _ => h.basic.degree) (fun _ _ => h.degree)
    (fun _ _ => h.priceG r.fg') (fun _ _ => h.kind.g r)
  simpa only [sum_const,card_univ,Fintype.card_unit,one_smul,ite_eq_left hf] using
    hd.weakG hh (fun _ _ => h.basic.endTime) (fun _ _ => h.basic.time)
theorem Stated.changed (h : Stated N C E s P axis ρ) (hp : P ≠ ⊥)
    (he : smallFront*ρ.H ≤ ρ.N ∧ smallBack*ρ.J ≤ ρ.N)
    (hk : Classified family P) : Stated N C E s P axis (reclass ρ family) :=
  ⟨⟨h.basic.time,h.basic.endTime,h.basic.samples,h.basic.charge,h.basic.degree,h.basic.height,
    h.basic.reverse⟩,fun hn => (hp hn).elim,h.parent,h.early,h.degree,h.height,h.reverse,h.front,fun _ => he,hk⟩
theorem Stated.grades (h : Stated N C E (val p.gap) P axis ρ)
    (ss : Survey N G C E p tab) (hd : Designed p) (hc : Invoice p.G P ρ.N)
    (hp : P ≠ ⊥) (he : smallFront*ρ.H ≤ ρ.N ∧ smallBack*ρ.J ≤ ρ.N) : Grades P ρ := by
  have hh := fun f hf => (h.changed (family:=f) hp he hf).ceilings ss hd hc
  refine ⟨?_,?_,fun h' => ⟨(hh .full h').1 rfl,(hh .full h').2.1 rfl,(hh .full h').2.2.1 rfl⟩,
    fun h' => (hh .front h').2.1 rfl,fun h' => (hh .back h').2.2.1 rfl,
    fun h' => (hh .weak h').2.2.2 rfl⟩
  · rw [h.height hp]
    exact ss.peak hd firstPane ss.left (h.parent hp) (h.early hp) h.basic.time h.basic.endTime
  rw [h.reverse hp]
  exact ss.peak hd secondPane ss.right (h.parent hp) (h.early hp) h.basic.time h.basic.endTime
end Iris71.Geo
end
end

/- AtlasHost71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Dual (Charged Active Frame Allocation Sheet Curve)
variable {ι : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
structure Host (c : Phase) (E : ℚ) (P : Ideal R) (axis : Bool) (ρ : Entry)
    (g : Decoders) (w₀ : K) (Γ Γ' : Finset K) (h : ℕ)
    {ι κ : Type} (I : Finset ι) (D : Finset κ) (sh : ι → Sheet) (cv : κ → Curve) : Prop where
  parent : Parent P axis
  packet : Packet g w₀ Γ h
  tuning : Tuning c h
  frame : Frame c E
  price : c.L ≤ 72936
  high : E ≤ Dual.E₁
  labels : On g w₀ P Γ'
  sample : Γ' ⊆ Γ
  number : ρ.N*Census.scale ≤ Γ'.card
  charged : Charged c ρ
  degree : ρ.G = multiplier axis E * degreeG P
  height : ρ.H = firstPane.actual E axis P
  reverse : ρ.J = secondPane.actual E axis P
  grades : Grades P ρ
  alloc : Allocation c E ρ I D sh cv
  panels : ∀ i ∈ I, val 900000 < ρ.t → ∃ J Γ₀, ∃ q : Surface J,
    Panel J c g w₀ Γ₀ ∧ sh i = surfaceSheet J q.size.le Γ₀.card ∧ P ≤ J ∧
    ∀ r, Active ρ r → surfaceN J*r ≤ ρ.G
def Outcome (c : Phase) (D₁ : Catalog) (P : Ideal R) (ρ : Entry) : Prop :=
  ∃ f, Classified f P ∧ Dual.Local c D₁ (reclass ρ f)
theorem Host.plain (q : Host c E P axis ρ g w₀ Γ Γ' h I D sh cv) :
    c.Plain ρ := q.alloc.plain q.frame
theorem Host.linkedG (q : Host c E P false ρ g w₀ Γ Γ' h I D sh cv) :
    degreeG P = ρ.G := by rw [q.degree];exact (one_mul _).symm
theorem Host.linkedI (q : Host c E P false ρ g w₀ Γ Γ' h I D sh cv) :
    degreeI P = 4*Dual.B*(ρ.H-ρ.G/2) := by
  rw [q.height,←q.linkedG]
  change degreeI P = 4*Dual.B*(1*(degreeG P/2+degreeI P/(4*Dual.B))-degreeG P/2)
  have := Dual.B_pos
  field_simp
  ring
theorem Host.linkedJ (q : Host c E P false ρ g w₀ Γ Γ' h I D sh cv) :
    degreeJ P = 4*Dual.A*(ρ.J-ρ.G/2) := by
  rw [q.reverse,←q.linkedG]
  change degreeJ P = 4*Dual.A*(1*(degreeG P/2+degreeJ P/(4*Dual.A))-degreeG P/2)
  have := Dual.A_pos
  field_simp
  ring
theorem Host.budget (q : Host c E P false ρ g w₀ Γ Γ' h I D sh cv)
    (hd : dim (planeIdeal P) = 3) : LinkedBudget P ρ := by
  refine ⟨q.parent.prime,q.parent.size,q.parent.seeds,hd,q.linkedG,?_,?_,
    q.grades.J.trans (by norm_num),q.charged.front⟩
  · rw [q.linkedI]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (div_nonneg q.charged.degree (by norm_num)))
      (mul_pos (by norm_num) Dual.B_pos).le
  rw [q.linkedJ]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (div_nonneg q.charged.degree (by norm_num)))
    (mul_pos (by norm_num) Dual.A_pos).le
end Iris71.Geo
end
end

/- IrisGeoHost -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {Z₀ J : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {axis : Bool}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
theorem debit_le (hz : Charged c z) :
    Flow.curveLoss z.G + (z.I/Link.c θ)^2 ≤ debit z := by
  have h₀ := Census.p_pos
  have hi := hz.I_nn
  have hj := hz.R_nn
  have ha := Dual.slope.ap
  have h₁ := hz.degree
  have h₂ := hz.height
  have h₃ := hz.reverse
  unfold debit Flow.curveLoss
  exact ((le_add_of_nonneg_right (by positivity)).trans
    (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))
theorem Host.refresh (q : Host c E Z₀ axis z g s t Γ h I D sh cv) (f : Family) :
    Host c E Z₀ axis (reclass z f) g s t Γ h I D sh cv := by
  have b := q.charged
  refine ⟨q.parent,q.packet,q.tuning,q.frame,q.price,q.high,q.labels,q.sample,q.number,
    ⟨⟨b.time,b.endTime,b.samples,b.charge,b.degree,b.height,b.reverse⟩,
      b.inside,b.front,b.reverseHalf,b.limit⟩,q.degree,q.height,q.reverse,?_,?_,q.panels⟩
  · exact ⟨q.grades.H,q.grades.J,q.grades.full,q.grades.front,q.grades.back,q.grades.weak⟩
  exact ⟨q.alloc.cart,q.alloc.curve,q.alloc.samples,q.alloc.charge⟩
theorem Host.linked_limit (q : Host c E Z₀ false z g s t Γ h I D sh cv) : z.G ≤ 3400 := by
  linarith only [q.charged.front,q.grades.H]
theorem Host.direct_limit (q : Host c E Z₀ false z g s t Γ h I D sh cv) :
    degreeI Z₀ ≤ 19000 ∧ degreeJ Z₀ ≤ 247000 := by
  rw [q.linkedI,q.linkedJ]
  norm_num [Dual.A,Dual.B]
  exact ⟨by linarith only [q.grades.H,q.charged.degree],by linarith only [q.grades.J,q.charged.degree]⟩
theorem Host.direct_width (q : Host c E Z₀ false z g s t Γ h I D sh cv) (p : PlaneLaw Z₀ F d) :
    planeX F ≤ 2000 := by
  by_cases hx : 11 ≤ planeX F
  · have hg := (q.grades.full (p.full (.inr (.inr hx)))).1
    have hu := Flow.depth_global p q.parent.size (q.linkedG.le.trans hg)
    exact_mod_cast ((Flow.depth_width q.parent.size p).trans hu).trans
      (show (413:ℚ)/θ ≤ 2000 by norm_num [θ])
  omega
theorem Host.reverse_limit (q : Host c E Z₀ false z g s t Γ h I D sh cv) (p : PlaneLaw Z₀ F d) :
    (planeX F:ℚ)*degreeJ Z₀ ≤ 570000000 := by
  have hx : (planeX F:ℚ) ≤ 2000 := by exact_mod_cast q.direct_width p
  exact (mul_le_mul hx q.direct_limit.2
    (q.charged.R_nn.trans_eq (show z.R = degreeJ Z₀ from q.linkedJ.symm)) (by norm_num)).trans
      (by norm_num)
theorem Host.active_height (q : Host c E Z₀ false z g s t Γ h I D sh cv)
    (hv : dim (planeIdeal Z₀) = 3) (p : PlaneLaw Z₀ F d) (hb : 1 ≤ planeB F) :
    0 < degreeI Z₀ := by
  have h₁ : 0 < (2*θ-θ^2) := by norm_num [θ]
  have h₂ : (0:ℚ) < d := by exact_mod_cast p.pos
  have h₃ : (0:ℚ) < planeB F := by exact_mod_cast hb
  exact (mul_pos h₁ (mul_pos h₂ h₃)).trans_le (p.lowerI q.parent.prime q.parent.size hv)
theorem Host.linked_min (q : Host c E Z₀ false z g s t Γ h I D sh cv)
    (p : PlaneLaw Z₀ F d) (hx : 1 ≤ planeX F) : val 15000000 ≤ z.G := by
  have hu := (Flow.depth_width q.parent.size p).trans
    (Flow.depth_global p q.parent.size q.linkedG.le)
  have hx' : (1:ℚ) ≤ planeX F := by exact_mod_cast hx
  norm_num [θ] at hu
  norm_num [val,unit,Certificate.rat]
  linarith only [hx',hu]
end Iris71.Geo
end
end

/- IrisGeoHostDirect -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {Z₀ J : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F Q N D₀ : R} {d : ℕ}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
variable {family : Family} {top ρ : ℕ}
theorem Host.trial (q : Host c E Z₀ false z g s t Γ h I D sh cv)
    (hd : z.N*Census.scale+debit z ≤ Γ.card)
    (hv : dim (planeIdeal Z₀) = 3) (p : PlaneLaw Z₀ F d)
    (hx : 1 ≤ planeX F) (hb : 1 ≤ planeB F) (hn : ParentProbe Z₀ F) :
    ∃ Γ', Trial c z Z₀ F d Γ' := by
  obtain ⟨f,a,b,hf⟩ := jet_law q.parent
  obtain ⟨Γ',hs,hr,he⟩ := clear_samples q.parent hf (last_positive hf p hb)
    (q.active_height hv p hb) q.direct_limit.1 q.packet q.tuning q.sample
  have hh := debit_le q.charged
  have hi : degreeI Z₀ = z.I := q.linkedI
  have hj : degreeJ Z₀ = z.R := q.linkedJ
  rw [hi] at he
  have hJ : degreeJ Z₀ ≤ 300000 := q.direct_limit.2.trans (by norm_num)
  have ha : planeA F < p7000 := by
    exact_mod_cast (((q.budget hv).narrow p).1.trans_lt
      (show (1000000:ℚ) < p7000 by norm_num [p7000]))
  refine ⟨Γ',q.parent,hv,p,hx,hb,q.linkedG,hi,hj,hj.ge.trans hJ,.inr ?_,?_⟩
  · linarith only [hd,he,hh]
  intro k u l fare
  exact graph_paid p q.parent hv hx ha hb q.linkedG q.linked_limit hJ (q.reverse_limit p) hn
    q.packet q.tuning q.frame (hs.trans q.sample) (fun _ hm => q.labels _ (hs hm)) hr fare
theorem Host.linked_panel (q : Host c E Z₀ false z g s t Γ h I D sh cv)
    (hv : dim (planeIdeal Z₀) = 3) (i : ι) (hi : i ∈ I) (ht : val 900000 < z.t) :
    ∃ J Γ', ∃ b : LinkedPanel Z₀ J c g s Γ' z, sh i = surfaceSheet J b.panel.size.le Γ'.card := by
  obtain ⟨J,Γ',_,p,he,hl,ha⟩ := q.panels i hi ht
  exact ⟨J,Γ',⟨q.budget hv,p,hl,ht,ha⟩,he⟩
theorem LinkedPanel.probe_zero (b : LinkedPanel Z₀ J c g s Γ z) (p : PlaneLaw Z₀ F d)
    (a : Probe Z₀ F Q N D₀) : ∀ v ∈ Γ, MvPolynomial.aeval (point g s v) Q = 0 :=
  fun v hv => a.eval p.free _ _ _ (b.panel.samples v hv _ (b.incident p.mem))
theorem Host.direct_high (q : Host c E Z₀ false z g s t Γ h I D sh cv)
    (hd : z.N*Census.scale+debit z ≤ Γ.card)
    (hv : dim (planeIdeal Z₀) = 3) (p : PlaneLaw Z₀ F d) (hb : 1 ≤ planeB F)
    (hw : 2 ≤ planeY F ∨ (1 ≤ planeY F ∧ 6 ≤ planeX F) ∨ 11 ≤ planeX F)
    (hn : ParentProbe Z₀ F) : Outcome c A₀ Z₀ z := by
  have hy := p.xy
  have hx : 1 ≤ planeX F := by omega
  obtain ⟨_,b⟩ := q.trial hd hv p hx hb hn
  have hu := q.refresh .full
  have hm := q.linked_min p hx
  have hp : 0 < z.G := lt_of_lt_of_le (by norm_num [val,unit,Certificate.rat]) hm
  refine ⟨.full,p.full hw,.linked hu.charged hm
    (hu.alloc.link_proper hu.frame hu.charged hp rfl (b.proper (by omega)) ?_)⟩
  intro i hi ht
  obtain ⟨J,Γ',a,he⟩ := hu.linked_panel hv i hi ht
  rw [he]
  by_cases hy' : planeY F = 0
  · have hs : (11:ℚ) ≤ planeX F := by exact_mod_cast (show 11 ≤ planeX F by omega)
    have hg := (depth_width q.parent.size p).trans (depth_global p q.parent.size q.linkedG.le)
    norm_num [θ] at hg
    apply a.value p hy'
    change 1 ≤ z.G
    linarith only [hg,hs]
  obtain ⟨Q,N,D₀,H,hQ⟩ := hn (Nat.pos_of_ne_zero hy')
  exact a.high p H.polar hQ (a.probe_zero p H) (by omega)
theorem Host.direct_low (q : Host c E Z₀ false z g s t Γ h I D sh cv)
    (hd : z.N*Census.scale+debit z ≤ Γ.card)
    (hv : dim (planeIdeal Z₀) = 3) (p : PlaneLaw Z₀ F d) (hb : 1 ≤ planeB F)
    (hx : planeX F ≤ 6) (hy : planeY F = 1) (hn : ParentProbe Z₀ F)
    (hf : Classified family Z₀) (he : LowCase family top ρ)
    (ht : z.N ≤ val top) (hr : val ρ*Dual.A*z.I ≤ Dual.B*z.R) : Outcome c A₀ Z₀ z := by
  have h₁ := hy.ge.trans p.xy
  obtain ⟨_,b⟩ := q.trial hd hv p h₁ hb hn
  have hu := q.refresh family
  have hm := q.linked_min p h₁
  have hp : 0 < z.G := lt_of_lt_of_le (by norm_num [val,unit,Certificate.rat]) hm
  refine ⟨family,hf,.linked hu.charged hm
    (hu.alloc.link_low hu.frame hu.charged hp he (b.low hx hy.le) ht hr ?_)⟩
  intro i hi ht'
  obtain ⟨J,Γ',a,hh⟩ := hu.linked_panel hv i hi ht'
  rw [hh]
  obtain ⟨Q,N,D₀,H,hQ⟩ := hn hy.ge
  exact a.low p H.polar hQ (a.probe_zero p H) hy hx
end Iris71.Geo
end
end

/- IrisRulingGerm -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset _root_.Twice.Atlas71 Atlas71.Multi Filter
open scoped Classical
variable {σ L : Type} [Field L]
local notation "A" => MvPolynomial σ L
variable {x : σ → L} {P : Ideal (MvPolynomial σ L)} {g : MvPolynomial σ L} {t n : ℕ}
theorem center_prime (x : σ → L) : (thick x 1).IsPrime := by
  have he : thick x 1 = RingHom.ker (aeval x : A →ₐ[L] L) := by
    ext f;rw [thick_one,RingHom.mem_ker]
  rw [he]
  exact RingHom.ker_isPrime _
theorem point_chart (x : σ → L) :
    ChartAt (RingHom.id A) (around x).toRingHom (thick x 1) where
  cover f := ⟨f,1,by simp only [Represents,RingHom.id_apply,map_one,mul_one,thick_one];simp⟩
  atPoint f := by rw [thick_at_zero]; rfl
theorem point_chart_ideal (x : σ → L) (P : Ideal A) :
    chartIdeal (RingHom.id A) (around x).toRingHom P = P.map (around x) := by
  rw [chartIdeal,Ideal.comap_id]; rfl
theorem point_chart_center (x : σ → L) :
    (thick x 1).map (around x) = thick 0 1 := by
  rw [thick_at_zero]
  exact Ideal.map_comap_of_surjective (around x) (fun f => ⟨_,around_around x f⟩) _
theorem tangent_center_le :
    thick (0 : σ → L) 1 ≤ tangent (thick 0 1) := by
  rw [thick_at_zero,pow_one,idealOfVars]
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  intro n
  rw [homogeneousComponent_of_mem (show MvPolynomial.X i ∈ homogeneousSubmodule σ L 1 from isHomogeneous_X _ _)]
  split
  · exact Ideal.mem_sup_left (Ideal.subset_span ⟨i,rfl⟩)
  · exact Ideal.zero_mem _
variable [Finite σ]
def probe (x : σ → L) : JetTest σ L :=
  (point_chart x).test (center_prime x) 0 (by
    rw [point_chart_ideal,point_chart_center]
    exact (dim_anti tangent_center_le).trans ((point_dimension σ L).le.trans (Nat.zero_le _)))
theorem probe_order (h : g ∈ thick x t) : (probe x).order g t :=
  ⟨g,1,by simp only [Represents,RingHom.id_apply,map_one,mul_one,thick_one];simp,by rw [thick_at_zero];exact h⟩
theorem probe_mass (x : σ → L) (n : ℕ) (P : Ideal A) :
    (probe x).mass n P = cost (tangent (P.map (around x))) n := by
  rw [← point_chart_ideal];rfl
theorem probe_away (hx : x ∉ zeroLocus L P) : (probe x).mass n P = 0 := by
  apply JetTest.away
  intro he
  refine hx (fun g hg => ?_)
  exact thick_one.mp (show g ∈ thick x 1 from he hg)
variable [Infinite L]
theorem probe_lower (hp : P.IsPrime) (hd : dim P = n) (hx : x ∈ zeroLocus L P) :
    1 ≤ (probe x).mass n P := by
  have hm : P.map (around x) ≤ thick 0 1 := by
    rw [← point_chart_center x]
    exact Ideal.map_mono (fun g hg => thick_one.mpr (hx g hg))
  have hp' : (P.map (around x)).IsPrime := by
    refine Ideal.map_isPrime_of_surjective (fun f => ⟨_,around_around x f⟩) ?_
    intro f hf
    rw [(map_eq_zero_iff _ (around_injective x)).mp (RingHom.mem_ker.mp hf)]
    exact P.zero_mem
  have he : dim (tangent (P.map (around x))) = n := by
    apply le_antisymm
    · rw [← point_chart_ideal,← hd]
      exact (probe x).dimension P
    · rw [← hd,← shift_dim x P]
      exact tangent_dim_lower hp' hm
  have hq := affineDegree_pos (local_nz hm)
  rw [probe_mass,← he,cost_at_dim,← ordinary_deg]
  rw [← ordinary_deg] at hq
  unfold deg mixed at *
  exact_mod_cast Int.add_one_le_iff.mpr (show (0:ℤ) < _ by exact_mod_cast hq)
omit [Infinite L] in
theorem probe_origin_le :
    cost (tangent (thick (0 : σ → L) 1)) 0 ≤ 1 := by
  let J := thick (0 : σ → L) 1
  let I := tangent J
  have hI : dim I = 0 :=
    Nat.eq_zero_of_le_zero ((dim_anti tangent_center_le).trans (point_dimension σ L).le)
  have hf := natDegree_affineHilbertPolynomial_eq_zero_iff.mp hI
  have hs : Function.Surjective (Algebra.linearMap L (A ⧸ I)) := by
    intro y
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨aeval (0:σ → L) f,?_⟩
    change Ideal.Quotient.mk I (C _) = Ideal.Quotient.mk I f
    rw [←sub_eq_zero,←map_sub,Ideal.Quotient.eq_zero_iff_mem]
    apply tangent_center_le
    rw [thick_one,map_sub,aeval_C]; exact sub_self _
  have hm := LinearMap.finrank_le_finrank_of_surjective hs
  rw [Module.finrank_self] at hm
  change cost I 0 ≤ _
  rw [cost,affineHilbertPolynomial_eq_C_finrank,Polynomial.coeff_C_zero]
  simpa using (show (↑(Module.finrank L (A ⧸ I)):ℚ) ≤ 1 by exact_mod_cast hm)
omit [Infinite L] in
theorem probe_upper (hp : P.IsPrime) (hd : dim P = 0) : (probe x).mass 0 P ≤ 1 := by
  by_cases hx : x ∈ zeroLocus L P
  · have hm : P ≤ thick x 1 := fun g hg => thick_one.mpr (hx g hg)
    have he : P = thick x 1 := hm.eq_or_lt.resolve_right (fun h => by
      have hp₀ : (thick x 1).IsPrime := center_prime x
      have hz := dim_strict hp h hp₀.ne_top
      omega)
    rw [probe_mass,he,point_chart_center]
    exact probe_origin_le
  · rw [probe_away hx];exact zero_le_one
end Iris71.Geo.Ruling
end
end

/- IrisRulingScreen -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Polynomial Classical
open HillQuoinScreen71
def embed : Polynomial K →+* Ω :=
  (algebraMap BaseField Ω).comp ((algebraMap (Polynomial K1_14.L) BaseField).comp
    (Polynomial.mapRingHom (algebraMap K K1_14.L)))
theorem embed_injective : Function.Injective embed :=
  (algebraMap BaseField Ω).injective.comp ((IsFractionRing.injective _ _).comp
    (Polynomial.map_injective _ (algebraMap K K1_14.L).injective))
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d h : ℕ} {s z : K}
variable {σ : Type} {x : K → σ → Ω}
variable {B : MvPolynomial σ Ω} {G : ℕ → MvPolynomial σ Ω}
abbrev embedK : K →+* Ω := embed.comp Polynomial.C
def offset (i : I) : Ω := embedK (P1.node i) - embed Polynomial.X
theorem offset_inj : Function.Injective offset :=
  fun _ _ he ↦ P1.node.injective (embedK.injective (sub_left_inj.mp he))
theorem offset_ne (i : I) : offset i ≠ 0 :=
  sub_ne_zero.mpr (fun h ↦ Polynomial.X_ne_C _ (embed_injective h.symm))
def Reads (x : K → σ → Ω) (g : Decoders) (u : Finset K)
    (B : MvPolynomial σ Ω) (G : ℕ → MvPolynomial σ Ω) (d : ℕ) :=
  ∀ z ∈ u, ∀ l ≤ d, eval (x z) (G l) = eval (x z) B ^ l * embed (Polynomial.hasseDeriv l (g z))
theorem Reads.test (q : Reads x g u B G d) (hz : z ∈ u) (hd : (g z).natDegree ≤ d) (i : I) :
    eval (x z) (tests d offset (embedK ∘ r) B G i) =
      eval (x z) B ^ d * embedK (Polynomial.eval (P1.node i) (g z) - r i) := by
  have hh := congrArg embed (read_taylor (g z) (P1.node i) d hd)
  simp only [map_sum,map_mul,map_pow,map_sub] at hh
  rw [tests,map_sub,map_sum,map_mul,eval_C,map_pow,Function.comp_apply,map_sub,mul_sub]
  congr 1
  · change _ = _ * embed _
    rw [hh,Finset.mul_sum]
    refine sum_congr rfl fun l hl ↦ ?_
    have hj := Nat.le_of_lt_succ (mem_range.mp hl)
    rw [map_mul,eval_C,map_mul,map_pow,q z hz l hj,←mul_assoc _ _ (embed _)]
    let b := eval (x z) B
    have ht : b^(d-l)*b^l = b^d := by rw [←pow_add,Nat.sub_add_cancel hj]
    rw [ht]
    unfold offset embedK
    simp only [RingHom.comp_apply]
    ring
  · rw [mul_comm]
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {P : Ideal (MvPolynomial σ Ω)} {v : σ → ℕ}
theorem Reads.screen (hg : Geo.Packet g s t h) (hd : h ≤ 5433) (hs : u ⊆ t)
    (hc : Reads x g u B G 136504) (hb : ∀ z ∈ u, eval (x z) B ≠ 0)
    (hB : WeightCap v 2 B) (hG : ∀ l ≤ 136504, WeightCap v (10+l*2) (G l))
    (hon : ∀ q ∈ P, ∀ z ∈ u, eval (x z) q = 0)
    (i : σ) (hi : v i ≤ 10) (hv : ∀ y : K, MvPolynomial.X i - C (x y i) ∉ P)
    (W : Weights u x v P 262144) : W.total < 262444 := by
  by_contra! hw
  obtain ⟨r,U,V,F,a,H,hfull,hdeg,_⟩ := hg
  have hcap : 131071 + U.natDegree - a ≤ 136504 := by omega
  obtain ⟨y,hy⟩ := except_one71 H.toPacket hcap
  let c := u.filter fun z => z ≠ y
  have hu : c ⊆ u := filter_subset _ _
  have h : Koala73.HillQuoin71.Codes c univ (fun z => marks r (g z)) := by
    refine ⟨by rw [card_univ,IRSProfile.card_index],fun _ _ => subset_univ _,
      fun z hz => hfull _ (hs (hu hz)),fun z hz => hy z (hs (hu hz)) (mem_filter.mp hz).2,
      fun z hz z' hz' hne => pair_bound71 H.toPacket hcap (hs (hu hz)) (hs (hu hz')) hne⟩
  have hL (z : K) : WeightCap v 10 (MvPolynomial.X i - C (x z i)) :=
    ((WeightCap.var (w := v) _).mono hi).sub ((WeightCap.const _).mono (Nat.zero_le _))
  let D := W.trim hu
  have ht : 262433*(↑(1 : ℕ) : ℚ) ≤ D.total := by
    have hq := W.retain hu (by decide) (hv y) (hL y) (by
      intro z hz hu'
      have hzy : z = y := by
        by_contra hne
        exact hu' (mem_filter.mpr ⟨hz,hne⟩)
      rw [map_sub,eval_X,eval_C,hzy,sub_self])
    change W.total - ((↑(10 : ℕ) : ℚ)+1) ≤ D.total at hq
    norm_num at hq ⊢
    linarith only [hw,hq]
  have ha (z : K) (hz : z ∈ c) : 2000*D.m z ≤ D.total := by
    have he := D.atom (by decide) (hv z) (hL z) hz (by rw [map_sub,eval_X,eval_C,sub_self])
    norm_num at he ht
    linarith only [he,ht]
  refine D.contradiction_hill_quoin71 h (by decide) (by decide) (by decide) ht ha
    offset (embedK ∘ r) offset_inj (fun i _ => offset_ne i)
    (fun z hz => hb _ (hu hz)) (fun q hq z hz => hon _ hq _ (hu hz)) ?_ hB hG
  intro z hz i _
  rw [hc.test (hu hz) ((H.degree _ (hs (hu hz))).trans hcap),mul_eq_zero,
    map_eq_zero_iff _ embedK.injective,sub_eq_zero,marks,mem_filter]
  simp only [mem_univ,true_and,pow_ne_zero _ (hb _ (hu hz)),false_or]
end Iris71.Geo.Ruling
end
end

/- IrisRulingTariff -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
open HillQuoinScreen71
variable {g : Decoders} {t u : Finset K} {h : ℕ} {s z : K}
variable {σ : Type} {x : K → σ → Ω}
variable {B U : MvPolynomial σ Ω} {G : ℕ → MvPolynomial σ Ω}
variable {P : Ideal (MvPolynomial σ Ω)} {v : σ → ℕ} {μ : K → ℚ} {b : ℚ}
def Allowance (u : Finset K) (x : K → σ → Ω) (v : σ → ℕ) (P : Ideal (MvPolynomial σ Ω))
    (μ : K → ℚ) (b : ℚ) : Prop :=
  ∀ {f : MvPolynomial σ Ω} {n : ℕ}, f ∉ P → WeightCap v n f →
    ∀ t : K → ℕ, (∀ z ∈ u, t z ≤ 262144) → (∀ z ∈ u, f ∈ thick (x z) (t z)) →
      4 * (∑ z ∈ u, μ z*t z) ≤ (n : ℚ)*b
theorem Reads.tariff (hg : Geo.Packet g s t h) (hd : h ≤ 5433) (hs : u ⊆ t)
    (hc : Reads x g u B G 136504) (hb : ∀ z ∈ u, eval (x z) B ≠ 0)
    (hB : WeightCap v 2 B) (hG : ∀ l ≤ 136504, WeightCap v (10+l*2) (G l))
    (hon : ∀ q ∈ P, ∀ z ∈ u, eval (x z) q = 0)
    (i : σ) (hi : v i ≤ 10) (hv : ∀ y : K, MvPolynomial.X i - C (x y i) ∉ P)
    (hm : ∀ z ∈ u, 0 ≤ μ z) (hn : 0 ≤ b) (ha : Allowance u x v P μ b) :
    ∑ z ∈ u, μ z ≤ 65611*b := by
  by_contra! hl
  let M := ∑ z ∈ u, μ z
  have hM : 0 < M := (mul_nonneg (by norm_num) hn).trans_lt hl
  let W : Weights u x v P 262144 := {
    m := fun z => 262444/M * μ z
    pos := fun z hz => mul_nonneg (by positivity) (hm z hz)
    cut := by
      intro f n hf hc t ht ho
      simp only [mul_assoc,←Finset.mul_sum]
      rw [div_mul_eq_mul_div,div_le_iff₀ hM]
      have h₀ : 65611*b ≤ M := hl.le
      linarith only [mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℚ) n),ha hf hc t ht ho,hM]
    }
  have hl' := hc.screen hg hd hs hb hB hG hon i hi hv W
  apply (lt_irrefl (262444:ℚ))
  apply lt_of_eq_of_lt _ hl'
  change 262444 = ∑ z ∈ u, 262444/M*μ z
  rw [← Finset.mul_sum]
  exact (div_mul_cancel₀ _ hM.ne').symm
abbrev Sensors := Option Slots71
def ticket : Sensors → ℕ
  | none => 4
  | some i => width71 10 2 i
def inputs (U B : MvPolynomial σ Ω) (G : ℕ → MvPolynomial σ Ω) : Sensors → MvPolynomial σ Ω
  | none => U
  | some none => B
  | some (some i) => G i.val
theorem input_slot {l : ℕ} (hl : l ≤ 136504) :
    inputs U B G (some (slot71 l)) = G l := by
  simp only [slot71,inputs,min_eq_left hl]
theorem Reads.recover (hg : Geo.Packet g s t h) (hd : h ≤ 5433) (hs : u ⊆ t)
    (hc : Reads x g u B G 136504) (hb : ∀ z ∈ u, eval (x z) B ≠ 0)
    (hon : ∀ z ∈ u, x z ∈ zeroLocus Ω P) (hv : ∀ y : Ω, U - C y ∉ P)
    (hm : ∀ z ∈ u, 0 ≤ μ z) (hn : 0 ≤ b)
    (ha : Allowance u (fun z i => eval (x z) (inputs U B G i)) ticket
      (P.comap (aeval (R:=Ω) (inputs U B G))) μ b) :
    ∑ z ∈ u, μ z ≤ 65611*b := by
  refine Reads.tariff (B := MvPolynomial.X (some none)) (G := fun l => MvPolynomial.X (some (slot71 l)))
    hg hd hs ?_ ?_ (WeightCap.var (w := ticket) (some none))
    (fun l _ => (WeightCap.var (w := ticket) _).mono (price_slot71 10 2 l)) ?_
    none (by decide) ?_ hm hn ha
  · intro z hz l hl
    simp only [eval_X,input_slot hl]
    exact hc z hz _ hl
  · intro z hz
    rw [eval_X]
    exact hb z hz
  · intro f hf z hz
    rw [← mapped_eval (F := inputs U B G) (x := x z) (fun _ => rfl),←aeval_eq_eval]
    exact hon z hz _ hf
  · intro z he
    rw [Ideal.mem_comap,map_sub,aeval_X,aeval_C] at he
    exact hv _ he
end Iris71.Geo.Ruling
end
end

/- IrisRulingMoment -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset _root_.Twice.Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {σ : Type} [Finite σ]
local notation "A" => MvPolynomial σ Ω
variable {x : K → σ → Ω} {P J : Ideal (MvPolynomial σ Ω)}
variable {t n d : ℕ} {g : MvPolynomial σ Ω} {b : ℚ} {u : Finset K}
variable {D : Submodule Ω (MvPolynomial σ Ω)}
variable {l : List (Submodule Ω (MvPolynomial σ Ω))}
def mass (x : K → σ → Ω) (u : Finset K) (n : ℕ) (P : Ideal A) : ℚ :=
  ∑ z ∈ u, (probe (x z)).mass n P
theorem mass_zero (hp : P.IsPrime) (hd : dim P = 0) (hi : Set.InjOn x ↑u) :
    mass x u 0 P ≤ mixed P [] := by
  have hn : 1 ≤ mixed P [] := by
    have hh := affineDegree_pos hp.ne_top
    rw [←ordinary_deg,deg,hd,List.replicate_zero,mixed] at hh
    unfold mixed
    exact_mod_cast Int.add_one_le_iff.mpr (show (0:ℤ) < _ by exact_mod_cast hh)
  apply le_trans _ hn
  by_cases he : ∃ z ∈ u, x z ∈ zeroLocus Ω P
  · obtain ⟨z,hz,h⟩ := he
    rw [mass,Finset.sum_eq_single_of_mem z hz]
    · exact probe_upper hp hd
    intro y hy hyz
    apply probe_away
    intro h'
    have hl : P ≤ thick (x z) 1 := fun f hf => thick_one.mpr (h f hf)
    have ha : P = thick (x z) 1 := hl.eq_or_lt.resolve_right fun he =>
      (show ¬ dim (thick (x z) 1) < dim P by omega)
        (dim_strict hp he (center_prime _).ne_top)
    apply hyz
    apply hi hy hz
    ext i
    have hu : MvPolynomial.X i - C (x z i) ∈ P := by
      rw [ha,thick_one,map_sub,aeval_X,aeval_C];exact sub_self _
    have hm := h' _ hu
    rw [map_sub,aeval_X,aeval_C] at hm
    exact sub_eq_zero.mp hm
  · push Not at he
    unfold mass
    rw [Finset.sum_eq_zero (fun z hz => probe_away (he z hz))]
    exact zero_le_one
theorem mass_charge (hp : P.IsPrime) (hd : dim P = n+1)
    (hl : ProperList l) (hlen : l.length = n) (hD : Good D)
    (hg : g ∉ P) (hQ : g ∈ D^d)
    (ha : ∀ J : Ideal A, J.IsPrime → P ≤ J → dim J = n →
      mass x u n J ≤ b * mixed J l) (hb : 0 ≤ b)
    (τ : K → ℕ) (hτ : ∀ z ∈ u, g ∈ thick (x z) (τ z)) :
    ∑ z ∈ u, (probe (x z)).mass (n+1) P * τ z ≤ (d : ℚ)*(b * mixed P (D::l)) := by
  obtain ⟨L,H⟩ := proper_cut hp hg hd
  have hh : ∑ z ∈ u, (L.map ((probe (x z)).mass n)).sum ≤
      b * (L.map (fun J => mixed J l)).sum := by
    have hj : ∀ J ∈ L, J.IsPrime ∧ P ≤ J ∧ dim J = n :=
      fun J h => ⟨(H.has J h).1,(H.has J h).2.1,(H.has J h).2.2.2⟩
    clear H
    induction L with
    | nil => simp
    | cons J L ih =>
      obtain ⟨hp',hle,hj'⟩ := hj J (List.mem_cons_self ..)
      simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,mul_add]
      exact add_le_add (ha J hp' hle hj') (ih (fun _ h => hj _ (List.mem_cons_of_mem _ h)))
  have hh' := H.globals _ _ hl hlen (hD.pow d) hQ
  rw [mixed_pow hl (by omega) hD] at hh'
  rw [mul_left_comm]
  refine le_trans ?_ (hh.trans (mul_le_mul_of_nonneg_left hh' hb))
  refine Finset.sum_le_sum fun z hz => ?_
  rw [mul_comm]
  exact H.germs _ _ (probe_order (hτ z hz))
end Iris71.Geo.Ruling
end
end

/- IrisRulingLadder -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset _root_.Twice.Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {σ : Type} [Finite σ]
local notation "A" => MvPolynomial σ Ω
variable {x : K → σ → Ω} {P J : Ideal (MvPolynomial σ Ω)}
variable {n h : ℕ} {B : MvPolynomial σ Ω} {G : ℕ → MvPolynomial σ Ω} {t u : Finset K}
variable {D : Submodule Ω (MvPolynomial σ Ω)} {s : K} {g : Decoders}
def Fits (D : Submodule Ω A) (U B : A) (G : ℕ → A) : Prop :=
  ∀ {f : MvPolynomial Sensors Ω} {k : ℕ}, WeightCap ticket k f →
    (aeval (R:=Ω) (inputs U B G) f)^4 ∈ D^k
structure Ladder (P : Ideal A) (D : Submodule Ω A) (B : A) (G : ℕ → A) : Prop where
  good : Good D
  moves : ∀ J : Ideal A, J.IsPrime → P ≤ J → 0 < dim J →
    ∃ U : A, (∀ y : Ω, U - C y ∉ J) ∧ Fits D U B G
theorem thick_four {f : A} {y : σ → Ω} (h : f ∈ thick y n) : f^4 ∈ thick y (4*n) := by
  rw [thick_eq_pow,mul_comm,pow_mul,←thick_eq_pow]
  exact Ideal.pow_mem_pow h _
theorem Ladder.mass_bound (q : Ladder P D B G)
    (hg : Geo.Packet g s t h) (hd : h ≤ 5433) (hs : u ⊆ t)
    (hc : Reads x g u B G 136504) (hb : ∀ z ∈ u, eval (x z) B ≠ 0)
    (hi : Set.InjOn x ↑u) (hp : J.IsPrime) (hle : P ≤ J) (hdim : dim J = n) :
    mass x u n J ≤ 65611^n * mixed J (List.replicate n D) := by
  induction n generalizing J u with
  | zero =>
    rw [pow_zero,one_mul,List.replicate_zero]
    exact mass_zero hp hdim hi
  | succ n ih =>
    obtain ⟨U,hv,hfit⟩ := q.moves J hp hle (by omega)
    let m z := (probe (x z)).mass (n+1) J
    let v := u.filter (fun z => x z ∈ zeroLocus Ω J)
    have hu : v ⊆ u := filter_subset _ _
    have hon : ∀ z ∈ v, x z ∈ zeroLocus Ω J := fun _ hz => (mem_filter.mp hz).2
    have he : mass x u (n+1) J = ∑ z ∈ v, m z := by
      symm
      refine Finset.sum_subset hu ?_
      intro z hz hn
      exact probe_away (fun h => hn (mem_filter.mpr ⟨hz,h⟩))
    have hm : ∀ z ∈ v, 0 ≤ m z := fun _ _ => JetTest.nonneg _ hdim.le
    have hl : ProperList (List.replicate n D) := ProperList.replicate q.good n
    have hpos : 0 ≤ 65611^n * mixed J (D :: List.replicate n D) :=
      mul_nonneg (by positivity) (mixed_nonneg (hl.cons q.good) (by simp [hdim]))
    have hc' : Reads x g v B G 136504 := fun z hz => hc z (hu hz)
    rw [he,List.replicate_succ,pow_succ',mul_assoc]
    refine hc'.recover hg hd (hu.trans hs) (fun z hz => hb z (hu hz)) hon hv hm hpos ?_
    intro f k hf hf' τ _ hτ
    let a := aeval (R:=Ω) (inputs U B G) f
    have ha : a ∉ J := hf
    have ha' : a^4 ∉ J := fun h => ha (hp.mem_of_pow_mem 4 h)
    have hτ' : ∀ z ∈ v, a^4 ∈ thick (x z) (4*τ z) :=
      fun z hz => thick_four (mapped_thick (F:=inputs U B G) (fun _ => rfl) (hτ z hz))
    have H := mass_charge hp hdim hl (List.length_replicate ..) q.good ha' (hfit hf')
      (fun J' hp' hj' hd' => ih (u:=v) (J:=J') (hu.trans hs) hc'
        (fun z hz => hb z (hu hz)) (hi.mono hu) hp' (hle.trans hj') hd')
      (by positivity) (fun z => 4*τ z) hτ'
    refine le_trans (le_of_eq ?_) H
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by dsimp [m];push_cast;ring
theorem Ladder.total (q : Ladder P D B G)
    (hg : Geo.Packet g s t h) (hd : h ≤ 5433) (hs : u ⊆ t)
    (hc : Reads x g u B G 136504) (hb : ∀ z ∈ u, eval (x z) B ≠ 0)
    (hi : Set.InjOn x ↑u) (hp : J.IsPrime) (hle : P ≤ J) (hdim : dim J = n)
    (hon : ∀ z ∈ u, x z ∈ zeroLocus Ω J) :
    (u.card:ℚ) ≤ 65611^n * mixed J (List.replicate n D) := by
  refine le_trans ?_ (q.mass_bound hg hd hs hc hb hi hp hle hdim)
  calc
    (u.card:ℚ) = ∑ _z ∈ u, (1:ℚ) := by simp
    _ ≤ mass x u n J := Finset.sum_le_sum (fun z hz => probe_lower hp hdim (hon z hz))
end Iris71.Geo.Ruling
end
end

/- IrisRulingTile -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset _root_.Twice.Atlas71 Atlas71.Multi
open scoped Classical
variable {σ ι α : Type}
local notation "A" => MvPolynomial σ Ω
variable {P : Ideal (MvPolynomial σ Ω)} {B U f q : MvPolynomial σ Ω}
variable {G : ℕ → MvPolynomial σ Ω} {c : Ω} {d w i j k : ℕ}
variable {a : ι → ℕ} {E : (Fin 3 ⊕ ι) ≃ σ}
def tile (E : (Fin 3 ⊕ ι) ≃ σ) (d w : ℕ) (a : ι → ℕ) (n : ℕ) : Submodule Ω A :=
  boxSpace E Ω (n*d) (n*w) (fun i => n*a i)
theorem tile_le (h : i ≤ j) : tile E d w a i ≤ tile E d w a j :=
  box_incl E (Nat.mul_le_mul_right _ h) (Nat.mul_le_mul_right _ h) (fun _ => Nat.mul_le_mul_right _ h)
theorem tile_mul (hf : f ∈ tile E d w a i) (hq : q ∈ tile E d w a j) :
    f*q ∈ tile E d w a (i+j) := by
  simp only [tile,add_mul]
  exact box_mul E hf hq
theorem tile_pow (hf : f ∈ tile E d w a i) (j : ℕ) : f^j ∈ tile E d w a (j*i) := by
  induction j with
  | zero => rw [pow_zero];exact box_one _
  | succ j ih => rw [pow_succ,Nat.succ_mul];exact tile_mul ih hf
theorem tile_prod {F : α → A} {b : α → ℕ} (S : Finset α) (hf : ∀ t, F t ∈ tile E d w a (b t)) :
    ∏ t ∈ S, F t ∈ tile E d w a (∑ t ∈ S, b t) := by
  induction S using Finset.induction_on with
  | empty => rw [prod_empty];exact box_one _
  | @insert t S ht ih => rw [prod_insert ht,sum_insert ht];exact tile_mul (hf t) ih
theorem tile_subst [Fintype α] {F : α → A} {b v : α → ℕ}
    (h : ∀ t, v t = 2*b t) (hf : ∀ t, F t ∈ tile E d w a (b t))
    {p : MvPolynomial α Ω} (hp : WeightCap v (2*k) p) :
    aeval (R:=Ω) F p ∈ tile E d w a k := by
  rw [as_sum p,map_sum]
  apply Submodule.sum_mem
  intro m hm
  have hv := hp m hm
  have he : Finsupp.weight v m = 2*(∑ i, m i*b i) := by
    rw [Finsupp.weight_eq_sum,mul_sum]
    exact sum_congr rfl fun i _ => by rw [h,smul_eq_mul];ring
  rw [he] at hv
  rw [aeval_monomial,Finsupp.prod_fintype _ _ (by simp),←Algebra.smul_def]
  apply Submodule.smul_mem
  exact tile_le (Nat.le_of_mul_le_mul_left hv (by decide))
    (tile_prod univ (fun i => tile_pow (hf i) _))
def spanCost : Sensors → ℕ
  | none => 2
  | some none => 1
  | some (some i) => 5+i.val
theorem ticket_eq (i : Sensors) : ticket i = 2*spanCost i := by
  rcases i with _|(_|i)
  · rfl
  · rfl
  · simp only [ticket,Koala73.Slices.Orbit.HillQuoinScreen71.width71,spanCost];omega
variable [Fintype σ]
theorem fits_box (hw : w ≤ d) (hU : U ∈ tile E d w a 2)
    (hB : B ∈ tile E d w a 1) (hG : ∀ l ≤ 136504, G l ∈ tile E d w a (5+l)) :
    Fits (tile E d w a 2) U B G := by
  have hh : ∀ i, inputs U B G i ∈ tile E d w a (spanCost i) := by
    rintro (_|(_|i))
    · exact hU
    · exact hB
    · exact hG i.val (Nat.le_of_lt_succ i.isLt)
  intro f k hf
  have hs := tile_subst ticket_eq hh (hf.pow 2)
  rw [map_pow] at hs
  have ht := tile_mul hs hs
  rw [← pow_add] at ht
  rw [tile,box_power_eq E (Nat.mul_le_mul_left 2 hw)]
  simp only [tile,add_mul] at ht
  simpa only [←Nat.two_mul,←mul_assoc,mul_comm k 2] using ht
end Iris71.Geo.Ruling
end
end

/- IrisRulingBox -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset _root_.Twice.Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {σ ι : Type} [Fintype σ] [Fintype ι]
local notation "A" => MvPolynomial σ Ω
variable {P J : Ideal (MvPolynomial σ Ω)} {B U : MvPolynomial σ Ω}
variable {G : ℕ → MvPolynomial σ Ω} {d w n h : ℕ}
variable {a : ι → ℕ} {E : (Fin 3 ⊕ ι) ≃ σ}
variable {x : K → σ → Ω} {t u : Finset K} {s : K} {g : Decoders}
def Coverage (P : Ideal A) (E : (Fin 3 ⊕ ι) ≃ σ) (d w : ℕ) (a : ι → ℕ) : Prop :=
  ∀ i : σ, MvPolynomial.X i ∈ tile E d w a 2 ∨ ∃ c : Ω, MvPolynomial.X i - C c ∈ P
theorem Coverage.ladder (q : Coverage P E d w a) (hw : w ≤ d)
    (hB : B ∈ tile E d w a 1) (hG : ∀ l ≤ 136504, G l ∈ tile E d w a (5+l)) :
    Ladder P (tile E d w a 2) B G := by
  refine ⟨box_good ..,?_⟩
  intro J hp hj hd
  by_contra! h'
  have h : ∀ i : σ, ∃ c : Ω, MvPolynomial.X i - C c ∈ J := by
    intro i
    rcases q i with h|⟨c,hc⟩
    · by_contra! hn
      exact h' _ hn (fits_box hw h hB hG)
    · exact ⟨c,hj hc⟩
  choose b hb using h
  have hf : zeroLocus Ω J ⊆ {b} := by
    intro y hy
    apply Set.mem_singleton_iff.mpr
    ext i
    have hu := hy _ (hb i)
    rw [map_sub,aeval_X,aeval_C] at hu
    exact sub_eq_zero.mp hu
  exact hd.ne' ((finite_zeroLocus_iff_natDegree_affineHilbertPolynomial_eq_zero J).mp
    ((Set.finite_singleton _).subset hf))
theorem Coverage.price (q : Coverage P E d w a) (hw : w ≤ d)
    (hB : B ∈ tile E d w a 1) (hG : ∀ l ≤ 136504, G l ∈ tile E d w a (5+l))
    (hg : Geo.Packet g s t h) (hd : h ≤ 5433) (hs : u ⊆ t)
    (hc : Reads x g u B G 136504) (hb : ∀ z ∈ u, eval (x z) B ≠ 0)
    (hi : Set.InjOn x ↑u) (hp : J.IsPrime) (hle : P ≤ J) (hdim : dim J = n)
    (hon : ∀ z ∈ u, x z ∈ zeroLocus Ω J) :
    (u.card:ℚ) ≤ 65611^n * mixed J (List.replicate n (tile E d w a 2)) :=
  (q.ladder hw hB hG).total hg hd hs hc hb hi hp hle hdim hon
theorem Coverage.of_coordinates (hw : 1 ≤ w) (hd : 1 ≤ d)
    (ha : ∀ i, 0 < a i ∨ ∃ c : Ω, MvPolynomial.X (seedSlot E i) - C c ∈ P) :
    Coverage P E d w a := by
  intro i
  obtain ⟨i,rfl⟩ := E.surjective i
  rcases i with i|i
  · left
    rw [tile,boxSpace,mem_restrictSupport_iff]
    intro m hm
    rw [support_X,Finset.mem_coe,Finset.mem_singleton] at hm
    subst m
    simp only [box,Set.mem_setOf_eq,xSlot,seedSlot,Finsupp.single_apply,E.injective.eq_iff,
      Sum.inl.injEq,reduceCtorEq,ite_false]
    fin_cases i <;> norm_num <;> omega
  · rcases ha i with h|h
    case inr => exact Or.inr h
    left
    rw [tile,boxSpace,mem_restrictSupport_iff]
    intro m hm
    rw [support_X,Finset.mem_coe,Finset.mem_singleton] at hm
    subst m
    simp only [box,Set.mem_setOf_eq,xSlot,seedSlot,Finsupp.single_apply,E.injective.eq_iff,
      Sum.inr.injEq,reduceCtorEq,ite_false]
    refine ⟨by omega,by omega,?_⟩
    intro j
    split_ifs with h'
    · subst j;omega
    · omega
end Iris71.Geo.Ruling
end
end

/- IrisRulingMotor -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
structure Motor where
  B : Raw
  force : Raw
  loss : Raw
namespace Motor
def turn (M : Motor) (f : Raw) : Raw := M.B * move f - M.force * pderiv 2 f
def num (M : Motor) : ℕ → Raw
  | 0 => v 0
  | i+1 => C (↑(i+1:ℕ):BaseField)⁻¹ *
      (M.turn (M.num i) - (i:Raw)*M.loss*M.num i)
def Regular (M : Motor) := M.turn M.B = M.B*M.loss
def Exact (M : Motor) (x : Fin 5 → BaseField) :=
  ∀ f, eval x (M.turn f) = eval x M.B*dX (eval x f)
variable (M : Motor) {i : ℕ} {f : Raw} {y : Polynomial L} {c : L} {n : ℕ}
theorem turn_mul (f g : Raw) : M.turn (f*g) = M.turn f*g + f*M.turn g := by
  simp only [turn,move_mul,Derivation.leibniz,smul_eq_mul]
  ring
theorem turn_sub (f g : Raw) : M.turn (f-g) = M.turn f-M.turn g := by
  simp only [turn,move,drift,Flow.slope,pderivX_sub,map_sub]
  ring
theorem turn_pow (f : Raw) (i : ℕ) :
    M.turn (f^i) = (i:Raw) * f^(i-1) * M.turn f := by
  induction i with
  | zero =>
    have hh := M.turn_mul 1 1
    simp only [one_mul,mul_one] at hh
    rw [pow_zero,show M.turn 1 = 0 from by linear_combination -hh]
    norm_num
  | succ i ih =>
    rw [pow_succ,M.turn_mul,ih]
    cases i with
    | zero => simp
    | succ j =>
      simp only [Nat.add_sub_cancel,Nat.cast_succ]
      rw [pow_succ f j]
      ring
theorem turn_coords
    (he : eval (coords y c n) M.force + eval (coords y c n) M.B * dX (coords y c n 2) = 0) :
    M.Exact (coords y c n) := by
  intro f
  rw [turn,map_sub,map_mul,map_mul,dX_eval,Fin.sum_univ_succ,Fin.sum_univ_four]
  change _ = _ * (_ + (eval (coords y c n) (pderiv 0 f)*dX (coords y c n 0) +
    (eval (coords y c n) (pderiv 1 f)*dX (coords y c n 1) +
     eval (coords y c n) (pderiv 2 f)*dX (coords y c n 2) +
     eval (coords y c n) (pderiv 3 f)*dX (coords y c n 3) +
     eval (coords y c n) (pderiv 4 f)*dX (coords y c n 4))))
  rw [phys0,phys1,phys3,phys4]
  simp only [move,Flow.slope,drift,map_add,map_mul,map_ofNat,eval_X]
  linear_combination -eval (coords y c n) (pderiv 2 f)*he
theorem hasse_step (i : ℕ) (y : Polynomial L) :
    dX (ι (Polynomial.hasseDeriv i y)) = (↑(i+1:ℕ) : BaseField)*ι (Polynomial.hasseDeriv (i+1) y) := by
  have hh := DFunLike.congr_fun (Polynomial.hasseDeriv_comp (R:=L) 1 i) y
  rw [LinearMap.comp_apply,Polynomial.hasseDeriv_one,LinearMap.smul_apply,Nat.choose_one_right,
    add_comm 1 i,nsmul_eq_mul] at hh
  rw [dX_algebraMap,hh,map_mul,map_natCast]
theorem succ_ne (h : i+1 ≤ 136504) : (↑(i+1:ℕ):BaseField) ≠ 0 := by
  have hn := nat_ne (n:=i+1) (by omega) (h.trans_lt (by decide))
  intro he
  apply hn
  rw [←map_natCast (algebraMap BaseField Ω),he,map_zero]
theorem correct {x : Fin 5 → BaseField} (hx : x 0 = ι y) (hM : M.Regular)
    (he : M.Exact x) (hb : eval x M.B ≠ 0) (hi : i ≤ 136504) :
    eval x (M.num i) = eval x M.B ^ i * ι (Polynomial.hasseDeriv i y) := by
  have hL : eval x M.loss = dX (eval x M.B) := by
    apply mul_left_cancel₀ hb
    rw [←map_mul,←show M.turn M.B = _ from hM,he]
  induction i with
  | zero => rw [num,eval_X,hx,pow_zero,one_mul,Polynomial.hasseDeriv_zero];rfl
  | succ i ih =>
    rw [num,map_mul,eval_C,map_sub,he,map_mul,map_mul,map_natCast,hL,ih (by omega),
      dX_mul,dX_pow,hasse_step]
    apply mul_left_cancel₀ (succ_ne hi)
    rw [←mul_assoc,mul_inv_cancel₀ (succ_ne hi),one_mul]
    cases i with
    | zero => simp
    | succ i =>
      simp only [Nat.add_sub_cancel,Nat.cast_succ,pow_succ]
      ring
end Motor
end Iris71.Geo.Ruling
end
end

/- IrisRulingImplicit -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
def implicitMotor (H : Raw) : Motor := {
  B := (pderiv 2 H)^2
  force := pderiv 2 H * move H
  loss := 2*(pderiv 2 H * move (pderiv 2 H) - move H * pderiv 2 (pderiv 2 H)) }
def activeMotor (H : Raw) : Motor := {
  B := Flow.slope H
  force := move (move H)
  loss := move (Flow.slope H) }
variable {H : Raw} {g : Decoders} {y : Polynomial L} {c : L} {n : ℕ} {s z : K} {Γ : Finset K}
theorem implicit_regular (H : Raw) : (implicitMotor H).Regular := by
  simp only [Motor.Regular,Motor.turn,implicitMotor,sq,move_mul,Derivation.leibniz,smul_eq_mul]
  ring
theorem active_regular (h : degreeOf 2 H = 0) : (activeMotor H).Regular := by
  have he : pderiv 2 (pderiv 1 H) = 0 :=
    pderiv_eq_zero_of_notMem_vars (fun hm => mem_vars_iff_degreeOf_ne_zero.mp hm
      (Nat.eq_zero_of_le_zero ((Atlas71.Multi.deriv_degree _ _ H).trans h.le)))
  simp only [Motor.Regular,Motor.turn,activeMotor,Flow.slope,two_mul,map_add,he]
  ring
theorem move_total (H : Raw) :
    eval (coords y c n) (move H) + eval (coords y c n) (pderiv 2 H)*dX (coords y c n 2) =
    dX (eval (coords y c n) H) := by
  rw [dX_eval,Fin.sum_univ_succ,Fin.sum_univ_four]
  change _ = _ + (eval (coords y c n) (pderiv 0 H)*dX (coords y c n 0) +
    (eval (coords y c n) (pderiv 1 H)*dX (coords y c n 1) +
     eval (coords y c n) (pderiv 2 H)*dX (coords y c n 2) +
     eval (coords y c n) (pderiv 3 H)*dX (coords y c n 3) +
     eval (coords y c n) (pderiv 4 H)*dX (coords y c n 4)))
  rw [phys0,phys1,phys3,phys4]
  simp only [move,Flow.slope,drift,map_add,map_mul,map_ofNat,eval_X]
  ring
theorem implicit_exact (hz : eval (coords y c n) H = 0) :
    (implicitMotor H).Exact (coords y c n) := by
  apply Motor.turn_coords
  have he := move_total (y:=y) (c:=c) (n:=n) H
  rw [hz,dX_zero] at he
  simp only [implicitMotor,map_mul,map_pow]
  linear_combination eval (coords y c n) (pderiv 2 H)*he
theorem active_slope (hw : degreeOf 2 H = 0) : pderiv 2 (move H) = Flow.slope H := by
  have hm : degreeOf 2 (pderivX H) = 0 := Nat.eq_zero_of_le_zero
    (degreeOf_le_iff.mpr fun _ h => degreeOf_le_iff.mp hw.le _ (support_pderivX_subset H h))
  have ha (F : Raw) (hf : degreeOf 2 F = 0) : pderiv 2 F = 0 :=
    pderiv_eq_zero_of_notMem_vars (fun h => mem_vars_iff_degreeOf_ne_zero.mp h hf)
  have h₁ (i : Fin 5) : pderiv 2 (pderiv i H) = 0 :=
    ha _ (Nat.eq_zero_of_le_zero ((Atlas71.Multi.deriv_degree _ _ H).trans hw.le))
  simp only [move,drift,Flow.slope,two_mul,map_add,ha _ hm,Derivation.leibniz,smul_eq_mul,h₁,
    pderiv_X_self,pderiv_X_of_ne (by decide : (1:Fin 5) ≠ 2)]
  ring
theorem active_exact (hw : degreeOf 2 H = 0) (hz : eval (coords y c n) H = 0) :
    (activeMotor H).Exact (coords y c n) := by
  apply Motor.turn_coords
  have he := move_total (y:=y) (c:=c) (n:=n) (move H)
  rw [coords_eval H hw,hz,dX_zero,dX_zero,active_slope hw] at he
  exact he
theorem Motor.sample (M : Motor) (hm : M.Regular)
    (he : M.Exact (physicalPoint g s z))
    (hb : eval (point g s z) (includeRaw M.B) ≠ 0) {i : ℕ} (hi : i ≤ 136504) :
    eval (point g s z) (includeRaw (M.num i)) = eval (point g s z) (includeRaw M.B) ^ i *
      embed (Polynomial.hasseDeriv i (g z)) := by
  rw [←aeval_eq_eval,raw_eval] at hb
  rw [←aeval_eq_eval,raw_eval,raw_eval]
  have hn : eval (physicalPoint g s z) M.B ≠ 0 := fun h => hb (by rw [h,map_zero])
  rw [M.correct (y:=liftPoly (g z)) rfl hm he hn hi,map_mul,map_pow,
    liftPoly,Polynomial.hasseDeriv_map]
  rfl
theorem implicit_reads (hz : ∀ z ∈ Γ, aeval (point g s z) (includeRaw H) = 0)
    (hb : ∀ z ∈ Γ, eval (point g s z) (includeRaw (implicitMotor H).B) ≠ 0) :
    Reads (point g s) g Γ (includeRaw (implicitMotor H).B)
      (fun i => includeRaw ((implicitMotor H).num i)) 136504 := by
  intro z hm i hi
  refine Motor.sample _ (implicit_regular _) ?_ (hb z hm) hi
  apply implicit_exact (y:=liftPoly (g z)) (c:=algebraMap K L (z-s)) (n:=p7000)
  have he := hz z hm
  rw [raw_eval,map_eq_zero_iff _ (algebraMap BaseField Ω).injective] at he
  exact he
end Iris71.Geo.Ruling
end
end

/- IrisRulingRates -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Flow _root_.Twice.Atlas71
open Atlas71.Multi (support_partial)
local notation "v" => MvPolynomial.X
variable {F G H : Raw} {d w m n : ℕ} {a b : Fin 2 → ℕ}
def Bound (F : Raw) (d w : ℕ) (a : Fin 2 → ℕ) : Prop :=
  F ∈ boxSpace slots BaseField d w a
theorem bound_iff : Bound F d w a ↔
    ∀ e ∈ F.support, e 0+e 1+e 2 ≤ d ∧ e 1+2*e 2 ≤ w ∧ e 3 ≤ a 0 ∧ e 4 ≤ a 1 := by
  rw [Bound,boxSpace,mem_restrictSupport_iff]
  constructor
  · exact fun h _ he => ⟨(h he).1,(h he).2.1,(h he).2.2 0,(h he).2.2 1⟩
  intro h e he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h e he
  exact ⟨h₁,h₂,fun i => by fin_cases i <;> first | exact h₃ | exact h₄⟩
theorem bound_raw : Bound F d w a ↔ includeRaw F ∈ boxSpace slots Ω d w a := by
  rw [Bound,boxSpace,boxSpace,mem_restrictSupport_iff,mem_restrictSupport_iff,raw_support]
theorem Bound.mono (h : Bound F d w a) (hd : d ≤ m) (hw : w ≤ n) (ha : ∀ i, a i ≤ b i) :
    Bound F m n b := box_incl slots hd hw ha h
theorem Bound.mono_idx (h : Bound F d w a) (hw : w ≤ n) : Bound F d n a :=
  h.mono le_rfl hw (fun _ => le_rfl)
theorem Bound.mul (h : Bound F d w a) (h' : Bound G m n b) :
    Bound (F*G) (d+m) (w+n) (fun i => a i + b i) := box_mul slots h h'
theorem Bound.add (h : Bound F d w a) (h' : Bound G d w a) :
    Bound (F+G) d w a := (boxSpace ..).add_mem h h'
theorem Bound.sub (h : Bound F d w a) (h' : Bound G d w a) :
    Bound (F-G) d w a := (boxSpace ..).sub_mem h h'
theorem Bound.const_mul (h : Bound F d w a) (c : BaseField) :
    Bound (C c*F) d w a := by
  rw [←smul_eq_C_mul];exact (boxSpace ..).smul_mem _ h
theorem Bound.nat_mul (h : Bound F d w a) (k : ℕ) : Bound ((k:Raw)*F) d w a := by
  simpa using h.const_mul k
theorem Bound.two_mul (h : Bound F d w a) : Bound (2*F) d w a := by
  rw [_root_.two_mul];exact h.add h
theorem Bound.third (h : Bound F d w a) : Bound (pderiv 2 F) d (w-2) a := by
  apply bound_iff.mpr
  intro e he
  have hh := bound_iff.mp h _ (support_partial he)
  simp at hh
  omega
theorem Bound.second (h : Bound F d w a) : Bound (pderiv 1 F) d (w-1) a := by
  apply bound_iff.mpr
  intro e he
  have hh := bound_iff.mp h _ (support_partial he)
  simp at hh
  omega
theorem Bound.hop (h : Bound F d w a) (i j : Fin 5)
    (hc : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)) : Bound (v j * pderiv i F) d (w+1) a := by
  apply bound_iff.mpr
  intro e he
  rw [support_X_mul] at he
  obtain ⟨m,hm,rfl⟩ := Finset.mem_map.mp he
  have hh := bound_iff.mp h _ (support_partial hm)
  change (Finsupp.single j (1:ℕ)+m) 0 + (Finsupp.single j (1:ℕ)+m) 1 +
    (Finsupp.single j (1:ℕ)+m) 2 ≤ d ∧ (Finsupp.single j (1:ℕ)+m) 1 +
    2*(Finsupp.single j (1:ℕ)+m) 2 ≤ w+1 ∧ (Finsupp.single j (1:ℕ)+m) 3 ≤ a 0 ∧
    (Finsupp.single j (1:ℕ)+m) 4 ≤ a 1
  rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp at hh ⊢ <;> omega
theorem Bound.move (h : Bound F d w a) : Bound (Flow.move F) d (w+1) a := by
  have he : Bound (pderivX F) d w a :=
    bound_iff.mpr fun _ he => bound_iff.mp h _ (support_pderivX_subset F he)
  rw [Flow.move,drift,Flow.slope,mul_left_comm (v 2) 2]
  exact ((he.mono_idx (Nat.le_succ _)).add (h.hop _ _ (.inl ⟨rfl,rfl⟩))).add
    (h.hop _ _ (.inr ⟨rfl,rfl⟩)).two_mul
end Iris71.Geo.Ruling
end
end
end Twice
