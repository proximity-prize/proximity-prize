-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Sky108

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzTinyLineLaw -/
section
noncomputable section
namespace Quartz71
open MvPolynomial
open scoped Classical
def OnLine (H : Law) {T : Type} [Field T] (ρ : Law →+* T) : Prop :=
  ∃ c b : T, ρ (MvPolynomial.X 1) = c * ρ (MvPolynomial.X 0) + b ∧
    ∀ u : T, eval₂Hom (ρ.comp MvPolynomial.C) ![u, c*u+b, ρ (MvPolynomial.X 2), ρ (MvPolynomial.X 3)] H = 0
def LineLaw : Prop :=
  ∀ {H : Law}, Irreducible H → jetDegree H = 5 → degreeOf 1 H = 3 →
    degreeOf 2 H ≤ 11000 →
    ∃ R : Law, ¬H ∣ R ∧ degreeOf 1 R ≤ 20 ∧ degreeOf 2 R ≤ 1000000 ∧
      ∀ {T : Type} [Field T] (ρ : Law →+* T), OnLine H ρ → ρ R = 0
end Quartz71
end
end

/- QuartzTinyBoard -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
structure Board where
  d : ℕ
  y : ℕ
  B : ℕ
  w : ℕ
  need : I → ℕ
namespace Board
variable (p : Board)
def regular : Prop := p.d ≤ p.B ∧ p.y ≤ p.w
def fullFee := ∑ i, area p.B p.w (p.need i)
def subFee (q : I → ℕ) := ∑ i, area (p.B-p.d) (p.w-p.y) (p.need i-q i)
end Board
end Tiny
variable {d y B w S h m n : ℕ} {P Q : Panel}
theorem strip_product_flex (hu : jdeg P ≤ d) (hv : degreeOf 1 P ≤ y) (hl : d ≤ B)
    (hw : y ≤ w) (hq : Q ∈ strip (B-d) (w-y) (S-degreeOf 3 P-B+(B-d)))
    (hs : degreeOf 3 P + B ≤ S) : P*Q ∈ strip B w S := by
  by_cases hn : Q = 0
  · rw [hn,mul_zero]; exact Submodule.zero_mem _
  obtain ⟨h₀,h₁,h₃⟩ := strip_caps hq hn
  exact strip_of ((weightedTotalDegree_mul_le ..).trans
      (show jdeg P+jdeg Q ≤ B by omega))
    ((degreeOf_mul_le ..).trans (by omega)) ((degreeOf_mul_le ..).trans_lt (by omega))
namespace Frame
variable (A : Frame)
abbrev Small_flex (P : Panel) (d y B w S m n : ℕ) :=
  Local (B-d) (w-y) (S-degreeOf 3 P-B) (m-n)
def multiplier_flex (P : Panel) (d y B w S m n : ℕ) : (Small_flex P d y B w S m n → L) →ₗ[L] Panel :=
  mix A.restore
theorem multiplier_flex_room (hu : jdeg P ≤ d) (hv : degreeOf 1 P ≤ y) (hl : d ≤ B)
    (hw : y ≤ w) (f : Small_flex P d y B w S m n → L) :
    P*A.multiplier_flex P d y B w S m n f ∈ strip B w S := by
  rw [multiplier_flex,mix_apply,Finset.mul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [mul_smul_comm]
  have hi := i.hk
  exact Submodule.smul_mem _ _ (strip_product_flex hu hv hl hw
    (A.reverse.move_strip i.base_mem) (by omega))
theorem multiplier_flex_test (h : xVar^n ∣ A.shift P) (hn : ¬xVar^(n+1) ∣ A.shift P)
    {f : Small_flex P d y B w S m n → L}
    (hz : trim m (A.shift (P*A.multiplier_flex P d y B w S m n f)) = 0) : f = 0 := by
  rw [map_mul,trim_zero] at hz
  have hd := divide_product h hn hz
  simp only [multiplier_flex,mix_apply,map_sum,map_smul,A.shift_restore] at hd
  exact funext (Slot.out_test hd)
end Frame
open Module
namespace Tiny
namespace Board
variable (p : Board) (P : Panel) (A : I → Frame) (q : I → ℕ) (S : ℕ)
abbrev Extra := (i : I) → Frame.Small_flex P p.d p.y p.B p.w S (p.need i) (q i) → L
abbrev Report := (i : I) → hub p.B p.w (S+p.B) (p.need i)
theorem extra_rank : finrank L (p.Extra P q S) = (S-degreeOf 3 P-p.B)*p.subFee q := by
  rw [finrank_pi_fintype,subFee,mul_sum]
  exact sum_congr rfl fun i _ => (finrank_pi L).trans (Slot.local_card ..)
theorem report_rank : finrank L (p.Report S) ≤ (S+p.B)*p.fullFee := by
  let _ : ∀ i : I, Module.Free L (hub p.B p.w (S+p.B) (p.need i)) := fun _ => by infer_instance
  rw [finrank_pi_fintype,fullFee,mul_sum]
  exact sum_le_sum fun i _ => hub_rank ..
end Board
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyGate -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
namespace Board
variable (p : Board) (P : Panel) (A : I → Frame) (q : I → ℕ) (S h : ℕ)
abbrev Grid := (box p.B p.w S h) × (p.Extra P q S)
def adjust (i : I) : p.Grid P q S h →ₗ[L] Panel :=
  ((box p.B p.w S h).subtype.comp (LinearMap.fst L _ _)) -
    (LinearMap.mulLeft L P).comp
      (((A i).multiplier_flex P p.d p.y p.B p.w S (p.need i) (q i)).comp
        ((LinearMap.proj i).comp (LinearMap.snd L _ _)))
def gate (i : I) : p.Grid P q S h →ₗ[L] Panel ⧸ curtain (p.need i) :=
  (trim _).comp ((A i).shift.toLinearMap.comp (p.adjust P A q S h i))
theorem gate_value (i : I) (x : p.Grid P q S h) :
    p.gate P A q S h i x =
      trim (p.need i) ((A i).shift
        (x.1.val-P*(A i).multiplier_flex P p.d p.y p.B p.w S (p.need i) (q i) (x.2 i))) := rfl
variable {p P q A S h}
theorem gate_room (hp : p.regular) (hu : jdeg P ≤ p.d) (hv : degreeOf 1 P ≤ p.y)
    (i : I) (x : p.Grid P q S h) :
    p.gate P A q S h i x ∈ hub p.B p.w (S+p.B) (p.need i) := by
  rw [gate_value]
  exact (A i).shift_room (Submodule.sub_mem _ (box_strip x.1.property)
    ((A i).multiplier_flex_room hu hv hp.1 hp.2 (x.2 i))) _
def gridMap (hp : p.regular) (hu : jdeg P ≤ p.d) (hv : degreeOf 1 P ≤ p.y) (A : I → Frame)
    (q : I → ℕ) (S h : ℕ) : p.Grid P q S h →ₗ[L] p.Report S :=
  LinearMap.pi fun i => (p.gate P A q S h i).codRestrict _ (gate_room hp hu hv i)
theorem gate_zero {hp : p.regular} {hu : jdeg P ≤ p.d} {hv : degreeOf 1 P ≤ p.y}
    {x : p.Grid P q S h} (hx : gridMap hp hu hv A q S h x = 0) (i : I) :
    p.gate P A q S h i x = 0 := congrArg Subtype.val (congrFun hx i)
theorem gate_test (hh : Exact A P q) {hp : p.regular} {hu : jdeg P ≤ p.d}
    {hv : degreeOf 1 P ≤ p.y} (f : p.Extra P q S)
    (hx : gridMap hp hu hv A q S h (0,f) = 0) : f = 0 := by
  funext i
  have he := gate_zero hx i
  rw [gate_value] at he
  apply (A i).multiplier_flex_test (hh.vanish i) (hh.exactOrder i)
  simpa only [Submodule.coe_zero,zero_sub,map_neg,neg_eq_zero] using he
end Board
open Module
variable {P Q : Panel} {B w S h E : ℕ} {p : Board} {A : I → Frame} {q : I → ℕ}
instance (p : Board) (S : ℕ) : Module.Finite L (p.Report S) := by
  unfold Board.Report
  infer_instance
instance (P : Panel) (p : Board) (q : I → ℕ) (S : ℕ) : Module.Finite L (p.Extra P q S) := by
  unfold Board.Extra
  infer_instance
theorem fit_rank_flex (hu : jdeg P = p.d) (hv : degreeOf 1 P = p.y)
    (hc : (S-degreeOf 3 P)*layers (p.B-p.d) (p.w-p.y) (h-ht P) + (S+p.B)*p.fullFee <
      S*layers p.B p.w h + (S-degreeOf 3 P-p.B)*p.subFee q) :
    (S-degreeOf 3 P)*layers (p.B-jdeg P) (p.w-degreeOf 1 P) (h-ht P) +
      finrank L (p.Report S) < S*layers p.B p.w h + finrank L (p.Extra P q S) := by
  rw [hu,hv,p.extra_rank]
  exact lt_of_le_of_lt (Nat.add_le_add_left (p.report_rank S) _) hc
theorem fit_grid_flex (hp : p.regular) (hn : P ≠ 0) (hu : jdeg P = p.d) (hv : degreeOf 1 P = p.y)
    (hh : Exact A P q)
    (hc : (S-degreeOf 3 P)*layers (p.B-p.d) (p.w-p.y) (h-ht P) + (S+p.B)*p.fullFee <
      S*layers p.B p.w h + (S-degreeOf 3 P-p.B)*p.subFee q) :
    ∃ Q : box p.B p.w S h, ∃ f : p.Extra P q S,
      Board.gridMap hp hu.le hv.le A q S h (Q,f) = 0 ∧ ¬P ∣ Q.val :=
  escape (B := p.B) (w := p.w) (S := S) (h := h)
    (M := p.Extra P q S) (N := p.Report S) (Board.gridMap hp hu.le hv.le A q S h) hn
    (Board.gate_test hh (hp := hp) (hu := hu.le) (hv := hv.le)) (fit_rank_flex hu hv hc)
def trained_flex (A : I → Frame) (q : I → ℕ) (p : Board) (P Q : Panel) : Prop :=
  ∀ i, ∃ M : Panel, xVar^(p.need i) ∣ (A i).shift (Q-P*M)
theorem train_flex (hp : p.regular) (hn : P ≠ 0) (hu : jdeg P = p.d) (hv : degreeOf 1 P = p.y)
    (hh : Exact A P q)
    (hc : (S-degreeOf 3 P)*layers (p.B-p.d) (p.w-p.y) (h-ht P) + (S+p.B)*p.fullFee <
      S*layers p.B p.w h + (S-degreeOf 3 P-p.B)*p.subFee q) :
    ∃ Q ∈ box p.B p.w S h, ¬P ∣ Q ∧ trained_flex A q p P Q := by
  obtain ⟨Q,f,hf,hnd⟩ := fit_grid_flex hp hn hu hv hh hc
  refine ⟨Q,Q.property,hnd,fun i => ?_⟩
  have hz := Board.gate_zero (x := (Q,f)) (hp := hp) (hu := hu.le) (hv := hv.le) hf i
  rw [Board.gate_value,trim_zero] at hz
  exact ⟨(A i).multiplier_flex P p.d p.y p.B p.w S (p.need i) (q i) (f i),hz⟩
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyParts -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {i : Fin 4} {F : Panel} {n : ℕ} {d : Fin 4 →₀ ℕ}
def parts (i : Fin 4) : Panel →ₐ[L] Polynomial Panel :=
  aeval (fun j => if j = i then Polynomial.X else Polynomial.C (MvPolynomial.X j))
theorem parts_free (hw : degreeOf i F = 0) : parts i F = Polynomial.C F := by
  apply MvPolynomial.hom_congr_vars (f₁:=(parts i).toRingHom)
    (f₂:=(Polynomial.C : Panel →+* Polynomial Panel)) (p₁:=F) _ _ rfl
  · ext c : 1
    exact (parts i).commutes c
  intro j hj _
  have h : j ≠ i := by rintro rfl;exact mem_vars_iff_degreeOf_ne_zero.mp hj hw
  change parts i (MvPolynomial.X j) = Polynomial.C (MvPolynomial.X j)
  rw [parts,aeval_X,ite_eq_right h]
theorem parts_at (i : Fin 4) (F : Panel) :
    (parts i F).eval (MvPolynomial.X i) = F := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [parts_free (degreeOf_C _ _),Polynomial.eval_C]
  | add f g hf hg => rw [map_add,Polynomial.eval_add,hf,hg]
  | mul_X f j hf =>
    rw [map_mul,Polynomial.eval_mul,hf,parts,aeval_X]
    split
    · subst j;rw [Polynomial.eval_X]
    rw [Polynomial.eval_C]
theorem parts_mono (i : Fin 4) (d : Fin 4 →₀ ℕ) (c : L) :
    parts i (monomial d c) =
      Polynomial.C (monomial (d.erase i) c) * Polynomial.X^(d i) := by
  by_cases h : c = 0
  · rw [h,map_zero,map_zero,map_zero,map_zero,zero_mul]
  have he : d = d.erase i + Finsupp.single i (d i) := by
    ext j;by_cases hj : j = i
    · subst j;simp
    simp [Finsupp.erase_ne hj,hj]
  have hw : degreeOf i (monomial (d.erase i) c) = 0 := by
    rw [degreeOf_monomial_eq _ _ h,Finsupp.erase_same]
  conv_lhs => rw [he,monomial_add_single,map_mul,parts_free hw,map_pow,parts,aeval_X,ite_eq_left rfl]
theorem slot_sum {ι : Type} (s : Finset ι) (p : ι → Polynomial Panel) (n : ℕ) :
    (∑ i ∈ s, p i).coeff n = ∑ i ∈ s, (p i).coeff n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi,Polynomial.coeff_add,ih]
theorem parts_support (h : d ∈ ((parts i F).coeff n).support) :
    ∃ e ∈ F.support, e i = n ∧ d = e.erase i := by
  by_contra! hc
  apply mem_support_iff.mp h
  conv_lhs => rw [as_sum F,map_sum,slot_sum,coeff_sum]
  refine sum_eq_zero (fun e he => ?_)
  rw [parts_mono,Polynomial.coeff_C_mul_X_pow]
  split
  next h =>
    rw [coeff_monomial,ite_eq_right]
    exact (hc e he h.symm).symm
  rfl
theorem parts_clean (i : Fin 4) (F : Panel) (n : ℕ) :
    degreeOf i ((parts i F).coeff n) = 0 := by
  rw [degreeOf_eq_sup]
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro d hd
  obtain ⟨e,_,_,rfl⟩ := parts_support hd
  exact Finsupp.erase_same.le
theorem parts_degree (i : Fin 4) (F : Panel) : (parts i F).natDegree ≤ degreeOf i F := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra hc
  obtain ⟨d,hd⟩ := support_nonempty.mpr hc
  obtain ⟨e,he,rfl,_⟩ := parts_support hd
  exact hn.not_ge (monomial_le_degreeOf i he)
theorem parts_other (F : Panel) (i e : Fin 4) (n : ℕ) :
    degreeOf e ((parts i F).coeff n) ≤ degreeOf e F := by
  apply degreeOf_le_iff.mpr
  intro d hd
  obtain ⟨f,hf,_,rfl⟩ := parts_support hd
  by_cases h : e = i
  · rw [h,Finsupp.erase_same]; omega
  rw [Finsupp.erase_ne h]
  exact monomial_le_degreeOf e hf
theorem parts_nonzero {F : Panel} {i : Fin 4} (h : F ≠ 0) :
    ∃ n, (parts i F).coeff n ≠ 0 := by
  by_contra! hh
  have he : parts i F = 0 := by apply Polynomial.ext; intro n; simp only [hh,Polynomial.coeff_zero]
  exact h ((parts_at i F).symm.trans (by rw [he,Polynomial.eval_zero]))
theorem parts_add (F G : Panel) (i : Fin 4) (n : ℕ) :
    (parts i (F+G)).coeff n = (parts i F).coeff n + (parts i G).coeff n := by
  rw [map_add,Polynomial.coeff_add]
theorem parts_mul {G : Panel} (F : Panel) (h : degreeOf i G = 0) (n : ℕ) :
    (parts i (F*G)).coeff n = (parts i F).coeff n * G := by
  rw [map_mul,parts_free h,Polynomial.coeff_mul_C]
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyMatrix -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
open Matrix
open scoped Matrix
namespace Syl
variable {P Q : Panel} {x w d y n m : ℕ}
abbrev Cells (w y : ℕ) := Fin w ⊕ Fin y
def spin (P Q : Panel) (i : Cells w y) : Panel :=
  match i with
  | .inl a => vVar^a.val*P
  | .inr a => vVar^a.val*Q
def ix (i : Cells w y) := (finSumFinEquiv i).val
def mat (P Q : Panel) (w y : ℕ) : Matrix (Cells w y) (Cells w y) Panel :=
  Matrix.of fun i j => (parts 1 (spin P Q i)).coeff (ix j)
theorem entry (i j : Cells w y) :
    mat P Q w y i j = (parts 1 (spin P Q i)).coeff (ix j) := rfl
theorem rank_v (P : Panel) (n : ℕ) : degreeOf 1 (vVar^n*P) ≤ n+degreeOf 1 P := by
  refine (degreeOf_mul_le ..).trans ?_
  refine Nat.add_le_add_right ((degreeOf_pow_le ..).trans ?_) _
  simp [vVar]
theorem short (hp : degreeOf 1 P ≤ y) (hq : degreeOf 1 Q ≤ w) (i : Cells w y) :
    (parts 1 (spin P Q i)).natDegree < w+y := by
  refine lt_of_le_of_lt (parts_degree ..) ?_
  cases i with
  | inl a => exact lt_of_le_of_lt (rank_v ..) (by omega)
  | inr a => exact lt_of_le_of_lt (rank_v ..) (by omega)
theorem write_row (hp : degreeOf 1 P ≤ y) (hq : degreeOf 1 Q ≤ w) (i : Cells w y) :
    (∑ j : Cells w y, mat P Q w y i j * vVar^(ix j)) = spin P Q i := by
  have hh := Polynomial.as_sum_range_C_mul_X_pow' (parts 1 (spin P Q i)) (short hp hq i)
  have he := congrArg (Polynomial.eval vVar) hh
  rw [parts_at] at he
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X] at he
  rw [← Fin.sum_univ_eq_sum_range] at he
  rw [← Equiv.sum_comp finSumFinEquiv] at he
  exact he.symm
theorem dependence (hd : (mat P Q w y).det = 0) :
    ∃ u : Cells w y → Panel, u ≠ 0 ∧ (∀ i, degreeOf 1 (u i) = 0) ∧
      u ᵥ* mat P Q w y = 0 := by
  obtain ⟨z,hz,hz'⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hd
  have ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! hh
    exact hz (funext hh)
  obtain ⟨n,hn⟩ := parts_nonzero (i := 1) hi
  refine ⟨fun j => (parts 1 (z j)).coeff n,fun h => hn (congrFun h i),
    fun _ => parts_clean ..,?_⟩
  ext j : 1
  have ht := congrArg (fun f => (parts 1 f).coeff n) (congrFun hz' j)
  simp only [vecMul,dotProduct,Pi.zero_apply,map_sum,slot_sum,map_zero,Polynomial.coeff_zero] at ht ⊢
  rw [← ht]
  exact sum_congr rfl fun k _ => (parts_mul (z k) (parts_clean ..) n).symm
end Syl
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyInvert -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
open Matrix
open scoped Matrix
namespace Syl
variable {P Q : Panel} {x w d y n m : ℕ}
def collapse (u : Fin n → Panel) := ∑ i, u i * vVar^i.val
theorem read_collapse {u : Fin n → Panel} (h : ∀ i, degreeOf 1 (u i) = 0)
    (j : Fin n) : (parts 1 (collapse u)).coeff j.val = u j := by
  rw [collapse,map_sum,slot_sum,sum_eq_single_of_mem j (mem_univ _)]
  · rw [map_mul,parts_free (h _),map_pow,vVar,parts,aeval_X,ite_eq_left rfl,
      Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl]
  intro i _ hi
  rw [map_mul,parts_free (h _),map_pow,vVar,parts,aeval_X,ite_eq_left rfl,
      Polynomial.coeff_C_mul_X_pow]
  split
  next he => exact False.elim (hi (by omega))
  rfl
theorem collapse_zero {u : Fin n → Panel} (h : ∀ i, degreeOf 1 (u i) = 0)
    (hh : collapse u = 0) (j : Fin n) : u j = 0 := by
  rw [← read_collapse h j,hh,map_zero,Polynomial.coeff_zero]
theorem collapse_degree {u : Fin n → Panel} (h : ∀ i, degreeOf 1 (u i) = 0)
    (hn : 0 < n) : degreeOf 1 (collapse u) < n := by
  rw [collapse,degreeOf_eq_sup]
  apply lt_of_le_of_lt (b := n-1) _ (by omega)
  refine Finset.sup_le_iff.mpr fun t ht => ?_
  obtain ⟨i,_,hm⟩ := mem_biUnion.mp (support_sum ht)
  have he := rank_v (u i) i.val
  rw [mul_comm, h i] at he
  exact (monomial_le_degreeOf 1 hm).trans (by omega)
theorem det_ne (hi : Irreducible P) (hp : degreeOf 1 P = y) (hy : 0 < y)
    (hq : degreeOf 1 Q ≤ w) (hn : ¬P ∣ Q) : (mat P Q w y).det ≠ 0 := by
  intro hd
  obtain ⟨u,hu,hv,hm⟩ := dependence hd
  have h₀ : ∑ i, u i * spin P Q i = 0 := by
    simp_rw [← write_row hp.le hq,mul_sum,← mul_assoc]
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [← sum_mul]
    exact mul_eq_zero_of_left (congrFun hm j) _
  have he : collapse (u ∘ Sum.inl)*P + collapse (u ∘ Sum.inr)*Q = 0 := by
    rw [Fintype.sum_sum_type] at h₀
    simpa only [collapse,sum_mul,mul_assoc,Function.comp_apply,spin] using h₀
  have hl : P ∣ collapse (u ∘ Sum.inr)*Q := by
    rw [show collapse (u ∘ Sum.inr)*Q = -(collapse (u ∘ Sum.inl)*P) from
      eq_neg_of_add_eq_zero_right he]
    exact dvd_neg.mpr (dvd_mul_left ..)
  have hr := (irreducible_iff_prime.mp hi).dvd_or_dvd hl |>.resolve_right hn
  have h₂ (i : Fin y) : degreeOf 1 ((u ∘ Sum.inr) i) = 0 := hv _
  have hz : collapse (u ∘ Sum.inr) = 0 := by
    by_contra h
    have hh : degreeOf 1 P ≤ degreeOf 1 (collapse (u ∘ Sum.inr)) := by
      obtain ⟨G,hG⟩ := hr
      rw [hG] at h ⊢
      rw [degreeOf_mul_eq hi.ne_zero (right_ne_zero_of_mul h)]
      omega
    rw [hp] at hh
    exact (collapse_degree h₂ hy).not_ge hh
  rw [hz,zero_mul,add_zero] at he
  have hz' := (mul_eq_zero.mp he).resolve_right hi.ne_zero
  exact hu (funext fun i => by
    cases i with
    | inl j => exact collapse_zero (u := u ∘ Sum.inl) (fun _ => hv _) hz' j
    | inr j => exact collapse_zero h₂ hz j)
end Syl
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyWitness -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
open Matrix
open scoped Matrix
namespace Syl
variable {P Q : Panel} {x w d y n m : ℕ}
theorem det_zero {R : Type} [CommRing R] [IsDomain R] (f : Panel →+* R)
    (hy : 0 < y) (hp : degreeOf 1 P ≤ y) (hq : degreeOf 1 Q ≤ w) (h₀ : f P = 0)
    (h₁ : f Q = 0) : f (mat P Q w y).det = 0 := by
  rw [RingHom.map_det]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨fun j => f vVar ^ ix j,?_,?_⟩
  · intro he
    have hh := congrFun he (finSumFinEquiv.symm ⟨0,by omega⟩)
    simp [ix] at hh
  ext i : 1
  have hz := congrArg f (write_row hp hq i)
  have hs : f (spin P Q i) = 0 := by cases i <;> simp [spin,h₀,h₁]
  simp only [Function.comp_apply,Matrix.mulVec,dotProduct,Matrix.map_apply,Pi.zero_apply,
      map_sum,map_mul,map_pow,hs] at hz
  exact hz
def raw (P Q : Panel) (i : Cells w y) : Panel := Sum.elim (fun _ => P) (fun _ => Q) i
def tilt (i : Cells w y) : ℕ := Sum.elim Fin.val Fin.val i
theorem spin_eq (i : Cells w y) : spin P Q i = vVar^(tilt i) * raw P Q i := by
  cases i <;> rfl
theorem entry_bound (i j : Cells w y) (hh : mat P Q w y i j ≠ 0) :
    degreeOf 0 (mat P Q w y i j) + ix j ≤ jdeg (raw P Q i) + tilt i := by
  rw [entry,spin_eq] at hh ⊢
  obtain ⟨d,hd⟩ := support_nonempty.mpr hh
  obtain ⟨g,hg,he,_⟩ := parts_support hd
  have hs : jdeg (vVar^(tilt i)*raw P Q i) ≤ jdeg (raw P Q i) + tilt i := by
    unfold jdeg
    refine (weightedTotalDegree_mul_le ..).trans ?_
    refine (Nat.add_le_add_right (weightedTotalDegree_pow_le ..) _).trans ?_
    rw [vVar,wt_var]
    simp [Nat.add_comm]
  have hl := (jdeg_index hg).trans hs
  have hU : degreeOf 0 ((parts 1 (vVar^(tilt i)*raw P Q i)).coeff (ix j)) ≤
      jdeg (raw P Q i) + tilt i - ix j := by
    apply degreeOf_le_iff.mpr
    intro e he'
    obtain ⟨b,hb,hm,rfl⟩ := parts_support he'
    rw [Finsupp.erase_ne (by decide : (0 : Fin 4) ≠ 1)]
    have := (jdeg_index hb).trans hs
    omega
  omega
theorem seed_bound (i j : Cells w y) :
    degreeOf 3 (mat P Q w y i j) ≤ degreeOf 3 (raw P Q i) := by
  rw [entry,spin_eq]
  refine (parts_other ..).trans ((degreeOf_mul_le ..).trans ?_)
  refine (Nat.add_le_add_right (degreeOf_pow_le ..) _).trans ?_
  simp [vVar,degreeOf_X_of_ne]
end Syl
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyDet -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
open Matrix
open scoped Matrix
namespace Syl
variable {P Q : Panel} {x w d y n m : ℕ}
variable {i : Fin 4} {B J : ℕ}
theorem term_degree (h : ∀ σ : Equiv.Perm (Cells w y),
    (∀ j, mat P Q w y (σ j) j ≠ 0) → ∑ j, degreeOf i (mat P Q w y (σ j) j) ≤ n) :
    degreeOf i (mat P Q w y).det ≤ n := by
  rw [Matrix.det_apply']
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun σ _ => ?_)
  by_cases hh : ∀ j, mat P Q w y (σ j) j ≠ 0
  · refine (degreeOf_mul_le ..).trans ?_
    rw [← map_intCast (MvPolynomial.C : L →+* Panel),degreeOf_C,zero_add]
    exact (degreeOf_prod_le ..).trans (h σ hh)
  push Not at hh
  obtain ⟨j,hj⟩ := hh
  rw [prod_eq_zero (f := fun i => mat P Q w y (σ i) i) (mem_univ j) hj,mul_zero,degreeOf_zero]
  exact Nat.zero_le _
theorem weight (w y : ℕ) : ∑ i : Cells w y, ix i = (∑ i : Cells w y, tilt i) + y*w := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [ix,tilt,sum_add_distrib]
  ring
theorem term_raw (c : Panel → ℕ) (P Q : Panel) (w y : ℕ) :
    ∑ i : Cells w y, c (raw P Q i) = w*c P + y*c Q := by
  rw [Fintype.sum_sum_type]
  simp [raw]
theorem degree_U (hp : jdeg P = d) (hq : jdeg Q ≤ B) (hy : y ≤ d) :
    degreeOf 0 (mat P Q w y).det ≤ y*B+(d-y)*w := by
  refine term_degree fun σ hs => ?_
  have hh := sum_le_sum (s := (univ : Finset (Cells w y))) fun j _ => entry_bound _ _ (hs j)
  rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp σ (fun i => jdeg (raw P Q i)),
    Equiv.sum_comp σ tilt,weight,term_raw jdeg,hp] at hh
  rw [Nat.sub_mul]
  have hm := Nat.mul_le_mul_right w hy
  rw [Nat.mul_comm w d] at hh
  have := Nat.mul_le_mul_left y hq
  omega
theorem degree_V (P Q : Panel) (w y : ℕ) : degreeOf 1 (mat P Q w y).det = 0 := by
  refine Nat.eq_zero_of_le_zero (term_degree fun σ _ => ?_)
  simp only [entry,parts_clean,sum_const_zero,le_refl]
theorem degree_Z (hp : degreeOf 3 P ≤ n) (hq : degreeOf 3 Q ≤ m) :
    degreeOf 3 (mat P Q w y).det ≤ y*m+w*n := by
  refine term_degree fun σ _ => ?_
  have hh := sum_le_sum (s := (univ : Finset (Cells w y))) fun j _ =>
    seed_bound (P := P) (Q := Q) (σ j) j
  rw [Equiv.sum_comp σ (fun i => degreeOf 3 (raw P Q i)),term_raw] at hh
  rw [Nat.add_comm]
  exact hh.trans (Nat.add_le_add (Nat.mul_le_mul_left w hp) (Nat.mul_le_mul_left y hq))
end Syl
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyReach -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
theorem sum_const_push {ι : Type} [Fintype ι] (hc : Fintype.card ι = sites) (n : ℕ) :
    ∑ _ : ι, n = sites*n := by
  rw [sum_const,smul_eq_mul,card_univ,hc]
theorem at_hit (ha : Function.Injective fun i => (A i).α)
    {F : Polynomial L} {z : L} (hf : F.natDegree ≤ d₀)
    (hh : target ≤ score A F z) (hx : ht Q < m*target)
    (hn : ∀ i, (A i).hit F z → (Polynomial.X - Polynomial.C (A i).α)^m ∣ sample F z Q) :
    sample F z Q = 0 := by
  by_contra h
  have hc := degree_floor ha hf h (fun i => if (A i).hit F z then m else 0) (by
    intro i
    split
    · exact hn i (by assumption)
    rw [pow_zero]; exact one_dvd _)
  rw [← sum_filter,sum_const,smul_eq_mul,mul_comm] at hc
  exact hx.not_ge ((Nat.mul_le_mul_left _ hh).trans hc)
def savings (q : I → ℕ) (d y B w m : ℕ) :=
  ∑ i, area (B-d) (w-y) (m-q i)
def budget (P : Panel) (q : I → ℕ) (d y B w m S : ℕ) :=
    (S-degreeOf 3 P)*layers (B-d) (w-y) (m*target-ht P) + (S+B)*(sites*area B w m) <
      S*layers B w (m*target) + (S-degreeOf 3 P-B)*savings q d y B w m
theorem reach (hg : GridData A f Γ) (hi : Irreducible P) (hu : jdeg P = d)
    (hv : degreeOf 1 P = y) (hy : 0 < y) (hh : Exact A P q) (hz : Solves f Γ P)
    (he : degreeOf 3 P ≤ E) (hB : d ≤ B) (hw : y ≤ w)
    (hn : 2 ≤ y*B+(d-y)*w) (hd : y*B+(d-y)*w ≤ 451)
    (hc : budget P q d y B w m S) :
    let n := y*B+(d-y)*w
    let c := y*S+w*E+n
    10000*Γ.card ≤ 10000*n + 10000*c + 89000*(n-1)*c := by
  let p : Board := ⟨d,y,B,w,fun _ => m⟩
  have hp : p.regular := ⟨hB,hw⟩
  have hfull : p.fullFee = sites*area B w m := by
    simp only [p,Board.fullFee]
    exact sum_const_push (ι := I) (by rw [IRSProfile.card_index]) (area B w m)
  unfold budget at hc
  rw [← hfull] at hc
  simp only [savings,p,Board.fullFee] at hc
  obtain ⟨Q,hQ,hnd,hq⟩ := train_flex (S := S) (h := m*target) hp hi.ne_zero hu hv hh hc
  have hne : Q ≠ 0 := fun hz => hnd (hz ▸ dvd_zero _)
  obtain ⟨h₀,h₁,hz',hx⟩ := box_caps hQ hne
  have hxy := degree1 P
  rw [hv,hu] at hxy
  refine hg.values (Subset.refl _) (Syl.det_ne hi hv hy h₁ hnd) (Syl.degree_V ..)
    (Syl.degree_U hu h₀ hxy) (Syl.degree_Z he hz'.le) hn hd ?_
  intro z h
  refine Syl.det_zero _ hy hv.le h₁ (hz _ h)
    (at_hit hg.injective (hg.degree _ h) (hg.hits _ h) hx ?_)
  intro i hh
  obtain ⟨M,hM⟩ := hq i
  have ht := (A i).contact_at hh hM
  rw [map_sub,map_mul,hz _ h,zero_mul,sub_zero] at ht
  exact ht
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyOrigin -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {l r j k a : ℕ} {D : Submodule L Panel}
theorem origin_step (hj : j ≤ r) (hr : r < l) (a k : ℕ) :
    origin l r j a k = origin l (r+1) j (a+1) k - origin l (r+1) (j+1) a k := by
  have h : uVar^(l-r) = uVar^(l-(r+1))*uVar := by rw [← pow_succ]; congr 1; omega
  unfold origin
  rw [h,pow_succ xVar,show r+1-j=r-j+1 by omega,
    show r+1-(j+1)=r-j by omega,pow_succ vVar,pow_succ (xVar*vVar-uVar)]
  ring
theorem origin_in (hc : ∀ l ≤ B, ∀ j ≤ min l w, ∀ a k, k < S →
      origin l (min l w) j a k ∈ D)
    (hl : l ≤ B) (hj : j ≤ r) (hr : r ≤ min l w) (hk : k < S) (a : ℕ) :
    origin l r j a k ∈ D := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction n generalizing j r a with
  | zero =>
    simp only [add_zero] at hn
    subst r
    exact hc _ hl _ hj _ _ hk
  | succ n ih =>
    have hb : r < l := by omega
    rw [origin_step hj hb]
    exact Submodule.sub_mem _ (ih (by omega : j ≤ r+1) _ (by omega))
      (ih (by omega : j+1 ≤ r+1) _ (by omega))
theorem all_in (hc : ∀ l ≤ B, ∀ j ≤ min l w, ∀ a k, k < S →
      origin l (min l w) j a k ∈ D)
    (hp : P ∈ strip B w S) : P ∈ D := by
  rw [P.as_sum]
  refine Submodule.sum_mem _ fun e he => ?_
  obtain ⟨hl,hj,hk⟩ := mem_strip.mp hp e he
  have hm := origin_in hc hl (Nat.zero_le _) (le_min (Nat.le_add_left ..) hj) hk (e 2)
  have hi : monomial e (P.coeff e) = P.coeff e • origin (e 0+e 1) (e 1) 0 (e 2) (e 3) := by
    rw [monomial4,smul_eq_C_mul,origin,pow_zero,Nat.add_sub_cancel,Nat.sub_zero]
    ring
  rw [hi]
  exact Submodule.smul_mem _ _ hm
theorem origin_rule (hu : jdeg P ≤ B) (hv : degreeOf 1 P ≤ w) (hh : xVar^m ∣ scale P)
    (hc : ∀ l ≤ B, ∀ j ≤ min l w, ∀ a k, m ≤ a+(l-min l w)+2*j →
      origin l (min l w) j a k ∈ D) : P ∈ D := by
  let S := degreeOf 3 P+1
  let F := mix (Slot.base : Local B w S m → Panel)
  let W := D ⊓ (curtain m).comap scale.toLinearMap
  have hm : P ∈ W ⊔ LinearMap.range F := by
    refine all_in ?_ (strip_of hu hv (Nat.lt_succ_self _))
    intro l hl j hj a k hk
    by_cases ha : a < spanAt w m l j
    · exact Submodule.mem_sup_right (in_mix _ (⟨l,j,a,k,hl,hj,ha,hk⟩ : Local B w S m))
    have hx : m ≤ a+(l-min l w)+2*j := by unfold spanAt at ha; omega
    apply Submodule.mem_sup_left
    refine ⟨hc _ hl _ hj _ _ hx,mem_curtain.mpr ?_⟩
    rw [AlgHom.toLinearMap_apply,scale_origin,wave]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (pow_dvd_pow _ hx) _) _) _) _
  obtain ⟨R,hR,_,⟨f,rfl⟩,he⟩ := Submodule.mem_sup.mp hm
  have hr : xVar^m ∣ scale R := mem_curtain.mp hR.2
  have hd := dvd_sub hh hr
  rw [← map_sub,← he,add_sub_cancel_left] at hd
  simp only [F,mix_apply,map_sum,map_smul,Slot.scale_base] at hd
  have hf : f = 0 := funext (Slot.out_test hd)
  rw [← he,hf,map_zero,add_zero]
  exact hR.1
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyOrders -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {e : Exp} {l r j k a n : ℕ}
theorem origin_weight (_hl : r ≤ l) (hd : e ∈ (origin l r j a k).support) :
    e 0 + e 2 = a+(l-r)+j := by
  let b : Fin 4 → ℕ := ![1,0,1,0]
  have h (i : Fin 4) : IsWeightedHomogeneous b (MvPolynomial.X i : Panel) (b i) :=
    isWeightedHomogeneous_X ..
  have h₀ : IsWeightedHomogeneous b (xVar*vVar-uVar) 1 :=
    ((h 2).mul (h 1)).sub (h 0)
  have ht := (((((h 2).pow a).mul ((h 3).pow k)).mul (h₀.pow j)).mul
    ((h 0).pow (l-r))).mul ((h 1).pow (r-j))
  have he := ht (mem_support_iff.mp hd)
  simp [b,exp_weight] at he
  omega
theorem origin_lower (_hl : l ≤ d) (hr : r = min l y) (hj : j ≤ r)
    (hh : m ≤ a+(l-r)+2*j) (hd : e ∈ (origin l r j a k).support) :
    m ≤ e 0+e 2+y ∧ m+e 1 ≤ e 0+2*e 2+y := by
  have hw := origin_weight (show r ≤ l by omega) hd
  have hJ := origin_wt ![1,1,0,0] l r j a k
  change jdeg _ ≤ _ at hJ
  have h₁ := (jdeg_index hd).trans hJ
  simp at h₁
  omega
theorem shift_lower (hu : jdeg P ≤ d) (hv : degreeOf 1 P ≤ y)
    (h : xVar^m ∣ scale P) (he : e ∈ P.support) :
    m ≤ e 0+e 2+y ∧ m+e 1 ≤ e 0+2*e 2+y := by
  let D := restrictSupport L {e : Exp | m ≤ e 0+e 2+y ∧ m+e 1 ≤ e 0+2*e 2+y}
  have hp : P ∈ D := by
    refine origin_rule hu hv h ?_
    intro l hl j hj a k hh
    unfold D
    rw [mem_restrictSupport_iff]
    exact fun {_} hd => origin_lower hl rfl hj hh hd
  unfold D at hp
  rw [mem_restrictSupport_iff] at hp
  exact hp he
def cost (a y m : ℕ) := max ((m+1-a)/2) (m-a-y)
theorem cost_le (hu : jdeg P ≤ d) (hv : degreeOf 1 P ≤ y)
    (h : xVar^m ∣ scale P) (he : e ∈ P.support) (ha : e 0 = a) (hy : e 1 = y) :
    cost a y m ≤ e 2 := by
  obtain ⟨h₀,h₁⟩ := shift_lower hu hv h he
  unfold cost
  omega
theorem residue_order (hu : jdeg P ≤ d) (hv : degreeOf 1 P ≤ y)
    (h : xVar^m ∣ scale P) (he : e ∈ P.support) (hz : e 2 = 0) :
    m+2*e 1 ≤ d+y ∧ m ≤ e 0+y := by
  have := shift_lower hu hv h he
  have := (jdeg_index he).trans hu
  omega
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyLead -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {i : Fin 4} {a : ℕ} {e : Exp}
theorem parts_at_exp (i : Fin 4) (he : e ∈ P.support) :
    ((parts i P).coeff (e i)).coeff (e.erase i) = P.coeff e := by
  conv_lhs => rw [as_sum P,map_sum,slot_sum,coeff_sum]
  rw [sum_eq_single_of_mem e he]
  · rw [parts_mono,Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl,coeff_monomial,ite_eq_left rfl]
  intro t _ ht
  rw [parts_mono,Polynomial.coeff_C_mul_X_pow]
  split
  next h =>
    rw [coeff_monomial,ite_eq_right]
    intro hh
    apply ht
    ext j
    by_cases hj : j = i
    · subst j;exact h.symm
    simpa only [Finsupp.erase_ne hj] using DFunLike.congr_fun hh j
  rfl
theorem part_exists (i : Fin 4) (hn : P ≠ 0) :
    ((parts i P).coeff (degreeOf i P)) ≠ 0 := by
  obtain ⟨e,he,hw⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.mpr hn)
    (fun d => d i)
  rw [degreeOf_eq_sup,hw]
  intro h
  apply mem_support_iff.mp he
  rw [← parts_at_exp i he,h]
  rfl
theorem parts_degree_exact (i : Fin 4) (hn : P ≠ 0) :
    (parts i P).natDegree = degreeOf i P :=
  le_antisymm (parts_degree i P) (Polynomial.le_natDegree_of_ne_zero (part_exists i hn))
variable (R : Frame)
theorem parts_move_v (P : Panel) :
    parts 1 (R.move P) = (parts 1 P).map R.move.toRingHom := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [Frame.move_C,parts_free (degreeOf_C _ _),Polynomial.map_C]
           exact congrArg Polynomial.C (R.move_C c).symm
  | add P Q hP hQ => rw [map_add,map_add,map_add,Polynomial.map_add,hP,hQ]
  | mul_X P j hP =>
    rw [map_mul,map_mul,map_mul,Polynomial.map_mul,hP]
    congr 1
    fin_cases j <;> simp [parts,Frame.center,uVar,vVar,xVar,zVar]
theorem parts_move_u (P : Panel) :
    parts 0 (R.move P) = Polynomial.taylor R.center ((parts 0 P).map R.move.toRingHom) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [Frame.move_C,parts_free (degreeOf_C _ _),Polynomial.map_C,Polynomial.taylor_C]
           exact congrArg Polynomial.C (R.move_C c).symm
  | add P Q hP hQ => rw [map_add,map_add,map_add,Polynomial.map_add,map_add,hP,hQ]
  | mul_X P j hP =>
    rw [map_mul,map_mul,map_mul,Polynomial.map_mul,Polynomial.taylor_mul,hP]
    congr 1
    fin_cases j <;> simp [parts,Frame.center,uVar,vVar,xVar,zVar]
theorem part_move_top (hn : P ≠ 0) (ha : degreeOf 0 P = a) :
    (parts 0 (R.move P)).coeff a = R.move ((parts 0 P).coeff a) := by
  have hin : Function.Injective R.move.toRingHom := Function.LeftInverse.injective R.move_back
  have hd := (Polynomial.natDegree_map_eq_of_injective hin (parts 0 P)).trans
    ((parts_degree_exact 0 hn).trans ha)
  rw [parts_move_u,← hd,Polynomial.coeff_taylor_natDegree,Polynomial.leadingCoeff,
    Polynomial.coeff_map]
  rfl
def tip₂ (a y : ℕ) (P : Panel) : Panel := (parts 0 ((parts 1 P).coeff y)).coeff a
theorem tip₂_move (hn : P ≠ 0) (hy : degreeOf 1 P = y)
    (ha : degreeOf 0 ((parts 1 P).coeff y) = a) :
    tip₂ a y (R.move P) = R.move (tip₂ a y P) := by
  have hc : (parts 1 P).coeff y ≠ 0 := hy ▸ part_exists 1 hn
  unfold tip₂
  rw [parts_move_v,Polynomial.coeff_map]
  exact part_move_top R hc ha
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyHeight -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a : ℕ} {e : Exp} {R : Frame}
theorem tip₂_support (he : e ∈ (tip₂ a y P).support) :
    ∃ t ∈ P.support, t 0 = a ∧ t 1 = y ∧ e 0 = 0 ∧ e 1 = 0 ∧ e 2 = t 2 ∧ e 3 = t 3 := by
  obtain ⟨b,hb,hb',rfl⟩ := parts_support he
  obtain ⟨c,hc,hc',rfl⟩ := parts_support hb
  exact ⟨c,hc,by simpa using hb',hc',by simp⟩
theorem tip₂_fixed (a y : ℕ) (P : Panel) : jdeg (tip₂ a y P) = 0 := by
  apply Nat.eq_zero_of_le_zero;apply jdeg_le.mpr
  intro e he
  obtain ⟨_,_,_,_,h₀,h₁,_⟩ := tip₂_support he
  rw [h₀,h₁]
theorem tip₂_height (a y : ℕ) (P : Panel) :
    ht (tip₂ a y P) ≤ ht P-d₀*(a+y) := by
  apply ht_le.mpr
  intro e he
  obtain ⟨t,ht',h₀,h₁,hh₀,hh₁,hh₂,_⟩ := tip₂_support he
  have h := height_index ht'
  simp only [grade,h₀,h₁] at h
  simp only [grade,hh₀,hh₁,hh₂,add_zero,mul_zero,zero_add]
  omega
theorem tip₂_dvd (hn : P ≠ 0) (hy : degreeOf 1 P = y)
    (ha : degreeOf 0 ((parts 1 P).coeff y) = a) (hh : xVar^m ∣ R.shift P) :
    xVar^(cost a y m) ∣ R.shift (tip₂ a y P) := by
  rw [R.shift_scale] at hh ⊢
  rw [← tip₂_move R hn hy ha]
  have hd : xVar^(cost a y m) ∣ tip₂ a y (R.move P) := by
    apply divide_iff.mpr
    intro e he
    obtain ⟨t,ht',h₀,h₁,_,_,h₂,_⟩ := tip₂_support he
    rw [h₂]
    exact cost_le (R.move_jdeg P) ((R.move_slope P).trans hy.le) hh ht' h₀ h₁
  simpa only [map_pow,scale_x] using map_dvd scale hd
theorem total_cost (hg : GridData A f Γ) (hh : Exact A P q)
    (hn : P ≠ 0) (hy : degreeOf 1 P = y) (he : degreeOf 3 P ≤ E)
    (hs : 10*E+30 < Γ.card) :
    ∃ a : ℕ, a+y ≤ jdeg P ∧ ∑ i, cost a y (q i) ≤ ht P-d₀*(a+y) := by
  let a := degreeOf 0 ((parts 1 P).coeff y)
  have hc : (parts 1 P).coeff y ≠ 0 := hy ▸ part_exists 1 hn
  have hne := part_exists 0 hc
  change tip₂ a y P ≠ 0 at hne
  have hfix := tip₂_fixed a y P
  refine ⟨a,?_,?_⟩
  · obtain ⟨e,he'⟩ := support_nonempty.mpr hne
    obtain ⟨t,ht',h₀,h₁,_⟩ := tip₂_support he'
    simpa only [h₀,h₁] using jdeg_index ht'
  have he' : degreeOf 3 (tip₂ a y P) ≤ E :=
    (parts_other _ _ _ _).trans ((parts_other _ _ _ _).trans he)
  by_cases hv : Solves f Γ (tip₂ a y P)
  · have hi := hg.values (Subset.refl _) hne
      (Nat.eq_zero_of_le_zero ((degree1 _).trans hfix.le))
      ((degree0 _).trans (hfix.le.trans (show 0 ≤ 2 by decide))) he' (by decide) (by decide) hv
    omega
  unfold Solves at hv
  push Not at hv
  obtain ⟨z,hz,hv⟩ := hv
  refine le_trans ?_ (tip₂_height a y P)
  apply degree_floor hg.injective (hg.degree z hz) hv
  intro i
  exact (A i).contact_fixed (tip₂_dvd hn hy rfl (hh.vanish i)) hfix
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyResidual -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {e : Exp} {R : Frame} {n : ℕ}
theorem base_nonempty (A : Frame) (hi : Irreducible P) (hv : 0 < degreeOf 1 P) :
    ∃ d ∈ (A.move P).support, d 2 = 0 := by
  by_contra! hn
  have hh : xVar ^ 1 ∣ A.move P := divide_iff.mpr fun d hd => Nat.pos_of_ne_zero (hn d hd)
  rw [pow_one] at hh
  have hc := map_dvd A.reverse.move hh
  rw [A.move_back] at hc
  rcases hi.dvd_iff.mp hc with hu|hu
  · have hx := hu.map A.move
    have he : A.move (A.reverse.move xVar) = xVar := by
      simpa only [Frame.reverse_reverse] using A.reverse.move_back xVar
    rw [he] at hx
    exact (prime_X (i := (2 : Fin 4))).not_isUnit hx
  · have hz := (deg_dvd 1 hu.dvd (A.reverse.move_nonzero (X_ne_zero 2))).trans
      (A.reverse.move_slope xVar)
    rw [xVar] at hz
    simp [degreeOf_X] at hz
    omega
theorem order_bound (R : Frame) (hi : Irreducible P) (hu : jdeg P ≤ d)
    (hv : 0 < degreeOf 1 P) : ¬xVar^(d+degreeOf 1 P+1) ∣ R.shift P := by
  intro hh
  rw [R.shift_scale] at hh
  obtain ⟨e,he,hz⟩ := base_nonempty R hi hv
  have h := residue_order ((R.move_jdeg P).trans hu) (R.move_slope P) hh he hz
  omega
theorem exact_profile (A : I → Frame) (hi : Irreducible P) (hu : jdeg P ≤ d)
    (hv : 0 < degreeOf 1 P) : ∃ q, (∀ i, q i ≤ d + degreeOf 1 P) ∧ Exact A P q := by
  have hh (i : I) : ∃ n, ¬xVar^(n+1) ∣ (A i).shift P := ⟨d+degreeOf 1 P,order_bound (A i) hi hu hv⟩
  refine ⟨fun i => Nat.find (hh i),fun i => Nat.find_min' (hh i) (order_bound (A i) hi hu hv),?_,
    fun i => Nat.find_spec (hh i)⟩
  intro i
  cases he : Nat.find (hh i) with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n => exact not_not.mp (Nat.find_min (hh i) (show n < Nat.find (hh i) by omega))
theorem base_ne_zero (R : Frame) (hi : Irreducible P) (hv : 0 < degreeOf 1 P) :
    (parts 2 (R.move P)).coeff 0 ≠ 0 := by
  obtain ⟨e,he,hz⟩ := base_nonempty R hi hv
  intro h
  apply mem_support_iff.mp he
  rw [← parts_at_exp 2 he,hz,h]
  rfl
theorem residue_shape (h : m+2 > d+y) (hu : jdeg P ≤ d) (hv : degreeOf 1 P ≤ y)
    (hh : xVar^m ∣ scale P) (he : e ∈ ((parts 2 P).coeff 0).support) :
    m-y ≤ e 0 ∧ e 0 ≤ d ∧ e 1 = 0 := by
  obtain ⟨t,ht,hx,rfl⟩ := parts_support he
  have hq := residue_order hu hv hh ht hx
  have hu' := (jdeg_index ht).trans hu
  simp
  omega
theorem divide_u (h : ∀ e ∈ P.support, n ≤ e 0) : uVar^n ∣ P := by
  rw [P.as_sum]
  refine Finset.dvd_sum fun d hd => ?_
  rw [monomial4]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (pow_dvd_pow _ (h d hd)) _) _) _) _
theorem x_dvd_rest (P : Panel) : xVar ∣ P - (parts 2 P).coeff 0 := by
  have hh : Polynomial.X ∣ parts 2 P - Polynomial.C ((parts 2 P).coeff 0) := by
    rw [Polynomial.X_dvd_iff,Polynomial.coeff_sub,Polynomial.coeff_C_zero,sub_self]
  have hd := map_dvd (Polynomial.evalRingHom xVar) hh
  rw [map_sub,Polynomial.coe_evalRingHom,Polynomial.eval_X,Polynomial.eval_C] at hd
  rw [xVar,parts_at] at hd
  exact hd
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyChip -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
open Germ
variable {e : Exp} {R : Frame} {n k l v r h : ℕ} {F : Polynomial L} {z : L}
theorem at_zero (R : Frame) (F : Polynomial L) (z : L) :
    Polynomial.X ∣ delta R F z ↔ R.hit F z := by
  rw [Polynomial.X_dvd_iff,delta,Polynomial.coeff_sub,Polynomial.taylor_coeff_zero,
    Polynomial.coeff_C_zero,sub_eq_zero,Frame.hit]
theorem at_miss (hs : sample F z P = 0) (hm : ¬ R.hit F z)
    (he : (parts 2 (R.move P)).coeff 0 = uVar^n*Q) :
    Polynomial.X ∣ sample (delta R F z) z Q := by
  have h := map_dvd (sample (delta R F z) z) (x_dvd_rest (R.move P))
  rw [map_sub,moved,hs,map_zero,zero_sub,he,map_mul,map_pow] at h
  rw [show sample (delta R F z) z xVar = Polynomial.X from insert_X ..,
    show sample (delta R F z) z uVar = delta R F z from insert_U ..] at h
  rw [dvd_neg] at h
  rcases Polynomial.prime_X.dvd_or_dvd h with hc|hc
  · exact (hm ((at_zero ..).mp (Polynomial.prime_X.dvd_of_dvd_pow hc))).elim
  exact hc
structure Chip (F : K → Polynomial L) (Γ : Finset K) (R : Frame) (E r : ℕ) where
  W : Panel
  nonzero : W ≠ 0
  valCap : degreeOf 0 W ≤ 2-r
  freeV : degreeOf 1 W = 0
  freeX : degreeOf 2 W = 0
  seed : degreeOf 3 W ≤ E
  miss : ∀ z ∈ Γ, 0 < r → ¬ R.hit (F z) (label z) →
    Polynomial.X ∣ sample (delta R (F z) (label z)) (label z) W
def rho (d y m : ℕ) := m+2-(d+y)
theorem make_chip (hi : Irreducible P) (hu : jdeg P ≤ d)
    (hv : degreeOf 1 P = y) (hy : 0 < y) (he : degreeOf 3 P+d ≤ E)
    (hz : Solves f Γ P) (hh : xVar^m ∣ R.shift P) :
    Nonempty (Chip f Γ R E (rho d y m)) := by
  by_cases ha : m+2 ≤ d+y
  · refine ⟨1,one_ne_zero,?_,?_,?_,?_,?_⟩
    · simp
    · simp
    · simp
    · simp
    intro z hz hs
    unfold rho at hs
    omega
  rw [R.shift_scale] at hh
  let U := (parts 2 (R.move P)).coeff 0
  have hs (e : Exp) (he : e ∈ U.support) : m-y ≤ e 0 ∧ e 0 ≤ d ∧ e 1 = 0 :=
    residue_shape (by omega) ((R.move_jdeg P).trans hu) ((R.move_slope P).trans hv.le) hh he
  obtain ⟨Q,hQ⟩ := divide_u (P := U) (n := m-y) (fun e he => (hs e he).1)
  have hn : U ≠ 0 := base_ne_zero R hi (by omega)
  have hq : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hn : uVar^(m-y)*Q ≠ 0)
  have hbound (i : Fin 4) := deg_dvd i (show Q ∣ U from hQ ▸ dvd_mul_left _ _) hn
  refine ⟨Q,hq,?_,?_,?_,?_,?_⟩
  · have hud : degreeOf 0 U ≤ d := degreeOf_le_iff.mpr fun e he => (hs e he).2.1
    rw [hQ,degreeOf_mul_eq (pow_ne_zero _ (X_ne_zero _)) hq,degreeOf_X_self_pow] at hud
    unfold rho
    omega
  · apply Nat.eq_zero_of_le_zero
    exact (hbound _).trans (degreeOf_le_iff.mpr fun e he => (hs e he).2.2.le)
  · exact Nat.eq_zero_of_le_zero ((hbound _).trans (parts_clean 2 _ _).le)
  · exact (hbound _).trans ((parts_other _ _ _ _).trans ((R.move_seed P).trans (by omega)))
  intro z hz' _ hm
  exact at_miss (hz z hz') hm hQ
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyTile -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
open Germ
variable {e : Exp} {R : Frame} {n k l v r h : ℕ} {F : Polynomial L} {z : L}
open Module
variable {C : Chip f Γ R E r}
abbrev tile (u S : ℕ) := Congruence.plane u 1 S 1
theorem tile_rank (u S : ℕ) : finrank L (tile u S) = S*u := by
  rw [Congruence.plane_rank,one_mul,mul_one]
theorem tile_row (R : Frame) (k : ℕ) (hp : P ∈ box B 0 S h) :
    (parts 2 (R.move P)).coeff k ∈ tile (B+1) (S+B) := by
  apply Congruence.shelf_mem.mpr
  intro e he
  obtain ⟨t,ht,_,rfl⟩ := parts_support he
  obtain ⟨hu,hv,hz⟩ := mem_strip.mp (R.move_strip (box_strip hp)) t ht
  simp
  omega
theorem tile_cap (hp : P ∈ tile u S) (hn : P ≠ 0) :
    degreeOf 0 P < u ∧ degreeOf 1 P = 0 ∧ degreeOf 2 P = 0 ∧ degreeOf 3 P < S := by
  obtain ⟨e,he⟩ := support_nonempty.mpr hn
  have hs := Congruence.shelf_mem.mp hp
  obtain ⟨hu,_,_,hz⟩ := hs e he
  refine ⟨(degreeOf_lt_iff (Nat.zero_lt_of_lt hu)).mpr (fun e he => (hs e he).1),
    Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr ?_),
    Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr ?_),
    (degreeOf_lt_iff (Nat.zero_lt_of_lt hz)).mpr (fun e he => (hs e he).2.2.2)⟩
  · exact fun e he => Nat.le_of_lt_succ (hs e he).2.1
  exact fun e he => Nat.le_of_lt_succ (hs e he).2.2.1
theorem tile_mem (hu : degreeOf 0 P < u) (hv : degreeOf 1 P ≤ 0)
    (hx : degreeOf 2 P ≤ 0) (hz : degreeOf 3 P < S) : P ∈ tile u S := by
  apply Congruence.shelf_mem.mpr
  intro e he
  exact ⟨(monomial_le_degreeOf 0 he).trans_lt hu,
    Nat.lt_succ_of_le ((monomial_le_degreeOf 1 he).trans hv),
    Nat.lt_succ_of_le ((monomial_le_degreeOf 2 he).trans hx),
    (monomial_le_degreeOf 3 he).trans_lt hz⟩
def Chip.piece (C : Chip f Γ R E r) (l k : ℕ) := uVar^l * C.W^k
theorem Chip.piece_ne (C : Chip f Γ R E r) (l k : ℕ) : C.piece l k ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) (pow_ne_zero _ C.nonzero)
abbrev room (r E B S l k : ℕ) := tile (B+1-(l+k*(2-r))) (S-k*E)
theorem room_fit (C : Chip f Γ R E r) (hp : P ∈ room r E B S l k) :
    C.piece l k * P ∈ tile (B+1) (S+B) := by
  by_cases hn : P = 0
  · rw [hn,mul_zero]; exact Submodule.zero_mem _
  obtain ⟨hu,hv,hx,hz⟩ := tile_cap hp hn
  have ht (i : Fin 4) : degreeOf i (C.piece l k * P) ≤
      l*degreeOf i uVar+k*degreeOf i C.W+degreeOf i P :=
    (degreeOf_mul_le ..).trans (Nat.add_le_add_right
      ((degreeOf_mul_le ..).trans (Nat.add_le_add (degreeOf_pow_le ..) (degreeOf_pow_le ..))) _)
  apply tile_mem
  · refine (ht 0).trans_lt ?_
    rw [uVar,degreeOf_X_self,mul_one]
    have := Nat.mul_le_mul_left k C.valCap
    omega
  · refine (ht 1).trans ?_
    simp [C.freeV,hv,uVar,degreeOf_X]
  · refine (ht 2).trans ?_
    simp [C.freeX,hx,uVar,degreeOf_X]
  · refine (ht 3).trans_lt ?_
    simp [uVar,degreeOf_X]
    have := Nat.mul_le_mul_left k C.seed
    omega
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyPort -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
open Germ
variable {e : Exp} {R : Frame} {n k l v r h : ℕ} {F : Polynomial L} {z : L}
open Module
variable {C : Chip f Γ R E r}
def row (R : Frame) (j : ℕ) : Panel →ₗ[L] Panel where
  toFun P := (parts 2 (R.move P)).coeff j
  map_add' P Q := by rw [map_add,map_add,Polynomial.coeff_add]
  map_smul' a P := by rw [map_smul,map_smul,AddMonoidAlgebra.coeff_smul_apply,RingHom.id_apply]
def rowMap (R : Frame) (B S h j : ℕ) :
    box B 0 S h →ₗ[L] tile (B+1) (S+B) :=
  ((row R j).comp (box B 0 S h).subtype).codRestrict _ (fun Q => tile_row R j Q.property)
namespace Chip
variable (C : Chip f Γ R E r)
def multiples (B S l k : ℕ) :
    room r E B S l k →ₗ[L] tile (B+1) (S+B) :=
  ((LinearMap.mulLeft L (C.piece l k)).comp (room r E B S l k).subtype).codRestrict _
    (fun P => room_fit C P.property)
theorem multiples_inj (B S l k : ℕ) : Function.Injective (C.multiples B S l k) := by
  intro x y he
  exact Subtype.ext (mul_left_cancel₀ (C.piece_ne l k) (congrArg Subtype.val he))
abbrev Port (B S l k : ℕ) := tile (B+1) (S+B) ⧸ LinearMap.range (C.multiples B S l k)
def test (B S l k h j : ℕ) : box B 0 S h →ₗ[L] C.Port B S l k :=
  (LinearMap.range (C.multiples B S l k)).mkQ.comp (rowMap R B S h j)
theorem test_zero {j : ℕ} {x : box B 0 S h} (hx : C.test B S l k h j x = 0) :
    C.piece l k ∣ (parts 2 (R.move x.val)).coeff j := by
  change (LinearMap.range (C.multiples B S l k)).mkQ (rowMap R B S h j x) = 0 at hx
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨y,hy⟩ := hx
  exact ⟨y.val,congrArg Subtype.val hy.symm⟩
def fee (r E B S l k : ℕ) := (S+B)*(B+1) - (S-k*E)*(B+1-(l+k*(2-r)))
theorem port_rank (B S l k : ℕ) :
    finrank L (C.Port B S l k) = fee r E B S l k := by
  have hc := Submodule.finrank_quotient_add_finrank (LinearMap.range (C.multiples B S l k))
  rw [LinearMap.finrank_range_of_inj (C.multiples_inj B S l k),tile_rank (B+1) (S+B),
    tile_rank (B+1-(l+k*(2-r))) (S-k*E)] at hc
  unfold fee
  rw [← hc,Nat.add_sub_cancel]
abbrev Site (B S m v : ℕ) := ∀ j : Fin (m+v*r), C.Port B S (m+v*r-j.val) (v*r-j.val)
def siteMap (B S m v h : ℕ) : box B 0 S h →ₗ[L] C.Site B S m v :=
  LinearMap.pi fun j => C.test B S (m+v*r-j.val) (v*r-j.val) h j.val
def siteFee (r E B S m v : ℕ) :=
  ∑ j ∈ range (m+v*r), fee r E B S (m+v*r-j) (v*r-j)
theorem site_rank (B S m v : ℕ) :
    finrank L (C.Site B S m v) = siteFee r E B S m v := by
  unfold Site siteFee
  let _ : ∀ j : Fin (m+v*r), Module.Free L (C.Port B S (m+v*r-j.val) (v*r-j.val)) :=
    fun _ => inferInstance
  rw [finrank_pi_fintype,← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl (fun j _ => C.port_rank ..)
end Chip
end Tiny
end Pressure
end Quartz71
end
end
