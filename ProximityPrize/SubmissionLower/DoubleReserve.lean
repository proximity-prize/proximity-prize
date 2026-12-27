import ProximityPrize.SubmissionLower.DoubleShadow
import ProximityPrize.SubmissionLower.CroppedPole
set_option Elab.async false
set_option linter.all false

set_option autoImplicit false

section DoubleReserve
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)
def stock (k : Type) [Field k] (a w l q₀ d n : ℕ) :=
  seriesSpace k (Hinge.pool a w l q₀) (fun x => n-d*x.degree)

instance stock_finite : Module.Finite k (stock k a w l q₀ d n) := space_finite

theorem stock_dim (k : Type) [Field k] (a w l q₀ d n : ℕ) :
    finrank k (stock k a w l q₀ d n) = Hinge.space a w l q₀ d n := series_dim ..

theorem stock_mem : F ∈ stock k a w l q₀ d n ↔
    ∀ x ∈ F.support,x ∈ Hinge.pool a w l q₀ ∧ (F.coeff x).natDegree + d*x.degree < n := by
  rw [stock,series_mem]
  exact forall_congr' fun x => forall_congr' fun _ => and_congr_right' (by omega)

theorem stock_le : stock k a w l q₀ d n ≤ cell k a w l q₀ :=
  fun _ hF => member.mpr fun x hx => (stock_mem.mp hF x hx).1

theorem stock_iff (hn : 0<n) :
    F ∈ stock k a w z q₀ d n ↔ F ∈ cell k a w z q₀ ∧ altitude d F < n := by
  constructor
  · intro h
    refine ⟨stock_le h,?_⟩
    have he : altitude d F ≤ n-1 := by
      refine altitude_iff.mpr fun x hx => ?_
      have := (stock_mem.mp h x hx).2
      omega
    omega
  rintro ⟨h₁,h₂⟩
  exact stock_mem.mpr fun x hx => ⟨member.mp h₁ x hx,(ceiling d F x hx).trans_lt h₂⟩

variable {ι : Type} {pin msg : ι → k}

variable {μ : ι → ℕ}
structure MeterC (b u a w z q₀ r₀ m e δ : ℕ) : Prop where
  size : b ≤ a
  width : u ≤ w
  cap : 2 ≤ z
  joint : r₀≤q₀
  high : ∃ n,m ≤ n ∧ BalancedC (a-b) (w-u) (z-2) (q₀-r₀) n
  localFee : ∀ j ≤ b+u,
    amount a w z q₀ (m-e*j) ≤ δ + amount (a-b) (w-u) (z-2) (q₀-r₀) (m-(e+1)*j)

variable {δ : ℕ}

theorem MeterC.fee [CharP k 2130706433] (h : MeterC H.totalDegree (Raw.index H) a w z q₀ r₀ m e δ)
    (hh : H ∈ cell k H.totalDegree (Raw.index H) 2 r₀) (hH : Atom R H) (hp : Precision α β H j) (d n : ℕ) :
    finrank k ((stock k a w z q₀ d n).map
      (modTestC H α β (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀) (m-e*j))) ≤ δ := by
  obtain ⟨t,ht,hb⟩ := h.high
  have hh := modTest_boundC (H:=H) hh
    h.size h.width h.cap h.joint hp hb (show m-e*j-j ≤ t by omega)
    (stock k a w z q₀ d n) stock_le
  have hl := h.localFee j (contact_bound hH hp.divides)
  rw [Nat.succ_mul,←Nat.sub_sub] at hl
  exact Nat.le_of_add_le_add_right (hh.trans hl)


section
def reserveC (pin msg : ι → k) (μ : ι → ℕ) (H : Form k) (a w z q₀ d n : ℕ) : Submodule k (Form k) where
  carrier := {F | F ∈ stock k a w z q₀ d n ∧ congruent pin msg μ H F}
  zero_mem' := ⟨zero_mem _,fun _ => ⟨0,by rw [mul_zero,sub_zero,map_zero];exact dvd_zero _⟩⟩
  add_mem' := by
    rintro F G ⟨hF,h₁⟩ ⟨hG,h₂⟩
    refine ⟨Submodule.add_mem _ hF hG,fun i => ?_⟩
    obtain ⟨F',hf⟩ := h₁ i
    obtain ⟨G',hg⟩ := h₂ i
    use F'+G'
    rw [mul_add,add_sub_add_comm,map_add]
    exact dvd_add hf hg
  smul_mem' := by
    rintro c F ⟨hF,hh⟩
    refine ⟨Submodule.smul_mem _ _ hF,fun i => ?_⟩
    obtain ⟨G,hg⟩ := hh i
    use c • G
    rw [mul_smul_comm,←smul_sub,AlgHom.map_smul_of_tower,Algebra.smul_def]
    exact dvd_mul_of_dvd_right hg _

theorem in_reserveC : F ∈ reserveC pin msg μ H a w z q₀ d n ↔
    F ∈ stock k a w z q₀ d n ∧ congruent pin msg μ H F := Iff.rfl

theorem reserve_leC : reserveC pin msg μ H a w z q₀ d n ≤ stock k a w z q₀ d n :=
  fun _ hf => hf.1

instance finite_reserveC : Module.Finite k (reserveC pin msg μ H a w z q₀ d n) :=
  Submodule.finiteDimensional_of_le reserve_leC

variable [Fintype ι]

theorem reserve_boundC [CharP k 2130706433] (h : MeterC H.totalDegree (Raw.index H) a w z q₀ r₀ m e δ)
    (hh : H ∈ cell k H.totalDegree (Raw.index H) 2 r₀) (hH : Raw.Atom R H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144) (d n : ℕ) :
    Hinge.space a w z q₀ d n ≤ 262144*δ+finrank k (reserveC pin msg (fun i => m-e*μ i) H a w z q₀ d n) := by
  let f (i : ι) := modTestC H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀) (m-e*μ i)
  let T (i : ι) := Image (pin i) (m-e*μ i) ⧸ shadowC H (pin i) (msg i)
    (a-H.totalDegree) (w-Raw.index H) (z-2) (q₀-r₀) (m-e*μ i)
  let _ : ∀ i,AddCommGroup (T i) := fun i => by unfold T;infer_instance
  let _ : ∀ i,Module k (T i) := fun i => by unfold T;infer_instance
  have ht := simultaneous (V:=stock k a w z q₀ d n)
    (W:=reserveC pin msg (fun i => m-e*μ i) H a w z q₀ d n) (P:=T) f (by
      intro F hF hh
      refine in_reserveC.mpr ⟨hF,fun i => ?_⟩
      obtain ⟨G,_,hg⟩ := modTest_zeroC.mp (hh i)
      exact ⟨G,hg⟩)
  rw [stock_dim] at ht
  refine ht.trans (Nat.add_le_add_right ?_ _)
  rw [←hc,←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ => h.fee hh hH (hp i) d n

end


end Aster71.DoubleCut
end
end
end DoubleReserve

section DoublePile
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

def count (a w z q₀ : ℕ) := (Hinge.pool a w z q₀).card
def shelf (k : Type) [Field k] (l a w z q₀ : ℕ) := Banner.palette l (cell k a w z q₀)
def stack (k : Type) [Field k] (l a w z q₀ h : ℕ) := Banner.palette l (stock k a w z q₀ 0 h)

theorem in_shelf : P ∈ shelf k l a w z q₀ ↔ P.natDegree≤l ∧ ∀ i,P.coeff i ∈ cell k a w z q₀ :=
  mem_palette

theorem in_stack : P ∈ stack k l a w z q₀ h ↔ P.natDegree≤l ∧ ∀ i,P.coeff i ∈ stock k a w z q₀ 0 h :=
  mem_palette

theorem stack_le : stack k l a w z q₀ h ≤ shelf k l a w z q₀ := palette_mono le_rfl stock_le

theorem stock_full : stock k a w z q₀ d n ≤ physical k a w w d n := fun _ hf => relax hf

theorem stack_full : stack k l a w z q₀ h ≤ slab k l a w h := palette_mono le_rfl stock_full

theorem shelf_full : shelf k l a w z q₀ ≤ rack k l a w :=
  palette_mono le_rfl (fun _ hf => (Clipped.caps.mp (caps.mp hf).1).1)

instance finite_stack : Module.Finite k (stack k l a w z q₀ h) :=
  Submodule.finiteDimensional_of_le stack_full

theorem stack_dim (k : Type) [Field k] (l a w z q₀ h : ℕ) :
    finrank k (stack k l a w z q₀ h)=(l+1)*(h*count a w z q₀) := by
  rw [stack,palette_dim,stock_dim,Hinge.space]
  simp [count,smul_eq_mul,mul_comm]

theorem cell_mono (ha : a≤b) : cell k a w z q₀ ≤ cell k b w z q₀ := by
  intro F hF
  exact caps.mpr ⟨box_mono ha le_rfl le_rfl (caps.mp hF).1,(caps.mp hF).2⟩

theorem shelf_product (hF : F ∈ cell k b u r r₀) (hP : P ∈ shelf k l a w z q₀) :
    LC F * P ∈ shelf k l (b+a) (u+w) (r+z) (r₀+q₀) := by
  obtain ⟨hd,h⟩ := in_shelf.mp hP
  refine in_shelf.mpr ⟨(Polynomial.natDegree_C_mul_le ..).trans hd,fun i => ?_⟩
  rw [Polynomial.coeff_C_mul]
  exact product hF (h i)

theorem shelf_const (D : Polynomial k) (hP : P ∈ shelf k l a w z q₀) :
    LC (cc D) * P ∈ shelf k l a w z q₀ := by
  have hc : cc D ∈ cell k 0 0 0 0 := caps.mpr ⟨const_box D,WeightCap.const _⟩
  simpa only [zero_add] using shelf_product hc hP

theorem thin (hh : 0<h) :
    F ∈ stock k a w z q₀ 0 h ↔ F ∈ cell k a w z q₀ ∧ ∀ x,(F.coeff x).natDegree<h := by
  constructor
  · intro hF
    refine ⟨stock_le hF,fun x => ?_⟩
    by_cases hx : x ∈ F.support
    · simpa only [zero_mul,add_zero] using (stock_mem.mp hF _ hx).2
    rw [MvPolynomial.notMem_support_iff.mp hx,Polynomial.natDegree_zero]
    exact hh
  rintro ⟨hF,hg⟩
  exact stock_mem.mpr fun x hx => ⟨member.mp hF x hx,by simpa using hg x⟩

theorem paint (f : Polynomial k → Polynomial k) (hf : f 0=0)
    (hF : F ∈ cell k a w z q₀) : repaint f F ∈ cell k a w z q₀ := by
  refine member.mpr fun x hx => member.mp hF x ?_
  by_contra he
  exact mem_support_iff.mp hx (by rw [repaint_coeff f hf,notMem_support_iff.mp he,hf])

theorem divide_cell (hD : 0<D.natDegree) (hF : F ∈ cell k a w z q₀) :
    ∃ G ∈ stock k a w z q₀ 0 D.natDegree,∃ R ∈ cell k a w z q₀,F=G+cc D*R := by
  have hd : (0:Polynomial k)%D=0 := by simp
  have hq : (0:Polynomial k)/D=0 := by simp
  refine ⟨repaint (· % D) F,(thin hD).mpr ⟨paint _ hd hF,fun x => ?_⟩,
    repaint (· / D) F,paint _ hq hF,?_⟩
  · rw [repaint_coeff _ hd]
    exact Polynomial.natDegree_mod_lt _ hD.ne'
  ext x : 1
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,MvPolynomial.coeff_C_mul,repaint_coeff _ hd,repaint_coeff _ hq]
  exact (EuclideanDomain.mod_add_div _ _).symm

theorem divide_shelf (hD : 0<D.natDegree) (hP : P ∈ shelf k l a w z q₀) :
    ∃ Q ∈ stack k l a w z q₀ D.natDegree,∃ S ∈ shelf k l a w z q₀,P=Q+LC (cc D)*S := by
  obtain ⟨hd,h⟩ := in_shelf.mp hP
  have hp (i : Fin (l+1)) := divide_cell hD (h i.val)
  choose G hG R hR he using hp
  let v (i : Fin (l+1)) : stock k a w z q₀ 0 D.natDegree := ⟨G i,hG i⟩
  let rows₀ (i : Fin (l+1)) : cell k a w z q₀ := ⟨R i,hR i⟩
  refine ⟨collect l _ v,⟨v,rfl⟩,collect l _ rows₀,⟨rows₀,rfl⟩,?_⟩
  apply Polynomial.ext
  intro i
  rw [Polynomial.coeff_add,Polynomial.coeff_C_mul]
  rcases lt_or_ge i (l+1) with hi|hi
  · rw [collect_low v hi,collect_low rows₀ hi]
    exact he ⟨i,hi⟩
  rw [collect_high v hi,collect_high rows₀ hi,mul_zero,add_zero]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)


end Aster71.DoubleCut
end
end
end DoublePile
