import ProximityPrize.SubmissionLower.DoubleShadow
import ProximityPrize.SubmissionLower.CroppedPole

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
