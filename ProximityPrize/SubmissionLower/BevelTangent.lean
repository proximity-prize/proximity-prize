import ProximityPrize.SubmissionLower.BevelPile

set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem first_var : xx 0 ∈ frame k 1 0 0 0 1 := by
  refine member.mpr fun x hx => ?_
  rw [MvPolynomial.support_X,mem_singleton] at hx
  subst x
  rw [tile,ord_eq,deg_eq]
  simp [Finsupp.single_apply]

theorem raise_cell (hh : 0<h) (hF : F ∈ stock k a w z q₀ L₀ 0 h) :
    xx 0 * F ∈ stock k (a+1) w z q₀ (L₀+1) 0 h := by
  obtain ⟨hb,hf⟩ := (thin hh).mp hF
  refine (thin hh).mpr ⟨?_,?_⟩
  · simpa only [zero_add,add_comm 1] using product first_var hb
  rw [mul_comm]
  exact Light.mul_var hh hf _


theorem drop_cell (hh : 0<h) (hF : xx 0 * F ∈ stock k a w z q₀ L₀ 0 h) :
    F ∈ stock k (a-1) w z q₀ (L₀-1) 0 h ∧ (a=0 → F=0) := by
  have ht := Banner.drop_column hh (stock_full hF)
  refine ⟨stock_mem.mpr fun x hx => ?_,ht.2⟩
  have hz : Finsupp.single (0:Coord) 1 + x ∈ (xx 0 * F).support := by
    rw [MvPolynomial.mem_support_iff,MvPolynomial.coeff_X_mul]
    exact MvPolynomial.mem_support_iff.mp hx
  have he := (stock_mem.mp hF _ hz).1
  rw [tile,deg_eq] at he
  have hx' := (phys_mem.mp ht.1 x hx)
  have hy := entry.mp hx'.1
  simp only [Finsupp.add_apply,Finsupp.single_apply] at he
  norm_num at he
  exact ⟨tile.mpr ⟨hy.1,hy.2.1,by omega,by omega,by rw [deg_eq];omega⟩,hx'.2⟩

theorem stock_mono (ha : a≤b) (hs : L₀≤L₁) : stock k a w z q₀ L₀ 0 h ≤ stock k b w z q₀ L₁ 0 h := by
  intro F hF
  refine stock_mem.mpr fun x hx => ⟨?_,(stock_mem.mp hF x hx).2⟩
  exact member.mp (cell_mono ha hs (stock_le hF)) x hx

theorem raise_one (hh : 0<h) (hP : P ∈ stack k l a w z q₀ L₀ h) :
    tangent k*P ∈ stack k (l+1) (a+1) w z q₀ (L₀+1) h := by
  obtain ⟨hd,hc⟩ := in_stack.mp hP
  refine in_stack.mpr ⟨Polynomial.natDegree_mul_le.trans ?_,fun i => ?_⟩
  · rw [tangent_degree]
    omega
  rw [tangent_coeff]
  refine Submodule.sub_mem _ ?_ (raise_cell hh (hc i))
  cases i with
  | zero => rw [Polynomial.coeff_X_mul_zero];exact Submodule.zero_mem _
  | succ i => rw [Polynomial.coeff_X_mul];exact stock_mono (Nat.le_succ _) (Nat.le_succ _) (hc i)

theorem drop_coeff (hh : 0<h) (hP : tangent k*P ∈ stack k l a w z q₀ L₀ h) (i : ℕ) :
    P.coeff i ∈ stock k (a-1) w z q₀ (L₀-1) 0 h ∧ (a=0 → P.coeff i=0) := by
  induction i with
  | zero =>
    apply drop_cell hh
    have he := (in_stack.mp hP).2 0
    rw [tangent_coeff,Polynomial.coeff_X_mul_zero,zero_sub] at he
    exact (Submodule.neg_mem_iff _).mp he
  | succ i ih =>
    apply drop_cell hh
    have he := (in_stack.mp hP).2 (i+1)
    rw [tangent_coeff,Polynomial.coeff_X_mul] at he
    exact (Submodule.sub_mem_iff_right _ (stock_mono (Nat.sub_le _ _) (Nat.sub_le _ _) ih.1)).mp he

theorem drop_one (hh : 0<h) (hP : tangent k*P ∈ stack k l a w z q₀ L₀ h) :
    P ∈ stack k (l-1) (a-1) w z q₀ (L₀-1) h ∧ (a=0 → P=0) := by
  refine ⟨in_stack.mpr ⟨?_,fun i => (drop_coeff hh hP i).1⟩,fun ha => ?_⟩
  · by_cases he : P=0
    · rw [he,Polynomial.natDegree_zero];omega
    have hd := (in_stack.mp hP).1
    rw [Polynomial.natDegree_mul (tangent_ne _) he,tangent_degree] at hd
    omega
  apply Polynomial.ext
  intro i
  rw [Polynomial.coeff_zero]
  exact (drop_coeff hh hP i).2 ha

theorem raise_many (hh : 0<h) (hP : P ∈ stack k l a w z q₀ L₀ h) (b : ℕ) :
    tangent k ^ b * P ∈ stack k (l+b) (a+b) w z q₀ (L₀+b) h := by
  induction b with
  | zero => simpa only [pow_zero,one_mul,add_zero] using hP
  | succ b ih =>
    rw [pow_succ',mul_assoc]
    exact raise_one hh ih

theorem drop_many (hh : 0<h) (hP : tangent k ^ b * P ∈ stack k l a w z q₀ L₀ h) :
    P ∈ stack k (l-b) (a-b) w z q₀ (L₀-b) h ∧ (a < b → P=0) := by
  induction b generalizing l a L₀ with
  | zero =>
    rw [pow_zero,one_mul] at hP
    exact ⟨hP,by omega⟩
  | succ b ih =>
    rw [pow_succ',mul_assoc] at hP
    obtain ⟨hq,he⟩ := drop_one hh hP
    obtain ⟨hs,hz⟩ := ih hq
    simp only [Nat.sub_sub,add_comm 1] at hs
    refine ⟨hs,fun ha => ?_⟩
    by_cases h₀ : a=0
    · exact (mul_eq_zero.mp (he h₀)).resolve_left (pow_ne_zero _ (tangent_ne k))
    exact hz (by omega)

def remainderCell (k : Type) [Field k] (l a w z q₀ L₀ h b : ℕ) :=
  if b≤a then stack k (l-b) (a-b) w z q₀ (L₀-b) h else ⊥

theorem remainder_eq (hD : 0<D.natDegree) (hl : b≤l) (hs : a≤L₀) (w z q₀ : ℕ) :
    stack k l a w z q₀ L₀ D.natDegree ⊓ atPole D b =
      (remainderCell k l a w z q₀ L₀ D.natDegree b).map (LinearMap.mulLeft k (tangent k ^ b)) := by
  apply le_antisymm
  · intro P hP
    obtain ⟨hp,he⟩ := Submodule.mem_inf.mp hP
    obtain ⟨Q,rfl⟩ := (residue_pole hD (stack_full hp)).mp he
    refine ⟨Q,?_,rfl⟩
    obtain ⟨hq,hz⟩ := drop_many hD hp
    rw [remainderCell]
    split
    · exact hq
    change Q=0
    exact hz (by omega)
  rintro _ ⟨P,hP,rfl⟩
  change tangent k ^ b * P ∈ _
  refine Submodule.mem_inf.mpr ⟨?_,tangent_mem D b P⟩
  rw [remainderCell] at hP
  split at hP
  · rename_i ha
    have hh := raise_many hD hP b
    rwa [Nat.sub_add_cancel hl,Nat.sub_add_cancel ha,Nat.sub_add_cancel (ha.trans hs)] at hh
  change P=0 at hP
  rw [hP,mul_zero]
  exact Submodule.zero_mem _


end Aster71.Bevel
end
end
