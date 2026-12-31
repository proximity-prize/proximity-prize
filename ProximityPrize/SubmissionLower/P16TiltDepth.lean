import ProximityPrize.SubmissionLower.P16TiltUnits

section PackP16TiltRank7113
set_option linter.all false
set_option Elab.async false

section UnitTiltRank7113
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
section BevelPile
section
noncomputable section
namespace Pine71.Bevel.Tilt.Four
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {J₀ J₁ : ℕ}

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ : ℕ}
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

def count (a w z q₀ J₀ L₀ : ℕ) := (tiles a w z q₀ J₀ L₀).card
def shelf (k : Type) [Field k] (l a w z q₀ J₀ L₀ : ℕ) := Banner.palette l (frame k a w z q₀ J₀ L₀)
def stack (k : Type) [Field k] (l a w z q₀ J₀ L₀ h : ℕ) := Banner.palette l (stock k a w z q₀ J₀ L₀ 0 h)

theorem in_shelf : P ∈ shelf k l a w z q₀ J₀ L₀ ↔ P.natDegree≤l ∧ ∀ i,P.coeff i ∈ frame k a w z q₀ J₀ L₀ :=
  mem_palette

theorem in_stack : P ∈ stack k l a w z q₀ J₀ L₀ h ↔ P.natDegree≤l ∧ ∀ i,P.coeff i ∈ stock k a w z q₀ J₀ L₀ 0 h :=
  mem_palette

theorem stack_le : stack k l a w z q₀ J₀ L₀ h ≤ shelf k l a w z q₀ J₀ L₀ := palette_mono le_rfl stock_le

theorem stock_full : stock k a w z q₀ J₀ L₀ d n ≤ Contact.physical k a w w d n := by
  intro F hf
  refine DoubleCut.relax (q₀:=q₀) (z:=z) (series_mem.mpr fun x hx => ⟨?_,(series_mem.mp hf x hx).2⟩)
  exact (mem_filter.mp (series_mem.mp hf x hx).1).1

theorem stack_full : stack k l a w z q₀ J₀ L₀ h ≤ slab k l a w h := palette_mono le_rfl stock_full

theorem shelf_full : shelf k l a w z q₀ J₀ L₀ ≤ rack k l a w :=
  palette_mono le_rfl (fun _ hf => (Clipped.caps.mp (DoubleCut.caps.mp (Tilt.caps.mp (caps.mp hf).1).1).1).1)

instance finite_stack : Module.Finite k (stack k l a w z q₀ J₀ L₀ h) :=
  Submodule.finiteDimensional_of_le stack_full

theorem stack_dim (k : Type) [Field k] (l a w z q₀ J₀ L₀ h : ℕ) :
    finrank k (stack k l a w z q₀ J₀ L₀ h)=(l+1)*(h*count a w z q₀ J₀ L₀) := by
  rw [stack,palette_dim,stock_dim,volume]
  simp [count,smul_eq_mul,mul_comm]

theorem cell_mono (ha : a≤b) (hs : L₀≤L₁) :
    frame k a w z q₀ J₀ L₀ ≤ frame k b w z q₀ J₀ L₁ := by
  intro F hF
  refine member.mpr fun x hx => ?_
  have h := member.mp hF x hx
  rw [tile] at h ⊢
  omega

theorem shelf_product (hF : F ∈ frame k b u r r₀ J₁ L₁) (hP : P ∈ shelf k l a w z q₀ J₀ L₀) :
    LC F * P ∈ shelf k l (b+a) (u+w) (r+z) (r₀+q₀) (J₁+J₀) (L₁+L₀) := by
  obtain ⟨hd,h⟩ := in_shelf.mp hP
  refine in_shelf.mpr ⟨(Polynomial.natDegree_C_mul_le ..).trans hd,fun i => ?_⟩
  rw [Polynomial.coeff_C_mul]
  exact product hF (h i)

theorem shelf_const (D : Polynomial k) (hP : P ∈ shelf k l a w z q₀ J₀ L₀) :
    LC (cc D) * P ∈ shelf k l a w z q₀ J₀ L₀ := by
  have hc : cc D ∈ frame k 0 0 0 0 0 0 := caps.mpr ⟨Tilt.caps.mpr ⟨DoubleCut.caps.mpr ⟨const_box D,WeightCap.const _⟩,WeightCap.const _⟩,WeightCap.const _⟩
  simpa only [zero_add] using shelf_product hc hP

theorem thin (hh : 0<h) :
    F ∈ stock k a w z q₀ J₀ L₀ 0 h ↔ F ∈ frame k a w z q₀ J₀ L₀ ∧ ∀ x,(F.coeff x).natDegree<h := by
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
    (hF : F ∈ frame k a w z q₀ J₀ L₀) : repaint f F ∈ frame k a w z q₀ J₀ L₀ := by
  refine member.mpr fun x hx => member.mp hF x ?_
  by_contra he
  exact mem_support_iff.mp hx (by rw [repaint_coeff f hf,notMem_support_iff.mp he,hf])

theorem divide_cell (hD : 0<D.natDegree) (hF : F ∈ frame k a w z q₀ J₀ L₀) :
    ∃ G ∈ stock k a w z q₀ J₀ L₀ 0 D.natDegree,∃ R ∈ frame k a w z q₀ J₀ L₀,F=G+cc D*R := by
  have hd : (0:Polynomial k)%D=0 := by simp
  have hq : (0:Polynomial k)/D=0 := by simp
  refine ⟨repaint (· % D) F,(thin hD).mpr ⟨paint _ hd hF,fun x => ?_⟩,
    repaint (· / D) F,paint _ hq hF,?_⟩
  · rw [repaint_coeff _ hd]
    exact Polynomial.natDegree_mod_lt _ hD.ne'
  ext x : 1
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,MvPolynomial.coeff_C_mul,repaint_coeff _ hd,repaint_coeff _ hq]
  exact (EuclideanDomain.mod_add_div _ _).symm

theorem divide_shelf (hD : 0<D.natDegree) (hP : P ∈ shelf k l a w z q₀ J₀ L₀) :
    ∃ Q ∈ stack k l a w z q₀ J₀ L₀ D.natDegree,∃ S ∈ shelf k l a w z q₀ J₀ L₀,P=Q+LC (cc D)*S := by
  obtain ⟨hd,h⟩ := in_shelf.mp hP
  have hp (i : Fin (l+1)) := divide_cell hD (h i.val)
  choose G hG R hR he using hp
  let v (i : Fin (l+1)) : stock k a w z q₀ J₀ L₀ 0 D.natDegree := ⟨G i,hG i⟩
  let rows₀ (i : Fin (l+1)) : frame k a w z q₀ J₀ L₀ := ⟨R i,hR i⟩
  refine ⟨collect l _ v,⟨v,rfl⟩,collect l _ rows₀,⟨rows₀,rfl⟩,?_⟩
  apply Polynomial.ext
  intro i
  rw [Polynomial.coeff_add,Polynomial.coeff_C_mul]
  rcases lt_or_ge i (l+1) with hi|hi
  · rw [collect_low v hi,collect_low rows₀ hi]
    exact he ⟨i,hi⟩
  rw [collect_high v hi,collect_high rows₀ hi,mul_zero,add_zero]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

end Pine71.Bevel.Tilt.Four
end
end
end BevelPile

section BevelTangent
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel.Tilt.Four
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {J₀ J₁ : ℕ}

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ : ℕ}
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
theorem first_var : xx 0 ∈ frame k 1 0 0 0 0 1 := by
  refine member.mpr fun x hx => ?_
  rw [MvPolynomial.support_X,mem_singleton] at hx
  subst x
  rw [tile,ord_eq,deg_eq]
  simp [Finsupp.single_apply]

theorem raise_cell (hh : 0<h) (hF : F ∈ stock k a w z q₀ J₀ L₀ 0 h) :
    xx 0 * F ∈ stock k (a+1) w z q₀ J₀ (L₀+1) 0 h := by
  obtain ⟨hb,hf⟩ := (thin hh).mp hF
  refine (thin hh).mpr ⟨?_,?_⟩
  · simpa only [zero_add,add_comm 1] using product first_var hb
  rw [mul_comm]
  exact Light.mul_var hh hf _

theorem drop_cell (hh : 0<h) (hF : xx 0 * F ∈ stock k a w z q₀ J₀ L₀ 0 h) :
    F ∈ stock k (a-1) w z q₀ J₀ (L₀-1) 0 h ∧ (a=0 → F=0) := by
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
  exact ⟨tile.mpr ⟨hy.1,hy.2.1,by omega,by omega,by omega,by rw [deg_eq];omega⟩,hx'.2⟩

theorem stock_mono (ha : a≤b) (hs : L₀≤L₁) : stock k a w z q₀ J₀ L₀ 0 h ≤ stock k b w z q₀ J₀ L₁ 0 h := by
  intro F hF
  refine stock_mem.mpr fun x hx => ⟨?_,(stock_mem.mp hF x hx).2⟩
  exact member.mp (cell_mono ha hs (stock_le hF)) x hx

theorem raise_one (hh : 0<h) (hP : P ∈ stack k l a w z q₀ J₀ L₀ h) :
    tangent k*P ∈ stack k (l+1) (a+1) w z q₀ J₀ (L₀+1) h := by
  obtain ⟨hd,hc⟩ := in_stack.mp hP
  refine in_stack.mpr ⟨Polynomial.natDegree_mul_le.trans ?_,fun i => ?_⟩
  · rw [tangent_degree]
    omega
  rw [tangent_coeff]
  refine Submodule.sub_mem _ ?_ (raise_cell hh (hc i))
  cases i with
  | zero => rw [Polynomial.coeff_X_mul_zero];exact Submodule.zero_mem _
  | succ i => rw [Polynomial.coeff_X_mul];exact stock_mono (Nat.le_succ _) (Nat.le_succ _) (hc i)

theorem drop_coeff (hh : 0<h) (hP : tangent k*P ∈ stack k l a w z q₀ J₀ L₀ h) (i : ℕ) :
    P.coeff i ∈ stock k (a-1) w z q₀ J₀ (L₀-1) 0 h ∧ (a=0 → P.coeff i=0) := by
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

theorem drop_one (hh : 0<h) (hP : tangent k*P ∈ stack k l a w z q₀ J₀ L₀ h) :
    P ∈ stack k (l-1) (a-1) w z q₀ J₀ (L₀-1) h ∧ (a=0 → P=0) := by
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

theorem raise_many (hh : 0<h) (hP : P ∈ stack k l a w z q₀ J₀ L₀ h) (b : ℕ) :
    tangent k ^ b * P ∈ stack k (l+b) (a+b) w z q₀ J₀ (L₀+b) h := by
  induction b with
  | zero => simpa only [pow_zero,one_mul,add_zero] using hP
  | succ b ih =>
    rw [pow_succ',mul_assoc]
    exact raise_one hh ih

theorem drop_many (hh : 0<h) (hP : tangent k ^ b * P ∈ stack k l a w z q₀ J₀ L₀ h) :
    P ∈ stack k (l-b) (a-b) w z q₀ J₀ (L₀-b) h ∧ (a < b → P=0) := by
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

def remainderCell (k : Type) [Field k] (l a w z q₀ J₀ L₀ h b : ℕ) :=
  if b≤a then stack k (l-b) (a-b) w z q₀ J₀ (L₀-b) h else ⊥

theorem remainder_eq (hD : 0<D.natDegree) (hl : b≤l) (hs : a≤L₀) (w z q₀ : ℕ) :
    stack k l a w z q₀ J₀ L₀ D.natDegree ⊓ atPole D b =
      (remainderCell k l a w z q₀ J₀ L₀ D.natDegree b).map (LinearMap.mulLeft k (tangent k ^ b)) := by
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

end Pine71.Bevel.Tilt.Four
end
end
end BevelTangent

section BevelDepth
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel.Tilt.Four
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {J₀ J₁ : ℕ}

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ : ℕ}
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
def poleImg (D : Polynomial k) (l a w z q₀ J₀ L₀ b : ℕ) :=
  (shelf k l a w z q₀ J₀ L₀).map (testPole D b)

def topImg (D : Polynomial k) (l a w z q₀ J₀ L₀ b : ℕ) :=
  (stack k l a w z q₀ J₀ L₀ D.natDegree).map (testPole D b)

def endImg (D : Polynomial k) (l a w z q₀ J₀ L₀ b : ℕ) :=
  (shelf k l a w z q₀ J₀ L₀).map (liftPole D b)

theorem decompose (hD : 0 < D.natDegree) (l a w z q₀ J₀ L₀ b : ℕ) :
    poleImg D l a w z q₀ J₀ L₀ b=topImg D l a w z q₀ J₀ L₀ b ⊔ endImg D l a w z q₀ J₀ L₀ b := by
  apply le_antisymm
  · rintro _ ⟨P,hP,rfl⟩
    obtain ⟨Q,hQ,S,hS,rfl⟩ := divide_shelf hD hP
    rw [map_add]
    exact Submodule.add_mem_sup ⟨Q,hQ,rfl⟩ ⟨S,hS,rfl⟩
  refine sup_le (Submodule.map_mono stack_le) ?_
  rintro _ ⟨P,hP,rfl⟩
  exact ⟨_,shelf_const D hP,rfl⟩

theorem disjoint (hD : 0 < D.natDegree) (l a w z q₀ J₀ L₀ b : ℕ) :
    Disjoint (topImg D l a w z q₀ J₀ L₀ b) (endImg D l a w z q₀ J₀ L₀ b) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨P,hP,rfl⟩ ⟨Q,_,he⟩
  rw [lift_apply] at he
  rw [pole_eq_zero]
  apply pole_separate (Q:=Q) hD (stack_full hP)
  rw [←pole_eq_zero,map_sub,he,sub_self]

instance top_finite : Module.Finite k (topImg D l a w z q₀ J₀ L₀ b) := by
  unfold topImg
  infer_instance

def deficit (l a w z q₀ J₀ L₀ b : ℕ) :=
  if b≤a then (l-b+1)*count (a-b) w z q₀ J₀ (L₀-b) else 0

theorem end_finite (hn : D≠0) (ih : Module.Finite k (poleImg D l a w z q₀ J₀ L₀ b)) :
    Module.Finite k (endImg D l a w z q₀ J₀ L₀ (b+1)) := by
  have hs := @shift_finite k _ (Labels k) _ _ (shelf k l a w z q₀ J₀ L₀) (atPole D (b+1)) (atPole D b)
  have hh := hs (LinearMap.mulLeft k (LC (cc D)))
  have hp := hh (fun x => pole_shift (b:=b) (P:=x) hn)
  have ht := hp ih
  exact ht

theorem end_rank (hn : D≠0) (l a w z q₀ J₀ L₀ b : ℕ) :
    finrank k (endImg D l a w z q₀ J₀ L₀ (b+1))=finrank k (poleImg D l a w z q₀ J₀ L₀ b) := by
  have hs := @shift_rank k _ (Labels k) _ _ (shelf k l a w z q₀ J₀ L₀) (atPole D (b+1)) (atPole D b)
  have hh := hs (LinearMap.mulLeft k (LC (cc D)))
  have hp := hh (fun x => pole_shift (b:=b) (P:=x) hn)
  exact hp

theorem base_rank (D : Polynomial k) (l a w z q₀ J₀ L₀ : ℕ) : poleImg D l a w z q₀ J₀ L₀ 0=⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨P,hP,rfl⟩
  rw [Submodule.mem_bot,pole_eq_zero,pole_zero]
  exact Submodule.mem_top

theorem all_finite (hD : 0<D.natDegree) (l a w z q₀ J₀ L₀ b : ℕ) :
    Module.Finite k (poleImg D l a w z q₀ J₀ L₀ b) := by
  induction b with
  | zero => rw [base_rank];infer_instance
  | succ b ih =>
    have hn : D≠0 := Polynomial.ne_zero_of_natDegree_gt hD
    have ht : Module.Finite k (endImg D l a w z q₀ J₀ L₀ (b+1)) :=
      end_finite hn ih
    rw [decompose hD]
    exact finite_sup (topImg D l a w z q₀ J₀ L₀ (b+1)) (endImg D l a w z q₀ J₀ L₀ (b+1)) top_finite ht

theorem rank_step (hD : 0<D.natDegree) (l a w z q₀ J₀ L₀ b : ℕ) :
    finrank k (poleImg D l a w z q₀ J₀ L₀ (b+1))=
      finrank k (topImg D l a w z q₀ J₀ L₀ (b+1))+finrank k (poleImg D l a w z q₀ J₀ L₀ b) := by
  have hn := Polynomial.ne_zero_of_natDegree_gt hD
  have hi := all_finite hD l a w z q₀ J₀ L₀ b
  have ht : Module.Finite k (endImg D l a w z q₀ J₀ L₀ (b+1)) :=
    end_finite hn hi
  rw [decompose hD]
  have he := @add_dim k _ _ _ _ (topImg D l a w z q₀ J₀ L₀ (b+1)) (endImg D l a w z q₀ J₀ L₀ (b+1))
    top_finite ht (disjoint hD l a w z q₀ J₀ L₀ (b+1))
  rw [he]
  exact congrArg (finrank k (topImg D l a w z q₀ J₀ L₀ (b+1)) + ·) (end_rank hn l a w z q₀ J₀ L₀ b)

theorem top_rank (hD : 0<D.natDegree) (hl : b≤l) (hs : a≤L₀) (w z q₀ : ℕ) :
    finrank k (topImg D l a w z q₀ J₀ L₀ b)+D.natDegree*deficit l a w z q₀ J₀ L₀ b =
      D.natDegree*((l+1)*count a w z q₀ J₀ L₀) := by
  have hr := image_kernel (M:=Labels k) (stack k l a w z q₀ J₀ L₀ D.natDegree) (atPole D b)
  have hh : Function.Injective (LinearMap.mulLeft k (tangent k ^ b)) :=
    fun _ _ h => mul_left_cancel₀ (pow_ne_zero _ (tangent_ne k)) h
  rw [remainder_eq hD hl hs,inj_map_dim (k:=k) (M:=Labels k) (N:=Labels k) (remainderCell k l a w z q₀ J₀ L₀ D.natDegree b) (f:=LinearMap.mulLeft k (tangent k^b)) hh,stack_dim] at hr
  change finrank k (topImg D l a w z q₀ J₀ L₀ b)+finrank k (remainderCell k l a w z q₀ J₀ L₀ D.natDegree b)=_ at hr
  rw [mul_left_comm D.natDegree,←hr]
  apply congrArg (Nat.add _)
  rw [deficit,remainderCell]
  by_cases hh : b≤a
  · rw [ite_eq_left hh,ite_eq_left hh,stack_dim];ring
  rw [ite_eq_right hh,ite_eq_right hh,mul_zero,finrank_bot]

theorem rank_depth (hD : 0<D.natDegree) (hb : b≤l) (hs : a≤L₀) (w z q₀ : ℕ) :
    finrank k (poleImg D l a w z q₀ J₀ L₀ b)+D.natDegree*(∑ j ∈ range b,deficit l a w z q₀ J₀ L₀ (j+1))=
      D.natDegree*(b*((l+1)*count a w z q₀ J₀ L₀)) := by
  induction b with
  | zero => rw [base_rank,finrank_bot,sum_range_zero,zero_mul,mul_zero,zero_add]
  | succ b ih =>
    rw [rank_step hD,sum_range_succ,mul_add,add_comm (D.natDegree * _),add_add_add_comm,
      top_rank hD hb hs,ih (by omega)]
    ring

end Pine71.Bevel.Tilt.Four
end
end
end BevelDepth

section BevelExact
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel.Tilt.Four
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {J₀ J₁ : ℕ}

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ : ℕ}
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
def degree (a w z p J₀ L₀ : ℕ) := ∑ x ∈ tiles a w z p J₀ L₀,x.degree
def depth (a w z p J₀ L₀ : ℕ) := ∑ x ∈ tiles a w z p J₀ L₀,(x 1+x 2+x 3)
def poles (a w z p J₀ L₀ : ℕ) := ∑ x ∈ tiles a w z p J₀ L₀,(x 0+1).choose 2

def raise0 (v : ℕ) (x : Shape) : Shape := vec (x 0+v) (x 1) (x 2) (x 3)
def drop0 (v : ℕ) (x : Shape) : Shape := vec (x 0-v) (x 1) (x 2) (x 3)

theorem grow (v : ℕ) (x : Shape) : drop0 v (raise0 v x)=x := by
  ext i;fin_cases i
  · exact Nat.add_sub_cancel _ _
  all_goals rfl

theorem shrink (h : v≤x 0) : raise0 v (drop0 v x)=x := by
  ext i;fin_cases i
  · exact Nat.sub_add_cancel h
  all_goals rfl

theorem add_cap (x : Shape) (v a w z p J₀ L₀ : ℕ) :
    raise0 v x ∈ tiles (a+v) w z p J₀ (L₀+v) ↔ x ∈ tiles a w z p J₀ L₀ := by
  rw [tile,tile,ord_eq,deg_eq,ord_eq x,deg_eq x]
  change (x 0+v+x 1+x 2+x 3≤a+v ∧ x 1+2*x 2+3*x 3≤w ∧ x 3≤z ∧ x 2+x 3≤p ∧ x 2+2*x 3≤J₀ ∧
    x 0+v+x 1+x 2+x 3+(x 1+x 2+x 3)≤L₀+v) ↔ _
  omega

theorem deficit_sum (hj : j<l) (hs : a≤L₀) (w z p : ℕ) :
    deficit l a w z p J₀ L₀ (j+1) = ∑ x ∈ tiles a w z p J₀ L₀,if j<x 0 then (l-j) else 0 := by
  rw [←sum_filter,sum_const,smul_eq_mul,mul_comm,deficit]
  split
  · rename_i he
    rw [show l-(j+1)+1=l-j by omega,count]
    apply congrArg ((l-j)*·)
    refine card_nbij' (raise0 (j+1)) (drop0 (j+1)) ?_ ?_ ?_ ?_
    · intro x hx
      have h := (add_cap x (j+1) _ _ _ _ _ _).mpr hx
      rw [Nat.sub_add_cancel he,Nat.sub_add_cancel (he.trans hs)] at h
      exact mem_filter.mpr ⟨h,show j<x 0+(j+1) by omega⟩
    · intro x hx
      obtain ⟨h,hx'⟩ := mem_filter.mp hx
      change drop0 (j+1) x ∈ tiles (a-(j+1)) w z p J₀ (L₀-(j+1))
      rw [←add_cap _ (j+1),shrink (by omega : j+1≤x 0),Nat.sub_add_cancel he,Nat.sub_add_cancel (he.trans hs)]
      exact h
    · exact fun x _ => grow _ _
    · exact fun _ hx => shrink (mem_filter.mp hx).2
  · rename_i he
    have hg : (tiles a w z p J₀ L₀).filter (fun x => j<x 0)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx,hy⟩ := mem_filter.mp hx
      have hz := (tile.mp hx).1
      rw [deg_eq] at hz;omega
    rw [hg,card_empty,mul_zero]

theorem penalty_sum (hv : v≤l) :
    (∑ j ∈ range v,(l-j))+(v+1).choose 2 = (l+1)*v := by
  induction v with
  | zero => simp
  | succ v ih =>
    specialize ih (by omega)
    rw [sum_range_succ,Nat.choose_succ_succ' (v+1) 1,Nat.choose_one_right,Nat.mul_succ,show 1+1=(2:ℕ) by rfl]
    omega

theorem total_loss (ha : a≤b) (hb : b≤l) (hs : a≤L₀) (w z p : ℕ) :
    (∑ j ∈ range b,deficit l a w z p J₀ L₀ (j+1))+poles a w z p J₀ L₀+(l+1)*depth a w z p J₀ L₀ =
    (l+1)*degree a w z p J₀ L₀ := by
  have hh : (∑ j ∈ range b,deficit l a w z p J₀ L₀ (j+1)) =
      ∑ x ∈ tiles a w z p J₀ L₀,∑ j ∈ range b,if j<x 0 then l-j else 0 := by
    rw [sum_comm (s:=tiles a w z p J₀ L₀)]
    exact sum_congr rfl fun j hj => deficit_sum ((mem_range.mp hj).trans_le hb) hs w z p
  rw [hh,poles,depth,degree,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hd := (tile.mp hx).1
  rw [deg_eq] at hd
  have hf : (range b).filter (fun j => j<x 0)=range (x 0) := by
    ext j
    rw [mem_filter,mem_range,mem_range];omega
  rw [←sum_filter,hf,penalty_sum (by omega),deg_eq,←Nat.mul_add]
  ring

theorem exact_rank (hD : 0<D.natDegree) (ha : a≤b) (hb : b≤l) (hs : a≤L₀) (w z p : ℕ) :
    finrank k (poleImg D l a w z p J₀ L₀ b)+D.natDegree*((l+1)*degree a w z p J₀ L₀)=
    D.natDegree*((l+1)*(b*count a w z p J₀ L₀+depth a w z p J₀ L₀)+poles a w z p J₀ L₀) := by
  rw [←total_loss ha hb hs,mul_add,mul_add,←add_assoc,←add_assoc,rank_depth hD hb hs]
  ring

end Pine71.Bevel.Tilt.Four
end
end
end BevelExact
section BevelStore
section
noncomputable section
namespace Pine71.Bevel.Tilt.Four
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {J₀ J₁ : ℕ}

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ : ℕ}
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
theorem rack_cC (hF : F ∈ frame k a w z q₀ J₀ L₀) : LC F ∈ shelf k 0 a w z q₀ J₀ L₀ := by
  refine in_shelf.mpr ⟨by simp,fun i => ?_⟩
  cases i with
  | zero => rw [Polynomial.coeff_C_zero];exact hF
  | succ i => rw [Polynomial.coeff_C_succ];exact zero_mem _

theorem rack_xC (hP : P ∈ shelf k l a w z q₀ J₀ L₀) : P*LV ∈ shelf k (l+1) a w z q₀ J₀ L₀ := by
  obtain ⟨hd,hf⟩ := in_shelf.mp hP
  refine in_shelf.mpr ⟨(Polynomial.natDegree_mul_le).trans
    (Nat.add_le_add hd Polynomial.natDegree_X_le),fun i => ?_⟩
  cases i with
  | zero => rw [Polynomial.coeff_mul_X_zero];exact zero_mem _
  | succ i => rw [Polynomial.coeff_mul_X];exact hf i

theorem rack_lineC (hP : P ∈ shelf k l a w z q₀ J₀ L₀) (A B : Polynomial k) :
    P*line A B ∈ shelf k (l+1) a w z q₀ J₀ L₀ := by
  have h₁ := shelf_const A (rack_xC hP)
  have h₂ := shelf_const B hP
  rw [Banner.line,mul_add,mul_left_comm P (LC (cc A)) LV,mul_comm P (LC (cc B))]
  have h₃ : shelf k l a w z q₀ J₀ L₀ ≤ shelf k (l+1) a w z q₀ J₀ L₀ := palette_mono (Nat.le_succ l) le_rfl
  exact Submodule.add_mem _ h₁ (h₃ h₂)

theorem rack_line_powC (hP : P ∈ shelf k l a w z q₀ J₀ L₀) (A B : Polynomial k) (i : ℕ) :
    P*line A B^i ∈ shelf k (l+i) a w z q₀ J₀ L₀ := by
  induction i with
  | zero => rwa [pow_zero,mul_one,add_zero]
  | succ i ih =>
    rw [pow_succ,←mul_assoc,←Nat.add_assoc]
    exact rack_lineC ih A B

theorem polar_rackC (hP : P ∈ shelf k l a w z q₀ J₀ L₀) (A B C D : Polynomial k) :
    polar l (line A B) (line C D) P ∈ shelf k l a w z q₀ J₀ L₀ := by
  obtain ⟨hd,hf⟩ := in_shelf.mp hP
  rw [polar_sum hd]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hx := rack_line_powC (rack_line_powC (rack_cC (hf i)) A B i) C D (l-i)
  rwa [zero_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))] at hx

theorem stable_axis (A : Axis k) (P : Labels k) (hp : P ∈ shelf k l a w z q₀ J₀ L₀) :
    A.swap l P ∈ shelf k l a w z q₀ J₀ L₀ :=
  polar_rackC hp _ _ _ _

theorem linear_lowerC (a w z q₀ J₀ L₀ d n : ℕ) :
    n*count a w z q₀ J₀ L₀ ≤ volume a w z q₀ J₀ L₀ d n+d*degree a w z q₀ J₀ L₀ := by
  rw [count,mul_comm,←smul_eq_mul,←sum_const,volume,degree,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun x _ => by omega

theorem linear_exactC (hn : d*a≤n) (w z q₀ J₀ L₀ : ℕ) :
    n*count a w z q₀ J₀ L₀ = volume a w z q₀ J₀ L₀ d n+d*degree a w z q₀ J₀ L₀ := by
  rw [count,mul_comm,←smul_eq_mul,←sum_const,volume,degree,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun x hx =>
    (Nat.sub_add_cancel ((Nat.mul_le_mul_left d (tile.mp hx).1).trans hn)).symm

theorem stretchC (hh : H ∈ frame k c u t₀ r₀ J₁ L₁) (hc : c≤a) (hu : u≤w) (hz : t₀≤z) (hr : r₀≤q₀) (hJ : J₁≤J₀) (hL : L₁≤L₀)
    (hP : P ∈ shelf k l (a-c) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)) : LC H*P ∈ shelf k l a w z q₀ J₀ L₀ := by
  have hx := shelf_product hh hP
  rwa [Nat.add_sub_of_le hc,Nat.add_sub_of_le hu,Nat.add_sub_of_le hz,Nat.add_sub_of_le hr,Nat.add_sub_of_le hJ,Nat.add_sub_of_le hL] at hx

def store (pin msg : ι → k) (μ : ι → ℕ) (H : Form k) (D : Polynomial k)
    (π : Labels k →ₗ[k] Labels k) (l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n : ℕ) :=
  curtail (k:=k) (M:=Labels k) (atPole D a)
    (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))
    (Banner.palette l (reserveC pin msg μ H a w z q₀ J₀ L₀ d n)) (LinearMap.mulLeft k (LC H)) π

theorem in_store : P ∈ store pin msg μ H D π l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n ↔
    P ∈ Banner.palette l (reserveC pin msg μ H a w z q₀ J₀ L₀ d n) ∧
      ∃ S ∈ shelf k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁),π P-LC H*S ∈ atPole D a := by
  unfold store
  exact in_curtail (M:=Labels k) (atPole D a)
    (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))
    (Banner.palette l (reserveC pin msg μ H a w z q₀ J₀ L₀ d n))
    (LinearMap.mulLeft k (LC H)) π P

theorem store_le : store pin msg μ H D π l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n ≤ Banner.palette l (stock k a w z q₀ J₀ L₀ d n) :=
  fun _ hp => palette_mono le_rfl reserve_leC (in_store.mp hp).1

theorem store_sub : store pin msg μ H D π l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n ≤ archive pin msg μ H D π l a w d n := by
  intro P hp
  obtain ⟨hP,S,hS,he⟩ := in_store.mp hp
  refine in_archive.mpr ⟨palette_mono le_rfl ?_ hP,S,shelf_full hS,he⟩
  intro F hF
  exact ⟨stock_full hF.1,hF.2⟩

instance store_finite : Module.Finite k (store pin msg μ H D π l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n) :=
  Submodule.finiteDimensional_of_le (K:=k) (V:=Labels k) store_sub

theorem store_rank (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (ha : H.totalDegree≤a) (hw : Raw.index H≤w) (hz : t₀≤z) (hr : r₀≤q₀) (hJ : J₁≤J₀) (hL : L₁≤L₀)
    (ht : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ J₁ L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ J₀ L₀,π P ∈ shelf k l a w z q₀ J₀ L₀)
    (pin msg : ι → k) (μ : ι → ℕ) (d n : ℕ) :
    (l+1)*finrank k (reserveC pin msg μ H a w z q₀ J₀ L₀ d n)+
        finrank k (poleImg D l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) a) ≤
      finrank k (poleImg D l a w z q₀ J₀ L₀ a)+finrank k (store pin msg μ H D π l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n) := by
  have hs := @curtail_bound k _ (Labels k) _ _ (shelf k l a w z q₀ J₀ L₀) (atPole D a)
    (shelf k l (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))
    (Banner.palette l (reserveC pin msg μ H a w z q₀ J₀ L₀ d n))
  have h₁ := hs (LinearMap.mulLeft k (LC H)) π
  have h₂ := h₁ (all_finite hD l a w z q₀ J₀ L₀ a) (palette_finite (l:=l) (V:=reserveC pin msg μ H a w z q₀ J₀ L₀ d n))
  have h₃ := h₂ (fun P hP => hp P (palette_mono le_rfl (reserve_leC.trans stock_le) hP))
  have h₄ := h₃ (fun P hP => stretchC ht ha hw hz hr hJ hL hP)
  have h₅ := h₄ (fun P => pole_cancel (P:=P) (b:=a) hh (Polynomial.ne_zero_of_natDegree_gt hD))
  rw [←palette_dim]
  exact h₅

end Pine71.Bevel.Tilt.Four
end
end
end BevelStore

section BevelCash
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel.Tilt.Four
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {J₀ J₁ : ℕ}

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ : ℕ}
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
def creditC (l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u n L h : ℕ) :=
  (l+1)*(n*count a w z q₀ J₀ L₀+L*count (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)+131071*degree (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)+
    h*depth (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))+h*poles (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)

def debitC (l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u n h δ c : ℕ) :=
  (l+1)*(n*count (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)+131071*degree a w z q₀ J₀ L₀+h*depth a w z q₀ J₀ L₀+262144*δ+c)+h*poles a w z q₀ J₀ L₀

theorem residual_columnsC {L : ℕ} (hn : L+131071*(a-b)≤n) (w z q₀ J₀ L₀ h : ℕ) :
    (n+h*a)*count (a-b) w z q₀ J₀ L₀ =
      volume (a-b) w z q₀ J₀ L₀ (131071+h) (n+h*a-L)+(131071+h)*degree (a-b) w z q₀ J₀ L₀+L*count (a-b) w z q₀ J₀ L₀ := by
  have he : (131071+h)*(a-b) ≤ n+h*a-L := by
    rw [add_mul]
    have := Nat.mul_le_mul_left h (Nat.sub_le a b)
    omega
  rw [←linear_exactC he,←add_mul,Nat.sub_add_cancel (by omega)]

end Pine71.Bevel.Tilt.Four
end
end
end BevelCash
section
noncomputable section
namespace Pine71.Bevel.Tilt.Four
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {J₀ J₁ : ℕ}

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ : ℕ}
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
def topTag {B : Type} [CommSemiring B] (F : MvPolynomial Coord B) :=
  weightedTotalDegree tag4 F

theorem tag_mul (hf : F≠0) (hg : G≠0) : topTag (F*G)=topTag F+topTag G := by
  let L := FractionRing (Polynomial k)
  let φ := MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) L)
  have he (T : Form k) : topTag (φ T) = topTag T := by
    unfold topTag weightedTotalDegree φ
    rw [base_support]
  rw [←he,map_mul,topTag,weight_mul _ (base_ne hf) (base_ne hg)]
  exact congrArg₂ Nat.add (he F) (he G)

theorem joint_box : F ∈ frame k a w z q₀ J₀ L₀ ↔
    F.totalDegree≤a ∧ Raw.index F≤w ∧ Clipped.endWeight F≤z ∧ topPair F≤q₀ ∧ topTag F≤J₀ ∧ topSlope F≤L₀ := by
  rw [caps,Tilt.caps,DoubleCut.caps,Clipped.clipped_box,topPair,topTag,topSlope]
  simp only [weightedTotalDegree,Finset.sup_le_iff,WeightCap]
  tauto

theorem tag_eq_four (he : Clipped.endWeight H = 2) (hp : topPair H = 2) : topTag H = 4 := by
  have hu : topTag H ≤ 4 := by
    refine Finset.sup_le fun x hx => ?_
    have ht : Finsupp.weight DoubleCut.tag x ≤ topPair H := le_sup (f:=Finsupp.weight DoubleCut.tag) hx
    rw [tag4_eq]
    rw [DoubleCut.tag_eq] at ht
    omega
  have hl : Clipped.endWeight H ≤ topTag H / 2 := by
    refine Finset.sup_le fun x hx => ?_
    have ht : Finsupp.weight tag4 x ≤ topTag H := le_sup (f:=Finsupp.weight tag4) hx
    rw [Clipped.tag_eq]
    rw [tag4_eq] at ht
    omega
  omega

def multipleC (H : Form k) (a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n : ℕ) :=
  (stock k (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) d
    (n-altitude d H)).map (LinearMap.mulLeft k H)

instance multiple_finiteC : Module.Finite k (multipleC H a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n) := by
  unfold multipleC
  infer_instance

theorem multiple_dimC (H : Form k) (a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n : ℕ) :
    finrank k (multipleC H a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n) ≤
      volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) d (n-altitude d H) := by
  rw [←stock_dim k]
  exact Submodule.finrank_map_le ..

theorem factor_physicalC (ht : Clipped.endWeight H = t₀ ∨ w-Raw.index H≤z-t₀) (hp : topPair H = r₀ ∨ w-Raw.index H≤q₀-r₀) (hjt : topTag H = J₁) (hsl : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁) (hF : F ∈ stock k a w z q₀ J₀ L₀ d n) (hd : H ∣ F) :
    F ∈ multipleC H a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n := by
  by_cases h₀ : F = 0
  · rw [h₀]
    exact zero_mem _
  obtain ⟨x,hx⟩ := support_nonempty.mpr h₀
  have hn := (Nat.zero_le _).trans_lt (stock_mem.mp hF _ hx).2
  obtain ⟨G,rfl⟩ := hd
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h₀
  obtain ⟨hb,hh⟩ := (stock_iff hn).mp hF
  rw [joint_box,totalDegree_mul_of_isDomain h₁ h₂,index_mul h₁ h₂,
    Clipped.endWeight_eq,degreeOf_mul_eq h₁ h₂,←Clipped.endWeight_eq H,←Clipped.endWeight_eq G,pair_mul h₁ h₂,tag_mul h₁ h₂,slope_mul h₁ h₂] at hb
  rw [altitude_mul h₁ h₂] at hh
  have ⟨hv,hq⟩ := index_caps G
  have hs := (slope_range G).2
  refine ⟨G,(stock_iff (by omega)).mpr ⟨joint_box.mpr ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩,by omega⟩,rfl⟩

variable {V : Submodule k (Labels k)}
theorem layer_stopC (htop : Clipped.endWeight H = t₀ ∨ w-Raw.index H≤z-t₀) (hp₀ : topPair H = r₀ ∨ w-Raw.index H≤q₀-r₀) (hjt : topTag H = J₁) (hsl : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁) (hv : V≤Banner.palette l (stock k a w z q₀ J₀ L₀ d n))
    (hh : ∀ P ∈ Banner.layer V H l a w d n r,LC H ∣ P) :
    finrank k (Banner.layer V H l a w d n r) ≤ (l+1)*volume (a-H.totalDegree)
      (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) d (n-Raw.altitude d H) := by
  have he : Banner.layer V H l a w d n r ≤ Banner.palette l (multipleC H a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ d n) := by
    intro P hP
    obtain ⟨hd,hf⟩ := mem_palette.mp (hv hP.1)
    have ht := (Polynomial.C_dvd_iff_dvd_coeff H P).mp (hh P hP)
    exact mem_palette.mpr ⟨hd,fun i => factor_physicalC htop hp₀ hjt hsl (hf i) (ht i)⟩
  refine (Submodule.finrank_mono (R:=k) (M:=Labels k) he).trans ?_
  rw [palette_dim]
  exact Nat.mul_le_mul_left _ (multiple_dimC ..)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable {M : Type} [AddCommGroup M] [Module E M] {ρ : Labels k → M}
  {V : Submodule k (Labels k)} {bill : ℕ → ℕ}

variable {cap : ℕ → Submodule E M} {fees bdr : ℕ → ℕ}

theorem sieveC [Module.Finite k V] (hz : faithful H E ρ) (htop : Clipped.endWeight H = t₀ ∨ w-Raw.index H≤z-t₀) (hp₀ : topPair H = r₀ ∨ w-Raw.index H≤q₀-r₀) (hjt : topTag H = J₁) (hsl : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁) (hv : V≤Banner.palette l (stock k a w z q₀ J₀ L₀ d n))
    (h₀ : cap 0=⊥) (hc : Monotone cap)
    (hf : ∀ t,Module.Finite E (cap t)) (hm : ∀ t≤w,finrank E (cap (t+1))=finrank E (cap t)+(l+1)*fees t)
    (hV : ∀ P ∈ V,ρ P ∈ cap (w+1))
    (hg : ∑ t ∈ range (w+1),fees t*bdr t ≤ c)
    (hp : (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H)
      (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) d (n-Raw.altitude d H) < finrank k V) :
    ∃ t≤w,∃ y ∈ fleet E ρ (Banner.layer V H l a w d n (bdr t)),y ∈ cap (t+1) ∧ y≠0 := by
  by_contra! hx
  have hr : ∀ t≤w,Disjoint (fleet E ρ (Banner.layer V H l a w d n (bdr t))) (cap (t+1)) :=
    fun t ht => Submodule.disjoint_def.mpr (hx t ht)
  have hs : ∀ P ∈ Banner.layer V H l a w d n (bdr w),LC H ∣ P :=
    fun P hP => zero_factor hz (hx w le_rfl _ (enters hP) (hV P hP.1))
  have hh : ∑ r ∈ range (bdr w),due w (fun t => (l+1)*fees t) bdr r ≤ (l+1)*c := by
    apply (due_total ..).trans
    simp_rw [Nat.mul_assoc]
    rw [←mul_sum]
    exact Nat.mul_le_mul_left _ hg
  have hv' : V ≤ physically k l a w d n := hv.trans (palette_mono le_rfl stock_full)
  have hb := layer_bill (V:=V) (H:=H) (l:=l) (a:=a) (w:=w) (d:=d) (n:=n)
    (bill:=due w (fun t => (l+1)*fees t) bdr) (m:=bdr w) hz
    (fun r _ => fleet_limit h₀ hc hf hm hV hr r)
  rw [layer_start hv'] at hb
  exact hp.not_ge (hb.trans (Nat.add_le_add hh (layer_stopC htop hp₀ hjt hsl hv hs)))

end Pine71.Bevel.Tilt.Four
end
end

noncomputable section
namespace Pine71.Bevel.Tilt.Four
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
variable {a b c d w u z p J₀ L s m g h e n Y₀ : ℕ}
variable {x : Shape}
theorem by_row {R : ℕ} (f : ℕ → ℕ → ℕ) (ha : w ≤ a) (hl : 2*w ≤ L) :
    (∑ x ∈ tiles a w z p R L, f x.degree (x 1+x 2+x 3)) =
      ∑ g ∈ range (w+1),
        ∑ j ∈ range (last3 z (min g p) (min R (w-g))+1),
          ∑ _i ∈ range (last2 (min g p) (min R (w-g)) j+1),
            ∑ k ∈ range (last0 a L g+1),f (k+g) g := by
  have e : (∑ x ∈ tiles a w z p R L, f x.degree (x 1+x 2+x 3)) =
      ∑ x ∈ indexBox a w z p R L,f (x.2.2.2+x.1) x.1 := by
    refine sum_bij' (fun x _ => indexOf x) (fun x _ => pointOf x) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [tile,ord_eq,deg_eq] at hx
      simp only [indexOf,indexBox,mem_sigma,mem_range,last3,last2,last0]
      omega
    · rintro ⟨g,j,i,k⟩ hx
      simp only [indexBox,mem_sigma,mem_range,last3,last2,last0] at hx
      rw [tile,ord_eq,deg_eq]
      change k+(g-i-j)+i+j ≤ a ∧ (g-i-j)+2*i+3*j ≤ w ∧ j ≤ z ∧ i+j ≤ p ∧
        i+2*j ≤ R ∧ k+(g-i-j)+i+j+((g-i-j)+i+j) ≤ L
      omega
    · intro x hx
      ext i
      fin_cases i
      · rfl
      · change x 1+x 2+x 3-x 2-x 3 = x 1
        omega
      · rfl
      · rfl
    · rintro ⟨g,j,i,k⟩ hx
      simp only [indexBox,mem_sigma,mem_range,last3,last2,last0] at hx
      change (⟨g-i-j+i+j,j,i,k⟩ : Indices) = _
      rw [show g-i-j+i+j = g by omega]
    intro x hx
    rw [deg_eq]
    change f (x 0+x 1+x 2+x 3) (x 1+x 2+x 3) = f (x 0+(x 1+x 2+x 3)) (x 1+x 2+x 3)
    simp only [add_assoc]
  rw [e]
  simp only [indexBox,sum_sigma]


def valueAt (a w z p J₀ c d h e g : ℕ) :=
  let s := a-g
  multiplicity z (min g p) (min J₀ (w-g)) *
    ((s+1)*(c+d*g+h*g) + d*(s*(s+1)/2) + e*(s*(s+1)*(s+2)/6))

theorem by_index (s g c d h e : ℕ) :
    ∑ i ∈ range (s+1),item c d h e (i+g) g =
      (s+1)*(c+d*g+h*g) + d*(s*(s+1)/2) + e*(s*(s+1)*(s+2)/6) := by
  have hs : (∑ i ∈ range (s+1),i) = s*(s+1)/2 := by
    have h₁ := sum_range_id_mul_two (s+1)
    rw [Nat.add_sub_cancel,mul_comm (s+1)] at h₁
    omega
  have hw : (∑ i ∈ range (s+1),(i+1).choose 2) = s*(s+1)*(s+2)/6 := by
    suffices (∑ i ∈ range (s+1),(i+1).choose 2)*6 = s*(s+1)*(s+2) by omega
    clear hs
    induction s with
    | zero => simp
    | succ s ih =>
      rw [sum_range_succ,add_mul,ih]
      have he := pole_twice (s+1)
      push_cast at he
      have hz : 2*((s+1+1).choose 2) = (s+1)*(s+1+1) := by exact_mod_cast he
      rw [show (s+1+1).choose 2*6 = 2*((s+1+1).choose 2)*3 by ring,hz]
      ring
  simp only [item,Nat.add_sub_cancel,mul_add,sum_add_distrib,←mul_sum,hs,hw,sum_const,
    card_range,nsmul_eq_mul,Nat.cast_id]
  rw [←mul_sum,hs]
  ring

def full (a w z p J₀ c d h e : ℕ) :=
  rectangle (valueAt a w z p J₀ c d h e) (w+1) 256

theorem full_eq (hw : w ≤ a) (z p J₀ c d h e : ℕ) :
    full a w z p J₀ c d h e =
      ∑ x ∈ physical a w z p J₀,item c d h e x.degree (x 1+x 2+x 3) := by
  rw [full,rectangle_eq,←full_tile,by_row _ hw (by omega)]
  refine sum_congr rfl fun g hg => ?_
  have hs : last0 a (2*a) g = a-g := by
    rw [mem_range] at hg
    unfold last0
    omega
  simp only [valueAt,hs,by_index,sum_const,card_range,nsmul_eq_mul,Nat.cast_id]
  rw [←sum_mul,coefficient]

/-- Every slope deletion already meets the fourth cap. -/
theorem removal (hf : Fit a w z p (a+w-L)) (hj : a+w-L ≤ J₀) (f : ℕ → ℕ → ℕ) :
    (∑ x ∈ physical a w z p J₀,f x.degree (x 1+x 2+x 3)) =
      (∑ x ∈ tiles a w z p J₀ L,f x.degree (x 1+x 2+x 3)) + sumRows a w (a+w-L) f := by
  have he := loss_eq hf f
  rw [←Bevel.tiles_eq a w z p L] at he
  have hi : (∑ x ∈ physical a w z p J₀,f x.degree (x 1+x 2+x 3)) +
      (∑ x ∈ Bevel.tiles a w z p L,f x.degree (x 1+x 2+x 3)) =
      (∑ x ∈ tiles a w z p J₀ L,f x.degree (x 1+x 2+x 3)) +
      ∑ x ∈ Hinge.pool a w z p,f x.degree (x 1+x 2+x 3) := by
    rw [physical,Bevel.tiles,tiles,sum_filter,sum_filter,sum_filter,←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨ha,hw,_⟩ := Hinge.inside.mp hx
    rw [ord_eq] at hw
    simp only [slope_eq]
    split_ifs <;> omega
  omega

def value (a w z p J₀ L c d h e : ℕ) := full a w z p J₀ c d h e - fastRows a w (a+w-L) c d h e

theorem value_eq (hf : Fit a w z p (a+w-L)) (hj : a+w-L ≤ J₀) (c d h e : ℕ) :
    value a w z p J₀ L c d h e =
      ∑ x ∈ tiles a w z p J₀ L,item c d h e x.degree (x 1+x 2+x 3) := by
  have ha := hf.tall
  rw [value,full_eq (by omega),fastRows_eq hf.tall hf.narrow,removal hf hj,Nat.add_sub_cancel]

theorem count_value (hf : Fit a w z p (a+w-L)) (hj : a+w-L ≤ J₀) :
    count a w z p J₀ L = value a w z p J₀ L 1 0 0 0 := by
  rw [value_eq hf hj]
  simp only [count,item,zero_mul,zero_add,one_mul,add_zero,Bevel.first_eq,sum_const,smul_eq_mul,mul_one]

theorem degree_value (hf : Fit a w z p (a+w-L)) (hj : a+w-L ≤ J₀) :
    degree a w z p J₀ L = value a w z p J₀ L 0 1 0 0 := by
  rw [value_eq hf hj]
  simp only [degree,item,zero_mul,zero_add,one_mul,add_zero,Bevel.first_eq,sum_const,smul_eq_mul,mul_one]

theorem depth_value (hf : Fit a w z p (a+w-L)) (hj : a+w-L ≤ J₀) :
    depth a w z p J₀ L = value a w z p J₀ L 0 0 1 0 := by
  rw [value_eq hf hj]
  simp only [depth,item,zero_mul,zero_add,one_mul,add_zero,Bevel.first_eq,sum_const,smul_eq_mul,mul_one]

theorem poles_value (hf : Fit a w z p (a+w-L)) (hj : a+w-L ≤ J₀) :
    poles a w z p J₀ L = value a w z p J₀ L 0 0 0 1 := by
  rw [value_eq hf hj]
  simp only [poles,item,zero_mul,zero_add,one_mul,add_zero,Bevel.first_eq,sum_const,smul_eq_mul,mul_one]

end Pine71.Bevel.Tilt.Four
end
end UnitTiltRank7113

end PackP16TiltRank7113
